import { randomUUID } from 'node:crypto'
import { appendFile, mkdir, readFile, readdir, rename, rm, writeFile } from 'node:fs/promises'
import { extname, join } from 'node:path'

type Input = Record<string, unknown>
type Handler = (input: Input) => unknown
type Field = {
  key: string; label: string; kind?: string; hint?: string; upload?: string; accept?: string; maxBytes?: number
  min?: number; max?: number
}
type Component = { type: 'form'; title: string; action: string; submitLabel: string; initial: Input; fields: Field[] }
type ThemeManifest = {
  schemaVersion: 1
  id: string
  label: string
  palettes?: Partial<Record<'light' | 'dark', Record<string, string>>>
  assets?: Record<string, string>
  portraitBackground?: string
  surfaces?: Partial<Record<'panel' | 'card' | 'inset', { blur?: number; opacity?: number }>>
  wallpaper?: { blur?: number; dim?: number; volume?: number }
}
type PluginContext = {
  get(service: 'mas.ui'): { scope(ctx: PluginContext, page: undefined, queries: Record<string, Handler>, actions: Record<string, Handler>): void }
  get(service: 'mas.theme'): {
    register(ctx: PluginContext, manifest: ThemeManifest, options: { root: string }): { update(manifest: ThemeManifest): void }
    snapshot(): { preference: { mode: string; railCollapsed?: boolean } }
    select(input: Input): unknown
  }
  get(service: 'mas.files'): { forPlugin(id: string): { data(...segments: string[]): Promise<string> } }
  get(service: 'mas.settings'): { section(ctx: PluginContext, id: string, section: { title: string; order?: number; components: Component[] }): void }
  inject(services: string[], callback: (ctx: PluginContext) => void): void
  effect(callback: () => () => void): void
}

type Slot = 'background' | 'portrait'
type Media = { file: string; name: string }
type Settings = {
  background?: Media
  portrait?: Media
  primary?: string
  tint?: boolean
  blur?: number
  dim?: number
  volume?: number
  cardBlur?: number
  cardOpacity?: number
}
type Upload = { path: string; extension: string; name: string; size: number; received: number; expires: ReturnType<typeof setTimeout> }

const pluginId = 'auto-mas-plugin-theme-custom'
const themeId = 'custom'
const mediaTypes = new Set(['.png', '.jpg', '.jpeg', '.webp', '.mp4', '.webm'])
const accept = '.png,.jpg,.jpeg,.webp,.mp4,.webm,image/png,image/jpeg,image/webp,video/mp4,video/webm'
const maxBytes = 200 * 1024 * 1024
const maxChunk = 4 * 1024 * 1024
const uploadLifetime = 30 * 60_000

function optionalNumber(value: unknown, label: string, max: number) {
  if (value === undefined || value === null || value === '') return undefined
  if (typeof value !== 'number' || !Number.isFinite(value) || value < 0 || value > max) throw new Error(`${label}须为 0 至 ${max} 之间的数字`)
  return value
}

type Rgb = [number, number, number]
// The console's built-in neutral colors. A custom accent keeps their lightness and replaces their hue.
const neutrals = {
  light: { background: '#f4f6fb', surface: '#ffffff', text: '#17233c', muted: '#5e6c84', border: '#e2e7f0',
    sidebar: '#101a32', 'sidebar-text': '#bfcae0', console: '#16213a', 'console-text': '#e1e9fb' },
  dark: { background: '#121827', surface: '#1b2436', text: '#ebf0fc', muted: '#a6b4cc', border: '#35415a',
    sidebar: '#0e1524', 'sidebar-text': '#bfcce4', console: '#101827', 'console-text': '#e1e9fb' },
} as const

function toRgb(hex: string): Rgb {
  return [1, 3, 5].map(start => Number.parseInt(hex.slice(start, start + 2), 16)) as Rgb
}
function toHex(rgb: Rgb) {
  return `#${rgb.map(channel => Math.round(Math.min(255, Math.max(0, channel))).toString(16).padStart(2, '0')).join('')}`
}
function toHsl([r, g, b]: Rgb): Rgb {
  const [red, green, blue] = [r / 255, g / 255, b / 255]
  const max = Math.max(red, green, blue), min = Math.min(red, green, blue), delta = max - min
  const lightness = (max + min) / 2
  if (!delta) return [0, 0, lightness]
  const hue = max === red ? ((green - blue) / delta) % 6 : max === green ? (blue - red) / delta + 2 : (red - green) / delta + 4
  return [(hue * 60 + 360) % 360, delta / (1 - Math.abs(2 * lightness - 1)), lightness]
}
function fromHsl([hue, saturation, lightness]: Rgb): Rgb {
  const chroma = (1 - Math.abs(2 * lightness - 1)) * saturation
  const second = chroma * (1 - Math.abs((hue / 60) % 2 - 1)), base = lightness - chroma / 2
  const [r, g, b] = hue < 60 ? [chroma, second, 0] : hue < 120 ? [second, chroma, 0] : hue < 180 ? [0, chroma, second]
    : hue < 240 ? [0, second, chroma] : hue < 300 ? [second, 0, chroma] : [chroma, 0, second]
  return [(r + base) * 255, (g + base) * 255, (b + base) * 255]
}
function luminance(rgb: Rgb) {
  const [r, g, b] = rgb.map(channel => {
    const value = channel / 255
    return value <= 0.04045 ? value / 12.92 : ((value + 0.055) / 1.055) ** 2.4
  })
  return 0.2126 * r + 0.7152 * g + 0.0722 * b
}
function contrast(first: Rgb, second: Rgb) {
  const [high, low] = [luminance(first), luminance(second)].sort((a, b) => b - a)
  return (high + 0.05) / (low + 0.05)
}
function mix(first: Rgb, second: Rgb, share: number): Rgb {
  return first.map((channel, index) => channel * share + second[index] * (1 - share)) as Rgb
}

/**
 * One accent color becomes a whole palette. The accent is nudged lighter or darker until it reads on the mode's
 * surface, the focus ring and the active sidebar item follow it, and with `tint` the neutral colors take its hue.
 */
function paletteFor(primary: string, mode: 'light' | 'dark', tint: boolean): Record<string, string> {
  const [hue, saturation] = toHsl(toRgb(primary))
  const palette: Record<string, string> = {}
  for (const [token, color] of Object.entries(neutrals[mode])) {
    const [, neutralSaturation, lightness] = toHsl(toRgb(color))
    palette[token] = tint ? toHex(fromHsl([hue, Math.min(neutralSaturation, saturation) * 0.7, lightness])) : color
  }
  const surface = toRgb(palette.surface)
  let [, , lightness] = toHsl(toRgb(primary))
  let accent = toRgb(primary)
  for (let step = 0; step < 40 && contrast(accent, surface) < 3.2; step++) {
    lightness = Math.min(1, Math.max(0, lightness + (mode === 'dark' ? 0.02 : -0.02)))
    accent = fromHsl([hue, saturation, lightness])
  }
  palette.primary = palette.focus = toHex(accent)
  palette['sidebar-active'] = toHex(mix(accent, toRgb(palette.sidebar), 0.26))
  return tint ? palette : { primary: palette.primary, focus: palette.focus, 'sidebar-active': palette['sidebar-active'] }
}

function manifestFor(settings: Settings): ThemeManifest {
  const { background, portrait, primary, tint = true, blur, dim, volume, cardBlur, cardOpacity } = settings
  const surface = cardBlur === undefined && cardOpacity === undefined ? undefined
    : { ...(cardBlur === undefined ? {} : { blur: cardBlur }), ...(cardOpacity === undefined ? {} : { opacity: cardOpacity / 100 }) }
  return {
    schemaVersion: 1, id: themeId, label: '自定义',
    ...(primary ? { palettes: { light: paletteFor(primary, 'light', tint), dark: paletteFor(primary, 'dark', tint) } } : {}),
    ...(background ? { assets: { 'background.workspace': background.file } } : {}),
    ...(portrait ? { portraitBackground: portrait.file } : {}),
    ...(blur === undefined && dim === undefined && !volume ? {} : {
      wallpaper: { ...(blur === undefined ? {} : { blur }), ...(dim === undefined ? {} : { dim: dim / 100 }),
        ...(volume ? { volume: volume / 100 } : {}) },
    }),
    ...(surface ? { surfaces: { panel: surface, card: surface, inset: surface } } : {}),
  }
}

export default {
  name: pluginId,
  inject: ['mas.ui', 'mas.theme', 'mas.files'],
  async apply(ctx: PluginContext) {
    const files = ctx.get('mas.files').forPlugin(pluginId)
    const mediaDir = await files.data('media')
    const uploadDir = await files.data('uploads')
    const settingsPath = join(await files.data(), 'settings.json')
    // Unfinished uploads do not survive a restart.
    await rm(uploadDir, { recursive: true, force: true })
    await mkdir(uploadDir, { recursive: true })

    let settings: Settings = await readFile(settingsPath, 'utf8').then(JSON.parse, error => {
      if (error.code !== 'ENOENT') throw new Error('自定义主题的 settings.json 无法读取', { cause: error })
      return {}
    })
    // A media file that vanished from disk would make the theme point at nothing.
    const present = new Set(await readdir(mediaDir))
    for (const slot of ['background', 'portrait'] as const) if (settings[slot] && !present.has(settings[slot].file)) delete settings[slot]

    const themes = ctx.get('mas.theme')
    const theme = themes.register(ctx, manifestFor(settings), { root: mediaDir })
    if (typeof theme?.update !== 'function') throw new Error('当前 Runtime 的主题服务不支持运行时更新，请升级或重启 Runtime 后再启用自定义主题')
    const uploads = new Map<string, Upload>()
    const discard = (id: string) => {
      const upload = uploads.get(id)
      if (!upload) return
      clearTimeout(upload.expires)
      uploads.delete(id)
      void rm(upload.path, { force: true })
    }
    ctx.effect(() => () => { for (const id of [...uploads.keys()]) discard(id) })

    async function receive(input: Input) {
      const { uploadId, name, size, offset, data } = input
      if (typeof data !== 'string' || typeof offset !== 'number' || typeof size !== 'number' || typeof name !== 'string') throw new Error('上传内容无效')
      const bytes = Buffer.from(data, 'base64')
      if (bytes.length > maxChunk) throw new Error('单次上传的数据过大')
      let id = typeof uploadId === 'string' ? uploadId : undefined
      if (!id) {
        const extension = extname(name).toLowerCase()
        if (!mediaTypes.has(extension)) throw new Error('背景仅支持 PNG、JPEG、WebP、MP4 和 WebM')
        if (!Number.isInteger(size) || size <= 0 || size > maxBytes) throw new Error(`背景文件须小于 ${maxBytes / 1024 / 1024} MiB`)
        if (uploads.size >= 4) throw new Error('有其他上传尚未完成，请稍后再试')
        id = randomUUID()
        const expires = setTimeout(discard, uploadLifetime, id)
        expires.unref()
        uploads.set(id, { path: join(uploadDir, id), extension, name: name.slice(0, 120), size, received: 0, expires })
      }
      const upload = uploads.get(id)
      if (!upload) throw new Error('上传已过期，请重新选择文件')
      if (offset !== upload.received || upload.received + bytes.length > upload.size) {
        discard(id)
        throw new Error('上传中断，请重新选择文件')
      }
      await appendFile(upload.path, bytes)
      upload.received += bytes.length
      return { uploadId: id }
    }

    // Moves a finished upload into the theme directory under a fresh name, so browsers never reuse a stale file.
    async function adopt(slot: Slot, token: unknown): Promise<Media | undefined> {
      if (typeof token !== 'string' || !token) return undefined
      const upload = uploads.get(token)
      if (!upload || upload.received !== upload.size) throw new Error('背景文件尚未上传完成，请重新选择')
      const file = `${slot}-${randomUUID()}${upload.extension}`
      await rename(upload.path, join(mediaDir, file))
      clearTimeout(upload.expires)
      uploads.delete(token)
      return { file, name: upload.name }
    }

    async function save(input: Input) {
      const primary = typeof input.primary === 'string' ? input.primary.trim() : ''
      if (primary && !/^#[0-9a-f]{6}$/iu.test(primary)) throw new Error('主题色须使用 #RRGGBB 格式')
      const next: Settings = {
        ...(primary ? { primary: primary.toLowerCase() } : {}),
        tint: input.tint !== false,
        blur: optionalNumber(input.blur, '背景模糊', 32),
        dim: optionalNumber(input.dim, '背景遮罩', 100),
        volume: optionalNumber(input.volume, '视频音量', 100),
        cardBlur: optionalNumber(input.cardBlur, '卡片磨砂', 32),
        cardOpacity: optionalNumber(input.cardOpacity, '卡片不透明度', 100),
      }
      const replaced: string[] = []
      for (const slot of ['background', 'portrait'] as const) {
        const uploaded = await adopt(slot, input[slot])
        const cleared = input[slot === 'background' ? 'clearBackground' : 'clearPortrait'] === true
        const kept = settings[slot]
        if (uploaded || cleared) {
          if (kept) replaced.push(kept.file)
          if (uploaded) next[slot] = uploaded
        } else if (kept) next[slot] = kept
      }
      theme.update(manifestFor(next))
      await writeFile(settingsPath, JSON.stringify(next, null, 2) + '\n')
      settings = next
      for (const file of replaced) await rm(join(mediaDir, file), { force: true })
      const { mode, railCollapsed } = themes.snapshot().preference
      themes.select({ themeId, mode, ...(railCollapsed === undefined ? {} : { railCollapsed }) })
      return { message: '已保存并切换到自定义主题。' }
    }

    const current = (slot: Slot) => settings[slot] ? `当前：${settings[slot].name}。` : '当前未设置。'
    const form: Component = {
      type: 'form', title: '自定义主题', action: 'theme-custom.save', submitLabel: '保存并应用',
      get initial() {
        const { primary = '', tint = true, blur, dim, volume, cardBlur, cardOpacity } = settings
        return { primary, tint, blur, dim, volume, cardBlur, cardOpacity, clearBackground: false, clearPortrait: false }
      },
      get fields(): Field[] {
        const media = { kind: 'upload', upload: 'theme-custom.upload', accept, maxBytes }
        return [
          { key: 'background', label: '背景', ...media,
            hint: `${current('background')}支持 PNG、JPEG、WebP（含动态 WebP）、MP4 和 WebM，视频循环播放，默认静音。` },
          { key: 'clearBackground', label: '移除背景', kind: 'boolean' },
          { key: 'portrait', label: '竖屏背景', ...media, hint: `${current('portrait')}可选，窗口高度大于宽度时使用。` },
          { key: 'clearPortrait', label: '移除竖屏背景', kind: 'boolean' },
          { key: 'primary', label: '主题色', kind: 'color', hint: '按钮、选中项、焦点和侧栏当前项的颜色。过亮或过暗时会按浅色、深色模式自动调整到可读。留空使用默认配色。' },
          { key: 'tint', label: '整体色调跟随主题色', kind: 'boolean', hint: '开启后，背景、卡片、边框和侧栏也带上主题色的色相。关闭则只改强调色。' },
          { key: 'blur', label: '背景模糊', kind: 'number', min: 0, max: 32, hint: '0 至 32 像素。' },
          { key: 'dim', label: '背景遮罩', kind: 'number', min: 0, max: 100, hint: '0 至 100。数值越大，背景越淡、文字越清晰。留空使用默认强度。' },
          { key: 'volume', label: '视频音量', kind: 'number', min: 0, max: 100, hint: '0 至 100，仅对视频背景有效。留空或 0 为静音。浏览器要求先与页面交互，打开页面后首次点击或按键时才会开始出声。' },
          { key: 'cardBlur', label: '卡片磨砂', kind: 'number', min: 0, max: 32, hint: '0 至 32 像素。让卡片透出模糊后的背景。' },
          { key: 'cardOpacity', label: '卡片不透明度', kind: 'number', min: 0, max: 100, hint: '0 至 100。留空时卡片不透明。' },
        ]
      },
    }
    ctx.get('mas.ui').scope(ctx, undefined, {}, { 'theme-custom.upload': receive, 'theme-custom.save': save })
    ctx.inject(['mas.settings'], scope => {
      scope.get('mas.settings').section(scope, 'appearance', { title: '外观与语言', order: 5, components: [form] })
    })
  },
}
