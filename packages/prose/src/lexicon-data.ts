import assert from "node:assert/strict"
import { isUtf8 } from "node:buffer"
import { lstatSync, readdirSync, readFileSync } from "node:fs"
import { dirname, join, resolve } from "node:path"
import { parseReading } from "./readings.ts"

export type Evidence = {
  name: string
  module: string
  parameters: string[]
  predicate: boolean
  signature: string
  definition: string
}

export type Manifest = {
  format: 1
  package: string
  source: string
  revision: string
  toolchain: string
  declarations: Evidence[]
}

export type Lexicon = (Omit<Manifest, "declarations"> & {
  declarations: (Evidence & { reading: string })[]
})[]

type Phrase = { module: string; name: string; reading: string }
type Phrases = Map<string, Phrase & { at: string }>

/** JSON.parse alone discards earlier members, even before a reviver can see them. */
export function parseJson(text: string): unknown {
  const objects: Set<string>[] = []
  // Consume whole strings so braces and colons inside values have no effect.
  for (const [token, quoted, colon] of text.matchAll(/[{}]|("(?:[^"\\]|\\.)*")(\s*:)?/g)) {
    if (token === "{") objects.push(new Set())
    else if (token === "}") objects.pop()
    else if (colon) {
      const keys = objects.at(-1)
      const key = JSON.parse(quoted)
      if (keys?.has(key)) throw Error(`Duplicate JSON member ${quoted}`)
      keys?.add(key)
    }
  }
  return JSON.parse(text)
}

function jsonAt(text: string, at: string) {
  try {
    return parseJson(text)
  } catch (error) {
    throw Error(`${at}: invalid JSON: ${error}`)
  }
}

function fields(value: unknown, keys: string[], at: string) {
  assert(
    value &&
      typeof value === "object" &&
      !Array.isArray(value) &&
      Object.keys(value).length === keys.length &&
      keys.every((key) => Object.hasOwn(value, key)),
    `${at}: expected exactly the fields ${keys.join(", ")}`,
  )
  return value as Record<string, unknown>
}

export const lakePackage = /^[A-Za-z_][A-Za-z0-9_-]*$/
export const identifier = /^(?!_$)[\p{L}_][\p{L}\p{M}\p{N}_']*$/u
export const github =
  /^https:\/\/github\.com\/[A-Za-z0-9]+(?:-[A-Za-z0-9]+)*\/(?!.*\.[gG][iI][tT]$)\w[\w.-]*$/
const leanVersion = /^4\.(?:0|[1-9]\d*)\.(?:0|[1-9]\d*)(?:-rc[1-9]\d*)?$/
const hash = /^[0-9a-f]{64}$/

function qualified(value: unknown, key: string, at: string): asserts value is string {
  assert(
    typeof value === "string" && value.split(".").every((part) => identifier.test(part)),
    `${at}: invalid ${key}`,
  )
}

function ordered(previous: string, name: string, at: string) {
  assert(name !== previous, `${at}: duplicate ${name}`)
  assert(name > previous, `${at}: expected ${name} before ${previous} (sort by name)`)
  return name
}

// Only descend through real directories. Never construct a path from manifest data.
function directory(path: string): string {
  const dir = resolve(path)
  const parent = dirname(dir)
  if (dir !== parent) directory(parent)
  assert(lstatSync(dir).isDirectory(), `${dir}: expected a directory, not a file or symlink`)
  return dir
}

function utf8(file: string) {
  const bytes = readFileSync(file)
  if (!isUtf8(bytes)) {
    let start = 0
    for (let line = 1; ; line++) {
      const end = bytes.indexOf("\n", start)
      if (end < 0 || !isUtf8(bytes.subarray(start, end)))
        throw Error(`${file}:${line}: invalid UTF-8`)
      start = end + 1
    }
  }
  return bytes.toString("utf8")
}

function readModule(file: string, module: string, phrases: Phrases) {
  const lines = utf8(file).split(/\r?\n/)
  if (lines.at(-1) === "") lines.pop()
  assert(lines.length, `${file}: empty module`)
  let previous = ""
  for (const [index, line] of lines.entries()) {
    const at = `${file}:${index + 1}`
    const { name, reading } = fields(jsonAt(line, at), ["name", "reading"], at)
    qualified(name, "name", at)
    assert(
      typeof reading === "string" && reading.trim() && !/Prose:|[\r\n\u2028\u2029]/u.test(reading),
      `${at}: ${name}: expected a single nonempty reading without Prose:`,
    )
    assert(!phrases.has(name), `${at}: duplicate ${name} (also at ${phrases.get(name)?.at})`)
    previous = ordered(previous, name, at)
    phrases.set(name, { module, name, reading, at })
  }
}

function phrasesIn(dir: string) {
  const phrases: Phrases = new Map()
  function visit(path: string, prefix: string) {
    for (const entry of readdirSync(path, { withFileTypes: true })) {
      const file = join(path, entry.name)
      if (entry.isDirectory()) {
        assert(identifier.test(entry.name), `${file}: invalid module directory`)
        visit(file, `${prefix}${entry.name}.`)
        continue
      }
      assert(entry.isFile(), `${file}: expected a regular file, not a symlink`)
      if (!prefix && entry.name === "manifest.json") continue
      const stem = entry.name.slice(0, -".jsonl".length)
      assert(entry.name.endsWith(".jsonl") && identifier.test(stem), `${file}: invalid module file`)
      readModule(file, prefix + stem, phrases)
    }
  }
  visit(directory(dir), "")
  assert(phrases.size, `${dir}: no phrases`)
  return phrases
}

/** Read authored records for maintenance without requiring a review baseline. */
export function readPhrases(dir: string): Phrase[] {
  return [...phrasesIn(dir).values()]
    .map(({ module, name, reading }) => ({ module, name, reading }))
    .sort((a, b) => (a.name < b.name ? -1 : a.name > b.name ? 1 : 0))
}

// A manifest must have one authored phrase per declaration. A bundled index
// carries the same evidence and its reading together, with no filesystem paths.
function compile(value: unknown, at: string, phrases?: Phrases): Lexicon[number] {
  const props = ["format", "package", "source", "revision", "toolchain", "declarations"]
  const header = fields(value, props, at)
  const { format, package: pkg, source, revision, toolchain, declarations } = header
  assert(format === 1, `${at}: unsupported format`)
  assert(typeof pkg === "string" && lakePackage.test(pkg), `${at}: invalid package`)
  assert(typeof source === "string" && github.test(source), `${at}: invalid GitHub source`)
  assert(typeof revision === "string" && /^[0-9a-f]{40}$/.test(revision), `${at}: invalid revision`)
  assert(typeof toolchain === "string" && leanVersion.test(toolchain), `${at}: invalid toolchain`)
  assert(Array.isArray(declarations) && declarations.length, `${at}: missing declarations`)

  const keys = ["name", "module", "parameters", "predicate", "signature", "definition"]
  if (!phrases) keys.push("reading")
  let previous = ""
  const entries = declarations.map((item, index) => {
    const location = `${at}: declarations[${index}]`
    const record = fields(item, keys, location)
    const { name, module, parameters, predicate, signature, definition } = record
    qualified(name, "name", location)
    const id = `${at}: ${name}`
    previous = ordered(previous, name, at)
    qualified(module, "module", id)
    assert(
      Array.isArray(parameters) && parameters.every((p) => typeof p === "string"),
      `${id}: invalid parameters`,
    )
    assert(typeof predicate === "boolean", `${id}: invalid predicate`)
    assert(typeof signature === "string" && hash.test(signature), `${id}: invalid signature`)
    assert(typeof definition === "string" && hash.test(definition), `${id}: invalid definition`)
    const phrase = phrases?.get(name)
    if (phrases) {
      assert(phrase, `${id}: missing phrase`)
      assert(phrase.module === module, `${phrase.at}: ${name}: expected defining module ${module}`)
      phrases.delete(name)
    }
    const reading = phrase ? phrase.reading : record.reading
    assert(
      typeof reading === "string" && parseReading(`Prose: ${reading}`, parameters),
      `${phrase?.at ?? at}: ${name}: invalid reading for parameters ${parameters.join(", ")}`,
    )
    return { name, module, parameters, predicate, signature, definition, reading }
  })
  if (phrases?.size) {
    const [extra] = phrases.values()
    throw Error(`${extra.at}: ${extra.name}: missing manifest declaration`)
  }
  return { format, package: pkg, source, revision, toolchain, declarations: entries }
}

export function readLexicon(root: string): Lexicon {
  const dir = directory(root)
  const packages = readdirSync(dir).sort()
  assert(packages.length, `${dir}: no packages`)
  return packages.map((pkg) => {
    const path = join(dir, pkg)
    assert(lakePackage.test(pkg), `${path}: invalid package directory`)
    const phrases = phrasesIn(path)
    const file = join(path, "manifest.json")
    const bundle = compile(jsonAt(utf8(file), file), file, phrases)
    assert(bundle.package === pkg, `${file}: expected package ${pkg}`)
    return bundle
  })
}

export function decodeLexicon(text: string): Lexicon {
  const data = jsonAt(text, "Lexicon")
  assert(Array.isArray(data) && data.length, "Lexicon: expected a nonempty package array")
  let previous = ""
  return data.map((value, index) => {
    const bundle = compile(value, `Lexicon[${index}]`)
    previous = ordered(previous, bundle.package, "Lexicon")
    return bundle
  })
}
