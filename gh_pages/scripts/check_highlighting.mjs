// Highlight every lib/*.pf with the site's codeToHTML and check the result:
// the only markup is <span class="..."> (not nested), </span> and <br>, and
// the rendered text is the source. Run from the repository root after
// code_block_syntax_generator.py: node gh_pages/scripts/check_highlighting.mjs
import fs from 'fs'

globalThis.codeBlocks = []  // codeUtils.js highlights these blocks on load
const { codeToHTML } = await import('../js/codeUtils.js')

const entities = { nbsp: ' ', lt: '<', gt: '>', equals: '=', sol: '/', semi: ';', amp: '&' }
let failures = 0
for (const file of fs.readdirSync('lib').filter(f => f.endsWith('.pf'))) {
    let code = fs.readFileSync(`lib/${file}`, 'utf8')
    code = (code[0] == '\n' ? code.substring(1) : code).replaceAll('\t', '    ')
    const html = codeToHTML(code)
    let depth = 0, problem = null
    const text = html.replace(/<[^>]*>/g, tag => {
        if (/^<span class="\w+">$/.test(tag)) depth++
        else if (tag == '</span>') depth--
        else if (tag != '<br>') problem ??= `unexpected markup ${tag}`
        if (depth < 0 || depth > 1) problem ??= `bad span nesting at ${tag}`
        return ''
    }).replace(/&#x([0-9A-F]+);/g, (_, h) => String.fromCodePoint(parseInt(h, 16)))
      .replace(/&(\w+);/g, (e, name) => entities[name] ?? e)
    if (!problem && text != code) {
        let i = 0
        while (text[i] == code[i]) i++
        problem = `rendered text differs from source near: ${JSON.stringify(text.slice(Math.max(0, i - 20), i + 40))}`
    }
    if (problem) {
        console.log(`lib/${file}: ${problem}`)
        failures++
    }
}
if (failures) process.exit(1)
console.log('highlighting ok')
