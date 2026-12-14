import { operators, prims, types, keywords, libs } from './codeKeywords.js'

// A token that is not part of a longer word; "(?!)" never matches.
function getRegex(ls) {
    return getRegexSymbols(ls.map(s => `(?<!\\w)(?:${s})(?!\\w)`))
}

function getRegexSymbols(ls) {
    return ls.toReversed().join("|") || "(?!)"
}

function replaceLeadingTabs(str) {
    if (str[0] != "\t") return str
    return "<span class=\"tab\"></span>" + replaceLeadingTabs(str.substring(1))
}


function codeToHTML(code) {
    // scan to get user defined functions and variables
    const fncRe = new RegExp("(?<=\\bfunction\\s)\\w+(?=\\s*[\\(|<])", "g")
	const funRe = new RegExp("(?<=\\bfun\\s)\\w+(?=\\s*[\\(|<])", "g")
    const recRe = new RegExp("(?<=\\brecursive\\s)\\w+(?=\\s*[\\(|<])", "g")
    const thmRe = new RegExp("(?<=\\btheorem\\s)\\w+(?=\\s*:)", "g")
    const uniRe = new RegExp("(?<=\\bunion\\s)\\w+(?=\\s*<)?", "g")
    // The further unions of `union A { ... } and B { ... }`.
    const andRe = new RegExp("(?<=^and\\s)\\w+(?=\\s*[{<])", "gm")
    const defRe = new RegExp("(?<=\\bdefine\\s)\\w+(?=\\s*:)?", "g")
	const appRe = new RegExp("(\\w+)\\(", "g")
    let defs = []
        .concat(Array.from(code.matchAll(fncRe)).flat())
	    .concat(Array.from(code.matchAll(funRe)).flat())
        .concat(Array.from(code.matchAll(recRe)).flat())
        .concat(Array.from(code.matchAll(thmRe)).flat())
        .concat(Array.from(code.matchAll(uniRe)).flat())
        .concat(Array.from(code.matchAll(andRe)).flat())
        .concat(Array.from(code.matchAll(defRe)).flat())
		.concat(Array.from(code.matchAll(appRe)).map(e => e[1]))
    defs = defs.filter(e => e !== undefined && e !== "operator")
	
    // One regex with a named group per token class, earlier groups winning.
    // Matching all classes in a single pass keeps a later class from matching
    // inside the <span class="..."> markup an earlier class produced.
    const tokenRe = new RegExp([
        ["comment", "\\&sol;\\*(.|\r|\n)+\\*\\&sol;|\\&sol;\\&sol;[^\r\n]+"],
        ["operator", getRegexSymbols(operators)],
        ["prim", getRegex(prims)],
        ["type", getRegex(types) + '|' + getRegex(libs)],
        ["keyword", getRegex(keywords)],
        ["defines", getRegex(defs)],
    ].map(([cls, re]) => `(?<${cls}>${re})`).join("|"), "g")
    // remove first new line
    code = (code[0] == '\n' ? code.substring(1) : code)
    // fixing things for html
	code = code.replaceAll(";", "(TEMPORARY_AMP)semi;");
	code = code.replaceAll("&", "&amp;");
	code = code.replaceAll("=", "&equals;");
	code = code.replaceAll("/", "&sol;");
    code = code.replaceAll("<", "&lt;");
    code = code.replaceAll(">", "&gt;");
	code = code.replaceAll("(TEMPORARY_AMP)", "&");
    // (heavy quote) lexing (heavy quote)
    code = code.replaceAll("\t", "    ");
    code = code.replaceAll(" ", "\x00"); // temporary
    code = code.replaceAll(tokenRe, (tok, ...args) => {
        const cls = Object.keys(args.at(-1)).find(k => args.at(-1)[k] !== undefined)
        return `<span class="${cls}">${tok}</span>`
    });
    code = code.replaceAll("\n", "<br>\n");
    code = code.replaceAll("\x00", "&nbsp;"); // told you it was temporary
    // unicode replacement
    code = code.replaceAll("λ", "&#x03BB;");
    code = code.replaceAll("≠", "&#x2260;");
    code = code.replaceAll("≤", "&#x2264;");
    code = code.replaceAll("≥", "&#x2265;");
    code = code.replaceAll("⊆", "&#x2286;");
    code = code.replaceAll("∈", "&#x2208;");
    code = code.replaceAll("∪", "&#x222A;");
    code = code.replaceAll("∩", "&#x2229;");
    code = code.replaceAll("⨄", "&#x2A04;");
    code = code.replaceAll("∘", "&#x2218;");
    code = code.replaceAll("∅", "&#x2205;");
    code = code.replaceAll("≅", "&#x2245;");
    code = code.replaceAll("∼", "&#x223C;");
    code = code.replaceAll("∥", "&#x2225;");
    code = code.replaceAll("⊥", "&#x22A5;");
    code = code.replaceAll("∠", "&#x2220;");
    code = code.replaceAll("△", "&#x25B3;");
    code = code.replaceAll("°", "&#x00B0;");

    return code;
}

export { codeToHTML }

function removeImports(code){
    let split = code.split("\n");
    // remove import statements
    while(split[0].trim().substring(0, 6) == "import") split.shift()
    // remove empty newlines
    while(split[0].trim()== "") split.shift()
    return split.join("\n")
}

function make_button(htmlCode, codeText){
    const copyButton = document.createElement("button")
    const copyTooltip = document.createElement("p")

    copyTooltip.classList.add("button-tooltip")
    copyButton.innerHTML = "<i class=\"fa-solid fa-clone\"></i>"
    copyButton.setAttribute("title", "Copy code")

    copyButton.onclick = () => {
        if (navigator) {
            navigator.clipboard.writeText(codeText[0] == '\n' ? codeText.substring(1) : codeText)
            copyTooltip.innerHTML = "Copied!"
        } else {
            copyTooltip.innerHTML = "Error copying code."
        }
        copyTooltip.style.opacity = "100";
    }
    copyButton.onmouseleave = copyButton.ontouchend = () => copyTooltip.style.opacity = "0";

    htmlCode.appendChild(copyButton)
    htmlCode.appendChild(copyTooltip)
}

// set codeblocks
for (let cb of codeBlocks) {
    try {
        const htmlCode = document.getElementById(cb)
        if (htmlCode == undefined) continue;

        // If code is cached just return that
        let code = cacheJS.get({'codeID': cb, 'type': 'html'})

        if(code){
            let codeText = cacheJS.get({'codeID': cb, 'type': 'text'})
            htmlCode.innerHTML = code
            make_button(htmlCode, codeText)
        } 
        // else make fetch and cache result
        else {
            const url = `${urlPrefix}/deduce-code/${cb}.pf`
            fetch(url)
            .then(res => {if (res.ok) return res.text(); else throw new Error()})
            .then(codeText => {
                codeText = removeImports(codeText)
                code = codeToHTML(codeText)
                cacheJS.set({'codeID': cb, 'type': 'html'}, code, 3600)
                cacheJS.set({'codeID': cb, 'type': 'text'}, codeText, 3600)
                htmlCode.innerHTML = code
                make_button(htmlCode, codeText)
            })
				.catch(err => {
					console.log(err)
					htmlCode.innerHTML = "Error loading code block..."
				})
        }
    } catch (error) {
        console.error(error);
    }
}
