#import "bibliography-data.typ": bibliography-data

// Labels are native Typst targets; references supplied by the book's
// reference rule also carry cross-reference metadata for the page list.
#let bib-backlinks(target) = context {
  let refs = query(metadata).filter(it => {
    let value = it.value
    (
      type(value) == dictionary
        and value.at("kind", default: none) == "cross-reference"
        and value.at("target", default: none) == target
    )
  })
  let seen = ()
  let pages = ()
  for mention in refs {
    let loc = mention.location()
    if loc.page() not in seen {
      seen.push(loc.page())
      let pos = loc.position()
      let pattern = loc.page-numbering()
      let folio = counter(page).at(loc)
      let shown = if pattern == none { str(folio.first()) } else {
        numbering(pattern, ..folio)
      }
      pages.push(link(
        (
          page: pos.page,
          x: pos.x,
          y: calc.max(0pt, pos.y - 8pt),
        ),
        shown,
      ))
    }
  }
  if pages.len() > 0 { [ #text(size: 9pt)[\[#pages.join(", ")\]]] }
}

#let bib-value(entry, field) = {
  let value = if field == "journal" {
    entry.at("shortjournal", default: entry.at("userb", default: entry.journal))
  } else { entry.at(field) }
  let position = 0
  for match in value.matches(regex("\\{([A-Za-z0-9.]+)\\}")) {
    value.slice(position, match.start)
    let token = match.captures.first().split(".")
    let data = if token.len() == 1 { entry } else {
      assert(token.first() in entry.related.split(","))
      bibliography-data.at(token.first())
    }
    if token.last() == "journal" {
      emph(bib-value(data, token.last()))
    } else { bib-value(data, token.last()) }
    position = match.end
  }
  let tail = value.slice(position)
  let offset = 0
  for match in tail.matches(regex("N\\^α|Ā")) {
    tail.slice(offset, match.start)
    if match.text == "N^α" { $N^alpha$ } else { $overline(A)$ }
    offset = match.end
  }
  tail.slice(offset)
}

#let bib-description(key) = {
  let entry = bibliography-data.at(key)
  let langs = (
    english: "en",
    french: "fr",
    german: "de",
    italian: "it",
    russian: "ru",
  )
  let lang = langs.at(entry.language)
  // Names stay in the script of the edition; Latin titles use their own
  // language's hyphenation even in the Russian surrounding book.
  show regex("\\p{Latin}[\\p{Latin}’'-]*"): set text(lang: lang)
  bib-value(entry, "annotation")
  for component in (
    (key,) + entry.at("related", default: "").split(",").filter(k => k != "")
  ) {
    let record = bibliography-data.at(component)
    if "doi" in record {
      [ #link("https://doi.org/" + record.doi, "DOI: " + record.doi)]
    }
  }
  bib-backlinks("bib:" + key)
}

#let bib-authors(entry) = {
  let authors = entry
    .author
    .split(" and ")
    .map(name => {
      let parts = name.split(", ")
      parts.join(" ")
    })
    .join(", ")
  if entry.author.contains(regex("\\p{Latin}")) {
    [#entry.userd (#authors)]
  } else { authors }
}

#let bib-entry(key) = {
  let entry = bibliography-data.at(key)
  figure(
    kind: "bibliography-entry",
    supplement: [],
    numbering: n => entry.usera,
    caption: none,
    block(width: 100%, above: 0pt, below: 0.25em, {
      set align(left)
      set par(first-line-indent: 0pt, hanging-indent: 1.5em)
      [#entry.at("userc", default: "")#entry.usera. #bib-description(key)]
    }),
  )
}

#let author-heading(key) = block(
  width: 100%,
  above: 0.8em,
  below: 0.25em,
  sticky: true,
  strong(bib-authors(bibliography-data.at(key))),
)

// Editorial sources have a separate numbering series from the printed list.
#let editorial-bib-entry(key, number) = figure(
  kind: "bibliography-entry",
  supplement: [],
  numbering: n => "Р" + str(number),
  caption: none,
  block(width: 100%, [
    Р#number. #bib-description(key)
    #link(bibliography-data.at(key).url)[Источник]
  ]),
)
