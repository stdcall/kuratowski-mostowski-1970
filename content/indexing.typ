// Insert the mark immediately before the term, or point it at a named object.
#let ix(term, sub: "", kind: "subject", display: none, target: none) = {
  metadata((
    index: kind,
    term: term,
    sub: sub,
    display: display,
    target: target,
  ))
}

#let index-list(kind) = context {
  let groups = (:)
  for mark in query(metadata) {
    let item = mark.value
    if type(item) != dictionary or item.at("index", default: none) != kind {
      continue
    }
    let dest = if item.target == none { mark.location() } else {
      let targets = query(item.target)
      assert(targets.len() == 1, message: "Неоднозначная цель указателя")
      targets.first().location()
    }
    let path = (
      (item.term,)
        + if type(item.sub) == array { item.sub } else if item.sub != "" {
          (item.sub,)
        } else { () }
    )
    for (depth, word) in path.enumerate() {
      let key = path.slice(0, depth + 1).join("\n")
      if key not in groups {
        groups.insert(key, (title: word, depth: depth, pages: (:)))
      }
    }
    let key = path.join("\n")
    if item.display != none { groups.at(key).title = item.display }
    let number = counter(page).at(dest).first()
    if str(number) not in groups.at(key).pages {
      groups.at(key).pages.insert(str(number), dest)
    }
  }
  set par(first-line-indent: 0pt, justify: false, spacing: 0.25em)
  let keys = if kind == "symbols" { groups.keys() } else {
    groups
      .keys()
      .sorted(key: word => word
        .split("\n")
        .map(part => lower(part)
          .replace("ё", "е")
          .replace("a-множество", "а-множество")
          .replace(regex("[^a-zа-я0-9α-ω]+"), ""))
        .join("\n"))
  }
  for key in keys {
    let row = groups.at(key)
    let numbers = row.pages.keys().map(int).sorted()
    let places = numbers.map(n => link(row.pages.at(str(n)), str(n))).join([, ])
    let prefix = [— ] * row.depth
    if numbers.len() == 0 {
      block(sticky: true, above: 0.35em, below: 0.25em)[#prefix#row.title]
    } else { par[#prefix#row.title #places] }
  }
}
