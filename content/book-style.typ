// Labels identify the printed sections even when the page breaks change.
#let division(..parts) = {
  let numbers = parts.pos()
  if numbers.len() == 1 {
    [Глава #numbering("I", numbers.first())]
  } else {
    [§~#numbers.at(1).]
  }
}

#let section-note-state = state("section-note", none)
#let section-note(target, body) = section-note-state.update((
  target: target,
  body: body,
))

// Inset also separates a diagram at the end of a theorem from its proof.
#let diagram-block(body) = block(
  width: 100%,
  breakable: false,
  above: 0pt,
  below: 0pt,
  inset: (y: 1.15em),
  align(center, body),
)

#let diagram-intro(body) = block(width: 100%, sticky: true, below: 0pt, body)

#let running-head = context {
  let page-no = counter(page).get().first()
  let chapters = query(heading.where(level: 1))
  if chapters.any(h => h.location().page() == here().page()) { return }
  let previous = chapters.filter(h => h.location().page() < here().page())
  if previous.len() == 0 { return }
  let chapter = previous.last()
  let sections = query(
    heading.where(level: 2).after(chapter.location()),
  ).filter(h => h.location().page() <= here().page())
  let title = if chapter.numbering == none {
    chapter.body
  } else if calc.even(page-no) or sections.len() == 0 {
    let n = counter(heading).at(chapter.location()).first()
    [Гл.~#numbering("I", n). #chapter.body]
  } else {
    let s = sections.last()
    let short = (
      sec-compatible-functions-boolean-quotients: [Функции, согласованные с
        эквивалентностью],
      sec-pairing-functions: [Отображение множества $N times N$ на $N$],
      sec-projective-uniformization: [Проективность множеств, определённых по
        индукции],
    )
    let title = short.at(str(s.label), default: s.body)
    [§~#counter(heading).at(s.location()).at(1). #title]
  }
  set text(size: 8.4pt)
  grid(
    columns: (18pt, 1fr, 18pt),
    align: (left, center, right),
    if calc.even(page-no) { str(page-no) },
    emph(title),
    if calc.odd(page-no) { str(page-no) },
  )
  v(0.6mm)
  line(length: 100%, stroke: 0.35pt)
}

#let book-style(body) = {
  set page(
    width: 145mm,
    height: 215mm,
    margin: (
      inside: 16mm,
      outside: 13mm,
      top: 20mm,
      bottom: 16mm,
    ),
    numbering: "1",
    footer: none,
    header: [#counter(footnote).update(0)#running-head],
  )
  set text(font: "Libertinus Serif", lang: "ru", size: 10pt)
  set par(
    justify: true,
    first-line-indent: 1.3em,
    leading: 0.48em,
    spacing: 0.85em,
  )
  show math.equation: set text(font: "New Computer Modern Math")
  show math.attach: a => if (
    repr(a.base) in ("[≤]", "[≥]", "[=]", "[≺]", "[≻]")
  ) {
    let fields = a.fields()
    let _ = fields.remove("base")
    math.attach(math.scripts(a.base), ..fields)
  } else { a }
  set math.equation(supplement: none)
  set heading(numbering: division)
  show heading.where(level: 3): set heading(numbering: none, outlined: false)
  show heading.where(level: 1): it => {
    pagebreak(weak: true)
    block(width: 100%, above: 7mm, below: 5mm, sticky: true, align(center)[
      #set par(justify: false)
      #if it.numbering != none {
        text(weight: "bold", tracking: 0.16em, division(
          ..counter(heading).at(it.location()),
        ))
        parbreak()
      }
      #text(
        font: "Liberation Sans",
        weight: "bold",
        size: 13pt,
        hyphenate: false,
        upper(it.body),
      )
      #if it.numbering != none [#parbreak()✶]
    ])
  }
  show heading.where(level: 2): it => {
    counter(math.equation).update(0)
    counter(figure.where(kind: "theorem")).update(0)
    counter(figure.where(kind: "definition")).update(0)
    counter(figure.where(kind: "example")).update(0)
    block(width: 100%, above: 0.95em, below: 0.6em, sticky: true, align(
      center,
      text(weight: "bold", size: 10.5pt, [
        #division(..counter(heading).at(it.location())) #it.body#context {
          let note = section-note-state.at(it.location())
          if note != none and it.has("label") and note.target == it.label {
            footnote(note.body)
          }
        }
      ]),
    ))
  }
  show figure.where(kind: "definition"): it => it.body
  show figure.where(kind: "vn-property"): it => it.body
  show figure.where(kind: "projective-law"): it => it.body
  show figure.where(kind: "example"): it => it.body
  show figure.where(kind: "theorem"): it => it.body
  show ref: it => {
    if it.form == "page" { it } else if (
      str(it.target).starts-with("pg-") and it.element != none
    ) {
      let loc = it.element.location()
      link(loc, text(weight: "semibold", str(counter(page).at(loc).first())))
    } else if (
      it.element != none
        and it.element.func() == metadata
        and (
          it.element.value in ("exercise", "single exercise")
        )
    ) {
      let loc = it.element.location()
      let shown = if it.supplement == auto or it.supplement == none {
        if it.element.value == "single exercise" { [упражнение] } else {
          text(weight: "semibold", str(counter("exercise").at(loc).first()))
        }
      } else { it.supplement }
      link(loc, shown)
    } else if it.element != none and it.element.func() == math.equation {
      let n = counter(math.equation).at(it.element.location()).first()
      let shown = if it.element.numbering == "a)" { numbering("(a)", n) } else {
        numbering(it.element.numbering, n)
      }
      link(it.element.location(), text(weight: "semibold", shown))
    } else if (
      it.element != none
        and it.element.func() == figure
        and (
          it.element.kind == "bibliography-entry"
        )
    ) {
      metadata((kind: "cross-reference", target: str(it.target)))
      link(it.element.location(), [
        \[#text(weight: "semibold", numbering(it.element.numbering, 1))#if (
          it.supplement != auto and it.supplement != none
        ) [, #it.supplement]\]
      ])
    } else if (
      it.element != none
        and it.element.func() == figure
        and (
          it.element.kind
            in ("theorem", "definition", "example", "projective-law")
        )
    ) {
      let n = counter(figure.where(kind: it.element.kind)).at(
        it.element.location(),
      )
      let printed = if it.element.numbering == none {
        it.element.supplement
      } else {
        numbering(it.element.numbering, ..n)
      }
      link(it.element.location(), text(weight: "semibold", printed))
    } else if (
      it.element != none
        and it.element.func() == figure
        and (
          it.element.kind == "axiom"
        )
    ) {
      link(it.element.location(), text(weight: "semibold", numbering(
        it.element.numbering,
        1,
      )))
    } else if (
      it.element != none
        and it.element.func() == heading
        and (
          it.element.numbering != none
        )
    ) {
      let parts = counter(heading).at(it.element.location())
      let pattern = if it.element.level == 1 { "I" } else { "1" }
      link(it.element.location(), text(weight: "semibold", numbering(
        pattern,
        parts.last(),
      )))
    } else { it }
  }
  // The logical laws form unmarked lists in the printed edition.
  set list(marker: [], indent: 1em, body-indent: 0pt, spacing: 0.68em)
  set enum(indent: 1em, body-indent: 0.55em, spacing: 0.68em)
  show enum: set block(above: 0.8em, below: 0.8em)
  show list: set block(above: 0.8em, below: 0.8em)
  show enum: set par(first-line-indent: 0pt)
  show list: set par(first-line-indent: 0pt)
  set footnote(numbering: "1)")
  body
}
