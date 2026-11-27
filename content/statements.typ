// The Roman and letter names are those assigned to the axioms in the text.
#let axiom(number: none, title: none, body) = {
  figure(
    kind: "axiom",
    supplement: [Аксиома],
    numbering: n => number,
    caption: none,
    block(width: 100%)[
      #set align(left)
      *Аксиома #number#if title != none [ (#title)].* #body
    ],
  )
}

#let statement(
  name,
  title: none,
  choice: false,
  numbered: true,
  marker: none,
  variant-of: none,
  suffix: [],
  note: none,
  breakable: true,
  body,
) = {
  let sequence = counter(figure.where(kind: "theorem"))
  let pattern = if not numbered { none } else if variant-of == none {
    "1"
  } else {
    n => context {
      let base = query(variant-of).first()
      [#sequence.at(base.location()).first()#suffix]
    }
  }
  figure(
    kind: "theorem",
    supplement: name,
    numbering: pattern,
    caption: none,
    block(
      width: 100%,
      breakable: breakable,
      above: 0.75em,
      below: 0.5em,
      context [
        #set align(left)
        #if variant-of != none { sequence.update(n => n - 1) }
        *#if marker != none [#marker ]#if choice [°]#name#if numbered [
          #sequence.display(pattern)]#if (
          title != none
        ) [ (#title)]#if note != none { footnote(note) }.* #emph(body)
      ],
    ),
  )
}

#let theorem = statement.with([Теорема])
#let corollary = statement.with([Следствие])
#let definition(numbered: true, choice: false, body) = figure(
  kind: "definition",
  supplement: [Определение],
  numbering: if numbered { "1" },
  caption: none,
  block(width: 100%, above: 0.75em, below: 0.8em, context [
    #set align(left)
    *#if choice [°]Определение#if numbered [
      #counter(figure.where(kind: "definition")).display()].* #body
  ]),
)
#let fresh-par(body) = par(first-line-indent: (amount: 1.3em, all: true), body)

// Each property keeps its own reference target even when prose interrupts the list.
#let statement-enum(kind, pattern, body, bold: false) = context {
  set align(left)
  enum(
    start: counter(figure.where(kind: kind)).get().first(),
    numbering: n => {
      let marker = numbering(pattern, n)
      if bold { strong(marker) } else { marker }
    },
    body,
  )
}

#let example(title: none, aside: false, breakable: true, body) = {
  figure(
    kind: "example",
    supplement: [Пример],
    numbering: "1",
    caption: none,
    block(width: 100%, breakable: breakable, context [
      #set align(left)
      #if aside [♯ ]*Пример #counter(
        figure.where(kind: "example"),
      ).display().#if title != none [ #title]* #body
    ]),
  )
}

#let folio(body) = {
  set ref(form: "page", supplement: none)
  body
}

#let proof(body) = [#parbreak()*Доказательство.* #body#parbreak()]

#let topic(numbered: false, marker: none, note: none, body) = {
  let pattern = if numbered { (..parts) => numbering("1.", parts.pos().last()) }
  show heading: it => strong(context [
    #if marker != none [#marker ]#if numbered [#counter(heading).display(
        pattern,
      )
    ]#it.body#if note != none { footnote(note) }
  ])
  heading(level: 3, numbering: pattern, outlined: false, bookmarked: true, body)
}

// The printed exercise number and the heading of its hint link to each other.
#let exercise-numbers(hints, ..parts) = {
  let numbers = parts.pos()
  counter("exercise").update(numbers.first())
  let printed = numbering("1.", ..numbers)
  let hint = hints.at(str(numbers.first()), default: none)
  if numbers.len() == 1 and hint != none { link(hint, printed) } else {
    printed
  }
}

#let editorial-note-counter = counter("editorial-note")
#let ed-note(body) = {
  editorial-note-counter.step()
  context {
    let mark = "*" + str(editorial-note-counter.get().first()) + ")"
    footnote(numbering: _ => mark)[#body~— _Прим. ред._]
    counter(footnote).update(n => n - 1)
  }
}
