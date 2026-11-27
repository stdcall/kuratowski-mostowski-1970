#let text-subscript = sub

// A subordinate formula retains the number of its base equation.
#let subequation(base: none, sub: none, body) = math.equation(
  block: true,
  numbering: n => context {
    let target = query(base).first()
    let number = counter(math.equation).at(target.location()).first()
    [(#number#text-subscript(str(sub)))]
  },
  [#body#context {
      let current = counter(math.equation).get().first()
      counter(math.equation).update(current - 1)
    }],
)
