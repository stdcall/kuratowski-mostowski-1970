#let all = math.op($and.big$, limits: true)
#let some = math.op($or.big$, limits: true)

#let primed-equation(base, body) = math.equation(
  block: true,
  numbering: n => context {
    let target = query(base).first()
    let number = counter(math.equation).at(target.location()).first()
    let printed = numbering(target.numbering, number)
    let bare = printed.replace(regex("^\\(|\\)$"), "")
    "(" + bare + "′)"
  },
  [#counter(math.equation).update(n => n - 1)#body],
)
