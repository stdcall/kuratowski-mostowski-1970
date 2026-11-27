#import "@preview/fletcher:0.6.0": diagram, edge, node
#import "../book-style.typ": diagram-block

#let projective-ladder(extend-arrows: true) = {
  set text(bottom-edge: "bounds")
  let last = if extend-arrows { ($bold(K)_(2n+1)$, $bold(K)_(2n+2)$) } else {
    ($bold(K)_(2n+1) dots$, $bold(K)_(2n+2) dots$)
  }
  let columns = (
    ($bold(K)_1$, $bold(K)_2$),
    ($bold(K)_3$, $bold(K)_4$),
    ($dots$, $dots$),
    ($bold(K)_(2n-1)$, $bold(K)_(2n)$),
    last,
  )
  if extend-arrows { columns.push(($dots$, $dots$)) }
  let parts = (node((0, 1), $bold(K)_0$),)
  for (i, pair) in columns.enumerate() {
    for row in range(2) {
      parts.push(node((i + 1, 2 * row), pair.at(row)))
    }
  }
  for row in range(2) { parts.push(edge((0, 1), (1, 2 * row), "-|>")) }
  for column in (1, 4) {
    for source in range(2) {
      for target in range(2) {
        parts.push(edge((column, 2 * source), (column + 1, 2 * target), "-|>"))
      }
    }
  }
  for column in (if extend-arrows { (2, 5) } else { (2,) }) {
    for row in range(2) {
      parts.push(edge((column, 2 * row), (column + 1, 2 * row), "-|>"))
    }
  }
  diagram-block(diagram(spacing: (1.1em, 1em), ..parts))
}
