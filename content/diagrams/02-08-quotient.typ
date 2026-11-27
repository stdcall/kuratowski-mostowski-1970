#import "../book-style.typ": diagram-block
#import "@preview/cetz:0.5.3"
#diagram-block(cetz.canvas(length: 1mm, {
  import cetz.draw: *
  content((0, 18), name: "X2", $X^2$, padding: 1mm)
  content((27, 18), name: "X", $X$, padding: 1mm)
  content((0, 0), name: "Q2", $(X slash R)^2$, padding: 1mm)
  content((27, 0), name: "Q", $X slash R$, padding: 1mm)
  for (a, b, label, p) in (
    ("X2", "X", $f$, (13.5, 15)),
    ("X2", "Q2", $k^2$, (-4, 9)),
    ("X", "Q", $k$, (30, 9)),
    ("Q2", "Q", $phi$, (13.5, -3)),
  ) {
    line(a, b, mark: (end: ">", fill: black), stroke: 0.5pt)
    content(p, label)
  }
}))
