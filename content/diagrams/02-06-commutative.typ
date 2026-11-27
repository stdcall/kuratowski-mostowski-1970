#import "../book-style.typ": diagram-block
#import "@preview/cetz:0.5.3"
#diagram-block(cetz.canvas(length: 1mm, {
  import cetz.draw: *
  content((0, 18), name: "X", $X$, padding: 1mm)
  content((18, 18), name: "Y", $Y$, padding: 1mm)
  content((0, 0), name: "Z", $Z$, padding: 1mm)
  content((18, 0), name: "T", $T$, padding: 1mm)
  for (a, b, label, p) in (
    ("X", "Y", $f$, (9, 15)),
    ("X", "Z", $g$, (3, 9)),
    ("Y", "T", $phi$, (21, 9)),
    ("Z", "T", $psi$, (9, -3)),
  ) {
    line(a, b, mark: (end: ">", fill: black), stroke: 0.5pt)
    content(p, label)
  }
}))
