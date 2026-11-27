#import "../book-style.typ": diagram-block
#import "../02-defs.typ": all, some
#import "@preview/cetz:0.5.3"

#diagram-block(cetz.canvas(length: 1mm, {
  import cetz.draw: *
  let labels = (
    a: $all_(x y) Phi(x, y)$,
    b: $some_x all_y Phi(x, y)$,
    c: $some_y all_x Phi(x, y)$,
    d: $all_x Phi(x, x)$,
    e: $all_y some_x Phi(x, y)$,
    f: $all_x some_y Phi(x, y)$,
    g: $some_x Phi(x, x)$,
    h: $some_(x y) Phi(x, y)$,
  )
  let positions = (
    a: (0, 0),
    b: (26, 17),
    c: (26, -17),
    d: (26, 0),
    e: (68, 17),
    f: (68, -17),
    g: (68, 0),
    h: (94, 0),
  )
  for (name, body) in labels {
    content(positions.at(name), name: name, body, padding: 1mm)
  }
  for (source, target) in (
    ("a", "b"),
    ("a", "d"),
    ("a", "c"),
    ("b", "e"),
    ("b", "g"),
    ("d", "e"),
    ("d", "g"),
    ("d", "f"),
    ("c", "g"),
    ("c", "f"),
    ("e", "h"),
    ("g", "h"),
    ("f", "h"),
  ) {
    line(source, target, mark: (end: ">", fill: black), stroke: 0.5pt)
  }
}))
