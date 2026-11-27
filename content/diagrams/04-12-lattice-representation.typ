#import "../book-style.typ": diagram-block
#set text(bottom-edge: "bounds")
#import "@preview/fletcher:0.6.0": diagram, edge, node
#diagram-block(diagram(
  spacing: (1.2em, 1.5em),
  node((1, 0), [дистрибутивная решетка]),
  node((0, 1), [решетка множеств]),
  node((2, 1), [булево кольцо с 1]),
  node((1, 2), [тело множеств]),
  edge((1, 0), (0, 1), "->"),
  edge((1, 0), (2, 1), "->"),
  edge((0, 1), (1, 2), "->"),
  edge((2, 1), (1, 2), "->"),
))
