#import "../book-style.typ": diagram-block
#set text(bottom-edge: "bounds")
#import "@preview/fletcher:0.6.0": diagram, edge
#let hom = edge.with(in-math: true)
#diagram-block(diagram(
  spacing: 2em,
  $
    H hom(->) hom("d", ->) & phi hom("d", ->) \
                 X hom(->) & chi
  $,
))
