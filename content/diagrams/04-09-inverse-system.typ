#import "../book-style.typ": diagram-block
#set text(bottom-edge: "bounds")
#import "@preview/fletcher:0.6.0": diagram, edge
#let hom = edge.with(in-math: true)
#let inverse-square(
  a,
  b,
  c,
  d,
  top-label,
  bottom-label,
  left-label,
  right-label,
) = {
  diagram-block(diagram(
    spacing: (3em, 2em),
    $
      #a hom("d", #left-label, ->) & #b hom("l", #top-label, ->, label-side: #right)
      hom("d", #right-label, ->, label-side: #right) \
      #c & #d hom("l", #bottom-label, ->, label-side: #right)
    $,
  ))
}
