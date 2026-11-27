#page(
  margin: 0pt,
  fill: rgb("c1c49b"),
  header: none,
  footer: none,
  numbering: none,
)[
  #for y in (
    6mm,
    8mm,
    10mm,
    12mm,
    14mm,
    16mm,
    200mm,
    202mm,
    204mm,
    206mm,
    208mm,
    210mm,
  ) {
    place(top + left, dy: y, line(length: 100%, stroke: 0.45pt))
  }
  #place(top + left, dx: 42.05mm, dy: 60.2mm, image(
    "../assets/cover-lettering.svg",
    width: 63.8mm,
  ))
]
