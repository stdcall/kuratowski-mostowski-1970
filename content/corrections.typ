#import "02-defs.typ": all, some
#set document(
  title: "Теория множеств. Исправления",
  author: (
    "К. Куратовский",
    "А. Мостовский",
  ),
  date: none,
)
#set page(width: 145mm, height: 215mm, margin: 18mm, numbering: "1")
#set text(font: "Libertinus Serif", lang: "ru", size: 10.5pt)
#show math.equation: set text(font: "New Computer Modern Math")
#let reading(value) = {
  for (n, part) in value.split("$").enumerate() {
    if calc.odd(n) {
      eval("$" + part + "$", mode: "markup", scope: (
        all: all,
        some: some,
        Id: math.op("Id"),
        Int: math.op("Int"),
        Fr: math.op("Fr"),
      ))
    } else { part }
  }
}
= Исправления

К. Куратовский, А. Мостовский. _Теория множеств._ Москва, «Мир», 1970.

Номера страниц относятся к печатному изданию 1970 года.

#let journal = json("../corrections.json")
#for item in journal.entries {
  for group in journal.groups.at(item.id, default: ()) {
    heading(level: group.level, reading(group.title))
  }
  block(breakable: false)[
    *С. #item.page. #reading(item.place)*

    _Напечатано._ #reading(item.original)

    _Исправлено._ #reading(item.corrected)

    #reading(item.reason)
  ]
}
