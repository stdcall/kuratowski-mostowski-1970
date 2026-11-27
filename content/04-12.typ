#import "book-style.typ": diagram-intro
#import "statements.typ": fresh-par
#import "statements.typ": exercise-numbers
#import "statements.typ": example
#import "indexing.typ": ix
#import "statements.typ": corollary, definition, ed-note, proof, theorem
#import "02-defs.typ": all, some

== Теория представления дистрибутивных решеток <sec-distributive-lattices>

#ix("Идеал", sub: "дистрибутивной решетки")Основное понятие в этой теории —
понятие идеала#footnote[
  Вместо идеала многие авторы — особенно в последнее время — используют #ix(
    "Фильтр",
  )понятие _фильтра_, т.~е. подмножества множества $A$, удовлетворяющего
  условиям, двойственным условиям @eq-lattice-ideal-join и
  @eq-lattice-ideal-downward:
  $
    (a in I) and (b in I) arrow.r (a and b in I), quad
    (a >= b) and (b in I) arrow.r (a in I).
  $
  Все приведенные ниже теоремы об идеалах можно превратить в теоремы о фильтрах
  простой заменой символов $or$, $and$, $<=$ символами $and$, $or$, $>=$.
].

#definition(numbered: false)[
  _Идеалом_ дистрибутивной решетки $A$ называется такое непустое множество
  $I subset A$, что #math.equation(
    block: true,
    numbering: "(1)",
    $
      (a in I) and (b in I) arrow.r (a or b in I),
    $,
  ) <eq-lattice-ideal-join>
  #math.equation(
    block: true,
    numbering: "(1)",
    $
      (a <= b) and (b in I) arrow.r (a in I).
    $,
  ) <eq-lattice-ideal-downward>
] <def-distributive-lattice-ideal>

#fresh-par[
  #ix("Идеал", sub: "простой")Идеал $I$ называется _простым_, если $I != A$ и
  для $a,b in A$
]
#math.equation(
  block: true,
  numbering: "(1)",
  $
    (a and b) in I arrow.r [(a in I) or (b in I)].
  $,
) <eq-lattice-prime-ideal>

#example[
  Пусть $A$ — решетка множеств (например, всех подмножеств произвольного
  множества $X$) и $a$ — произвольный элемент суммы $S(A)$. Семейство $I$
  множеств $M in A$, не содержащих элемента $a$, образует простой идеал в $A$,
  если это семейство непусто.
  #ed-note[Условие непустоты необходимо по определению идеала. Например, при
    $A = {{a}}$ семейство множеств, не содержащих $a$, пусто.]
] <example-point-prime-ideal>

Если $a,b,c,dots$ — произвольные, не совпадающие элементы суммы $S(A)$, то
семейство тех $M in A$, которые не содержат ни одного из элементов $a,b,c,dots$,
также является идеалом, вообще говоря, не простым, если это семейство непусто.

#example[
  Семейство всех конечных множеств $M in A$ является идеалом в $A$, если в $A$
  есть хотя бы одно конечное множество.
] <example-finite-set-ideal>

#example(aside: true)[
  Если $A$ — семейство всех подмножеств множества вещественных чисел, то
  семейство множеств лебеговой меры $0$ образует идеал в $A$. ♯
] <example-null-set-ideal>

В произвольной решетке множество ${x: x <= a}$ есть идеал. Называется он #ix(
  "Идеал",
  sub: "главный, порожденный элементом",
)_главным идеалом, порожденным элементом $a$_.

Мы будем пользоваться следующими общими свойствами идеалов: #math.equation(
  block: true,
  numbering: "(1)",
  $
    (a or b in I) arrow.r (a in I) and (b in I).
  $,
) <eq-ideal-join-membership>

В самом деле, $a <= a or b$ и $b <= a or b$. Если $a or b in I$, то $a in I$ и
$b in I$ в силу @eq-lattice-ideal-downward. #math.equation(
  block: true,
  numbering: "(1)",
  $
    (a in I) arrow.r (a and b in I).
  $,
) <eq-ideal-meet-membership>

В самом деле, $a and b <= a$.

#math.equation(block: true, numbering: "(1)", block(width: 90%)[
  _Множество $I^*(b)$ таких элементов $x$, что $x <= i or b$ для некоторого
  $i in I$, является идеалом и $I subset I^*(b)$, $b in I^*(b)$._
]) <eq-ideal-generated-extension>

В самом деле, если $x <= i_1 or b$ и $y <= i_2 or b$, то
$x or y <= (i_1 or i_2) or b$, откуда $x or y in I^*(b)$, поскольку
$i_1 or i_2 in I$. Если $x <= i or b$ и $y <= x$, то $y <= i or b$. Таким
образом, $I^*(b)$ — идеал. Включения $I subset I^*(b)$ и $b in I^*(b)$ очевидны.

#math.equation(block: true, numbering: "(1)", block(width: 90%)[
  _Пусть идеалы $I_t$ для $t in T$ образуют такое непустое монотонное семейство
  идеалов, что $a in I_t$, $b in.not I_t$ для каждого $t$. Тогда сумма
  $I = union.big_(t in T) I_t$ является идеалом и $a in I$, $b in.not I$._
]) <eq-chain-union-ideals>

В самом деле, если $x in I_(t_1)$ и $y in I_(t_2)$, то оба элемента $x,y$
принадлежат либо $I_(t_1)$, либо $I_(t_2)$. В каждом из этих случаев
$(x or y) in I$. Если $y in I_t$ и $x <= y$, то $x in I_t$, а потому $x in I$.
Таким образом, $I$ — идеал, и очевидно, что $a in I$, $b in.not I$.

#math.equation(block: true, numbering: "(1)", block(width: 90%)[
  _Если $b ≰ a$, то существует такой идеал $I$, что $a in I$, $b in.not I$._
]) <eq-separating-ideal-exists>

Действительно, таким идеалом будет множество ${x: x <= a}$.

Пусть $b ≰ a$ и $bold(P)_(a,b)$ — семейство всех идеалов, содержащих $a$ и не
содержащих $b$.

#math.equation(block: true, numbering: "(1)", block(width: 90%)[
  _Если решетка $A$ дистрибутивна и $b ≰ a$, то каждый максимальный элемент $I$
  семейства $bold(P)_(a,b)$ является простым идеалом._
]) <eq-maximal-separating-ideal-prime>

В самом деле, возьмем $x and y in I$. Если $x in.not I$, то $I$ — собственное
подмножество идеала $I^*(x)$, а тогда $I^*(x)$ не принадлежит семейству
$bold(P)_(a,b)$. Так как $a in I^*(x)$, то и $b in I^*(x)$, откуда
$b <= i_1 or x$ для некоторого $i_1 in I$. Аналогично, если $y in.not I$, то
$b <= i_2 or y$ для некоторого $i_2 in I$. В силу дистрибутивности решетки $A$
#math.equation(
  block: true,
  numbering: n => "(I)",
  [
    $
      b = b and b <= (i_1 or x) and (i_2 or y) = \
      = (i_1 and i_2) or (i_1 and y) or (x and i_2) or (x and y).
    $
    #context {
      let current = counter(math.equation).get().first()
      counter(math.equation).update(current - 1)
    }],
) <eq-prime-ideal-distributive-proof>

Элементы $i_1 and i_2$, $i_1 and y$ и $x and i_2$ принадлежат $I$ в силу
@eq-ideal-meet-membership, а элемент $x and y$ мы взяли из $I$. Поэтому правая
часть в @eq-prime-ideal-distributive-proof принадлежит $I$, откуда, согласно
@eq-lattice-ideal-downward, $b in I$ вопреки условию $I in bold(P)_(a,b)$. Таким
образом, предположение, что ни $x$, ни $y$ не принадлежат $I$, ведет к
противоречию. Так как $b in.not I$, то $I != A$. Следовательно, $I$ — простой
идеал.

В гл.~@chapter-well-orders из @eq-chain-union-ideals и
@eq-separating-ideal-exists мы получим (с помощью аксиомы выбора) следующий
результат: #math.equation(block: true, numbering: "(°1)", block(width: 90%)[
  _Семейство $bold(P)_(a,b)$ имеет максимальный элемент, т.~е. существует идеал
  $I in bold(P)_(a,b)$, который не является собственным подмножеством никакого
  идеала из $bold(P)_(a,b)$._
]) <eq-maximal-separating-ideal-exists>

#diagram-intro[
  Итак, мы ввели понятия дистрибутивной решетки, булева кольца, решетки
  множеств, тела множеств. Приведем схему, показывающую взаимосвязь между этими
  понятиями:
]

#include "diagrams/04-12-lattice-representation.typ"

Докажем, что каждая дистрибутивная решетка изоморфна решетке множеств, а каждое
булево кольцо с единицей — телу множеств.

#theorem(choice: true)[
  Для каждой дистрибутивной решетки существует изоморфная ей решетка множеств.
] <th-distributive-lattice-set-representation>

#proof[
  Пусть $A$ — дистрибутивная решетка. Элементу $a in A$ ставим в соответствие
  семейство $R(a)$ простых идеалов $I$, для которых $a in.not I$.

  Это соответствие взаимно однозначно. Действительно, если $a != b$, то либо
  $a ≰ b$, либо $b ≰ a$. Тогда, согласно @eq-maximal-separating-ideal-prime и
  @eq-maximal-separating-ideal-exists, существует такой простой идеал $I$, что
  либо $I in bold(P)_(a,b)$, либо $I in bold(P)_(b,a)$, т.~е. такой, что либо
  $a in I$, $b in.not I$, либо $b in I$, $a in.not I$. В первом случае
  $I in.not R(a)$, $I in R(b)$, во втором — $I in R(a)$, $I in.not R(b)$. В
  обоих случаях $R(a) != R(b)$.

  Из @eq-lattice-ideal-join и @eq-ideal-join-membership получаем
  $
    I in R(a or b) equiv (a or b) in.not I
    equiv [(a in.not I) or (b in.not I)] equiv \
    [I in R(a) or I in R(b)] equiv [I in R(a) union R(b)],
  $
  а из @eq-lattice-prime-ideal и @eq-ideal-meet-membership
  $
    I in R(a and b) equiv (a and b) in.not I
    equiv [(a in.not I) and (b in.not I)] equiv \
    [I in R(a) and I in R(b)] equiv [I in R(a) inter R(b)].
  $
  Следовательно,
  $ R(a or b) = R(a) union R(b), quad R(a and b) = R(a) inter R(b). $

  Эти равенства доказывают, что класс, составленный из всех семейств $R(a)$,
  является решеткой множеств, изоморфной решетке $A$.
]

#theorem(choice: true)[
  Для каждого булева кольца существует изоморфное тело множеств.
] <th-boolean-ring-set-representation>

#proof[
  Если решетка $A$ из теоремы @th-distributive-lattice-set-representation
  представляет собой булево кольцо, то нулевому элементу $o$ соответствует
  пустое множество: $R(o) = emptyset$. Кроме того,
  $ R(a triangle b) = R(a) triangle R(b). $
  Действительно, если $a,b in.not I$, то $a and b in.not I$ по простоте идеала.
  Так как $(a and b) and (a triangle b) = o in I$, то $a triangle b in I$. Если
  же ровно один из элементов $a,b$ принадлежит $I$, то $a triangle b$ не
  принадлежит $I$ в силу замкнутости идеала относительно сложения. Наконец, если
  $a,b in I$, то и $a triangle b in I$. Вместе с равенством
  $R(a and b) = R(a) inter R(b)$ это доказывает, что множество всех семейств
  $R(a)$ — тело множеств, изоморфное кольцу $A$.
  #ed-note[В издании доказательство использует единицу кольца и абсолютные
    дополнения. Здесь сохранено общее утверждение теоремы: тело множеств в
    авторском определении замкнуто относительно $triangle$ и $inter$ и может не
    иметь единицы.]
]

Приведем для теоремы @th-boolean-ring-set-representation ее топологическую
интерпретацию. Пусть $A$ — булево кольцо с нулевым элементом $o$ и единичным
$i$, и пусть $P$ — множество всех простых идеалов кольца $A$. Каждое из семейств
$R(a)$ назовем _окрестностью_ каждого своего элемента. Для любого множества
$X subset P$ будем считать, что $I in overline(X)$, если каждая окрестность
идеала $I$ содержит элемент из $X$.

#theorem(choice: true)[
  (I) $P$ — компактное топологическое пространство. (II) Множества $R(a)$
  одновременно открыты и замкнуты в $P$. (III) Каждое открытое и замкнутое
  множество в $P$ совпадает с одним из множеств $R(a)$.
] <th-stone-space-representation>

#proof[
  Проверку аксиом топологии оставляем читателю.

  Для того чтобы доказать, что пространство $P$ компактно, рассмотрим
  центрированное семейство $bold(K)$ замкнутых множеств. Покажем, что
  $inter.big_(X in bold(K)) X != emptyset$.

  Обозначим через $bold(K)^*$ семейство всех конечных произведений вида
  $inter.big_(j < n) X_j$, где $n$ — произвольное натуральное число, а
  $X_j in bold(K)$. Таким образом, семейство $bold(K)^*$ — это семейство
  непустых замкнутых множеств. Положим
  $ I = {a in A: some_(X in bold(K)^*) (R(a) inter X = emptyset)}. $

  Очевидно, что $a_1 <= a_2 in I arrow.r a_1 in I$. Если $a_1,a_2 in I$, то
  $R(a_1) inter X_1 = emptyset = R(a_2) inter X_2$ для некоторых
  $X_1,X_2 in bold(K)^*$, поэтому
  $[R(a_1) union R(a_2)] inter (X_1 inter X_2) = emptyset$. Так как
  $X_1 inter X_2 in bold(K)^*$ и $R(a_1) union R(a_2) = R(a_1 or a_2)$, то и
  $a_1 or a_2 in I$. Следовательно, $I$ — идеал.

  Покажем, что $i in.not I$. В противном случае для некоторого множества
  $X in bold(K)^*$ было бы $R(i) inter X = emptyset$, откуда
  $P inter X = emptyset$, т.~е. $X = emptyset$, вопреки центрированности
  семейства $bold(K)$.

  Таким образом, в силу @eq-maximal-separating-ideal-exists существует простой
  идеал $I_0 supset I$. Значит, он принадлежит $P$. Покажем, что
  $I_0 in inter.big_(X in bold(K)) X$.

  Пусть $X$ — произвольное множество, принадлежащее $bold(K)$, и пусть $R(a)$ —
  окрестность идеала $I_0$. Тогда $a in.not I_0$ и тем более $a in.not I$. По
  определению идеала $I$ тогда $R(a) inter Y != emptyset$ для каждого
  $Y in bold(K)^*$; в частности, $R(a) inter X != emptyset$. Следовательно,
  каждая окрестность идеала $I_0$ имеет непустое пересечение с $X$, а потому
  $I_0 in overline(X) = X$, откуда $I_0 in inter.big_(X in bold(K)) X$, и
  утверждение (I) теоремы @th-stone-space-representation доказано.

  Второе утверждение справедливо, поскольку семейство $R(a)$ открыто в $P$ (как
  окрестность), а его дополнение $P - R(a)$ открыто, так как оно равно $R(-a)$,
  т.~е. также окрестность.

  Чтобы доказать последнее утверждение, предположим, что множество $X$ открыто и
  замкнуто в пространстве $P$, и пусть $bold(L) = {R(a): R(a) subset X}$. Так
  как каждый элемент открытого множества $X$ имеет по крайней мере одну
  окрестность $R(a)$, содержащуюся в $X$, то $union.big_(Y in bold(L)) Y = X$ и
  потому $X inter inter.big_(Y in bold(L)) (P - Y) = emptyset$. Следовательно,
  семейство, составленное из множества $X$ и из множеств $P - Y$, где
  $Y in bold(L)$, имеет пустое пересечение. Поскольку оно состоит из всех
  замкнутых множеств, оно не центрировано, т.~е. существует такое конечное
  подмножество ${R(a_0),R(a_1),dots,R(a_(n-1))}$ семейства $bold(L)$, что
  $X inter inter.big_(i < n) (P - R(a_i)) = emptyset$. Тогда
  $ X = union.big_(j < n) R(a_j) = R(lr(or.big_(j < n) a_j)), $
  т.~е. $X$ имеет вид $R(a)$, что и требовалось доказать.
]

#ix("Пространство", sub: "Стоуна")#ix("Стоун М.", kind: "names")Построенное в
теореме @th-stone-space-representation пространство $P$ называется
_пространством Стоуна кольца $A$_.

Из теоремы @th-stone-space-representation вытекает

#corollary(choice: true)[
  Каждое булево кольцо с единицей изоморфно телу открыто-замкнутых множеств
  компактного пространства#footnote[
    Изложенная в этом параграфе теория представлений булевых колец восходит к
    #ix("Стоун М.", kind: "names")Стоуну @bib:Stone1936. Обобщили эту теорию на
    случай булевых алгебр с операторами #ix("Йонсон", kind: "names")Йонсон и
    #ix(
      "Тарский",
      kind: "names",
    )Тарский @bib:Jonsson1951. Существует обширная литература, посвященная
    представлениям недистрибутивных решеток. Литературу до 1948~г. приводит #ix(
      "Биркгоф",
      kind: "names",
    )Биркгоф в книге @bib:Birkhoff1952. Из более новых работ см., например,
    Йонсона @bib:Jonsson1953 @bib:Jonsson1960b @bib:Jonsson1962 и #ix(
      "Гретцер",
      kind: "names",
    )Гретцера @bib:Gratzer1963.
  ].
] <cor-stone-representation>

=== Упражнения

#set enum(numbering: exercise-numbers.with((:)))

+ Построить решетку множеств, изоморфную решетке $N$, упорядоченной отношением
  делимости.
+ #metadata("exercise") <ex-maximal-ideal-prime>
  Если идеал $I != A$ дистрибутивной решетки $A$ максимален (т.~е. каждый идеал,
  содержащий $I$, равен либо $A$, либо $I$), то он простой. Обратное неверно.
+ Если $A$ — булево кольцо с единицей, то идеал $I$ прост тогда и только тогда,
  когда для произвольного $a in A$ либо $a in I$, либо $-a in I$.
+ В булевой алгебре с единицей понятия простого идеала и максимального идеала,
  отличного от $A$, совпадают.
+ Семейство идеалов дистрибутивной решетки $A$ само будет дистрибутивной
  решеткой, если в качестве отношения порядка взять отношение включения.
