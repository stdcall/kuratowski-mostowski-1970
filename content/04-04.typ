#import "statements.typ": exercise-numbers
#import "statements.typ": folio
#import "indexing.typ": ix
#import "statements.typ": ed-note, proof, theorem
#import "02-defs.typ": all, some

== $sigma$-аддитивные и $sigma$-мультипликативные семейства множеств <sec-sigma-closed-families>

#ix("Семейство множеств", sub: "σ-аддитивное")#ix(
  "Семейство множеств",
  sub: "σ-мультипликативное",
)Семейство множеств $bold(R)$ называется _$sigma$-аддитивным_ (соответственно
_$sigma$-мультипликативным_), если $union.big_n H_n in bold(R)$ (соответственно
$inter.big_n H_n in bold(R)$) для каждой последовательности $H in bold(R)^N$.

Из теорем @th-least-operation-closed-family и @th-generated-family-closure-laws
(§~@sec-operation-closed-families,
стр.~#folio[@th-least-operation-closed-family]), обобщенных на случай функций,
определенных на последовательностях множеств, вытекают следующие две теоремы.

#ix("B(R)", kind: "symbols", display: [$bold(B)(bold(R))$ — наименьшее
  $sigma$-аддитивное и $sigma$-мультипликативное семейство, содержащее
  $bold(R)$])#theorem[
  Для каждого семейства $bold(R)$ существует наименьшее $sigma$-аддитивное и
  $sigma$-мультипликативное семейство $bold(B)(bold(R))$, содержащее $bold(R)$.
] <th-generated-sigma-family>

#theorem[
  Для любых семейств $bold(R), bold(R)_1, bold(R)_2$

  #math.equation(
    block: true,
    numbering: "(1)",
    $
      bold(R) subset bold(B)(bold(R)),
    $,
  ) <eq-sigma-family-extensivity>
  #math.equation(
    block: true,
    numbering: "(1)",
    $
      bold(R)_1 subset bold(R)_2
      arrow.r bold(B)(bold(R)_1) subset bold(B)(bold(R)_2),
    $,
  ) <eq-sigma-family-monotonicity>
  #math.equation(
    block: true,
    numbering: "(1)",
    $
      bold(B)(bold(B)(bold(R))) = bold(B)(bold(R)).
    $,
  ) <eq-sigma-family-idempotence>
] <th-sigma-family-closure-laws>

Выполняя операции $union.big_n$ и $inter.big_n$ на последовательностях, члены
которых принадлежат $bold(B)(bold(R))$, мы получаем множества, принадлежащие
$bold(B)(bold(R))$. Это позволяет произвести классификацию множеств,
принадлежащих $bold(B)(bold(R))$: для произвольного семейства множеств $bold(R)$
#ix("R_σ", kind: "symbols", display: [$bold(R)_sigma$ — семейство множеств вида
  $union.big_n H_n$, где $H in bold(R)^N$])#ix(
  "R_δ",
  kind: "symbols",
  display: [$bold(R)_delta$ — семейство множеств вида $inter.big_n H_n$, где
    $H in bold(R)^N$],
)обозначим через $bold(R)_sigma$ семейство множеств вида $union.big_n H_n$, где
$H in bold(R)^N$, и через $bold(R)_delta$ семейство всех множеств вида
$inter.big_n H_n$, где $H in bold(R)^N$. Очевидно, что
$
  bold(R) subset bold(R)'
  arrow.r (bold(R)_sigma subset bold(R)'_sigma)
  and (bold(R)_delta subset bold(R)'_delta).
$

Можно определить $sigma$-аддитивное семейство как такое семейство, для которого
$bold(R) = bold(R)_sigma$, а $sigma$-мультипликативное как такое, для которого
$bold(R) = bold(R)_delta$. Так как семейство $bold(B)(bold(R))$ и
$sigma$-аддитивно и $sigma$-мультипликативно, то
$
  (bold(B)(bold(R)))_sigma = bold(B)(bold(R))
  = (bold(B)(bold(R)))_delta,
$
а так как $bold(R) subset bold(B)(bold(R))$, то справедлива

#theorem[
  Семейство $bold(B)(bold(R))$ содержит в качестве подмножеств каждое из
  семейств
  $
    bold(R)_sigma, quad bold(R)_(sigma delta),
    quad bold(R)_(sigma delta sigma), dots \
    bold(R)_delta, quad bold(R)_(delta sigma),
    quad bold(R)_(delta sigma delta), dots
  $
] <th-finite-borel-levels-containment>

Вообще говоря, никакие два из этих семейств не совпадают; кроме того, они не
исчерпывают всего семейства $bold(B)(bold(R))$.

Опишем теперь метод, позволяющий решить, принадлежит ли данное множество,
определенное при помощи высказывательной функции, семейству
$bold(B)(bold(R))$#footnote[См. #ix("Куратовский К.", kind: "names")Куратовский
  и #ix(
    "Тарский",
    kind: "names",
  )Тарский @bib:Kuratowski1931b, #ix("Куратовский К.", kind: "names")Куратовский
  @bib:Kuratowski1931a.].

Пусть $Phi(i, j, dots, k, x)$~— высказывательная функция, переменные
$i, j, dots, k$ пробегают множество $N$. Положим
$ Z_(i,j,dots,k) = {x: Phi(i, j, dots, k, x)}, $
$ W = {x: Omega'_i Omega''_j dots Omega_k^((h)) Phi(i, j, dots, k, x)}, $
где каждый из символов $Omega', Omega'', dots, Omega^((h))$ обозначает либо
квантор всеобщности, либо квантор существования.

#theorem[
  Если для произвольных $i, j, dots, k in N$ множество $Z_(i,j,dots,k)$
  принадлежит $bold(B)(bold(R))$, то $W in bold(B)(bold(R))$.
] <th-borel-quantifier-closure>

#proof[
  Проведем индукцию по числу кванторов. Если $h = 0$, то $W = Z_(i,j,dots,k)$ и
  тогда $W in bold(B)(bold(R))$ по условию. Если теорема верна для $h - 1$
  квантора, то каждое из множеств
  $ W_i = {x: Omega''_j dots Omega_k^((h)) Phi(i, j, dots, k, x)} $
  принадлежит $bold(B)(bold(R))$. Если $Omega'$~— квантор существования, то
  $W = union.big_(i in N) W_i$, а если $Omega'$~— квантор всеобщности, то
  $W = inter.big_(i in N) W_i$. В обоих случаях $W in bold(B)(bold(R))$, и
  теорема доказана.
]

Наиболее интересный пример семейства $bold(B)(bold(R))$ получим, если в качестве
$bold(R)$ возьмем семейство $bold(F)$ замкнутых множеств произвольного
топологического пространства $X$. В этом случае $bold(B)(bold(R))$ называется
#ix("Семейство множеств", sub: "борелевских")_семейством борелевских множеств_
пространства $X$#footnote[По имени французского математика #ix(
    "Борель",
    kind: "names",
  )Бореля, первым рассмотревшего такие множества.].

♯ Докажем, например, что множество предельных точек последовательности
непрерывных функций есть множество типа $bold(F)_(sigma delta)$.

Для этого запишем условие #ix("Коши", kind: "names")Коши сходимости
последовательности вещественных чисел $a_1, a_2, dots, a_n, dots$, где индексы
$k$, $m$, $i$ пробегают положительные натуральные числа:
$ all_k some_m all_i [abs(a_(m+i) - a_m) <= 1/k]. $

Отсюда видно, что множество $Z$ предельных точек последовательности непрерывных
функций $f_1, f_2, dots, f_n, dots$ имеет вид
$ Z = {x: all_k some_m all_i [abs(f_(m+i) lr((x)) - f_m lr((x))) <= 1/k]}. $

Полагая
$ Z_(k,m,i) = {x: abs(f_(m+i) lr((x)) - f_m lr((x))) <= 1/k}, $
получаем
$
  Z = inter.big_(k=1)^infinity union.big_(m=1)^infinity
  inter.big_(i=1)^infinity Z_(k,m,i).
$

Так как $Z_(k,m,i)$ (при фиксированных индексах) замкнуто (это следует из
непрерывности рассматриваемых функций), то $Z$ есть множество типа
$bold(F)_(sigma delta)$. ♯

=== Упражнения

#set enum(numbering: exercise-numbers.with((:)))

+ Доказать, что a) произведение двух множеств типа $bold(F)_sigma$ является
  множеством типа $bold(F)_sigma$, b) сумма бесконечной последовательности
  множеств типа $bold(F)_sigma$ является множеством типа $bold(F)_sigma$.

  Аналогичные свойства доказать для множества типа $bold(F)_(sigma delta)$ и для
  борелевских множеств.
+ Доказать, что каждое открытое множество в $cal(E)^n$ является множеством типа
  $bold(F)_sigma$.
+ Доказать, что #ix("Борель", kind: "names")борелевские множества в $cal(E)^n$
  образуют наименьшее $sigma$-аддитивное и $sigma$-мультипликативное семейство,
  содержащее семейство $bold(G)$ всех открытых множеств.
+ Заменить в формулах @eq-sigma-family-extensivity–@eq-sigma-family-idempotence
  семейство $bold(B)(bold(R))$ на $bold(R)_sigma$ или $bold(R)_delta$ и доказать
  полученные формулы.#ed-note[
    Стандартное доказательство идемпотентности здесь использует счётный выбор:
    для каждого члена последовательности из $bold(R)_sigma$ выбирают
    представляющую его последовательность членов $bold(R)$, а затем свёртывают
    полученную двойную последовательность по биекции $N times N arrow.r N$. Для
    $bold(R)_delta$ рассуждение двойственно.
  ]
+ #metadata("exercise") <ex-borel-finite-families>
  Привести примеры (конечных) семейств $bold(R)$, для которых
  $bold(R) = bold(R)_sigma = bold(R)_(sigma delta)$, а также семейств, для
  которых $bold(R) != bold(R)_sigma != bold(R)_(sigma delta)
  = bold(R)_(sigma delta sigma)$#footnote[Упражнение~@ex-borel-finite-families
    связано с проблемой #ix(
      "Колмогоров А. Н.",
      kind: "names",
    )Колмогорова (см. Fund. Math., 25 (1935), 578). До сих пор не решен
    следующий частный случай этой проблемы: существует ли такое семейство
    $bold(R)$, что
    $bold(R)_(sigma delta sigma) != bold(R)_(sigma delta sigma delta)
    = bold(R)_(sigma delta sigma delta sigma)$? См. также #ix(
      "Серпинский",
      kind: "names",
    )Серпинский @bib:Sierpinski1951b.].
