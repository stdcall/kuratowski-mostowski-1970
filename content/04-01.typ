#import "statements.typ": fresh-par
#import "statements.typ": exercise-numbers
#import "statements.typ": folio
#import "statements.typ": example
#import "indexing.typ": ix
#import "statements.typ": proof, theorem
#import "02-defs.typ": all, primed-equation, some
#let Int = math.op("Int")

В этой главе, как и в предыдущих, мы берем за основу систему аксиом $Sigma^0$,
причем теоремы, не помеченные знаком °, не зависят от аксиомы выбора.

Цель настоящей главы~— обобщить операции сложения, умножения и декартова
умножения на произвольные семейства множеств.

== Бесконечные суммы и произведения <sec-infinite-unions-intersections>

Пусть $F$~— функция, значениями которой являются подмножества некоторого
фиксированного множества $cal(X)$, а область ее определения~— непустое множество
$T$. Тогда $F in (2^cal(X))^T$. Вместо $F(t)$ мы будем писать $F_t$.

#ix("сумма семейства", kind: "symbols", display: [$S(bold(W)) = union.big_t F_t$
  — сумма множеств семейства $bold(W)$ значений функции $F$])#ix(
  "произведение семейства",
  kind: "symbols",
  display: [$P(bold(W)) = inter.big_t F_t$ — произведение множеств семейства
    $bold(W)$ значений функции $F$],
)Пусть $bold(W)$~— множество значений функции $F$, т.~е. семейство множеств
$F_t$, когда $t$ пробегает все $T$. Сумму множеств семейства $bold(W)$ будем
обозначать $S(bold(W))$, а произведение~— $P(bold(W))$. Мы будем использовать
обозначения
$ S(bold(W)) = union.big_t F_t quad "и" quad P(bold(W)) = inter.big_t F_t. $

Очевидно, что

#math.equation(
  block: true,
  numbering: "(1)",
  $
    x in union.big_t F_t equiv some_t (x in F_t), quad
    x in inter.big_t F_t equiv all_t (x in F_t).
  $,
) <eq-indexed-union-intersection-membership>

Если $T$ состоит только из одного элемента $a$, то
$ union.big_(t in T) F_t = F_a = inter.big_(t in T) F_t; $
если же $T$ состоит из двух элементов $a$ и $b$, то
$
  union.big_(t in T) F_t = F_a union F_b quad "и" quad
  inter.big_(t in T) F_t = F_a inter F_b.
$

Таким образом, рассматриваемые здесь понятия обобщают понятия суммы и
произведения множеств на случай произвольного семейства слагаемых
(сомножителей).

Из @eq-indexed-union-intersection-membership вытекают равенства

#math.equation(
  block: true,
  numbering: "(1)",
  $
    union.big_y {x: Phi(x, y)} = {x: some_y Phi(x, y)}, \
    inter.big_y {x: Phi(x, y)} = {x: all_y Phi(x, y)},
  $,
) <eq-indexed-union-intersection-comprehension>

справедливые для каждой высказывательной функции двух переменных $Phi(x, y)$ (с
ограниченной областью определения).

В самом деле, полагая $F_y = {x: Phi(x, y)}$, получаем
$ Phi(z, y) equiv z in {x: Phi(x, y)} equiv z in F_y, $
поэтому
$
  z in {x: some_y Phi(x, y)} &equiv some_y Phi(z, y)
  equiv some_y (z in F_y) equiv \
  &equiv z in union.big_y F_y equiv z in union.big_y {x: Phi(x, y)}.
$

Второе равенство в @eq-indexed-union-intersection-comprehension доказывается
аналогично.

Используя @eq-indexed-union-intersection-membership и формулы, характеризующие
кванторы, §~@sec-propositional-functions гл.~@chapter-axioms, получаем следующие
законы для обобщенных операций:

#math.equation(
  block: true,
  numbering: "(1)",
  $
    inter.big_t F_t subset F_t subset union.big_t F_t,
  $,
) <eq-indexed-basic-inclusions>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    inter.big_t (F_t inter G_t) = inter.big_t F_t inter inter.big_t G_t,
  $,
) <eq-indexed-intersection-pairwise>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    union.big_t (F_t union G_t) = union.big_t F_t union union.big_t G_t,
  $,
) <eq-indexed-union-pairwise>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    inter.big_t F_t union inter.big_t G_t
    = inter.big_(t s) (F_t union G_s) subset inter.big_t (F_t union G_t),
  $,
) <eq-indexed-intersection-union-inclusion>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    union.big_t (F_t inter G_t) subset union.big_(t s) (F_t inter G_s)
    = union.big_t F_t inter union.big_t G_t,
  $,
) <eq-indexed-union-intersection-inclusion>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    -(inter.big_t F_t) = union.big_t (-F_t),
  $,
) <eq-indexed-complement-intersection>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    -(union.big_t F_t) = inter.big_t (-F_t),
  $,
) <eq-indexed-complement-union>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    inter.big_t (A union F_t) = A union inter.big_t F_t,
  $,
) <eq-fixed-union-indexed-intersection>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    union.big_t (A inter F_t) = A inter union.big_t F_t,
  $,
) <eq-fixed-intersection-indexed-union>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    [all_t (A subset F_t)] arrow.r [A subset (inter.big_t F_t)],
  $,
) <eq-indexed-intersection-universal>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    [all_t (F_t subset A)] arrow.r [(union.big_t F_t) subset A],
  $,
) <eq-indexed-union-universal>

В формулах @eq-indexed-complement-intersection и @eq-indexed-complement-union
минус означает дополнение до множества $cal(X)$.

Все эти законы непосредственно следуют из соответствующих законов
§~@sec-propositional-functions гл.~@chapter-axioms. Докажем, например, закон де
#ix("Морган де", kind: "names")Моргана @eq-indexed-complement-intersection:
$
  x in -(inter.big_t F_t) &equiv not (x in inter.big_t F_t)
  equiv not [all_t (x in F_t)] equiv \
  &equiv some_t (x in -F_t) equiv x in union.big_t (-F_t).
$

Здесь последовательно применяются формулы @eq-membership-difference
стр.~#folio[@eq-membership-difference], @eq-not-universal
стр.~#folio[@eq-not-universal], @eq-indexed-union-intersection-membership
стр.~#folio[@eq-indexed-union-intersection-membership].

Диаграмма, приведенная на стр.~@pg-quantifier-diagram, позволяет получить
дополнительные законы для бесконечных операций. Для этого достаточно знак
импликации $arrow.r$ заменить знаком включения $subset$, а функцию $Phi$
заменить функцией двух переменных $F$, значениями которой являются множества.

В частности, получим следующую важную формулу:

#math.equation(
  block: true,
  numbering: "(1)",
  $
    union.big_t inter.big_s F_(t s) subset inter.big_s union.big_t F_(t s).
  $,
) <eq-indexed-union-intersection-exchange>

Вообще говоря, знак включения здесь нельзя заменить обратным (см.
стр.~@pg-quantifier-diagram).

#theorem[
  Сумма $union.big_t F_t$~— единственное множество $S$, удовлетворяющее условиям

  #math.equation(
    block: true,
    numbering: "(1)",
    $
      all_t (F_t subset S),
    $,
  ) <eq-indexed-union-upper-bound>
  #math.equation(
    block: true,
    numbering: "(1)",
    $
      all_X {[all_t (F_t subset X)] arrow.r (S subset X)}.
    $,
  ) <eq-indexed-union-least-upper-bound>

  Произведение $inter.big_t F_t$~— единственное множество $P$, удовлетворяющее
  условиям

  #primed-equation(
    <eq-indexed-union-upper-bound>,
    $
      all_t (P subset F_t),
    $,
  ) <eq-indexed-intersection-lower-bound>
  #primed-equation(
    <eq-indexed-union-least-upper-bound>,
    $
      all_X {[all_t (X subset F_t)] arrow.r (X subset P)}.
    $,
  ) <eq-indexed-intersection-greatest-lower-bound>

  Другими словами, сумма $union.big_t F_t$ является _наименьшим_ множеством,
  содержащим все множества $F_t$, а произведение $inter.big_t F_t$ является
  _наибольшим_ множеством, содержащимся в каждом из множеств $F_t$.
] <th-indexed-extremal-properties>

#proof[
  Из @eq-indexed-basic-inclusions и @eq-indexed-union-universal следует, что
  сумма $union.big_t F_t$ удовлетворяет условиям @eq-indexed-union-upper-bound и
  @eq-indexed-union-least-upper-bound. Если какое-то множество $S$ удовлетворяет
  этим условиям, то из @eq-indexed-union-upper-bound и
  @eq-indexed-union-universal непосредственно следует, что
  $union.big_t F_t subset S$. Подставляя $X = union.big_t F_t$ в
  @eq-indexed-union-least-upper-bound и используя @eq-indexed-basic-inclusions,
  получаем, что $S subset union.big_t F_t$. Таким образом,
  $S = union.big_t F_t$.

  Доказательство для произведения аналогично.
]

#ix(
  "Закон",
  sub: ("ассоциативности", "обобщенный"),
  target: <th-indexed-associativity>,
)#theorem(title: [обобщенные законы ассоциативности])[
  Если $T = union.big_u H_u$, где $H$~— функция с областью определения $U$,
  значениями которой являются множества (т.~е. $H in (2^T)^U$), то

  #math.equation(
    block: true,
    numbering: "(1)",
    $
      union.big_(t in T) F_t = union.big_(u in U) union.big_(t in H_u) F_t,
    $,
  ) <eq-indexed-union-associativity>
  #math.equation(
    block: true,
    numbering: "(1)",
    $
      inter.big_(t in T) F_t = inter.big_(u in U) inter.big_(t in H_u) F_t.
    $,
  ) <eq-indexed-intersection-associativity>
] <th-indexed-associativity>

#proof[
  Полагая
  $
    S = union.big_(t in T) F_t quad "и" quad
    S_u = union.big_(t in H_u) F_t,
  $
  записываем @eq-indexed-union-associativity в виде

  #math.equation(
    block: true,
    numbering: "(1)",
    $
      S = union.big_(u in U) S_u.
    $,
  ) <eq-indexed-union-regrouped>

  Имеем $F_t subset S$ для каждого $t in T$ и, в частности, для каждого
  $t in H_u$, откуда по теореме @th-indexed-extremal-properties $S_u subset S$.

  Обратно, пусть $X supset S_u$ для произвольного $u in U$. Для каждого $t in T$
  существует такое $u in U$, что $t in H_u$, откуда $S_u supset F_t$ и, значит,
  $X supset F_t$. Так как это верно для любого $t$, то $X supset S$. Применяя
  теорему @th-indexed-extremal-properties, получаем @eq-indexed-union-regrouped.

  Равенство @eq-indexed-intersection-associativity доказывается аналогично.
]

#ix(
  "Закон",
  sub: ("коммутативности", "обобщенный"),
  target: <th-indexed-commutativity>,
)#theorem(title: [обобщенные законы коммутативности])[
  Если $phi$~— перестановка множества $T$, то
  $
    union.big_(t in T) F_t = union.big_(t in T) F_(phi(t)), quad
    inter.big_(t in T) F_t = inter.big_(t in T) F_(phi(t)).
  $
] <th-indexed-commutativity>

#proof[
  Пусть $S = union.big_t F_(phi(t))$. Если $t in T$, то
  $t = phi(phi^c lr((t)))$, а так как $S supset F_(phi(u))$ для произвольного
  $u in T$, то, в частности, $S supset F_t$ для $u = phi^c lr((t))$. Обратно,
  если $X$~— такое множество, что $X supset F_t$ для всех $t in T$, то
  $X supset F_(phi(t))$, поскольку $phi(t) in T$. Отсюда $X supset S$, а это и
  значит, что $S$~— наименьшее множество, содержащее все множества $F_t$, т.~е.
  $S = union.big_t F_t$.

  Вторая формула доказывается аналогично.
]

#ix(
  "Закон",
  sub: ("дистрибутивности", "обобщенный"),
  target: <th-complete-set-distributivity>,
)#ix(
  "Тарский",
  kind: "names",
  target: <th-complete-set-distributivity>,
)#theorem(title: [обобщенные законы дистрибутивности])[
  Если#footnote[См. #ix("Тарский", kind: "names")Тарский @bib:Tarski1935.]
  $
    M = union.big_(u in U) T_u quad "и" quad
    bold(K) = {Y in 2^M: all_(u in U) (Y inter T_u != 0)},
  $
  то

  #math.equation(
    block: true,
    numbering: "(1)",
    $
      inter.big_(u in U) union.big_(t in T_u) F_t
      = union.big_(Y in bold(K)) inter.big_(t in Y) F_t,
    $,
  ) <eq-complete-distributivity-meets-joins>
  #math.equation(
    block: true,
    numbering: "(1)",
    $
      union.big_(u in U) inter.big_(t in T_u) F_t
      = inter.big_(Y in bold(K)) union.big_(t in Y) F_t.
    $,
  ) <eq-complete-distributivity-joins-meets>
] <th-complete-set-distributivity>

#proof[
  Пусть $Y in bold(K)$ и $u in U$. По определению семейства $bold(K)$ множество
  $Y inter T_u$ не пусто, т.~е. существует $t_0 in Y inter T_u$. Согласно
  @eq-indexed-basic-inclusions,
  $
    inter.big_(t in Y) F_t subset F_(t_0)
    subset union.big_(t in T_u) F_t.
  $

  Так как это верно для любого $u in U$ (но фиксированного $Y$), то в силу
  теоремы @th-indexed-extremal-properties
  $ inter.big_(t in Y) F_t subset inter.big_(u in U) union.big_(t in T_u) F_t. $

  Так как $Y$ произвольно, то, согласно @eq-indexed-basic-inclusions,

  #math.equation(
    block: true,
    numbering: "(1)",
    $
      union.big_(Y in bold(K)) inter.big_(t in Y) F_t
      subset inter.big_(u in U) union.big_(t in T_u) F_t.
    $,
  ) <eq-complete-distributivity-forward>

  Для того чтобы доказать обратное включение, возьмем

  #math.equation(
    block: true,
    numbering: "(1)",
    $
      a in inter.big_(u in U) union.big_(t in T_u) F_t.
    $,
  ) <eq-complete-distributivity-member>

  Положим

  #math.equation(
    block: true,
    numbering: "(1)",
    $
      Y = {t in M: a in F_t}.
    $,
  ) <eq-complete-distributivity-index-set>

  Если $u in U$, то, согласно @eq-complete-distributivity-member,
  $a in union.big_(t in T_u) F_t$. Значит, существует такое $t in T_u$, что
  $a in F_t$. Поэтому $t in Y$, откуда $Y inter T_u != 0$. По определению
  $bold(K)$ тогда $Y in bold(K)$. Из @eq-complete-distributivity-index-set
  следует, что $all_(t in Y) (a in F_t)$, т.~е. $a in inter.big_(t in Y) F_t$ и

  #math.equation(
    block: true,
    numbering: "(1)",
    $
      a in union.big_(Y in bold(K)) inter.big_(t in Y) F_t.
    $,
  ) <eq-complete-distributivity-member-conclusion>

  Таким образом, мы показали, что для произвольного $a$ из
  @eq-complete-distributivity-member следует
  @eq-complete-distributivity-member-conclusion, т.~е. что
  $
    inter.big_(u in U) union.big_(t in T_u) F_t
    subset union.big_(Y in bold(K)) inter.big_(t in Y) F_t.
  $

  Это включение вместе с включением @eq-complete-distributivity-forward и дают
  равенство @eq-complete-distributivity-meets-joins.

  Для доказательства @eq-complete-distributivity-joins-meets заменим в
  @eq-complete-distributivity-meets-joins $F_t$ на $S - F_t$, где
  $S = union.big_(t in M) F_t$:
  $
    inter.big_(u in U) union.big_(t in T_u) (S - F_t)
    = union.big_(Y in bold(K)) inter.big_(t in Y) (S - F_t).
  $

  Применяя законы де Моргана @eq-indexed-complement-intersection и
  @eq-indexed-complement-union и формулу $-(-F_t) = F_t$, получаем
  @eq-complete-distributivity-joins-meets.
]

Теперь обобщим формулы (1)–(4), §~@sec-compatible-functions-boolean-quotients
гл.~@chapter-axioms, характеризующие образы и прообразы конечных сумм и
произведений, на бесконечные суммы и произведения.

#theorem[
  Пусть $F in (2^cal(X))^T$ и $f in cal(Y)^cal(X)$. Тогда

  #math.equation(
    block: true,
    numbering: "(1)",
    $
      f^1 lr((union.big_t F_t)) = union.big_t f^1 lr((F_t)),
    $,
  ) <eq-image-indexed-union>
  #math.equation(
    block: true,
    numbering: "(1)",
    $
      f^1 lr((inter.big_t F_t)) subset inter.big_t f^1 lr((F_t)).
    $,
  ) <eq-image-indexed-intersection>

  Если функция $f$ взаимно однозначна, то знак включения в
  @eq-image-indexed-intersection можно заменить знаком равенства.
] <th-images-indexed-operations>

#proof[
  Из определения образа получаем
  $
    y in f^1 lr((union.big_t F_t))
    &equiv some_x [(x in union.big_t F_t) and (y = f(x))] equiv \
    &equiv some_x [some_t ((x in F_t) and (y = f(x)))] equiv \
    &equiv some_t [some_x ((x in F_t) and (y = f(x)))] \
    &equiv some_t (y in f^1 lr((F_t))) equiv y in union.big_t f^1 lr((F_t)),
  $
  откуда следует равенство @eq-image-indexed-union.

  Аналогично с помощью @eq-quantifier-interchange,
  стр.~#folio[@eq-quantifier-interchange], получаем
  $
    y in f^1 lr((inter.big_t F_t))
    &equiv some_x [(x in inter.big_t F_t) and (y = f(x))] equiv \
    &equiv some_x all_t [(x in F_t) and (y = f(x))] arrow.r \
    &arrow.r all_t some_x [(x in F_t) and (y = f(x))] equiv \
    &equiv all_t (y in f^1 lr((F_t))) equiv y in inter.big_t f^1 lr((F_t)),
  $
  откуда следует @eq-image-indexed-intersection.

  Если функция $f$ взаимно однозначна, то, применяя
  @eq-image-indexed-intersection к обратной функции $f^c$ и множествам
  $f^1 lr((F_t))$, получаем
  $
    f^(-1) lr((inter.big_t f^1 lr((F_t))))
    subset inter.big_t f^(-1) lr((f^1 lr((F_t)))) = inter.big_t F_t,
  $
  откуда в силу @eq-relation-image-monotonicity,
  стр.~#folio[@eq-relation-image-monotonicity],
  $ inter.big_t f^1 lr((F_t)) subset f^1 lr((inter.big_t F_t)). $

  Так как обратное включение @eq-image-indexed-intersection также выполняется,
  то теорема @th-images-indexed-operations доказана.
]

#theorem[
  Если $G in (2^cal(Y))^T$ и $f in cal(Y)^cal(X)$, то

  #math.equation(
    block: true,
    numbering: "(1)",
    $
      f^(-1) lr((union.big_t G_t)) = union.big_t f^(-1) lr((G_t)),
    $,
  ) <eq-preimage-indexed-union>
  #math.equation(
    block: true,
    numbering: "(1)",
    $
      f^(-1) lr((inter.big_t G_t)) = inter.big_t f^(-1) lr((G_t)).
    $,
  ) <eq-preimage-indexed-intersection>
] <th-preimages-indexed-operations>

#proof[
  Из определения прообраза (см. стр.~@pg-preimage-definition) получаем
  $
    y in f^(-1) lr((union.big_t G_t))
    &equiv f(y) in union.big_t G_t equiv some_t [f(y) in G_t] equiv \
    &equiv some_t [y in f^(-1) lr((G_t))]
    equiv y in union.big_t f^(-1) lr((G_t)); \
    y in f^(-1) lr((inter.big_t G_t))
    &equiv f(y) in inter.big_t G_t equiv all_t [f(y) in G_t] equiv \
    &equiv all_t [y in f^(-1) lr((G_t))]
    equiv y in inter.big_t f^(-1) lr((G_t)),
  $
  откуда следуют утверждения теоремы.
]

Равенства @eq-image-indexed-union и @eq-preimage-indexed-union означают, что
операции взятия образа и прообраза аддитивны, а равенство
@eq-preimage-indexed-intersection~— что операция взятия прообраза еще и
мультипликативна. Операция взятия образа мультипликативна лишь для
взаимнооднозначных функций.

Рассмотрим несколько примеров. Пусть множество $1$ будет топологическим
пространством (гл.~@chapter-set-algebra, §~@sec-set-algebra-topology).

#example[
  _Если значения функции_ $F$~— _замкнутые множества_ (гл.~@chapter-set-algebra,
  §~@sec-set-algebra-topology, стр.~@pg-closed-set), _то произведение_
  $P = inter.big_t F_t$ _также замкнуто_.
] <example-closed-intersections>

#proof[
  Так как $P subset F_t$, то $overline(P) subset overline(F_t)$ для каждого $t$,
  откуда $overline(P) subset F_t$, поскольку $overline(F_t) = F_t$. Тогда
  $overline(P) subset inter.big_t F_t = P$, а так как и $P subset overline(P)$
  (аксиома @eq-closure-extensivity, гл.~@chapter-set-algebra,
  §~@sec-set-algebra-topology, стр.~#folio[@eq-closure-union]), то
  $overline(P) = P$.
]

#example[
  _Если значения функции_ $G$~— _открытые множества, то сумма_
  $S = union.big_t G_t$ _также открыта_.
] <example-open-unions>

#proof[
  Множества $1 - G_t$ замкнуты, поэтому и произведение $inter.big_t (1 - G_t)$
  замкнуто. Согласно закону де Моргана @eq-indexed-complement-union, множество
  $1 - S$ также замкнуто, а это значит, что множество $S$ открыто.
]

#metadata((kind: "passage")) <pg-regular-closed-supremum>
#example[
  _Если значения функции_ $D$~— _регулярно замкнутые множества_
  (гл.~@chapter-set-algebra, §~@sec-boolean-algebras, стр.~@pg-regular-closed),
  _то множество_ $S_0 = overline(union.big_t D_t)$ _также регулярно замкнуто и
  содержит в качестве подмножеств все множества_ $D_t$. _Каждое регулярно
  замкнутое множество, содержащее в качестве подмножеств все множества_ $D_t$,
  _содержит также и_ $S_0$.
] <example-regular-closed-join>

#proof[
  Очевидно, что $S_0 supset D_t$, откуда $Int(S_0) supset Int(D_t)$ и

  #math.equation(
    block: true,
    numbering: n => "(I)",
    $
      overline(Int(S_0)) supset overline(Int(D_t)) = D_t.
    $,
  ) <eq-regular-closed-supremum-bound>

  Так как $t$ произвольно, то по теореме @th-indexed-extremal-properties
  $
    overline(Int(S_0)) supset union.big_t D_t quad "и" quad
    overline(Int(S_0)) supset overline(union.big_t D_t) = S_0.
  $

  В то же время $Int(S_0) subset S_0$ и потому
  $ overline(Int(S_0)) subset overline(S_0) = S_0. $

  Следовательно, $S_0 = overline(Int(S_0))$, т.~е. множество $S_0$ регулярно
  замкнуто. В силу @eq-regular-closed-supremum-bound $S_0$ содержит каждое
  множество $D_t$.

  Если $Z$~— регулярно замкнутое множество и $Z supset D_t$ для каждого $t$, то
  $Z supset union.big_t D_t$ и тогда
  $Z = overline(Z) supset overline(union.big_t D_t) = S_0$.
]

#example[
  _Если значения функции_ $D$~— _регулярно замкнутые множества, то множество_
  $P_0 = overline(Int(inter.big_t D_t))$ _также регулярно замкнуто и содержится
  в каждом из множеств_ $D_t$. _Каждое регулярно замкнутое множество,
  содержащееся в каждом из множеств_ $D_t$, _содержится также и в_ $P_0$.
] <example-regular-closed-meet>

#proof[
  Обозначим $X = inter.big_t D_t$. Тогда
  $
    P_0 = overline(Int(X)) = X^(c-c-), quad "поэтому" quad
    overline(Int(P_0)) = X^(c-c-c-c-).
  $

  Применяя формулу @eq-complement-closure-reduction, гл.~@chapter-set-algebra
  §~@sec-set-algebra-topology, получаем
  $ overline(Int(P_0)) = X^(c-c-) = P_0. $

  Таким образом, $P_0$ регулярно замкнуто.

  Так как $X subset D_t$, то $Int(X) subset Int(D_t)$ и
  $overline(Int(X)) subset overline(Int(D_t))$, т.~е.
  $P_0 subset overline(Int(D_t)) = D_t$ для каждого $t$.

  Наконец, если $Z$~— регулярно замкнутое множество и $Z subset D_t$ для каждого
  $t$, то $Z subset inter.big_t D_t$. Поэтому $Int(Z) subset Int(X)$ и
  $Z = overline(Int(Z)) subset overline(Int(X)) = P_0$.
]

#example[
  В связи с теоремами, сформулированными в
  примерах~@example-closed-intersections и @example-open-unions, можно
  определить топологическое пространство, беря в качестве первичного понятия,
  вместо понятия замыкания, понятие замкнутого множества или открытого
  множества.
] <example-topology-from-closed-sets>

#metadata((kind: "page-target")) <pg-topology-by-closed-sets>
#ix("Топологическое пространство")#ix("Множество", sub: "замкнутое")#ix(
  "Множество",
  sub: "открытое",
)А именно под _топологическим пространством_ будем понимать множество, в котором
выделено некоторое семейство $bold(F)$ подмножеств, называемых _замкнутыми
множествами_, удовлетворяющих следующим двум условиям:

Здесь и далее произведение пустого семейства подмножеств пространства $1$
полагается равным $1$, а его сумма — пустому множеству. Конечные суммы и
произведения в определениях баз и подбаз включают и пустое семейство.

#enum(
  numbering: "I.",
  [Если $bold(W) subset bold(F)$, то $P(bold(W)) in bold(F)$ (т.~е. произведение
    любого семейства замкнутых множеств замкнуто).],
  [Если семейство $bold(W)$ конечно и $bold(W) subset bold(F)$, то
    $S(bold(W)) in bold(F)$ (т.~е. сумма конечного числа замкнутых множеств
    замкнута).],
)

#fresh-par[
  Если в качестве первичного понятия взять понятие открытого множества, то,
  обозначая через $bold(G)$ семейство открытых множеств, принимаем двойственные
  аксиомы:
]

#enum(
  numbering: n => numbering("I", n) + "′.",
  [Если $bold(W) subset bold(G)$, то $S(bold(W)) in bold(G)$.],
  [Если семейство $bold(W)$ конечно и $bold(W) subset bold(G)$, то
    $P(bold(W)) in bold(G)$.],
)

#fresh-par[
  Система аксиом (I)–(II) эквивалентна системе
  @eq-closure-union–@eq-closure-empty, гл.~@chapter-set-algebra,
  стр.~#folio[@eq-closure-union]. Последняя выполняется, если определить
  $overline(A)$ формулой $overline(A) = P(bold(W)_A)$, где $bold(W)_A$~—
  семейство всех замкнутых множеств, содержащих $A$. Тогда
  $(A = overline(A)) equiv (A in bold(F))$.
]

Аналогичное замечание относится к системе аксиом (I′)–(II′).

#ix("База", sub: "топологического пространства")#ix(
  "Замкнутая подбаза топологического пространства",
)#example[
  _Замкнутой базой_ топологического пространства называют такое семейство
  $bold(R) subset bold(F)$, что для каждого $A in bold(F)$ существует семейство
  $bold(W) subset bold(R)$, для которого $A = P(bold(W))$.
] <example-closed-base>

_Замкнутой подбазой_ называется каждое такое семейство $bold(R) subset bold(F)$,
что семейство всех конечных сумм множеств из $bold(R)$ образует замкнутую базу.

#ix("Открытая подбаза топологического пространства")#example[
  _Открытая база_
  и _открытая подбаза_ определяются аналогично~— заменой $bold(F)$ на $bold(G)$,
  произведения на сумму и суммы на произведение.
] <example-open-base>

=== Упражнения

#set enum(numbering: exercise-numbers.with((:)))

+ Пусть $F in (2^cal(X))^T$, $f in cal(Y)^cal(X)$ и $cal(X) = union.big_t F_t$.
  Пусть $f_t = f |_(F_t)$. Доказать, что
  $f^(-1) lr((Y)) = union.big_t f_t^(-1) lr((Y))$ для каждого $Y subset cal(Y)$.
+ Доказать, что
  $
    (union.big_t F_t) times (union.big_u G_u)
    = union.big_(t,u) (F_t times G_u), \
    (inter.big_t F_t) times (inter.big_u G_u)
    = inter.big_(t,u) (F_t times G_u).
  $
+ #metadata("exercise") <ex-generalized-set-operation>
  Пусть $T$~— произвольное множество и $bold(K) subset 2^T$. Определим операцию
  $D_bold(K)$ на функциях $F in (2^cal(X))^T$ формулой
  $ x in D_bold(K) lr((F)) equiv {t: x in F_t} in bold(K). $
  Для каких $bold(K)$ операция $D_bold(K)$ совпадает с определенными на
  стр.~#folio[@eq-indexed-union-intersection-membership] операциями сложения и
  умножения?
+ Если $I$~— идеал в $2^T$ и $bold(K) = 2^T - I$, то операция $D_bold(K)$
  дистрибутивна относительно конечного сложения, т.~е.
  $
    all_t (F_t = G_t union H_t)
    arrow.r (D_bold(K) lr((F)) = D_bold(K) lr((G)) union D_bold(K) lr((H))).
  $
+ Доказать, что семейство всех интервалов $r < x < s$, где $r$ и $s$~—
  рациональные числа, образует открытую базу пространства $cal(E)$ вещественных
  чисел.

  Доказать, что бесконечные лучи вида ${x: r < x}$ и ${x: x < r}$ образуют
  открытую подбазу этого пространства.
+ Пусть $X$~— произвольное множество и $bold(R)$~— произвольное семейство его
  подмножеств. Доказать, что $X$ можно рассматривать как топологическое
  пространство с открытой (или замкнутой) подбазой $bold(R)$.
+ #metadata("exercise") <ex-quotient-topology>
  Если $X$~— топологическое пространство, а $bold(R)$~— отношение
  эквивалентности над полем $X$, то $X/bold(R)$ также будет топологическим
  пространством, если принять, что множество $U subset X/bold(R)$ открыто в
  $X/bold(R)$ тогда и только тогда, когда сумма $S(U) = union.big_(Z in U) Z$
  открыта в $X$.
+ Доказать, что каноническое отображение $X arrow.r X/bold(R)$ непрерывно в
  определенной в упражнении~@ex-quotient-topology фактортопологии.
