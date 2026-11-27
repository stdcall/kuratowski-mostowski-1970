#import "indexing.typ": ix
#import "statements.typ": proof, theorem
#import "02-defs.typ": all, some

== Образы и прообразы <sec-images-preimages>

Рассмотрим произвольные множества $A, B$ и отношение $R$, $R subset A times B$.
Множество

$ R^(1)(X) = {y: some_(x in X) (x R y)}, quad #text[где] X subset A, $

называется #ix("R¹(X)", kind: "symbols", display: [$R^(1)(X)$ — образ множества
  $X$ при отношении $R$])#ix("Множества", sub: "образ")_образом_ множества $X$
при данном отношении $R$. Очевидно, что $R^1: 2^A arrow.r 2^B$.

В частности, если $f$ — функция, то множество $f^(1)(X)$ состоит из значений,
принимаемых функцией $f$ на множестве $X$. Будем писать #ix(
  "f¹(X)",
  kind: "symbols",
  display: [$f^(1)(X)$ — множество значений, принимаемых функцией $f$ на
    множестве
    $X$],
)$f^(1)(X) = {f(x): x in X}$.

Эта же запись применяется и в случае операций, например ${⟨x, y⟩: x in X}$,
${S(X): X in bold(A)}$ и т.~п. Как мы уже знаем, нет такой функции, значением
которой для произвольного $x$ была бы пара $⟨x, y⟩$, и нет такой функции,
значением которой для произвольного семейства $bold(X)$ было бы множество
$S(bold(X))$, но каждая такая операция определяет функцию, если ограничить ее
область определения каким-нибудь заданным множеством (см. теорему
@th-operation-on-set §~@sec-functions). В выражениях типа ${⟨x, y⟩: x in X}$,
${S(X): X in bold(A)}$ надо бы, строго говоря, вместо символов $⟨x, y⟩$, $S(X)$
писать значения функций с областями определения $X$ и $bold(A)$ соответственно.

#metadata((kind: "passage")) <pg-preimage-definition>
Из определения обратного отношения (стр.~@pg-converse-relation) следует, что
если $Y subset B$, то образом множества $Y$ при отношении $R^c$ является
множество

$
  R^(-1)(Y) = {x: some_(y in Y) (y R^c x)}
  = {x: some_(y in Y) (x R y)}.
$

Оно называется #ix("Множества", sub: "прообраз")#ix(
  "R⁻¹(Y)",
  kind: "symbols",
  display: [$R^(-1)(Y)$ — прообраз множества $Y$ при отношении $R$],
)_прообразом_ множества $Y$ при отношении $R$. Если $R = f$ — функция, то #ix(
  "f⁻¹(Y)",
  kind: "symbols",
  display: [$f^(-1)(Y)$ — прообраз множества $Y$ по функции $f$],
)

$
  f^(-1)(Y) = {x: some_(y in Y) (f(x) = y)}
  = {x: f(x) in Y},
$

т.~е.

$ x in f^(-1)(Y) equiv f(x) in Y. $

Если множество $Y$ состоит из одного элемента $Y = {y}$, то $f^(-1)(Y)$
называется #ix("Множество", sub: "уровня функции")_множеством уровня_ функции
$f$, определенным элементом $y$. Различные множества уровня попарно не
пересекаются, сумма всех множеств уровня совпадает с областью определения
функции.

Докажем несколько простых законов для образов и прообразов.

#theorem[
  Если $R subset A times B$ и $X_1, X_2$ — подмножества множества $A$, то
  #math.equation(
    block: true,
    numbering: "(1)",
    $
      R^(1)(X_1) union R^(1)(X_2) = R^(1)(X_1 union X_2),
    $,
  ) <eq-relation-image-union>
  #math.equation(
    block: true,
    numbering: "(1)",
    $
      X_1 subset X_2 arrow.r R^(1)(X_1) subset R^(1)(X_2),
    $,
  ) <eq-relation-image-monotonicity>
  #math.equation(
    block: true,
    numbering: "(1)",
    $
      R^(1)(X_1 inter X_2) subset R^(1)(X_1) inter R^(1)(X_2).
    $,
  ) <eq-relation-image-intersection>
]
<th-relation-image-laws>

#proof[
  Равенство @eq-relation-image-union следует из того, что

  $
    y in R^(1)(X_1 union X_2)
    &equiv some_x {[(x in X_1) or (x in X_2)] and (x R y)} equiv \
    &equiv some_x [(x in X_1) and (x R y)]
    or some_x [(x in X_2) and (x R y)] equiv \
    &equiv y in R^(1)(X_1) or y in R^(1)(X_2) equiv \
    &equiv y in R^(1)(X_1) union R^(1)(X_2).
  $

  Для доказательства @eq-relation-image-monotonicity достаточно заметить, что
  если $X_1 subset X_2$, то $X_2 = X_1 union X_2$ и, значит, согласно
  @eq-relation-image-union:

  $ R^(1)(X_2) = R^(1)(X_1) union R^(1)(X_2) supset R^(1)(X_1). $

  Наконец, включение @eq-relation-image-intersection справедливо, так как
  $X_1 inter X_2 subset X_i$ для $i = 1, 2$; отсюда в силу
  @eq-relation-image-monotonicity получаем
  $R^(1)(X_1 inter X_2) subset R^(1)(X_1)$ и
  $R^(1)(X_1 inter X_2) subset R^(1)(X_2)$, откуда
  $R^(1)(X_1 inter X_2) subset R^(1)(X_1) inter R^(1)(X_2)$.
]

#theorem[
  Если $f in B^A$, $Y_1 subset B$, $Y_2 subset B$, то #math.equation(
    block: true,
    numbering: "(1)",
    $
      f^(-1)(Y_1 union Y_2) = f^(-1)(Y_1) union f^(-1)(Y_2),
    $,
  ) <eq-preimage-union>
  #math.equation(
    block: true,
    numbering: "(1)",
    $
      f^(-1)(Y_1 inter Y_2) = f^(-1)(Y_1) inter f^(-1)(Y_2),
    $,
  ) <eq-preimage-intersection>
  #math.equation(
    block: true,
    numbering: "(1)",
    $
      f^(-1)(Y_1 - Y_2) = f^(-1)(Y_1) - f^(-1)(Y_2).
    $,
  ) <eq-preimage-difference>
]
<th-preimage-laws>

#proof[
  Равенство @eq-preimage-union представляет собой частный случай формулы
  @eq-relation-image-union. Докажем равенство @eq-preimage-intersection:

  $
    x in f^(-1)(Y_1 inter Y_2) &equiv f(x) in Y_1 inter Y_2
    equiv (f(x) in Y_1) and (f(x) in Y_2) equiv \
    &equiv (x in f^(-1)(Y_1)) and (x in f^(-1)(Y_2)) equiv \
    &equiv (x in f^(-1)(Y_1) inter f^(-1)(Y_2)).
  $

  Равенство @eq-preimage-difference доказывается аналогично.
]

Теоремы @th-relation-image-laws и @th-preimage-laws показывают, что операция
взятия образа по данному отношению аддитивна, но не мультипликативна. Операция
же взятия прообраза аддитивна и мультипликативна.

#theorem[
  Если функция $f: A arrow.r B$ взаимно однозначна, то для произвольных
  $X_1, X_2 subset A$
  $
    f^(1)(X_1 inter X_2) = f^(1)(X_1) inter f^(1)(X_2), \
    f^(1)(X_1 - X_2) = f^(1)(X_1) - f^(1)(X_2).
  $
]
<th-injective-image-laws>

Для доказательства достаточно в теореме @th-preimage-laws заменить $f$ на $f^c$.

#theorem[
  Если $f: A arrow.r B$, $Y subset f^(1)(A)$, $X subset A$, то
  $ f^(1)(f^(-1)(Y)) = Y, quad f^(-1)(f^(1)(X)) supset X. $
]
<th-image-preimage-inclusions>

Первая формула верна, поскольку

$
  y in f^(1)(f^(-1)(Y)) & equiv some_x [(x in f^(-1)(Y)) and (y = f(x))] equiv \
  & equiv some_x [(f(x) in Y) and (y = f(x))] equiv (y in Y),
$

а вторая — поскольку

$ (x in X) arrow.r (f(x) in f^(1)(X)) equiv x in f^(-1)(f^(1)(X)). $

Во второй формуле знак включения не всегда можно заменить знаком равенства.
Если, например, $f$ — функция вещественной переменной $f(x) = x^2$, то для
$X = {x: x >= 0}$ имеем $f^(-1)(f^(1)(X)) != X$. Если же $f$ взаимно однозначна,
то очевидно, что $f^(-1)(f^(1)(X)) = X$.

И, наконец, приведем еще одну важную теорему.

#theorem[
  Если $S subset A times B$ и $R subset B times C$, то
  $(R compose S)^1(X) = R^(1)(S^(1)(X))$ для каждого $X subset A$.
]
<th-composition-image>

#proof[
  $
    y in (R compose S)^1(X)
    &equiv some_(x in X) (x R compose S y) equiv \
    &equiv some_(x in X) some_z [(x S z) and (z R y)] equiv \
    &equiv some_z some_(x in X) [(x S z) and (z R y)] equiv \
    &equiv some_z [(z in S^(1)(X)) and (z R y)] equiv \
    &equiv y in R^(1)(S^(1)(X)).
  $
]

Из теоремы @th-composition-image следует, в частности, что если $f: A arrow.r B$
и $g: B arrow.r C$, то $(g compose f)^1(X) = g^(1)(f^(1)(X))$ для каждого
$X subset A$.

*Упражнения*

+ Доказать, что
  $
    f^(1)(X_1) - f^(1)(X_2) subset f^(1)(X_1 - X_2), \
    f^(1)(X inter f^(-1)(Y)) = f^(1)(X) inter Y.
  $
+ Если $g = f|_A$, то $g^(-1)(Y) = A inter f^(-1)(Y)$.
+ Значение $y$ функции $f$ называют _значением порядка $n$_, если множество
  $f^(-1)({y})$ содержит ровно $n$ элементов. Говорят, что #ix(
    "Функции",
    sub: "порядок",
  )_функция $f$ имеет порядок_ $<= n$, если каждое ее значение имеет порядок
  $<= n$.

  Доказать, что если функция $f$, определенная на множестве $X$, имеет порядок
  $<= n$ и $A subset X$, то сужение $f|_(f^(-1)(f^(1)(A)) - A)$ имеет порядок
  $<= n - 1$.
+ Даны система из $r + 1$ непересекающихся множеств $A_0, dots, A_r$, являющихся
  подмножествами множества $X$, и определенная на $X$ функция порядка $<= n$
  $(n >= r)$. Обозначим через $B$ множество
  $f^(1)(A_0) inter dots inter f^(1)(A_r)$. Доказать, что сужение
  $f|_(A_i inter f^(-1)(B))$ имеет порядок $<= n - r$.
+ Образы и прообразы функций находят важное применение в топологии при
  определении непрерывных функций.

  Пусть $X$ и $Y$ — топологические пространства, $f: X arrow.r Y$. Функция $f$
  называется #ix("Функция", sub: "непрерывная")_непрерывной_, если прообразы
  открытых множеств в $Y$ являются открытыми множествами в $X$.

  Доказать, что каждое из следующих условий необходимо и достаточно для того,
  чтобы функция $f$ была непрерывной:

  #enum(numbering: "a)")[
    прообразы замкнутых множеств замкнуты,
  ][
    $f^(1)(overline(A)) subset overline(f^(1)(A))$,
  ][
    $overline(A) subset f^(-1)[overline(f^(1)(A))]$,
  ][
    $overline(f^(-1)(B)) subset f^(-1)(overline(B))$,
  ][
    $f^1[overline(f^(-1)(B))] subset overline(B)$,
  ]

  причем $A subset X$ и $B subset Y$.
+ Пусть $f$ — взаимно однозначное отображение множества $X$ на $Y$ (т.~е.
  $f^c: Y arrow.r X$). Отображение $f$ называется #ix(
    "Гомеоморфизм",
  )_гомеоморфизмом_, если $f$ и $f^c$ непрерывны.

  Доказать, что каждое из условий, полученных из (b)–(e) заменой знака включения
  знаком равенства, необходимо и достаточно для того, чтобы $f$ было
  гомеоморфизмом.
+ Показать на примере, что образ открытого множества не обязательно открыт, даже
  если функция непрерывна.

  То же для замкнутых множеств.
+ Доказать, что суперпозиция двух непрерывных функций непрерывна.
