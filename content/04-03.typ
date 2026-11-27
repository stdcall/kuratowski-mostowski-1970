#import "statements.typ": example
#import "statements.typ": exercise-numbers
#import "indexing.typ": ix
#import "statements.typ": proof, theorem
#import "02-defs.typ": all

== Семейства множеств, замкнутые относительно данной операции <sec-operation-closed-families>

Пусть $X$~— некоторое фиксированное множество, $f$~— функция произвольного числа
переменных, каждая из которых пробегает какое-нибудь семейство подмножеств
множества $X$. Для простоты изложения будем считать, что $f$~— функция двух
переменных, т.~е. областью ее определения является декартово произведение
$2^X times 2^X$.

#ix("Семейство множеств", sub: "замкнутое относительно операции")Семейство
$bold(R) subset 2^X$ называется _замкнутым относительно функции_ $f$, если
$
  all_(Y_1,Y_2) [(Y_1 in bold(R)) and (Y_2 in bold(R))
    arrow.r (f(Y_1,Y_2) in bold(R))].
$

#theorem[
  Для каждого семейства $bold(R) subset 2^X$ существует такое семейство
  $bold(R)_1$, что

  #enum(
    numbering: "a)",
    [$bold(R) subset bold(R)_1 subset 2^X$,],
    [семейство $bold(R)_1$ замкнуто относительно операции $f$,],
    [семейство $bold(R)_1$~— наименьшее из семейств, обладающих свойствами a) и
      b), т.~е. если для $bold(R)'$ выполнены условия

      #math.equation(
        block: true,
        numbering: "(1)",
        $
          bold(R) subset bold(R)' subset 2^X, quad
          all_(Y_1,Y_2) [(Y_1 in bold(R)') and (Y_2 in bold(R)')
            arrow.r (f(Y_1,Y_2) in bold(R)')],
        $,
      ) <eq-generated-family-conditions>

      то $bold(R)_1 subset bold(R)'$.],
  )
] <th-least-operation-closed-family>

#proof[
  Пусть $bold(K)$~— множество всех семейств $bold(R)'$, для которых выполняется
  @eq-generated-family-conditions. Оно непусто, поскольку $2^X in bold(K)$.
  Искомым семейством $bold(R)_1$ будет произведение
  $inter.big_(bold(R)' in bold(K)) bold(R)'$.
]

Семейство $bold(R)_1$, обладающее свойствами a)–c), определяется однозначно.
Действительно, если $bold(R)_2$ обладает этими свойствами, то из минимальности
семейства $bold(R)_1$ (свойство c)) получаем $bold(R)_1 subset bold(R)_2$.
Аналогично $bold(R)_2 subset bold(R)_1$, так как $bold(R)_2$ также обладает
свойством c). Следовательно, $bold(R)_1 = bold(R)_2$; мы будем обозначать это
семейство $bold(R)^*$.

#theorem[
  Для произвольных семейств $bold(R), bold(R)_1, bold(R)_2$ выполняются
  следующие условия:

  #enum(
    numbering: "I.",
    [$bold(R) subset bold(R)^*$,],
    [$bold(R)_1 subset bold(R)_2 arrow.r bold(R)_1^* subset bold(R)_2^*$,],
    [$bold(R)^(**) = bold(R)^*$.],
  )
] <th-generated-family-closure-laws>

#proof[
  Включение I следует из теоремы @th-least-operation-closed-family (свойство
  a)). Импликация II следует из того, что $bold(R)_2^*$ замкнуто относительно
  $f$ и содержит $bold(R)_1$, значит, в силу минимальности
  $bold(R)_2^* supset bold(R)_1^*$. Наконец, для доказательства равенства III
  заметим, что из условия I следует включение $bold(R)^* subset bold(R)^(**)$.
  Так как $bold(R)^* supset bold(R)^*$ и $bold(R)^*$ замкнуто относительно $f$,
  то в силу минимальности $bold(R)^(**) subset bold(R)^*$.
]

Теоремы @th-least-operation-closed-family и @th-generated-family-closure-laws
имеют свои аналоги для случая, когда дана не одна функция $f$, а произвольное
семейство таких функций, и $bold(R)^*$~— наименьшее семейство, содержащее
$bold(R)$ и замкнутое относительно всех функций. Областями определения этих
функций могут быть последовательности подмножеств или даже семейства подмножеств
множества $X$. Мы не будем останавливаться на этих обобщениях.

#example[
  Пусть $f$ обозначает сложение множеств, т.~е. $f(Y_1,Y_2) = Y_1 union Y_2$.
  Наименьшее семейство множеств, содержащее $bold(R)$ и замкнутое относительно
  $f$, обозначим символом #ix("R_s", kind: "symbols", display: [$bold(R)_s$ —
    наименьшее семейство, содержащее $bold(R)$ и замкнутое относительно сложения
    множеств])$bold(R)_s$. Это семейство состоит из конечных сумм вида
  $union.big_(i<n) Y_i$, где $n in N$, $n != 0$ и
  $Y = (Y_0, Y_1, dots, Y_(n-1))$~— последовательность множеств, принадлежащих
  $bold(R)$, т.~е. $Y in bold(R)^n$.
] <example-generated-unions>

Аналогично, если функция $g$ задается равенством $g(Y_1,Y_2) = Y_1 inter Y_2$,
то наименьшее семейство, содержащее $bold(R)$ и замкнутое относительно $g$, #ix(
  "R_d",
  kind: "symbols",
  display: [$bold(R)_d$ — наименьшее семейство, содержащее $bold(R)$ и замкнутое
    относительно умножения множеств],
)обозначим символом $bold(R)_d$. Это семейство состоит из произведений вида
$inter.big_(i<n) Y_i$, где $n in N$, $n != 0$ и $Y in bold(R)^n$.

#example[
  #ix(
    "Решетка",
    sub: "множеств, порожденная семейством, замкнутым относительно операции",
  )_Решеткой множеств, порожденной семейством_ $bold(R)$, назовем наименьшее
  семейство, содержащее $bold(R)$ и замкнутое относительно обеих операций $f$,
  $g$ из примера~@example-generated-unions.
] <example-generated-lattice>

#theorem[
  Решетка множеств, порожденная $bold(R)$, совпадает с семейством
  $bold(R)_(s d)$, причем $bold(R)_(s d) = bold(R)_(d s)$.
] <th-generated-set-lattice>

#proof[
  Докажем сначала вторую часть теоремы. Пусть $Z in bold(R)_(s d)$, т.~е.
  $Z = inter.big_(i<n) Y_i$, где $n in N$, $n != 0$ и $Y_i in bold(R)_s$ для
  $i < n$. Докажем индукцией по $n$, что $Z in bold(R)_(d s)$.

  Для $n = 1$ имеем $Z = Y_0 in bold(R)_s$, а $bold(R)_s subset bold(R)_(d s)$,
  так как $bold(R) subset bold(R)_d$. Предположим, что теорема верна для
  $n = k$. Пусть $Z$~— произведение $k + 1$ члена $Y_i$ и все они принадлежат
  $bold(R)_s$. В частности, пусть $Y_k = union.big_(j<m) T_j$, где $m in N$,
  $m != 0$ и $T_j in bold(R)$ для $j < m$. Обозначим $Z' = inter.big_(i<k) Y_i$.
  По предположению индукции $Z' in bold(R)_(d s)$ и, значит,
  $Z' = union.big_(h<p) V_h$, где $p in N$, $p != 0$ и $V_h in bold(R)_d$ для
  $h < p$. Так как $Z = Z' inter Y_k$, то
  $
    Z = Z' inter union.big_(j<m) T_j
    = union.big_(j<m) (Z' inter T_j)
    = union.big_(j<m) union.big_(h<p) (V_h inter T_j).
  $

  Поскольку $V_h inter T_j in bold(R)_d$, получаем отсюда, что
  $Z in bold(R)_(d s)$. Таким образом, $bold(R)_(s d) subset bold(R)_(d s)$.
  Аналогично доказывается обратное включение.

  Теперь покажем, что $bold(R)_(s d)$~— решетка множеств, порожденная семейством
  $bold(R)$. Ясно, что семейство $bold(R)_(s d)$ содержится в этой решетке, так
  как операции сложения и умножения не выводят нас из решетки. С другой стороны,
  $
    bold(R)_(s d) = (bold(R)_(s d))_d
    = bold(R)_(d s) = (bold(R)_(d s))_s,
  $
  следовательно, семейство $bold(R)_(s d)$ замкнуто относительно операций
  сложения и умножения и потому содержит решетку, порожденную $bold(R)$.
]

=== Упражнения

#set enum(numbering: exercise-numbers.with((
  "3": <hint-arbitrary-lattice-closure>,
)))

+ Пусть $bold(R)_r$~— наименьшее семейство подмножеств множества $X$, содержащее
  $bold(R)$ и замкнутое относительно операции $Y_1 - Y_2$. Доказать, что a)
  $bold(R)_d subset bold(R)_r$, b) если $X in bold(R)$, то
  $bold(R)_s subset bold(R)_r$.

  Доказать также, что условие $X in bold(R)$ в пункте b) существенно.
+ Наименьшим телом множеств, содержащим семейство $bold(R)$ и множество $X$,
  является $(bold(R) union attach(bold(R), tl: c) union {emptyset, X})_(s d)$,
  где $attach(bold(R), tl: c) = {X - Y: Y in bold(R)}$.
+ #metadata("exercise") <ex-arbitrary-lattice-closure>
  Пусть $bold(R)_Sigma$ (соответственно $bold(R)_Delta$) означает наименьшее
  семейство, содержащее $bold(R)$ и такое, что
  $union.big_(Y in bold(S)) Y in bold(R)_Sigma$
  (соответственно $inter.big_(Y in bold(S)) Y in bold(R)_Delta$) для каждого
  непустого семейства $bold(S) subset bold(R)$. Доказать, что
  $bold(R)_(Sigma Delta) = bold(R)_(Delta Sigma)$.

  #metadata(none) <hint-arbitrary-lattice-closure>
  @ex-arbitrary-lattice-closure[_Указание._] Использовать теорему
  @th-complete-set-distributivity §~@sec-infinite-unions-intersections.
