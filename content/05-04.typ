#import "statements.typ": fresh-par
#import "statements.typ": definition, proof, statement, theorem
#import "indexing.typ": ix

== Арифметика кардинальных чисел <sec-cardinal-arithmetic>

Определим операции сложения, умножения и возведения в степень для кардинальных
чисел. Определения будут даны так, чтобы для конечных кардинальных чисел (т.~е.
для нуля и натуральных чисел) они совпадали с обычными арифметическими
операциями#footnote[

  Основные определения и теоремы §~@sec-cardinal-arithmetic восходят к #ix(
    "Кантор",
    kind: "names",
  )Кантору @bib:Cantor1895.
].

#ix("Сумма", sub: "кардинальных чисел")
#definition[
  Кардинальное число $frak(m)$ называется _суммой_ чисел $frak(n)_1$ и
  $frak(n)_2$, т.~е.
  $ frak(m) = frak(n)_1 + frak(n)_2, $
  если каждое множество мощности $frak(m)$ можно представить в виде суммы двух
  непересекающихся множеств, одно из которых имеет мощность $frak(n)_1$, а
  другое $frak(n)_2$.
] <def-cardinal-sum>

#statement([Лемма])[
  Для двух произвольных множеств $A_1$ и $A_2$ существуют такие два множества
  $B_1$ и $B_2$, что #math.equation(
    block: true,
    numbering: n => "(0)",
    $A_1 tilde B_1, quad A_2 tilde B_2, quad B_1 inter B_2 = 0.$,
  ) <eq-disjoint-equinumerous-copies>
  #counter(math.equation).update(n => n - 1)
] <lemma-disjoint-equinumerous-copies>

В самом деле, возьмем $a_1 != a_2$ (например $a_1 = 0$, $a_2 = {0}$). Тогда
множества $B_1 = {a_1} times A_1$ и $B_2 = {a_2} times A_2$ искомые (см.
§~@sec-equinumerosity-cardinals, формула @eq-equinumerous-singleton).

#theorem[
  Для каждой пары кардинальных чисел $frak(n)_1$, $frak(n)_2$ существует сумма
  $frak(n)_1 + frak(n)_2$.
] <thm-cardinal-sum-exists>

#proof[
  Пусть $overline(overline(A_1)) = frak(n)_1$,
  $overline(overline(A_2)) = frak(n)_2$ и множества $B_1$ и $B_2$ удовлетворяют
  условиям @eq-disjoint-equinumerous-copies. Тогда $B_1 union B_2$ распадается
  на два непересекающихся множества мощностей соответственно $frak(n)_1$ и
  $frak(n)_2$. Каждое множество, равномощное множеству $B_1 union B_2$,
  очевидно, обладает этим свойством. Значит,
  $overline(overline(B_1 union B_2)) = frak(n)_1 + frak(n)_2$, что и требовалось
  доказать.
]

Попутно мы еще доказали, что
$
  overline(overline(A_1)) + overline(overline(A_2))
  = overline(overline(A_1 union A_2)), "если" A_1 inter A_2 = 0.
$

#ix("Закон", sub: ("коммутативности", "сложения кардинальных чисел"))
#ix("Закон", sub: ("ассоциативности", "сложения кардинальных чисел"))
#theorem[
  Сложение кардинальных чисел коммутативно и ассоциативно, т.~е. для
  произвольных кардинальных чисел $frak(n)_1$, $frak(n)_2$ и $frak(n)_3$
  #math.equation(
    block: true,
    numbering: "(1)",
    $frak(n)_1 + frak(n)_2 = frak(n)_2 + frak(n)_1,$,
  ) <eq-cardinal-addition-commutative>
  #math.equation(
    block: true,
    numbering: "(1)",
    $frak(n)_1 + (frak(n)_2 + frak(n)_3)
    = (frak(n)_1 + frak(n)_2) + frak(n)_3.$,
  ) <eq-cardinal-addition-associative>
] <thm-cardinal-addition-laws>

#proof[
  Если $overline(overline(A)) = frak(n)_1 + frak(n)_2$, то $A = A_1 union A_2$,
  где $A_1 inter A_2 = 0$, $overline(overline(A_1)) = frak(n)_1$ и
  $overline(overline(A_2)) = frak(n)_2$. Так как $A = A_2 union A_1$, то
  $overline(overline(A)) = frak(n)_2 + frak(n)_1$, и равенство
  @eq-cardinal-addition-commutative доказано. Равенство
  @eq-cardinal-addition-associative доказывается аналогично.
]

*Пример.* Из теорем @thm-countable-two-union и @cor-finite-countable-union
§~@sec-countable-sets следует, что #math.equation(
  block: true,
  numbering: "(1)",
  $frak(a) + frak(a) = frak(a), quad n + frak(a) = frak(a).$,
) <eq-countable-addition>

#ix("Произведение", sub: "кардинальных чисел")
#definition[
  Кардинальное число $frak(m)$ называется _произведением_ кардинальных чисел
  $frak(n)_1$ и $frak(n)_2$, т.~е.
  $ frak(m) = frak(n)_1 dot frak(n)_2, $
  если каждое множество мощности $frak(m)$ равномощно декартову произведению
  $A_1 times A_2$, где $overline(overline(A_1)) = frak(n)_1$ и
  $overline(overline(A_2)) = frak(n)_2$.
] <def-cardinal-product>

#fresh-par[
  Таким образом,
]
$
  overline(overline(A_1)) dot overline(overline(A_2))
  = overline(overline(A_1 times A_2)).
$
Ясно, что для произвольных чисел $frak(n)_1$ и $frak(n)_2$ произведение
$frak(n)_1 dot frak(n)_2$ всегда существует.

Определение @def-cardinal-product обобщает на случай произвольных кардинальных
чисел обычное арифметическое произведение: например, $3 dot 4$ — это количество
предметов, которые можно разложить на три группы по четыре предмета, т.~е.
количество элементов множества $A times B$, где $A$ имеет три, а $B$ — четыре
элемента.

#ix("Закон", sub: ("коммутативности", "умножения кардинальных чисел"))
#ix("Закон", sub: ("ассоциативности", "умножения кардинальных чисел"))
#theorem[
  Умножение кардинальных чисел коммутативно, ассоциативно и дистрибутивно
  относительно сложения, т.~е. для произвольных кардинальных чисел $frak(n)_1$,
  $frak(n)_2$ и $frak(n)_3$ #math.equation(
    block: true,
    numbering: "(1)",
    $frak(n)_1 dot frak(n)_2 = frak(n)_2 dot frak(n)_1,$,
  ) <eq-cardinal-multiplication-commutative>
  #math.equation(
    block: true,
    numbering: "(1)",
    $frak(n)_1 dot (frak(n)_2 dot frak(n)_3)
    = (frak(n)_1 dot frak(n)_2) dot frak(n)_3,$,
  ) <eq-cardinal-multiplication-associative>
  #math.equation(
    block: true,
    numbering: "(1)",
    $frak(n)_1 dot (frak(n)_2 + frak(n)_3)
    = (frak(n)_1 dot frak(n)_2) + (frak(n)_1 dot frak(n)_3).$,
  ) <eq-cardinal-multiplication-distributive>
] <thm-cardinal-multiplication-laws>

#proof[
  Равенства @eq-cardinal-multiplication-commutative и
  @eq-cardinal-multiplication-associative непосредственно следуют из формул
  @eq-equinumerous-swap и @eq-equinumerous-product-associative
  §~@sec-equinumerosity-cardinals, равенство
  @eq-cardinal-multiplication-distributive — из формул
  $ A_1 times (A_2 union A_3) = (A_1 times A_2) union (A_1 times A_3), $
  $ [A_2 inter A_3 = 0] arrow.r [(A_1 times A_2) inter (A_1 times A_3) = 0] $
  (гл.~@chapter-axioms, §~@sec-cartesian-products-relations).
]

#theorem[
  Число 1 играет роль единицы для умножения, т.~е. для произвольного
  $frak(n)$
  #math.equation(
    block: true,
    numbering: "(1)",
    $frak(n) dot 1 = frak(n).$,
  ) <eq-cardinal-multiplication-unit>
] <thm-cardinal-multiplication-unit>

Это непосредственно следует из формулы @eq-equinumerous-singleton
§~@sec-equinumerosity-cardinals.

*Пример.* Из теоремы @thm-countable-cartesian-product §~@sec-countable-sets
получаем для $n > 0$ #math.equation(
  block: true,
  numbering: "(1)",
  $frak(a) dot frak(a) = frak(a), quad frak(a) dot n = frak(a).$,
) <eq-countable-multiplication>

Обозначим $n$-кратное произведение $frak(m) dot frak(m) dot dots dot frak(m)$
символом $frak(m)^n$. Согласно определению @def-cardinal-product, $frak(m)^n$
является мощностью множества всех последовательностей $(a_1, dots, a_n)$ длины
$n$, где $a_1, dots, a_n$ — элементы множества $A$ мощности $frak(m)$.
Символически (гл.~@chapter-axioms, §~@sec-functions)
$ (overline(overline(A)))^n = overline(overline(A^n)). $

#ix("Степень", sub: "кардинального числа")
#definition[
  Кардинальное число $frak(m)$ называется _степенью_ с основанием $frak(n)$ и
  показателем $frak(p)$, т.~е.
  $ frak(m) = frak(n)^(frak(p)), $
  если каждое множество мощности $frak(m)$ равномощно множеству $A^B$, где
  $overline(overline(A)) = frak(n)$ и $overline(overline(B)) = frak(p)$.
] <def-cardinal-power>

#fresh-par[
  Таким образом,
]
$
  (overline(overline(A)))^(overline(overline(B)))
  = overline(overline(A^B)).
$
Ясно, что для любой пары кардинальных чисел $frak(n)$ и $frak(p)$ степень
$frak(n)^(frak(p))$ всегда существует.

#theorem[
  Для произвольных кардинальных чисел $frak(n)$, $frak(p)$, $frak(q)$
  #math.equation(
    block: true,
    numbering: "(1)",
    $frak(n)^(frak(p)+frak(q)) = frak(n)^(frak(p)) dot frak(n)^(frak(q)),$,
  ) <eq-cardinal-power-sum>
  #math.equation(
    block: true,
    numbering: "(1)",
    $(frak(n) dot frak(p))^(frak(q))
    = frak(n)^(frak(q)) dot frak(p)^(frak(q)),$,
  ) <eq-cardinal-power-product>
  #math.equation(
    block: true,
    numbering: "(1)",
    $(frak(n)^(frak(p)))^(frak(q)) = frak(n)^(frak(p) dot frak(q)),$,
  ) <eq-cardinal-power-power>
  #math.equation(
    block: true,
    numbering: "(1)",
    $frak(n)^1 = frak(n),$,
  ) <eq-cardinal-power-one>
  #math.equation(
    block: true,
    numbering: "(1)",
    $1^(frak(n)) = 1.$,
  ) <eq-cardinal-one-power>
] <thm-cardinal-power-laws>

Эти равенства непосредственно следуют из формул @eq-equinumerous-singleton,
@eq-equinumerous-currying– @eq-equinumerous-power-disjoint-union
§~@sec-equinumerosity-cardinals.

#theorem[
  Если множество $A$ имеет мощность $frak(m)$, то множество $2^A$ всех
  подмножеств множества $A$ имеет мощность $2^(frak(m))$, т.~е.
  $ overline(overline(2^A)) = 2^(overline(overline(A))). $
] <thm-power-set-cardinality>

#proof[
  $2^(frak(m))$ есть мощность множества ${0,1}^A$ всех функций $f$, определенных
  на $A$ и принимающих значения $0$ и $1$. Каждая такая функция однозначно
  определяется множеством $X_f$ тех $a$, для которых $f(a) = 1$ ($f$ называется
  характеристической функцией этого множества, см.
  гл.~@chapter-infinite-operations, §~@sec-set-sequence-operations). Различным
  функциям $f_1$ и $f_2$ соответствуют различные множества $X_(f_1)$, $X_(f_2)$.
  Сопоставляя функции $f in {0,1}^A$ множество $X_f subset A$, мы устанавливаем
  взаимно однозначное соответствие между множествами ${0,1}^A$ и $2^A$.
]
