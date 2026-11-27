#import "statements.typ": corollary, proof, theorem
#import "indexing.typ": ix

== Свойства чисел $frak(a)$ и $frak(c)$ <sec-countable-continuum-properties>

Обозначим
$ frak(c)=2^frak(a). $
#ix("Мощность континуума")
#ix("мощность континуума", kind: "symbols", display: [$frak(c)$ — мощность
  континуума])
Число $frak(c)$ называют _мощностью континуума_. Это число, как и число
$frak(a)$, часто встречается в различных разделах теории множеств и ее
приложений. Докажем несколько формул, связывающих числа $n$ (_натуральные
числа_), $frak(a)$ и $frak(c)$.

#math.equation(
  block: true,
  numbering: "(1)",
  $frak(c)=frak(c)+frak(c).$,
) <eq-continuum-addition>
В самом деле (см. @eq-cardinal-power-sum, §~@sec-cardinal-arithmetic),
$frak(c)+frak(c)=2frak(c)=2 dot 2^frak(a)=2^(1+frak(a))=2^frak(a)=frak(c)$,
поскольку $1+frak(a)=frak(a)$.

#math.equation(
  block: true,
  numbering: "(1)",
  $n<frak(a)<frak(c).$,
) <eq-continuum-larger-countable>
Это следует из @eq-finite-below-countable и @eq-cantor-cardinal-inequality,
§~@sec-cardinal-inequalities.

#math.equation(
  block: true,
  numbering: "(1)",
  $n+frak(c)=frak(a)+frak(c)=frak(c).$,
) <eq-continuum-absorbs-countable-sum>
В самом деле, в силу @eq-continuum-larger-countable (см.
@eq-cardinal-addition-monotone, §~@sec-cardinal-inequalities)
$ frak(c)<=n+frak(c)<=frak(a)+frak(c)<=frak(c)+frak(c), $
а в силу @eq-continuum-addition
$ frak(c)<=n+frak(c)<=frak(a)+frak(c)<=frak(c). $
Применяя теорему~@thm-cantor-bernstein §~@sec-cardinal-inequalities, получаем
отсюда равенства @eq-continuum-absorbs-countable-sum.

#math.equation(
  block: true,
  numbering: "(1)",
  $frak(c)=frak(c) dot frak(c).$,
) <eq-continuum-product>
В самом деле, $frak(c)=2^frak(a)=2^(frak(a)+frak(a))
=2^frak(a) dot 2^frak(a)=frak(c) dot frak(c)$, так как $frak(a)+frak(a)=frak(a)$
(см. @eq-countable-addition, §~@sec-cardinal-arithmetic).

#math.equation(
  block: true,
  numbering: "(1)",
  $n dot frak(c)=frak(a) dot frak(c)=frak(c) quad "для" n>0.$,
) <eq-continuum-absorbs-countable-product>
В самом деле, из @eq-continuum-larger-countable в силу
@eq-cardinal-product-monotone, §~@sec-cardinal-inequalities, следует, что
$ frak(c)<=n dot frak(c)<=frak(a) dot frak(c)<=frak(c) dot frak(c), $
откуда с помощью теоремы Кантора—Бернштейна и равенства @eq-continuum-product
получаем @eq-continuum-absorbs-countable-product. Из @eq-continuum-product легко
получить по индукции #math.equation(
  block: true,
  numbering: "(1)",
  $frak(c)^n=frak(c), quad n>0,$,
) <eq-continuum-finite-power>
#math.equation(
  block: true,
  numbering: "(1)",
  $n^frak(a)=frak(a)^frak(a)=frak(c)^frak(a)=frak(c), quad n>1.$,
) <eq-countable-exponents-continuum>
В самом деле (см. @eq-cardinal-power-power, §~@sec-cardinal-arithmetic),
$
  frak(c)=2^frak(a)<=n^frak(a)<=frak(a)^frak(a)<=frak(c)^frak(a)
  =(2^frak(a))^frak(a)=2^(frak(a) dot frak(a))=2^frak(a)=frak(c),
$
откуда с помощью теоремы Кантора—Бернштейна получаем
@eq-countable-exponents-continuum.

Аналогично доказываются формулы, относящиеся к числу $frak(f)=2^frak(c)$:
#math.equation(
  block: true,
  numbering: "(1)",
  $
    n+frak(f)=frak(a)+frak(f)=frak(c)+frak(f)=frak(f)+frak(f)=frak(f), \
    n dot frak(f)=frak(a) dot frak(f)=frak(c) dot frak(f)=frak(f) dot frak(f)=frak(f), quad n>0, \
    n^frak(c)=frak(a)^frak(c)=frak(c)^frak(c)=frak(f)^frak(c)=frak(f), quad n>1.
  $,
) <eq-next-power-cardinal-properties>

Приведем теперь примеры множеств мощностей $frak(c)$ и $2^frak(c)$.

#theorem[
  Множество Кантора $C$ имеет мощность $frak(c)$.
] <thm-cantor-space-cardinality>
#proof[
  $C={0,1}^N$ и, значит, $overline(overline(C))=2^frak(a)$ по
  теореме~@thm-power-set-cardinality, §~@sec-cardinal-arithmetic.
]

#theorem[
  Множество всех бесконечных последовательностей натуральных чисел имеет
  мощность $frak(c)$.
] <thm-baire-space-cardinality>
#proof[
  Это множество $N^N$, поэтому его мощность равна $frak(a)^frak(a)=frak(c)$.
]

#text[♯]
#theorem[
  Следующие множества имеют мощность $frak(c)$:
  #enum(numbering: "a)")[
    множество всех иррациональных чисел интервала $(0,1)$,
  ][
    множество всех точек этого интервала,
  ][
    множество $cal(E)$ всех вещественных чисел,
  ][
    множество всех точек пространства $cal(E)^n$, где $n$ — положительное
    натуральное число.
  ]
] <thm-euclidean-cardinality>
#proof[
  В самом деле, (a) вытекает из замечания на стр.~@pg-baire-irrationals и из
  теоремы~@thm-baire-space-cardinality, (b) — из замечания, что множество точек
  интервала $(0,1)$ представляет собой сумму счетного множества рациональных
  чисел этого интервала и множества иррациональных чисел, которое имеет мощность
  $frak(c)$, (c) — из замечания, что функция
  $ y=1/2+1/pi upright("arc tg") x $
  взаимно однозначно отображает множество $cal(E)$ на интервал $(0,1)$, (d) — из
  (c) и равенства @eq-continuum-finite-power.
] #text[♯]

#theorem[
  Если $overline(overline(A))=frak(c)$, $overline(overline(B))=frak(a)$ и
  $B subset A$, то $overline(overline(A-B))=frak(c)$.
] <thm-continuum-minus-countable>
#proof[
  Из @eq-continuum-finite-power следует, что $A times A tilde A$. Поэтому
  достаточно показать, что если $M$ — счетное подмножество произведения
  $A times A$, то разность $A times A-M$ имеет мощность $frak(c)$. Проекция на
  $A$ множества $M$ имеет мощность не выше счетной. Значит, существует элемент
  $a in A$, который не принадлежит этой проекции. Множество
  ${chevron.l a,y chevron.r: y in A}$ не пересекается с $M$ и имеет мощность
  $frak(c)$. Тогда разность $A times A-M$ имеет мощность $>=frak(c)$. С другой
  стороны, эта разность имеет мощность $<=frak(c)$, поскольку она является
  частью множества $A times A$. Поэтому, согласно теореме Кантора—Бернштейна,
  $A times A-M$ имеет мощность $frak(c)$.
]

#text[♯]
#corollary[
  Множество трансцендентных чисел имеет мощность $frak(c)$.
] <cor-transcendental-cardinality>
#proof[
  Достаточно применить теорему~@thm-continuum-minus-countable, принимая в ней в
  качестве $A$ множество $cal(E)$ всех вещественных чисел, а в качестве $B$ —
  множество всех алгебраических чисел.
]
Это следствие, доказанное Кантором в 1874~г., было одним из первых приложений
теории множеств к конкретным математическим проблемам.

#theorem[
  Множество $cal(E)^N$ бесконечных последовательностей вещественных чисел имеет
  мощность $frak(c)$.
] <thm-real-sequence-cardinality>
#proof[
  $overline(overline(cal(E)^N))=frak(c)^frak(a)=frak(c)$
  (согласно @eq-countable-exponents-continuum).
]

#theorem[
  Множество непрерывных функций вещественного переменного имеет мощность
  $frak(c)$.
] <thm-continuous-function-cardinality>
#proof[
  Пусть $r_1,r_2,dots,r_n,dots$ — последовательность всех рациональных чисел.
  Каждой непрерывной функции $f$ вещественного переменного сопоставим
  последовательность вещественных чисел #math.equation(
    block: true,
    numbering: "(1)",
    $f(r_1),f(r_2),dots,f(r_n),dots.$,
  ) <eq-function-rational-values>
  Если функции $f$ и $g$ различны, то и соответствующие им последовательности
  $
    f(r_1),f(r_2),dots,f(r_n),dots quad "и" quad g(r_1),g(r_2),dots,g(r_n),dots
  $
  также различны. В самом деле, если $f!=g$, то $f(x)!=g(x)$ для некоторого $x$.
  Если $r_(k_n)$ — последовательность рациональных чисел, сходящихся к $x$, то
  $f(r_(k_n))=g(r_(k_n))$ не для всех $n$, так как иначе в силу непрерывности
  функций $f$ и $g$ было бы
  $
    f(x)=lim_(n arrow infinity) f(r_(k_n))=lim_(n arrow infinity) g(r_(k_n))=g(x).
  $
  Таким образом, множество непрерывных функций вещественного переменного
  равномощно множеству последовательностей @eq-function-rational-values,
  мощность которого по теореме~@thm-real-sequence-cardinality не больше
  $frak(c)$. С другой стороны, мощность множества непрерывных функций не меньше
  $frak(c)$, так как оно содержит все константы. Согласно
  теореме~@thm-cantor-bernstein §~@sec-cardinal-inequalities, отсюда следует
  теорема~@thm-continuous-function-cardinality.
]

#theorem[
  Множество $cal(E)^cal(E)$ всех функций вещественного переменного имеет
  мощность $2^frak(c)$.
] <thm-real-function-cardinality>
#proof[
  $overline(overline(cal(E)^cal(E)))=frak(c)^frak(c)=2^frak(c)$
  (согласно @eq-next-power-cardinal-properties).
]

#metadata("single exercise") <ex-closed-real-subsets>
#link(<hint-closed-real-subsets>)[*Упражнение*]

Доказать, что семейство $R$ всех замкнутых множеств пространства $cal(E)$ имеет
мощность $frak(c)$.

#metadata(none) <hint-closed-real-subsets>
@ex-closed-real-subsets[_Указание:_] Для доказательства неравенства
$overline(overline(R))<=frak(c)$ сопоставьте каждому множеству $X in R$
семейство непересекающихся с ним интервалов с рациональными концами и покажите,
что множество всех таких семейств имеет мощность $frak(c)$. С другой стороны,
$overline(overline(R))>=frak(c)$, поскольку одноточечные множества принадлежат
$R$. #text[♯]
