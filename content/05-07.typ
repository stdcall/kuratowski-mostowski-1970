#import "statements.typ": fresh-par
#import "statements.typ": example
#import "statements.typ": definition, proof, theorem
#import "indexing.typ": ix

== Обобщенные суммы кардинальных чисел <sec-generalized-cardinal-sums>

Пусть $T$ — произвольное множество, а $frak(f)$ — определенная на нем функция,
принимающая в качестве значений кардинальные числа. Вместо $frak(f)(x)$ будем
писать $frak(f)_x$. Предположим, что функция $frak(f)$ удовлетворяет следующему
условию: #math.equation(
  block: true,
  numbering: n => "(W)",
  $
    & "существует такая функция" F^((0)), "определенная на" T "и" \
    & "принимающая в качестве значений множества, что"
      overline(overline(F_x^((0))))=frak(f)_x \
    & "для всех" x in T.
  $,
) <eq-cardinal-family-representatives>
#counter(math.equation).update(n => n - 1)
Для многих функций $frak(f)$ выполнение условия
@eq-cardinal-family-representatives легко проверить, например, когда $frak(f)$
имеет только конечное число различных значений. В гл.~@chapter-well-orders,
§~@sec-zermelo-well-ordering мы покажем, что условие
@eq-cardinal-family-representatives выполняется для каждой функции $frak(f)$,
так что в действительности условие @eq-cardinal-family-representatives не
ограничивает общности наших рассмотрений.

#theorem(choice: true)[
  Существует такая функция $F$, определенная на $T$ и принимающая в качестве
  значений множества, что #math.equation(
    block: true,
    numbering: "(1)",
    $overline(overline(F_x))=frak(f)_x quad "для" x in T,$,
  ) <eq-cardinal-sum-representatives>
  #math.equation(
    block: true,
    numbering: "(1)",
    $F_x inter F_y=0 quad "для" x!=y.$,
  ) <eq-cardinal-sum-disjoint>
  Если, кроме того, $F^((1))$ и $F^((2))$ — две функции, для которых выполняются
  условия @eq-cardinal-sum-representatives и @eq-cardinal-sum-disjoint, то
  $ union.big_x F_x^((1)) tilde union.big_x F_x^((2)). $
] <thm-cardinal-sum-well-defined>
#proof[
  Положим
  $ F_x=F_x^((0)) times {x} quad "для" x in T, $
  где $F^((0))$ — любая функция, удовлетворяющая условию
  @eq-cardinal-family-representatives. Если $x!=y$, то $F_x inter F_y=0$, так
  как множество $F_x$ состоит из упорядоченных пар со вторым элементом $x$,
  $F_y$ — из упорядоченных пар со вторым элементом $y$. Кроме того,
  $overline(overline(F_x))=overline(overline(F_x^((0))))=frak(f)_x$. Таким
  образом, функция $F$ удовлетворяет условиям @eq-cardinal-sum-representatives и
  @eq-cardinal-sum-disjoint.

  Пусть условиям @eq-cardinal-sum-representatives и @eq-cardinal-sum-disjoint
  удовлетворяют функции $F^((1))$ и $F^((2))$. Для каждого $x in T$ множество
  $Phi_x$ функций, взаимно однозначно отображающих $F_x^((1))$ на $F_x^((2))$,
  непусто. Для пустого $F_x^((1))$ положим $phi_x=0$. Если же $F_x^((1))$ и
  $F_y^((1))$ непусты и $x!=y$, то $Phi_x inter Phi_y=0$, так как каждая из
  функций, принадлежащих $Phi_x$, определена на $F_x^((1))$ и, значит, отлична
  от каждой из функций, принадлежащих $Phi_y$. Тогда согласно аксиоме выбора
  существует множество $Psi$, содержащее точно один общий элемент с каждым из
  множеств $Phi_x$, для которых $F_x^((1))!=0$. Пусть $phi_x$ — этот
  единственный элемент произведения $Psi inter Phi_x$, т.~е. некоторая функция,
  отображающая взаимно однозначно множество $F_x^((1))$ на $F_x^((2))$. Легко
  показать, что функция $f=union.big_(x in T) phi_x$ отображает взаимно
  однозначно сумму $union.big_x F_x^((1))$ на $union.big_x F_x^((2))$. Теорема
  доказана.
]

#ix("Сумма", sub: "последовательности кардинальных чисел")
#definition(numbered: false, choice: true)[
  _Суммой_ $frak(f)_x$ (для $x in T$) кардинальных чисел называется кардинальное
  число $overline(overline(union.big_x F_x))$, где $F$ — произвольная функция,
  удовлетворяющая условиям @eq-cardinal-sum-representatives и
  @eq-cardinal-sum-disjoint.
] <def-generalized-cardinal-sum>
#fresh-par[
  Это число будем обозначать символом $sum_(x in T) frak(f)_x$ или
  $sum_x frak(f)_x$, т.~е.
]
#math.equation(
  block: true,
  numbering: "(1)",
  $sum_(x in T) frak(f)_x=overline(overline(union.big_(x in T) F_x)).$,
) <eq-generalized-cardinal-sum>
Определение это корректно, так как число $overline(overline(union.big_x F_x))$
не зависит от выбора функции $F$, удовлетворяющей
@eq-cardinal-sum-representatives и @eq-cardinal-sum-disjoint, и так как такая
функция при условии @eq-cardinal-family-representatives всегда существует.
Независимость мощности от выбора представителей в общем случае требует аксиомы
выбора, так что использование понятия суммы произвольного множества кардинальных
чисел предполагает прежде всего принятие аксиомы выбора#footnote[
  На тот факт, что при определении суммы бесконечной последовательности
  кардинальных чисел необходима аксиома выбора, обратил внимание #ix(
    "Серпинский",
    kind: "names",
  )Серпинский @bib:Sierpinski1918.]. Если $T={1,2}$, то
$sum_(t in T) frak(f)_t=frak(f)_1+frak(f)_2$. Если $T=N$, то сумма также
обозначается
$
  frak(f)_0+frak(f)_1+frak(f)_2+frak(f)_3+dots quad "или" quad sum_(n=0)^infinity frak(f)_n
$
и называется суммой ряда кардинальных чисел.

#ix("Закон", sub: ("ассоциативности", "обобщенный"))
#ix("Закон", sub: ("коммутативности", "обобщенный"))
#theorem(choice: true, title: [обобщенный закон коммутативности])[
  Если $phi$ — произвольная перестановка множества $T$, то
  $ sum_x frak(f)_x=sum_x frak(f)_(phi(x)). $
] <thm-cardinal-sum-commutativity>
Для доказательства достаточно заметить, что в силу
теоремы~@th-indexed-commutativity гл.~@chapter-infinite-operations
§~@sec-infinite-unions-intersections и равенства @eq-generalized-cardinal-sum
$
  sum_x frak(f)_x=overline(overline(union.big_x F_x))
  =overline(overline(union.big_x F_(phi(x))))=sum_x frak(f)_(phi(x)),
$
где $F$ — произвольная функция, удовлетворяющая условиям
@eq-cardinal-sum-representatives и @eq-cardinal-sum-disjoint.

#theorem(choice: true, title: [обобщенный закон ассоциативности])[
  Если $T=union.big_(y in I) T_y$ и множества $T_y$ попарно не пересекаются, то
  $ sum_(x in T) frak(f)_x=sum_(y in I) (sum_(x in T_y) frak(f)_x). $
] <thm-cardinal-sum-associativity>
#proof[
  Обозначим
  $ frak(g)_y=sum_(x in T_y) frak(f)_x, quad y in I, $
  т.~е. $frak(g)_y=overline(overline(union.big_(x in T_y) F_x))$. Тогда по
  теореме~@th-indexed-associativity гл.~@chapter-infinite-operations
  §~@sec-infinite-unions-intersections
  $
    sum_(y in I) frak(g)_y
    =overline(overline(union.big_(y in I) (union.big_(x in T_y) F_x)))
    =overline(overline(union.big_(x in T) F_x)),
  $
  откуда $sum_(y in I) frak(g)_y=sum_(x in T) frak(f)_x$, и теорема доказана.
]

#ix("Закон", sub: (
  "дистрибутивности",
  "обобщенный",
  "умножения относительно сложения",
))
#theorem(choice: true, title: [обобщенный закон дистрибутивности умножения
  относительно сложения])[
  Для произвольного кардинального числа $frak(m)$
  $ (sum_x frak(f)_x) dot frak(m)=sum_x (frak(f)_x dot frak(m)). $
] <thm-cardinal-sum-distributivity>
#proof[
  Пусть $overline(overline(M))=frak(m)$. Тогда
  $
    (sum_x frak(f)_x) frak(m)=overline(overline((union.big_x F_x) times M))
    quad "и" quad sum_x (frak(f)_x dot frak(m))
    =overline(overline(union.big_x (F_x times M))).
  $
  В то же время (см. упр.~2 гл.~@chapter-infinite-operations
  §~@sec-infinite-unions-intersections)
  $ (union.big_x F_x) times M=union.big_x (F_x times M). $
]

#theorem(choice: true)[
  Если $frak(g)_x<=frak(f)_x$ для $x in T$, то
  $ sum_x frak(g)_x<=sum_x frak(f)_x. $
] <thm-cardinal-sum-monotone>
#proof[
  Пусть $K_x$ — семейство тех $X subset F_x$, которые имеют мощность
  $frak(g)_x$. Тогда $K_x!=0$ для каждого $x in T$. Значит, существует (см.
  теорему~@th-arbitrary-cartesian-product-nonempty
  гл.~@chapter-infinite-operations §~@sec-general-cartesian-products) функция
  $G$, принадлежащая $product_(x in T) K_x$, т.~е. $G_x in K_x$. Следовательно,
  $ G_x subset F_x quad "и" quad overline(overline(G_x))=frak(g)_x, $
  откуда
  $
    union.big_x G_x subset union.big_x F_x quad "и" quad
    overline(overline(union.big_x G_x))=sum_x frak(g)_x,
  $
  а это доказывает, что $sum_x frak(g)_x<=sum_x frak(f)_x$.
]

#theorem(choice: true)[
  Если $S subset T$, то
  $ sum_(x in S) frak(f)_x<=sum_(x in T) frak(f)_x. $
] <thm-cardinal-sum-index-monotone>
#proof[
  Пусть
  $ frak(g)_x=cases(frak(f)_x &"для" x in S, 0 &"для" x in T-S.). $
  Из теоремы~@thm-cardinal-sum-monotone следует, что
  $sum_(x in T) frak(g)_x<=sum_(x in T) frak(f)_x$, с другой стороны,
  $sum_(x in T) frak(g)_x=sum_(x in S) frak(f)_x$.
]

#theorem(choice: true)[
  Если $frak(f)_x=frak(m)$ для всех $x in T$ и $frak(n)=overline(overline(T))$,
  то
  $ sum_(x in T) frak(f)_x=frak(m) dot frak(n). $
] <thm-cardinal-constant-sum>
#proof[
  При $frak(m)=0$ обе стороны равенства равны нулю. Пусть теперь $frak(m)>0$ и
  $overline(overline(M))=frak(m)$. Тогда для каждого $x$ существует функция $f$,
  взаимно однозначно отображающая множество $F_x$ на $M$. Пусть $Phi_x$ —
  множество всех таких функций. По аксиоме выбора существует множество $Psi$,
  содержащее точно по одному элементу из каждого множества $Phi_x$. Пусть $f_x$
  — этот единственный элемент произведения $Psi inter Phi_x$. Обозначим для
  $t in union.big_x F_x$
  $ phi(t)=chevron.l f_(x)(t),x chevron.r, $
  где $x$ — (единственный) элемент множества $T$, для которого $t in F_x$.
  Функция $phi$ отображает сумму $union.big_x F_x$ на $M times T$. Эта функция
  взаимно однозначна. В самом деле, если
  $
    phi(t_1)=chevron.l f_(x_1) lr((t_1)),x_1 chevron.r quad "и" quad
    phi(t_2)=chevron.l f_(x_2) lr((t_2)),x_2 chevron.r,
  $
  то $x_1!=x_2$ влечет $phi(t_1)!=phi(t_2)$, поскольку вторые элементы
  упорядоченных пар различны. Если же $x_1=x_2=x$, то из взаимной однозначности
  функции $f_x$ следует, что $t_1!=t_2$ влечет $phi(t_1)!=phi(t_2)$. Таким
  образом, $union.big_x F_x tilde M times T$, и теорема доказана.
]

#theorem(choice: true)[
  Если $frak(f)_x<=frak(m)$ для $x in T$ и $frak(n)=overline(overline(T))$, то
  $ sum_x frak(f)_x<=frak(m) dot frak(n). $
] <thm-cardinal-sum-bound>
#proof[
  Полагая $frak(m)_x=frak(m)$ для $x in T$, из
  теоремы~@thm-cardinal-sum-monotone получаем
  $sum_x frak(f)_x<=sum_x frak(m)_x$, а из теоремы~@thm-cardinal-constant-sum —
  $sum_x frak(m)_x=frak(m) dot frak(n)$.
]

#example[
  Вычислим сумму $sum k_n$, где $k_n$ — положительное натуральное число, а $n$
  пробегает множество натуральных чисел $N$. Для этого заметим, что в силу
  теоремы~@thm-cardinal-constant-sum #math.equation(
    block: true,
    numbering: "(1)",
    $
      1+1+1+dots=1 dot frak(a)=frak(a), quad
      frak(a)+frak(a)+frak(a)+dots=frak(a) dot frak(a)=frak(a),
    $,
  ) <eq-countable-constant-series>
  а так как по теореме~@thm-cardinal-sum-monotone
  $ 1+1+1+dots<=sum_(n=1)^infinity k_n<=frak(a)+frak(a)+frak(a)+dots, $
  то по теореме Кантора—Бернштейна
  $ sum_(n=1)^infinity k_n=frak(a). $
  В частности,
  $ 2+2+2+dots=frak(a), \ 1+2+3+dots=frak(a), \ 1!+2!+3!+dots=frak(a). $
] <example-countable-sum-naturals>

#example[
  Из равенств @eq-countable-constant-series следует, что сумма счетного числа
  счетных множеств счетна (ср. теорему~@thm-countable-union-choice
  §~@sec-countable-sets).
] <example-countable-sum-countables>

#example[
  В силу теоремы~@thm-cardinal-constant-sum
  $ frak(c)+frak(c)+frak(c)+dots=frak(c) dot frak(a)=frak(c). $
  Аналогично сумма $sum_(x in T) frak(f)_x$, где множество $T$ имеет мощность
  $frak(c)$ и все слагаемые равны $frak(c)$, равна $frak(c) dot frak(c)$, т.~е.
  $frak(c)$.
] <example-countable-sum-continua>
