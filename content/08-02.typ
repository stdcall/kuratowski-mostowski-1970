#import "statements.typ": fresh-par
#import "statements.typ": exercise-numbers
#import "statements.typ": corollary, definition, proof, theorem
#import "indexing.typ": ix

== Кардинальное число $aleph(frak(m))$. Функция Хартогса <sec-hartogs-function>

Обобщим конструкцию, изложенную в §~@sec-countable-ordinals для кардинального
числа $frak(a)$, на случай произвольного кардинального числа $frak(m)$.

#ix("Хартогс", kind: "names")
#theorem[
  Для каждого кардинального числа $frak(m)$ существует множество #math.equation(
    block: true,
    numbering: "(1)",
    $Z(frak(m))={xi: overline(xi)<=frak(m)}.$,
  ) <eq-hartogs-ordinal-set>
] <thm-hartogs-ordinals-form-set>
#proof[
  Пусть $overline(overline(A))=frak(m)$. Каждое отношение $R$, поле которого
  содержится в $A$, представляет собой подмножество произведения $A times A$,
  т.~е. $R in 2^(A times A)$. Поэтому существует множество $bold(R)$ отношений
  $R in 2^(A times A)$, вполне упорядочивающих свои поля. Сопоставим каждому
  отношению $R in bold(R)$ его тип. По аксиоме замены получим такое множество
  $Z(frak(m))$ порядковых чисел, что
  $ xi in Z(frak(m)) arrow overline(xi)<=frak(m). $
  Обратно, если $overline(xi)<=frak(m)$, то существует отношение $R$,
  упорядочивающее некоторое подмножество множества $A$ по типу $xi$, откуда
  $xi in Z(frak(m))$.
]

#theorem[
  Если $xi in Z(frak(m))$, то $W(xi) subset Z(frak(m))$.
] <thm-hartogs-ordinal-set-initial>
Действительно, $eta<xi$ влечет $overline(eta)<=overline(xi)$.

#ix("Функция", sub: "Хартогса")
#ix("функция Хартогса", kind: "symbols", display: [$aleph(frak(m))$ — функция
  Хартогса])
#definition(numbered: false)[
  $aleph(frak(m))=overline(overline(Z(frak(m))))$.
] <def-hartogs-cardinal>
#fresh-par[
  По этому определению каждому кардинальному числу $frak(m)$ ставится в
  соответствие кардинальное число $overline(overline(Z(frak(m))))$, которое при
  бесконечном $frak(m)$ является алефом. Это соответствие называется _функцией
  Хартогса_#footnote[
    См. #ix("Хартогс", kind: "names")Хартогс @bib:Hartogs1915.
    Теоремы~@thm-hartogs-not-embeddable и @thm-hartogs-well-orderable-larger
    принадлежат Хартогсу.
  ].
]

#theorem[
  $not (aleph(frak(m))<=frak(m))$.
] <thm-hartogs-not-embeddable>
#proof[
  Множество $Z(frak(m))$, будучи множеством порядковых чисел, вполне упорядочено
  отношением $<=$. Пусть $xi=overline(Z(frak(m)))$. Предположим, что
  $aleph(frak(m))<=frak(m)$, т.~е. $overline(xi)<=frak(m)$. Тогда
  $xi in Z(frak(m))$ и по теореме~@thm-hartogs-ordinal-set-initial множество
  $W(xi)$ является отрезком множества $Z(frak(m))$. Но это невозможно, потому
  что, согласно теореме~@th-ordinal-predecessors-type §~@sec-ordinal-numbers
  гл.~@chapter-well-orders, $overline(W(xi))=xi=overline(Z(frak(m)))$, а ни одно
  множество не может быть подобно своему отрезку.
]

#corollary[
  $frak(m)<frak(m)+aleph(frak(m))$.
] <cor-hartogs-larger-sum>
Неравенство $<=$ очевидно, а равенство невозможно, поскольку оно влечет
$frak(m)>=aleph(frak(m))$.

#theorem[
  Если существует порядковое число $xi$ мощности $frak(m)$, то
  $aleph(frak(m))>frak(m)$.
] <thm-hartogs-well-orderable-larger>
#proof[
  Пусть $xi in Z(frak(m))$. Тогда по теореме~@thm-hartogs-ordinal-set-initial
  $W(xi) subset Z(frak(m))$ и, значит, $aleph(frak(m))>=overline(xi)=frak(m)$,
  откуда по теореме~@thm-hartogs-not-embeddable $aleph(frak(m))>frak(m)$.
]

#theorem[
  Для каждого множества $X$ порядковых чисел существует такое порядковое число
  $alpha$, что $overline(xi)<overline(alpha)$ для каждого $xi in X$.
] <thm-ordinal-set-larger-cardinality>
#proof[
  Пусть $S=union.big_(xi in X) W(xi)$, $frak(m)=overline(overline(S))$ и
  $alpha=overline(Z(frak(m)))$. Так как $xi=overline(W(xi))$ и $W(xi) subset S$
  для каждого $xi in X$, то по теореме~@thm-hartogs-well-orderable-larger
  $
    overline(xi)=overline(overline(W(xi)))<=overline(overline(S))=frak(m)
    <aleph(frak(m))=overline(overline(Z(frak(m))))=overline(alpha).
  $
]

#theorem[
  $aleph(frak(m))<2^(aleph(frak(m)))<=2^(2^(frak(m)^2))$.
] <thm-hartogs-power-bound>
#proof[
  Пусть $overline(overline(A))=frak(m)$ и $bold(X)$ — семейство отношений
  $R subset A times A$, вполне упорядочивающих свои поля. Очевидно, что
  $bold(X) subset 2^(A times A)$. Множество $bold(X)$ разлагается в сумму
  #math.equation(
    block: true,
    numbering: "(1)",
    $bold(X)=union.big_(alpha in Z(frak(m))) bold(X)_alpha,$,
  ) <eq-hartogs-order-type-partition>
  где $bold(X)_alpha$ — подсемейство в $bold(X)$, состоящее из отношений типа
  $alpha$. Каждому множеству $Y subset Z(frak(m))$ взаимно однозначно
  соответствует сумма
  $union.big_(alpha in Y) bold(X)_alpha=F(Y) subset bold(X)$, поэтому семейство
  этих подмножеств $Y$ имеет мощность
  $<=2^(overline(overline(bold(X))))<=2^(2^(frak(m)^2))$. Отсюда
  $2^(aleph(frak(m)))<=2^(2^(frak(m)^2))$, что и требовалось доказать.
]

*Упражнения*

#enum(numbering: exercise-numbers.with(("1": <hint-hartogs-power-bound>)))[
  #metadata("exercise") <ex-hartogs-power-bound>

  Пользуясь аксиомой выбора, доказать, что #math.equation(
    block: true,
    numbering: "(1)",
    $aleph(frak(m))<=2^(frak(m)^2).$,
  ) <eq-hartogs-choice-bound>
  #metadata(none) <hint-hartogs-power-bound>
  @ex-hartogs-power-bound[_Указание:_] Из аксиомы выбора следует, что существует
  множество $T$, содержащее по одному элементу из каждого множества
  $bold(X)_alpha$ (см. формулу @eq-hartogs-order-type-partition). Из равенства
  $frak(m)^2=frak(m)$ для бесконечного $frak(m)$, которое мы докажем в
  §~@sec-cardinal-laws-choice (формула @eq-cardinal-square-choice), получите
  более сильное неравенство, чем @eq-hartogs-choice-bound, а именно
  $ aleph(frak(m))<=2^frak(m). $
  Конечный случай проверьте непосредственно.
][
  #metadata("exercise") <ex-lindenbaum-hartogs>
  #ix("Линденбаум", kind: "names")
  (Линденбаум) Заменить в определениях множества $Z(frak(m))$ и кардинального
  числа $aleph(frak(m))$ отношение $<=$ на $<=^*$
  (стр.~@pg-surjective-cardinal-comparison) и доказать для так определенных
  чисел $aleph^* lr((frak(m)))$ теоремы, аналогичные
  теоремам~@thm-hartogs-not-embeddable–@thm-hartogs-well-orderable-larger.
]
