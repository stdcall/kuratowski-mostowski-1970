#import "statements.typ": fresh-par
#import "statements.typ": exercise-numbers, folio, proof, theorem
#import "indexing.typ": ix
#import "02-defs.typ": all, some

В этой главе мы изучим свойства так называемых недостижимых кардинальных чисел,
расположенных, как мы увидим, очень далеко в иерархии кардинальных чисел. Хотя
свойства этих чисел можно исследовать на основе системы аксиом
$Sigma^circle.small["TR"]$, существование их нельзя установить без введения
новых аксиом.

Кроме того, мы обсудим гипотезу континуума и некоторые ее следствия. Эта
гипотеза сформулирована #ix("Кантор", kind: "names")Кантором и относится к
вопросу о взаимосвязи между степенной иерархией и иерархией алефов. Установлено,
что она не зависит от аксиом системы $Sigma^circle.small["TR"]$ и аксиомы VIII.
Некоторые математики рассматривают ее в качестве новой аксиомы теории множеств.

Мы излагаем эти два вопроса в одной главе потому, что они неразрешимы в принятой
нами аксиоматике.

== Недостижимые числа <sec-inaccessible-numbers>

Разобьем начальные числа, т.~е. порядковые числа вида $omega_alpha$, на #ix(
  "Порядковое число",
  sub: ("начальное", "нерегулярное"),
)регулярные и нерегулярные#footnote[Нерегулярные числа иногда называют
  _особыми_. —
  _Прим. перев._] числа. Число $omega_alpha$ называется _нерегулярным_, если оно
конфинально меньшему числу, т.~е. если существует последовательность $phi$ типа
$beta$, где $beta$ — предельное порядковое число, $beta < omega_alpha$ и
$lim_(xi < beta) phi_xi = omega_alpha$; в противном случае порядковое число
$omega_alpha$ называется #ix("Порядковое число", sub: (
  "начальное",
  "регулярное",
))_регулярным_.

#theorem(choice: true)[
  Порядковое число $omega_(alpha+1)$ для каждого $alpha$ регулярно.
] <th-successor-initial-ordinal-regular>

#proof[
  Если $omega_(alpha+1) = lim_(xi < beta) phi_xi$, где $beta$ — предельное число
  $< omega_(alpha+1)$, то, обозначив $gamma = italic("cf")(beta)$, получим
  $gamma < alpha + 1$ и $italic("cf")(omega_(alpha+1)) <= gamma <= alpha$
  вопреки теореме @thm-successor-aleph-regular §~@sec-aleph-arithmetic
  гл.~@chapter-cardinal-arithmetic.
]

#ix("Порядковое число", sub: "слабо недостижимое")Начальное число $omega_alpha$
называется _слабо недостижимым_, если оно регулярно, а его индекс $alpha$ —
предельное число. Например, $omega$ слабо недостижимо, а $omega_omega$,
$omega_(Omega)$, $omega_(omega_omega)$ и т.~д. нерегулярны и потому не будут
слабо недостижимыми.

#theorem[
  Если $alpha > 0$, то $omega_alpha$ слабо недостижимо тогда и только тогда,
  когда $alpha = omega_alpha = italic("cf")(alpha)$.
] <th-weakly-inaccessible-ordinal-characterization>

#proof[
  Пусть $alpha > 0$ и $omega_alpha$ слабо недостижимо. Тогда $alpha$ —
  предельное порядковое число, не равное нулю. Если бы было
  $alpha < omega_alpha$, то из равенства
  $omega_alpha = lim_(xi < alpha) omega_xi$ следовало бы, что $omega_alpha$
  нерегулярно. Значит, $alpha = omega_alpha$, так как $beta <= omega_beta$ для
  всех $beta$. Пусть $gamma = italic("cf")(alpha)$. Тогда существует такая
  возрастающая последовательность $phi$ типа $omega_gamma$, что
  $alpha = lim_(xi < omega_gamma) phi(xi)$, откуда
  $omega_alpha = lim_(xi < omega_gamma) omega_(phi(xi))$. Действительно, если бы
  было $gamma < alpha$, то $omega_alpha$ было бы нерегулярным.

  Обратно, пусть $alpha = omega_alpha = italic("cf")(alpha) > 0$. Тогда $alpha$
  — предельное порядковое число. Чтобы доказать, что $omega_alpha$ слабо
  недостижимо, достаточно показать, что оно регулярно. Пусть $beta$ — предельное
  порядковое число $<= omega_alpha$ и $omega_alpha = lim_(xi < beta) phi(xi)$.
  Если $gamma = italic("cf")(beta)$, то $beta$ будет пределом возрастающей
  последовательности $psi$ типа $omega_gamma$. Поэтому
  $omega_alpha = lim_(xi < omega_gamma) phi(psi(xi))$, откуда
  $italic("cf")(alpha) <= gamma$. С другой стороны, $gamma <= omega_gamma$ и
  $omega_gamma <= beta$, поскольку $psi(xi) >= xi$ для $xi < omega_gamma$. Таким
  образом, $italic("cf")(alpha) <= gamma <= omega_gamma <= beta <= omega_alpha$,
  откуда по условию теоремы $alpha = beta$. Значит, $omega_alpha$ не конфинально
  никакому порядковому числу $< omega_alpha$, и теорема доказана.
]

*Замечание.* Равенство $alpha = omega_alpha$ не характеризует недостижимые
числа. Действительно, если $beta$ — последовательность типа $omega$,
определенная по индукции с помощью формул $beta_0 = 0$,
$beta_(n+1) = omega_(beta_n)$, то порядковое число $alpha = lim_n beta_n$
удовлетворяет уравнению $alpha = omega_alpha$ (см.
стр.~#folio[@th-normal-sequence-fixed-point]), но $omega_alpha$ нерегулярно, ибо
$italic("cf")(alpha) = 0$ (см. упражнение~@ex-weak-inaccessible-cardinal-index).

Введем теперь понятия слабо и сильно недостижимых кардинальных чисел. #ix(
  "Кардинальное число",
  sub: "слабо недостижимое",
)Кардинальное число $frak(m)$ называется _слабо недостижимым_#footnote[Это
  понятие впервые ввел #ix("Хаусдорф", kind: "names")Хаусдорф
  @bib:Hausdorff1908.], если оно является алефом, $frak(m) = aleph_alpha$, а
$omega_alpha$ — слабо недостижимое порядковое число.

Охарактеризуем слабо недостижимые кардинальные числа в терминах теории
мощностей.

#theorem(choice: true)[
  Кардинальное число $frak(m)$ слабо недостижимо тогда и только тогда, когда оно
  бесконечно и удовлетворяет следующим условиям:

  #enum(
    numbering: "(I)",
    [
      если $frak(n) < frak(m)$, то найдется такое кардинальное число $frak(p)$,
      что $frak(n) < frak(p) < frak(m)$,
    ],
    [
      если $I$ — множество мощности $< frak(m)$, а $frak(f)$ — функция,
      определенная на $I$ и принимающая в качестве значений кардинальные числа
      $< frak(m)$, то $sum_(x in I) frak(f)_x < frak(m)$.
    ],
  )


] <th-weakly-inaccessible-cardinal-characterization>

#proof[
  Пусть $frak(m)$ — слабо недостижимое кардинальное число,
  $frak(m) = aleph_alpha$. Тогда $alpha$ будет предельным порядковым числом,
  откуда следует (I). При $frak(m) = aleph_0$ условие (II) означает, что сумма
  конечного числа конечных кардинальных чисел конечна. Пусть теперь
  $frak(m) > aleph_0$, а множество $I$ и функция $frak(f)$ удовлетворяют условию
  (II). Для конечного $I$ утверждение очевидно. Если $I$ бесконечно, заменив при
  необходимости $frak(f)_x$ сверху на $max(frak(f)_x, aleph_0)$, можно считать,
  что $I = W(omega_lambda)$, где $lambda < alpha$, и
  $frak(f)(x) = aleph_(phi(x))$, где $phi(x) < alpha$ для $x < omega_lambda$.

  Если среди порядковых чисел $phi(x)$ существует наибольшее, скажем $mu$, то
  $
    sum_(x < omega_lambda) aleph_(phi(x)) <= aleph_lambda aleph_mu
    = aleph_(max(lambda, mu)) < aleph_alpha.
  $
  В противном случае положим $mu = lim_(x < omega_lambda) phi(x)$. В силу
  недостижимости тогда $mu < alpha$, откуда
  $
    sum_(x < omega_lambda) aleph_(phi(x)) <= aleph_lambda dot aleph_mu < aleph_alpha.
  $
  В обоих случаях $sum_(x in I) frak(f)_x < frak(m)$.

  Обратно, пусть $frak(m)$ — бесконечное кардинальное число, удовлетворяющее
  условиям (I) и (II). Пусть $frak(m) = aleph_alpha$. Из условия (I) следует,
  что $alpha$ — предельное число. Если бы $omega_alpha$ было нерегулярным, то
  нашлись бы такое предельное порядковое число $beta < omega_alpha$ и такая
  возрастающая последовательность $phi$ типа $beta$, что
  $omega_alpha = lim_(xi < beta) phi(xi)$. Полагая $I = W(beta)$ и
  $ frak(f)_xi = overline(overline(W(phi(xi)))) quad "для" xi in I, $
  получили бы тогда
  $
    aleph_alpha = overline(overline(union.big_(xi < beta) W(phi(xi))))
    <= sum_(xi in I) frak(f)_xi,
  $
  что противоречит условию (II), так как каждая начальная часть $W(phi(xi))$
  имеет мощность $< aleph_alpha$. Теорема доказана.
]

#ix("Кардинальное число", sub: "сильно недостижимое")Кардинальное число
$frak(m)$ называется _сильно недостижимым_#footnote[Это понятие ввел #ix(
    "Тарский",
    kind: "names",
  )Тарский (см. его статью @bib:Tarski1938[стр. 87, примечание 1]). Первой
  публикацией, в которой оно используется, была работа #ix(
    "Серпинский",
    kind: "names",
  )Серпинского и Тарского @bib:Sierpinski1930. Эквивалентное определение сильно
  недостижимых чисел дал #ix("Цермело", kind: "names")Цермело
  @bib:Zermelo1930.], если оно слабо недостижимо и

#enum(numbering: "(I)", start: 3, [
  $frak(n) < frak(m) arrow.r 2^frak(n) < frak(m)$.
])

#fresh-par[
  Очевидно, что условие (I) следует из условия (III).
]

Вопрос о том, существуют ли слабо недостижимые кардинальные числа, не являющиеся
сильно недостижимыми, нельзя решить на основе принятых нами аксиом. Из
обобщенной гипотезы континуума, которую мы будем обсуждать в
§~@sec-continuum-hypothesis, следует, что каждое слабо недостижимое кардинальное
число сильно недостижимо.

#theorem(choice: true)[
  Кардинальное число $frak(m) = aleph_alpha$ сильно недостижимо тогда и только
  тогда, когда оно слабо недостижимо и $pi(alpha) = alpha$ (определение операции
  $pi$ см. на стр.~@pg-powers-aleph-index).
] <th-strong-inaccessible-power-index>

#proof[
  Если $frak(m)$ слабо недостижимо и $pi(alpha) = alpha$, то $frak(n) < frak(m)$
  влечет $frak(n) < aleph_0$ или $frak(n) = aleph_beta$ для некоторого
  $beta < alpha$. В первом случае $2^frak(n) < frak(m)$, во втором
  $2^frak(n) <= 2^(a_beta) = a_(beta+1) = aleph_(pi(beta+1))$. Так как $pi$
  строго возрастает, то $2^frak(n) < aleph_(pi(alpha)) = aleph_alpha = frak(m)$.
  Следовательно, число $frak(m)$ удовлетворяет условию (III), т.~е. сильно
  недостижимо.

  Обратно, если $frak(m)$ сильно недостижимо и $alpha = 0$, то очевидно, что
  $pi(alpha) = alpha$. Если $alpha != 0$, то $alpha$ — предельное порядковое
  число, т.~е. $alpha = lim_(beta < alpha) beta$. Так как операция $pi$
  монотонна и непрерывна, то $pi(alpha) = lim_(beta < alpha) pi(beta)$. В силу
  условия (III) тогда $beta < alpha arrow.r aleph_(pi(beta)) < aleph_alpha$ и,
  значит, $pi(beta) < alpha$ для $beta < alpha$, откуда
  $lim_(beta < alpha) pi(beta) = alpha$. Следовательно, $pi(alpha) = alpha$, что
  и требовалось доказать.
]

#theorem(choice: true)[
  Для того чтобы кардинальное число $frak(m) = aleph_alpha$ было сильно
  недостижимым, необходимо и достаточно, чтобы выполнялись условия (III) и

  #enum(numbering: "(I)", start: 4, [
    $sum_(frak(x) < frak(m)) frak(m)^frak(x) = frak(m)$.
    #footnote[Теоремы~@th-strong-inaccessible-exponent-sum и
      @th-strong-inaccessible-universe принадлежат #ix(
        "Тарский",
        kind: "names",
      )Тарскому @bib:Tarski1938.]
  ])


] <th-strong-inaccessible-exponent-sum>

#proof[
  Пусть $frak(m) = aleph_alpha$ сильно недостижимо. Достаточно показать, что оно
  удовлетворяет условию (IV). Более того, очевидно, можно предположить, что
  $frak(m) > aleph_0$ и, значит (по теореме
  @th-weakly-inaccessible-ordinal-characterization), что
  $alpha = omega_alpha = italic("cf")(alpha)$. Пусть $frak(x) < frak(m)$. Тогда
  либо $frak(x)$ конечно, либо $frak(x) = aleph_xi$, где $xi < alpha$. В первом
  случае $frak(m)^frak(x) = frak(m)$ при $frak(x) != 0$, а $frak(m)^0 = 1$. Во
  втором случае равенство $alpha = italic("cf")(alpha)$ влечет
  $xi < italic("cf")(alpha)$ в силу следствия @cor-power-hierarchy-powers
  §~@sec-power-cardinal-hierarchy и теоремы @th-strong-inaccessible-power-index
  и
  $
    frak(m)^frak(x) = aleph_alpha^(aleph_xi) = a_alpha^(aleph_xi)
    = a_alpha = aleph_alpha = frak(m).
  $
  Поэтому $frak(m)^frak(x) = frak(m)$ для всех $0 < frak(x) < frak(m)$, откуда
  $sum_(frak(x) < frak(m)) frak(m)^frak(x) = frak(m) dot frak(m) = frak(m)$.

  Обратно, пусть выполняются условия (III) и (IV). Покажем, что тогда
  выполняются условия (I)–(III). Так как условие (III) влечет условие (I), то
  остается показать, что выполняется условие (II).

  Для конечного $I$ условие (II) очевидно. Пусть $frak(f)$ — трансфинитная
  последовательность кардинальных чисел, меньших $frak(m)$, и пусть тип этой
  последовательности равен $omega_beta$, где $beta < alpha$. Согласно теореме
  Ю.~Кёнига (стр.~#folio[@thm-konig-cardinal-inequality]),
  $
    sum_(gamma < omega_beta) frak(f)_gamma < frak(m)^(aleph_beta)
    <= sum_(frak(x) < frak(m)) frak(m)^frak(x) = frak(m),
  $
  что и требовалось доказать.
]

#theorem(choice: true)[
  Пусть $frak(m)$ и $frak(n)$ — кардинальные числа и $frak(m) >= aleph_0$. Число
  $frak(m)$ сильно недостижимо и больше $frak(n)$ тогда и только тогда, когда
  существует такое семейство $bold(R)$ мощности $frak(m)$, что #math.equation(
    block: true,
    numbering: "(1)",
    block(width: 90%)[
      _среди его множеств найдется множество $A$ мощности $>= frak(n)$,_
    ],
  ) <eq-inaccessible-universe-large-element>
  #math.equation(
    block: true,
    numbering: "(1)",
    $
      x in Y in bold(R) arrow.r (x "— множество") and (x in bold(R)),
    $,
  ) <eq-inaccessible-universe-transitive>
  #math.equation(
    block: true,
    numbering: "(1)",
    $
      X in bold(R) arrow.r 2^X in bold(R),
    $,
  ) <eq-inaccessible-universe-powerset>
  #math.equation(
    block: true,
    numbering: "(1)",
    $
      (X subset bold(R)) and all_(f in bold(R)^X)
      [(f^1 lr((X)) != bold(R))] arrow.r (X in bold(R)).
    $,
  ) <eq-inaccessible-universe-small-subsets>
] <th-strong-inaccessible-universe>

#proof[
  Пусть $frak(m) = aleph_alpha$ сильно недостижимо и $frak(m) > frak(n)$. Если
  $alpha = 0$, то требуемым семейством, очевидно, будет $R_omega$ (см.
  §~@sec-power-cardinal-hierarchy). Покажем, что при $alpha != 0$ требуемым
  семейством будет $R_alpha$.

  Семейство $R_alpha$ имеет мощность $frak(m)$, так как $omega + alpha = alpha$
  и потому $a_alpha = overline(overline(R_(omega+alpha)))
  = overline(overline(R_alpha))$, а в силу теоремы
  @th-strong-inaccessible-power-index $a_alpha = aleph_alpha$.

  Условие @eq-inaccessible-universe-large-element выполняется, если
  $frak(n) < aleph_0$. Если $frak(n) = aleph_beta$, где $beta < alpha$, то
  $R_(omega+beta)$ содержит подмножество мощности $aleph_beta$, поскольку
  $overline(overline(R_(omega+beta))) = a_beta$. Но так как
  $omega + beta < omega + alpha = alpha$, то
  $R_(omega+beta) in R_(omega+beta+1) subset R_alpha$ и, значит, некоторый
  элемент семейства $R_alpha$ имеет мощность $>= frak(n)$. Таким образом,
  условие @eq-inaccessible-universe-large-element выполняется.

  Если $X in Y in R_alpha$, то $X in R_alpha$, что доказывает условие
  @eq-inaccessible-universe-transitive. Условие
  @eq-inaccessible-universe-powerset следует из
  теоремы~@thm-cumulative-hierarchy-transitive §~@sec-power-cardinal-hierarchy,
  так как
  $
    X in R_alpha arrow.r some_(beta < alpha) (X in R_beta) and
    [X in R_beta arrow.r 2^X subset R_beta arrow.r 2^X in R_(beta+1) subset R_alpha].
  $

  Наконец, для доказательства выполнимости условия
  @eq-inaccessible-universe-small-subsets предположим, что $X subset R_alpha$ и
  не существует функции, отображающей $X$ на $R_alpha$. Для каждого $Y in X$
  найдется такое наименьшее порядковое число $eta(Y)$, что $Y in R_(eta(Y))$.
  Если бы множество всех этих чисел было конфинально $alpha$, то существовала бы
  сходящаяся к $alpha$ возрастающая последовательность типа
  $omega_(italic("cf")(alpha))$, членами которой были бы порядковые числа вида
  $eta(Y)$. Так как $italic("cf")(alpha) = alpha = omega_alpha$, то множество
  членов этой последовательности должно иметь мощность $frak(m) = aleph_alpha$,
  откуда $overline(overline(X)) >= frak(m) = aleph_alpha = a_alpha
  = overline(overline(R_(omega+alpha))) = overline(overline(R_alpha))$. Тогда
  вопреки нашему предположению существовала бы функция, отображающая $X$ на
  $R_alpha$. Таким образом, мы показали, что найдется такое порядковое число
  $gamma < alpha$, что $eta(Y) < gamma$ для каждого $Y in X$, т.~е.
  $X subset R_gamma$, $X in R_(gamma+1)$ и $X in R_alpha$.

  Обратно, пусть семейство $bold(R)$ удовлетворяет условиям
  @eq-inaccessible-universe-large-element–@eq-inaccessible-universe-small-subsets
  и $frak(m) = overline(overline(bold(R)))$. Из
  @eq-inaccessible-universe-large-element, @eq-inaccessible-universe-transitive
  и @eq-inaccessible-universe-powerset вытекает, что $frak(m) > frak(n)$, а из
  @eq-inaccessible-universe-powerset — что $frak(m)$ удовлетворяет условию
  (III), а значит, и условию (I). Осталось показать, что $frak(m)$ удовлетворяет
  условию (II).

  Для этого заметим, что из @eq-inaccessible-universe-small-subsets вытекает,
  что каждое подмножество семейства $bold(R)$ мощности, меньшей $frak(m)$,
  принадлежит $bold(R)$. В силу условий @eq-inaccessible-universe-transitive и
  @eq-inaccessible-universe-powerset каждый элемент семейства $bold(R)$ будет
  множеством мощности $< overline(overline(bold(R))) = frak(m)$, содержащимся в
  $bold(R)$. Следовательно, $bold(R)$ совпадает с семейством всех своих
  подмножеств мощности $< frak(m)$. Согласно следствию
  @cor-smaller-cardinality-subsets §~@sec-aleph-powers, тогда
  $frak(m) = sum_(frak(x) < frak(m)) frak(m)^frak(x)$, и по теореме
  @th-strong-inaccessible-exponent-sum $frak(m)$ строго недостижимо.
]

=== Упражнения

#set enum(numbering: exercise-numbers.with((
  "3": <hint-weak-inaccessible-cardinal-index>,
)))

+ (#ix("Серпинский", kind: "names")Серпинский — Тарский) Пусть $S_alpha lr((X))$
  ($P_alpha lr((X))$) — семейство сумм (произведений) менее $aleph_alpha$
  множеств из $X$. Доказать, что если $aleph_alpha$ сильно недостижимо, то
  $ S_alpha lr((P_alpha lr((X)))) = P_alpha lr((S_alpha lr((X)))). $
+ (#ix("Тарский", kind: "names")Тарский) Показать, что бесконечное кардинальное
  число $frak(m)$ строго недостижимо тогда и только тогда, когда
  $product_(x in I) frak(f)_x < frak(m)$ для каждой функции $frak(f)$, область
  определения $I$ которой имеет мощность $< frak(m)$ и которая принимает в
  качестве значений кардинальные числа $< frak(m)$.
+ #metadata("exercise") <ex-weak-inaccessible-cardinal-index>
  Показать, что кардинальное число $frak(m) = aleph_alpha$ слабо недостижимо и
  больше $aleph_0$ тогда и только тогда, когда $alpha$ — предельное порядковое
  число и $italic("cf")(alpha) = alpha$.

  #metadata(none) <hint-weak-inaccessible-cardinal-index>
  @ex-weak-inaccessible-cardinal-index[_Указание._] Если $beta$ — такая
  возрастающая последовательность типа $omega_(italic("cf")(alpha))$, что
  $alpha = lim_(xi < omega_(italic("cf")(alpha))) beta_xi$, то
  $alpha > beta_xi >= xi$ для $xi < omega_(italic("cf")(alpha))$ и потому
  $alpha >= omega_(italic("cf")(alpha)) = omega_alpha$.
