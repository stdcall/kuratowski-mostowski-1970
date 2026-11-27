#import "statements.typ": folio
#import "statements.typ": corollary, fresh-par, proof, theorem
#import "indexing.typ": ix
#import "02-defs.typ": all

== Гипотеза континуума <sec-continuum-hypothesis>

#ix("Кантор", kind: "names")Кантор предполагал, что числа $aleph_1$ и $a_1$
совпадают. Но оказалось, что это предположение, названное #ix(
  "Гипотеза континуума",
)_гипотезой континуума_, не зависит от аксиом теории множеств.

Гипотеза континуума представляет собой частный случай #ix(
  "Гипотеза континуума",
  sub: "обобщенная",
)_обобщенной гипотезы континуума_, по которой _иерархия алефов и степенная
иерархия совпадают_: #math.equation(
  block: true,
  numbering: "(1)",
  $
    a_alpha = aleph_alpha quad "для любого порядкового числа" alpha.
  $,
) <eq-generalized-continuum-hypothesis>

Эта гипотеза также не зависит от аксиом теории множеств. Для краткости мы будем
обобщенную гипотезу континуума обозначать через (H).

#theorem(choice: true)[
  В системе аксиом $Sigma^circle.small["TR"]$ и VIII гипотеза (H) эквивалентна
  утверждению #math.equation(
    block: true,
    numbering: n => "(C)",
    [
      #block(width: 90%)[_если $frak(m)$ — произвольное бесконечное кардинальное
      число, то не существует такого кардинального числа $frak(x)$, что
      $frak(m) < frak(x) < 2^frak(m)$._]
      #context {
        let n = counter(math.equation).get().first()
        counter(math.equation).update(n - 1)
      }
    ],
  ) <eq-continuum-no-intermediate-cardinal>
] <th-generalized-continuum-no-intermediate>

#proof[
  Если $frak(m) = aleph_alpha$, то, согласно гипотезе (H),
  $ 2^frak(m) = 2^(aleph_alpha) = 2^(a_alpha) = a_(alpha+1) = aleph_(alpha+1), $
  и между $frak(m)$ и $2^frak(m)$ нет никакого промежуточного кардинального
  числа. Обратно, предположим, что между $frak(m)$ и $2^frak(m)$ нет никакого
  промежуточного кардинального числа, и докажем по индукции, что равенство
  @eq-generalized-continuum-hypothesis верно. Для $alpha = 0$ это очевидно. Если
  @eq-generalized-continuum-hypothesis верно для некоторого $alpha$, то оно
  верно и для $alpha + 1$, поскольку
  $ a_(alpha+1) = 2^(a_alpha) >= aleph_(alpha+1) > aleph_alpha = a_alpha, $
  и если бы было $a_(alpha+1) != aleph_(alpha+1)$, то число $aleph_(alpha+1)$
  лежало бы между $2^(a_alpha)$ и $a_alpha$. Наконец, если
  @eq-generalized-continuum-hypothesis верно для всех $xi < lambda$, где
  $lambda$ — предельное порядковое число, то
  $
    a_lambda = sum_(alpha < lambda) a_alpha = sum_(alpha < lambda) aleph_alpha = aleph_lambda.
  $
]

Обобщенная гипотеза континуума упрощает законы возведения в степень кардинальных
чисел.

#theorem(choice: true)[
  Из (H) следует, что

  #enum(
    numbering: "a)",
    [
      $pi(alpha) = alpha$ для всех $alpha$,
    ],
    [
      если $alpha$ — ненулевое предельное порядковое число и $beta < alpha$, то
      $
        a_alpha^(a_beta) = cases(
          a_alpha & "для" beta < italic("cf")(alpha),
          a_(alpha+1) & "для" italic("cf")(alpha) <= beta <= alpha
        ).
      $
    ],
  )


] <th-gch-cardinal-powers>

#proof[
  Очевидно, что $pi(0) = 0$. Если $pi(alpha) = alpha$, то по определению
  $aleph_(pi(alpha+1)) = a_(alpha+1)$, а согласно (H)
  $aleph_(pi(alpha+1)) = aleph_(alpha+1)$, откуда $pi(alpha + 1) = alpha + 1$.
  Если $lambda$ — предельное порядковое число и (a) верно для всех
  $alpha < lambda$, то
  $
    aleph_(pi(lambda)) = sum_(xi < lambda) aleph_(pi(xi))
    = sum_(xi < lambda) aleph_xi = aleph_lambda
  $
  и, значит, $pi(lambda) = lambda$.

  Из (a) с учетом теоремы @thm-power-hierarchy-aleph-exponents
  §~@sec-power-cardinal-hierarchy гл.~@chapter-cardinal-arithmetic получаем (b).
]

#theorem(choice: true)[
  Из (H) следует, что для $s_(alpha,beta) = sum_(xi < beta) a_alpha^(a_xi)$

  #enum(
    numbering: "(I)",
    [
      $s_(alpha,delta+1) = a_alpha^(a_delta)$,
    ],
    [
      $s_(gamma+1,beta) = a_(gamma+1)$, если $0 < beta < gamma + 1$, $beta$ —
      предельное порядковое число,
    ],
    [
      $s_(gamma+1,beta) = a_beta$, если $beta > gamma + 1$, $beta$ — ненулевое
      предельное порядковое число,
    ],
    [
      $s_(alpha,beta) = a_alpha$, если $alpha$ и $beta$ — ненулевые предельные и
      $beta <= italic("cf")(alpha)$,
    ],
    [
      $s_(alpha,beta) = a_(alpha+1)$, если $alpha$ и $beta$ — ненулевые
      предельные и $italic("cf")(alpha) < beta <= alpha$,
    ],
    [
      $s_(alpha,beta) = a_beta$, если $alpha$ и $beta$ — предельные и
      $beta > alpha$, $beta != 0$.
    ],
  )


] <th-gch-sums-fixed-base>

#proof[
  #enum(
    numbering: "(I)",
    [
      Так как $overline(delta + 1) <= a_delta$, то
      $
        a_alpha^(a_delta) <= sum_(xi < delta+1) a_alpha^(a_xi)
        <= a_alpha^(a_delta) dot overline(delta + 1) = a_alpha^(a_delta).
      $
    ],
    [
      По определению
      $
        s_(gamma+1,beta) = sum_(xi < beta) 2^(a_gamma dot a_xi)
        = sum_(xi < beta) 2^(a_gamma) = \
        = sum_(xi < beta) a_(gamma+1) = overline(beta) dot a_(gamma+1) = a_(gamma+1).
      $
    ],
    [
      Аналогично
      $
        s_(gamma+1,beta) = a_(gamma+1) + sum_(gamma+1 < xi < beta) a_(xi+1) = a_beta.
      $
    ],
    [
      По теореме @th-gch-cardinal-powers
      $
        s_(alpha,beta) = sum_(xi < beta) a_alpha^(a_xi)
        = sum_(xi < beta) a_alpha = a_alpha dot overline(beta) = a_alpha.
      $
    ],
    [
      Аналогично
      $
        s_(alpha,beta) = a_alpha + sum_(italic("cf")(alpha) <= xi < beta) a_alpha^(a_xi)
        = a_alpha + overline(beta - italic("cf")(alpha)) dot a_(alpha+1) = a_(alpha+1).
      $
    ],
    [
      Из простой формулы $a_alpha^(a_xi) = a_(xi+1)$ для $alpha <= xi$ получаем
      $
        s_(alpha,beta) >= sum_(alpha <= xi < beta) a_alpha^(a_xi)
        = sum_(alpha <= xi < beta) a_(xi+1) = a_beta,
      $
      и в то же время очевидно, что
      $
        sum_(xi < beta) a_alpha^(a_xi)
        <= sum_(xi < alpha) a_alpha^(a_xi) + sum_(alpha <= xi < beta) a_alpha^(a_xi) \
        <= overline(alpha) dot a_(alpha+1) + overline(beta) sum_(xi < beta) a_(xi+1) <= a_beta.
      $
    ],
  )

  #fresh-par[
    Гипотезу (H) мы использовали только при доказательстве (IV) и (V). С помощью
    теоремы @th-gch-cardinal-powers можно выразить $s_(alpha,delta+1)$ через
    значения $alpha$, $delta$.
  ]
]

Аналогично можно вычислить сумму
$t_(alpha,beta) = sum_(xi < alpha) a_xi^(a_beta)$. Приведем этот результат без
доказательства.

#theorem(choice: true)[
  #enum(
    numbering: "(I)",
    [
      $t_(gamma+1,beta) = a_gamma^(a_beta)$,
    ],
    [
      $t_(alpha,beta) = a_(beta+1)$, если $beta >= alpha$ и $alpha$ — ненулевое
      предельное порядковое число,
    ],
    [
      $t_(alpha,beta) = a_alpha$, если $beta < alpha$ и $alpha$ — ненулевое
      предельное порядковое число.
    ],
  )


] <th-gch-sums-fixed-exponent>

Формула (I) сводит вычисление $t_(gamma+1,beta)$ к теореме
@th-gch-cardinal-powers.

Принимая гипотезу (H), можно не различать слабо и сильно недостижимые
кардинальные числа. Это показывает

#theorem(choice: true)[
  Из (H) следует, что каждое слабо недостижимое кардинальное число сильно
  недостижимо.
] <th-gch-weak-strong-inaccessible>

#proof[
  Если выполняются условия (I) и (II) теоремы
  @th-weakly-inaccessible-cardinal-characterization §~@sec-inaccessible-numbers,
  то $frak(m) = aleph_alpha$, где $alpha$ — предельное порядковое число. При
  $frak(n) < aleph_0$ имеем $2^frak(n) < frak(m)$. Для бесконечного
  $frak(n) < frak(m)$ получаем $frak(n) = aleph_xi$, где $xi < alpha$.
  Следовательно, согласно (H),
  $2^frak(n) = aleph_(xi+1) < aleph_alpha = frak(m)$ и, значит, $frak(m)$
  удовлетворяет условию (III) §~@sec-inaccessible-numbers.
]

Существует много простых свойств кардинальных чисел, эквивалентных гипотезе (H).
Приведем несколько примеров#footnote[См. #ix("Бахман", kind: "names")Бахман
  @bib:Bachmann1955[стр. 157]. Эта книга содержит много других эквивалентностей
  подобного рода.].

#context counter(math.equation).update(0)
#theorem[
  В системе аксиом $Sigma^circle.small["TR"]$ гипотеза (H) эквивалентна каждой
  из следующих формул: #math.equation(
    block: true,
    numbering: "(1)",
    $
      all_alpha (aleph_(alpha+1)^(aleph_alpha) = aleph_(alpha+1)),
    $,
  ) <eq-gch-successor-power-equality>
  #math.equation(
    block: true,
    numbering: "(1)",
    $
      all_alpha (aleph_(alpha+1)^(aleph_alpha) < aleph_(alpha+2)^(aleph_alpha)),
    $,
  ) <eq-gch-successor-power-strict>
  #math.equation(
    block: true,
    numbering: "(1)",
    $
      all_alpha (sum_(xi <= alpha) aleph_(alpha+1)^(aleph_xi) = aleph_(alpha+1)).
    $,
  ) <eq-gch-small-subsets-cardinality>
] <th-gch-equivalent-power-identities>

*Замечание.* Равенство @eq-gch-small-subsets-cardinality означает, что для
каждого множества $X$ мощности $aleph_(alpha+1)$ семейство всех подмножеств $X$,
неравномощных ему, имеет ту же мощность, что и $X$. Для множеств $X$, мощность
которых выражается алефом с предельным индексом, такая формула неверна (если мы
принимаем гипотезу (H); см. теорему @th-gch-sums-fixed-base, формулу (V)).

#proof[
  $("H") equiv #[@eq-gch-successor-power-equality]$, ибо
  $
    aleph_alpha < aleph_(alpha+1) <= aleph_(alpha+1)^(aleph_alpha)
    <= 2^(aleph_alpha dot aleph_alpha) = 2^(aleph_alpha).
  $

  $("H") arrow.r #[@eq-gch-successor-power-strict]$, поскольку
  $
    aleph_(alpha+1)^(aleph_alpha) = 2^(aleph_alpha dot aleph_alpha)
    = 2^(aleph_alpha) = aleph_(alpha+1)
  $
  и
  $
    aleph_(alpha+2)^(aleph_alpha) = (2^(aleph_(alpha+1)))^(aleph_alpha)
    = 2^(aleph_(alpha+1)) = aleph_(alpha+2).
  $

  Докажем, что $not ("H") arrow.r not #[@eq-gch-successor-power-strict]$. Если
  $aleph_(alpha+1) < 2^(aleph_alpha)$, то
  $aleph_(alpha+1) < aleph_(alpha+2) <= 2^(aleph_alpha)$ и потому
  $
    2^(aleph_alpha) <= aleph_(alpha+1)^(aleph_alpha)
    <= aleph_(alpha+2)^(aleph_alpha) <= (2^(aleph_alpha))^(aleph_alpha) = 2^(aleph_alpha),
  $
  откуда следует $not #[@eq-gch-successor-power-strict]$.

  $("H") arrow.r #[@eq-gch-small-subsets-cardinality]$, так как, согласно (H),
  $sum_(xi <= alpha) aleph_(alpha+1)^(aleph_xi) = s_(alpha+1,alpha+1)$, а по
  теореме @th-gch-sums-fixed-base (I) легко получить
  $s_(alpha+1,alpha+1) = a_(alpha+1) = aleph_(alpha+1)$. С другой стороны,
  $#[@eq-gch-small-subsets-cardinality] arrow.r ("H")$, поскольку
  $aleph_(alpha+1)^(aleph_alpha) <= aleph_(alpha+1)$ и, значит,
  $
    2^(aleph_alpha) <= aleph_(alpha+1)^(aleph_alpha)
    <= aleph_(alpha+1) <= 2^(aleph_alpha),
  $
  откуда $aleph_(alpha+1) = 2^(aleph_alpha)$.
]

#theorem(choice: true)[
  В системе аксиом $Sigma^circle.small["TR"]$ гипотеза (H) эквивалентна
  утверждению #math.equation(
    block: true,
    numbering: n => "(T)",
    [
      #block(width: 90%)[_для каждого бесконечного множества $X$ множество $2^X$
      можно представить в виде суммы $union.big_(xi < alpha) M_xi$ строго
      возрастающей последовательности множеств $M_xi$, равномощных $X$._]
      #context {
        let n = counter(math.equation).get().first()
        counter(math.equation).update(n - 1)
      }
    ],
  ) <eq-gch-powerset-increasing-union>
] <th-gch-increasing-union-characterization>

#proof[
  $("H") arrow.r #[@eq-gch-powerset-increasing-union]$. Пусть
  $overline(overline(X)) = aleph_gamma$. Из (H) следует, что $2^X$ равномощно
  $ W(omega_(gamma+1)) = union.big_(omega_gamma < xi < omega_(gamma+1)) W(xi). $
  Выбирая в качестве $M_xi$ образ множества $W(xi)$, получаем нужное
  представление множества $2^X$.

  $#[@eq-gch-powerset-increasing-union] arrow.r ("H")$. Предположим, что
  множество $2^X$ можно представить, как указано в
  @eq-gch-powerset-increasing-union, и пусть
  $overline(overline(X)) = aleph_gamma$. Тогда
  $2^(aleph_gamma) = aleph_gamma dot overline(alpha)$ и, значит,
  $overline(alpha) >= aleph_(gamma+1)$ и $alpha >= omega_(gamma+1)$. Положим
  $S = union.big_(xi < omega_(gamma+1)) M_xi$. Тогда $2^X = S$. Действительно,
  $overline(overline(S)) = aleph_(gamma+1)$, ибо по условию $M_xi subset M_eta$,
  $M_xi != M_eta$ и $overline(overline(M_xi)) = aleph_gamma$ для
  $xi < eta < alpha$. Если $Y in 2^X$, то найдется такое число $eta < alpha$,
  что $Y in M_eta$. Так как $overline(overline(M_eta)) = aleph_gamma$, то
  множество $M_eta$ не может содержать всей суммы $S$; поэтому найдется такое
  число $xi < omega_(gamma+1)$, что $M_xi - M_eta != 0$, откуда $eta < xi$ и
  $eta < omega_(gamma+1)$. Следовательно, $2^X subset S$. Обратное включение
  очевидно.

  В силу только что доказанного равенства
  $2^(aleph_gamma) = overline(overline(S)) = aleph_(gamma+1)$, что и требовалось
  доказать.
]

В следующем параграфе мы выведем из гипотезы (H) некоторые теоремы теории
упорядоченных множеств.

Гипотеза (H) и даже ее частный случай $2^(aleph_0) = aleph_1$ имеют много
следствий в различных разделах математики и, в частности, в теории функций
вещественного переменного. Мы приведем только один характерный пример.

#theorem(choice: true, marker: [♯])[
  Из гипотезы континуума следует, что существует такое несчетное подмножество
  $Z$ множества $cal(E)$ вещественных чисел, что его пересечение с каждым нигде
  не плотным в $cal(E)$ множеством счетно#footnote[См. #ix(
      "Лузин Н. Н.",
      kind: "names",
    )Лузин @bib:Luzin1914.].
] <th-luzin-set-under-continuum-hypothesis>

#proof[
  Пусть $bold(R)$ — семейство замкнутых нигде не плотных в $cal(E)$ множеств.
  Так как $overline(overline(bold(R))) = frak(c)$ (см. @ex-closed-real-subsets
  на с.~#folio[@ex-closed-real-subsets]), то найдется последовательность $F$
  типа $Omega$, членами которой служат все элементы из $bold(R)$.

  Обозначим $E_xi = F_xi - union.big_(eta < xi) F_eta$. Тогда $E_xi != 0$ для
  несчетного числа индексов $xi$, ибо в противном случае нашлось бы такое
  порядковое число $alpha < Omega$, что
  $
    union.big_(eta < alpha) F_eta = union.big_(eta < beta) F_eta
    quad "для" alpha <= beta < Omega
  $
  и $union.big_(eta < alpha) F_eta = cal(E)$, так как каждое одноэлементное
  множество принадлежит $bold(R)$. Тогда $cal(E)$ можно было бы представить в
  виде суммы счетного числа нигде не плотных множеств, что противоречит одной из
  основных теорем топологии — теореме Бэра#footnote[См. #ix(
      "Куратовский К.",
      kind: "names",
    )Куратовский @bib:Kuratowski1966.]. Обозначим через $bold(S)$ семейство
  непустых множеств $E_xi$. В силу аксиомы выбора существует множество $Z$,
  содержащее по одной точке из каждого из этих множеств. Следовательно,
  $overline(overline(Z)) > aleph_0$. Пусть $H$ — нигде не плотное в $cal(E)$
  подмножество. Так как замыкание $overline(H)$ множества $H$ также нигде не
  плотно и принадлежит $bold(R)$, то $overline(H) = F_xi$ для некоторого
  $xi < Omega$. А так как $overline(overline(Z inter F_xi)) <= aleph_0$, то тем
  более $overline(overline(Z inter H)) <= aleph_0$. ♯
]

В заключение этого параграфа докажем теорему, показывающую, что из гипотезы
@eq-continuum-no-intermediate-cardinal следует аксиома выбора.

#theorem[
  Если $frak(m)$ — бесконечное кардинальное число и ни между $frak(m)$ и
  $2^frak(m)$, ни между $2^frak(m)$ и $2^(2^frak(m))$ нет никаких промежуточных
  кардинальных чисел, то $frak(m)$ — алеф.
] <th-continuum-two-gaps-well-orderable>

#proof[
  Пусть $H(frak(m))$ обозначает высказывательную функцию
  $ all_(frak(x)) not (frak(m) < frak(x) < 2^frak(m)). $

  В силу следствия @cor-cantor-successor-strict §~@sec-cardinal-laws-choice
  гл.~@chapter-cardinal-arithmetic $frak(m) = frak(m) + 1$, поскольку
  $frak(m) <= frak(m) + 1 < 2^frak(m)$. Так как
  $frak(m) <= frak(m) + frak(m) < 2^frak(m) dot 2 = 2^(frak(m)+1)$, то
  $frak(m) <= 2frak(m) <= 2^frak(m)$, откуда по условию либо
  $frak(m) = 2frak(m)$, либо $2frak(m) = 2^frak(m)$. Но второе равенство
  невозможно в силу теоремы @thm-specker-finite-power
  §~@sec-cardinal-laws-choice гл.~@chapter-cardinal-arithmetic, ибо
  $frak(m)^2 >= 2frak(m)$.

  Докажем теперь, что $H(frak(m))$ влечет $frak(m)^2 = frak(m)$. Действительно,
  $frak(m) <= frak(m)^2 <= 2^frak(m) dot 2^frak(m)
  = 2^(frak(m)+frak(m)) = 2^frak(m)$, но равенство $frak(m)^2 = 2^frak(m)$
  невозможно по теореме @thm-specker-finite-power §~@sec-cardinal-laws-choice
  гл.~@chapter-cardinal-arithmetic, и остается $frak(m)^2 = frak(m)$.

  По теореме @thm-hartogs-power-bound §~@sec-hartogs-function
  гл.~@chapter-cardinal-arithmetic $2^(aleph(frak(m))) <= 2^(2^frak(m))$ и
  $
    2^frak(m) <= 2^frak(m) + aleph(frak(m)) < 2^(2^frak(m) + aleph(frak(m))) \
    = 2^(2^frak(m)) dot 2^(aleph(frak(m)))
    <= 2^(2^frak(m)) dot 2^(2^frak(m)) \
    = 2^(2^frak(m) dot 2) = 2^(2^frak(m)+1) = 2^(2^frak(m)),
  $
  а из $H(2^frak(m))$ получаем $2^frak(m) = 2^frak(m) + aleph(frak(m))$, откуда
  $aleph(frak(m)) <= 2^frak(m)$.

  Так как
  $
    frak(m) < frak(m) + aleph(frak(m)) <= frak(m) dot aleph(frak(m)) \
    <= 2^frak(m) dot aleph(frak(m)) <= 2^frak(m) dot 2^frak(m)
    = 2^(frak(m)+frak(m)) = 2^frak(m),
  $
  то $frak(m) + aleph(frak(m)) = frak(m) dot aleph(frak(m))$ в силу
  $H(frak(m))$, а тогда (см. лемму @lemma-hartogs-sum-product-choice
  §~@sec-cardinal-laws-choice гл.~@chapter-cardinal-arithmetic) $frak(m)$ —
  алеф.
]

#corollary(numbered: false)[
  Из гипотезы @eq-continuum-no-intermediate-cardinal следует аксиома
  выбора#footnote[
    Это следствие было доказано #ix("Тарский", kind: "names")Тарским и #ix(
      "Линденбаум",
      kind: "names",
    )Линденбаумом @bib:Tarski1926. Приведенное здесь доказательство принадлежит
    #ix("Шпеккер", kind: "names")Шпеккеру @bib:Specker1954. Еще одно
    доказательство дал #ix("Серпинский", kind: "names")Серпинский
    @bib:Sierpinski1947a.].
] <cor-generalized-continuum-implies-choice>
