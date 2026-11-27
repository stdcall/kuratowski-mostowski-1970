#import "statements.typ": folio
#import "statements.typ": example
#import "statements.typ": corollary, proof, theorem
#import "indexing.typ": ix

== Степени алефов <sec-aleph-powers>
#ix("Алефов степени")

#theorem[
  Если $alpha<=beta$, то $aleph_alpha^(aleph_beta)=2^(aleph_beta)$.
] <thm-aleph-power-large-exponent>
#proof[
  Из неравенства $2<aleph_alpha<2^(aleph_alpha)$ с учетом законов возведения в
  степень для кардинальных чисел получаем
  $
    2^(aleph_beta)<=aleph_alpha^(aleph_beta)
    <=2^(aleph_alpha dot aleph_beta)=2^(aleph_beta),
  $
  откуда следует утверждение теоремы.
]

#ix("Хаусдорф", kind: "names") #ix("Формула", sub: "Хаусдорфа") #theorem(
  choice: true,
  title: [рекуррентная формула Хаусдорфа],
  note: [См. Хаусдорф @bib:Hausdorff1904.],
)[
  #math.equation(
    block: true,
    numbering: "(1)",
    $aleph_(alpha+1)^(aleph_beta)
    =aleph_alpha^(aleph_beta) dot aleph_(alpha+1).$,
  ) <eq-hausdorff-recursion>
] <thm-hausdorff-recursion>
#proof[
  Рассмотрим два случая. _Случай I:_ $alpha+1<=beta$. По
  теореме~@thm-aleph-power-large-exponent #math.equation(
    block: true,
    numbering: "(1)",
    $aleph_(alpha+1)^(aleph_beta)
    =2^(aleph_beta)=aleph_alpha^(aleph_beta),$,
  ) <eq-hausdorff-large-exponent>
  но так как $aleph_(alpha+1)<=aleph_beta<2^(aleph_beta)$, то #math.equation(
    block: true,
    numbering: "(1)",
    $aleph_alpha^(aleph_beta) aleph_(alpha+1)
    =2^(aleph_beta) dot aleph_(alpha+1)<=2^(aleph_beta) dot 2^(aleph_beta)
    =2^(aleph_beta+aleph_beta)=2^(aleph_beta).$,
  ) <eq-hausdorff-large-product-bound>
  Из @eq-hausdorff-large-exponent и @eq-hausdorff-large-product-bound получаем
  $
    aleph_(alpha+1)^(aleph_beta)=2^(aleph_beta)=aleph_alpha^(aleph_beta)
    <=aleph_alpha^(aleph_beta) dot aleph_(alpha+1)<=2^(aleph_beta)
    =aleph_(alpha+1)^(aleph_beta),
  $
  откуда следует @eq-hausdorff-recursion.

  _Случай II:_ $beta<alpha+1$. В этом случае #math.equation(
    block: true,
    numbering: "(1)",
    $aleph_alpha^(aleph_beta) dot aleph_(alpha+1)
    <=aleph_(alpha+1)^(aleph_beta) dot aleph_(alpha+1)
    =aleph_(alpha+1)^(aleph_beta+1)=aleph_(alpha+1)^(aleph_beta).$,
  ) <eq-hausdorff-small-product-bound>
  Осталось показать, что верно также и обратное неравенство. Рассмотрим для
  этого множество $W(omega_(alpha+1))^(W(omega_beta))$, т.~е. множество
  трансфинитных последовательностей типа $omega_beta$, все члены которых меньше
  $omega_(alpha+1)$. Покажем, что #math.equation(
    block: true,
    numbering: "(1)",
    $W(omega_(alpha+1))^(W(omega_beta))
    subset union.big_(xi<omega_(alpha+1)) W(xi)^(W(omega_beta)).$,
  ) <eq-hausdorff-bounded-sequences>
  Если $phi$ — трансфинитная последовательность типа
  $omega_beta<omega_(alpha+1)$, то (см. теорему~@thm-successor-aleph-regular
  §~@sec-aleph-arithmetic) множество ее членов не конфинально
  $W(omega_(alpha+1))$. Значит, существует порядковое число
  $xi<omega_(alpha+1)$, для которого $W(xi)$ содержит все члены
  последовательности $phi$. Таким образом, $phi in W(xi)^(W(omega_beta))$, и
  включение @eq-hausdorff-bounded-sequences доказано. Так как
  $overline(overline(W(xi)))=overline(xi)<=aleph_alpha$ для
  $xi<omega_(alpha+1)$, то
  $overline(overline(W(xi)^(W(omega_beta))))<=aleph_alpha^(aleph_beta)$. Из
  @eq-hausdorff-bounded-sequences по лемме~@lemma-union-cardinality-below-sum
  §~@sec-aleph-arithmetic и теореме~@thm-cardinal-sum-bound
  §~@sec-generalized-cardinal-sums гл.~@chapter-cardinal-numbers получаем
  $
    aleph_(alpha+1)^(aleph_beta)
    =overline(overline(W(omega_(alpha+1))^(W(omega_beta))))
    <=overline(overline(union.big_(xi<omega_(alpha+1)) W(xi)^(W(omega_beta))))
    <=sum_(xi<omega_(alpha+1)) overline(overline(W(xi)^(W(omega_beta))))
    <=aleph_alpha^(aleph_beta) dot aleph_(alpha+1),
  $
  а так как одновременно выполняется и @eq-hausdorff-small-product-bound, то
  равенство @eq-hausdorff-recursion доказано.
]

#ix("Формула", sub: "рекуррентная Тарского")
#theorem(
  choice: true,
  title: [рекуррентная формула #ix("Тарский", kind: "names")Тарского],
  note: [См. Тарский @bib:Tarski1925.],
)[
  Если $phi$ — возрастающая последовательность типа $alpha$ ($alpha$ — ненулевое
  предельное число), $lambda=lim_(xi<alpha) phi(xi)$ и
  $beta<italic("cf")(alpha)$, то #math.equation(
    block: true,
    numbering: "(1)",
    $aleph_lambda^(aleph_beta)
    =sum_(xi<alpha) aleph_(phi(xi))^(aleph_beta).$,
  ) <eq-tarski-power-recursion>
  В частности, #math.equation(
    block: true,
    numbering: "(1)",
    $aleph_alpha^(aleph_beta)
    =sum_(xi<alpha) aleph_xi^(aleph_beta)$,
  ) <eq-tarski-identity-recursion>
  для каждого ненулевого предельного $alpha$ и каждого
  $beta<italic("cf")(alpha)$.
] <thm-tarski-power-recursion>
#proof[
  По условию
  $italic("cf")(omega_lambda)=italic("cf")(lambda)=italic("cf")(alpha)$, поэтому
  ни одна трансфинитная последовательность типа $omega_beta$ со значениями из
  $W(omega_lambda)$ не сходится к $omega_lambda$ и, значит, для каждой такой
  последовательности существует такое порядковое число $xi<alpha$, что данная
  последовательность принадлежит $W(omega_(phi(xi)))^(W(omega_beta))$.
  Следовательно,
  $
    W(omega_lambda)^(W(omega_beta)) subset union.big_(xi<alpha) W(omega_(phi(xi)))^(W(omega_beta)),
    quad "откуда" quad aleph_lambda^(aleph_beta)
    <=sum_(xi<alpha) aleph_(phi(xi))^(aleph_beta).
  $
  В то же время верно обратное неравенство, так как
  $aleph_lambda>=overline(alpha)$ влечет
  $
    aleph_lambda^(aleph_beta)=aleph_lambda dot aleph_lambda^(aleph_beta)
    >=overline(alpha) aleph_lambda^(aleph_beta)
    >=sum_(xi<alpha) aleph_(phi(xi))^(aleph_beta).
  $
]

#ix("Формула", sub: "обобщенная Хаусдорфа")
#theorem(choice: true, title: [обобщенная формула Хаусдорфа])[
  Если $n$ — конечное число, то #math.equation(
    block: true,
    numbering: "(1)",
    $aleph_(alpha+n)^(aleph_beta)
    =aleph_alpha^(aleph_beta) dot aleph_(alpha+n).$,
  ) <eq-hausdorff-finite-recursion>
] <thm-hausdorff-finite-recursion>
#proof[
  Для $n=0$ равенство очевидно, а для $n=1$ @eq-hausdorff-finite-recursion
  совпадает с @eq-hausdorff-recursion. Пусть теорема верна для некоторого $n$.
  Заменяя в @eq-hausdorff-recursion $alpha$ на $alpha+n$, получаем
  $
    aleph_(alpha+n+1)^(aleph_beta)=aleph_(alpha+n)^(aleph_beta) dot aleph_(alpha+n+1),
  $
  откуда по предположению индукции и следствию~@cor-aleph-sum-product-maximum
  §~@sec-aleph-arithmetic
  $
    aleph_(alpha+n+1)^(aleph_beta)
    =aleph_alpha^(aleph_beta) dot aleph_(alpha+n) dot aleph_(alpha+n+1)
    =aleph_alpha^(aleph_beta) dot aleph_(alpha+n+1).
  $
  Таким образом, @eq-hausdorff-finite-recursion верно для $n+1$ и, значит, для
  любого конечного $n$.
]
Из формулы @eq-hausdorff-finite-recursion ($alpha=0$) и
теоремы~@thm-aleph-power-large-exponent вытекает

#ix("Бернштейн", kind: "names") #ix("Формула", sub: "Бернштейна") #theorem(
  choice: true,
  title: [формула Бернштейна],
  note: [

    См. #ix("Бернштейн", kind: "names")Бернштейн @bib:Bernstein1905. Много
    других результатов, касающихся возведения в степень алефов, приведено в
    книге #ix("Бахман", kind: "names")Бахмана @bib:Bachmann1955, стр.~143–155.
  ],
)[
  Для конечных $n$ #math.equation(
    block: true,
    numbering: "(1)",
    $aleph_n^(aleph_beta)=2^(aleph_beta) dot aleph_n.$,
  ) <eq-bernstein-aleph-power>
] <thm-bernstein-aleph-power>

#example[
  Из равенства @eq-bernstein-aleph-power следует, что
  $ aleph_1^(aleph_0)=2^(aleph_0) dot aleph_1. $
] <example-bernstein-aleph-power>

#example[
  В силу теоремы~@thm-aleph-power-large-exponent
  $ aleph_0^(aleph_1)=2^(aleph_1). $
] <example-large-exponent-aleph>

#example[
  Положим в @eq-tarski-identity-recursion $alpha=omega_1=Omega$, $beta=0$. Так
  как $italic("cf")(omega_1)=1$, то по теореме~@thm-tarski-power-recursion
  $ aleph_Omega^(aleph_0)=sum_(xi<Omega) aleph_xi^(aleph_0). $
] <example-tarski-aleph-power>

Приведем теперь теорему, в доказательстве которой используется теорема Ю.~Кёнига
(стр.~#folio[@thm-konig-cardinal-inequality]). #theorem(choice: true)[
  Если $alpha$ — ненулевое предельное порядковое число и
  $beta>=italic("cf")(alpha)$, то для каждого кардинального числа $frak(m)$
  #math.equation(
    block: true,
    numbering: "(1)",
    $aleph_alpha!=frak(m)^(aleph_beta).$,
  ) <eq-limit-aleph-not-large-power>
] <thm-limit-aleph-not-large-power>
#proof[
  Пусть $xi=italic("cf")(alpha)$. Тогда порядковое число $alpha$ конфинально
  $omega_xi$, т.~е. существует такая возрастающая последовательность $phi$ типа
  $omega_xi$, что
  $ lim_(zeta<omega_xi) phi(zeta)=alpha. $
  По теореме~@thm-aleph-cofinal-sum §~@sec-aleph-arithmetic #math.equation(
    block: true,
    numbering: "(1)",
    $aleph_alpha=sum_(zeta<omega_xi) aleph_(phi(zeta)),$,
  ) <eq-limit-aleph-cofinal-sum>
  а по теореме Кёнига
  $
    sum_(zeta<omega_xi) aleph_(phi(zeta))
    <product_(zeta<omega_xi) aleph_(phi(zeta+1))
    <=product_(zeta<omega_xi) aleph_(phi(zeta)),
  $
  где последняя оценка получается дополнением произведения по последующим
  индексам до произведения по всем индексам; остальные множители непусты. Итак,
  #math.equation(
    block: true,
    numbering: "(1)",
    $sum_(zeta<omega_xi) aleph_(phi(zeta))
    <product_(zeta<omega_xi) aleph_(phi(zeta)).$,
  ) <eq-limit-aleph-konig-product>
  С другой стороны, так как $aleph_(phi(zeta))<aleph_alpha$ и
  $overline(omega_xi)=aleph_xi<=aleph_beta$, то #math.equation(
    block: true,
    numbering: "(1)",
    $product_(zeta<omega_xi) aleph_(phi(zeta))
    <=aleph_alpha^(aleph_beta).$,
  ) <eq-limit-aleph-product-bound>
  Из формул @eq-limit-aleph-cofinal-sum–@eq-limit-aleph-product-bound получаем
  #math.equation(
    block: true,
    numbering: "(1)",
    $aleph_alpha<aleph_alpha^(aleph_beta).$,
  ) <eq-limit-aleph-power-increase>
  Если бы существовало такое кардинальное число $frak(m)$, что
  $aleph_alpha=frak(m)^(aleph_beta)$, то было бы
  $
    aleph_alpha^(aleph_beta)=frak(m)^(aleph_beta aleph_beta)
    =frak(m)^(aleph_beta)=aleph_alpha,
  $
  что противоречит @eq-limit-aleph-power-increase. Таким образом, неравенство
  @eq-limit-aleph-not-large-power доказано.
]

#corollary(choice: true)[
  Если $beta>=italic("cf")(alpha)$, то $aleph_alpha<aleph_alpha^(aleph_beta)$.
] <cor-limit-aleph-power-increase>
Из теоремы~@thm-limit-aleph-not-large-power, в частности, следует, что ни для
каких $frak(m)$ и $beta$ не верны равенства $aleph_omega=frak(m)^(aleph_beta)$,
$aleph_(omega_omega)=frak(m)^(aleph_beta)$, $aleph_epsilon=frak(m)^(aleph_beta)$
(определение $epsilon$ см. на стр.~@pg-first-epsilon-number). Действительно,
$italic("cf")(omega)=italic("cf")(omega_omega)=italic("cf")(epsilon)=0$. Из
теоремы~@thm-limit-aleph-not-large-power следует также, что если
$aleph_(omega_n)=frak(m)^(aleph_beta)$, то $beta$ может принимать только одно из
значений $0,1,dots,n-1$. В самом деле, $italic("cf")(omega_n)=n$ и потому
$aleph_(omega_n)!=frak(m)^(aleph_beta)$ для $beta>=n$.

#corollary(choice: true)[
  $aleph_omega!=2^(aleph_0)$.
] <cor-continuum-not-aleph-omega>
В самом деле, если $aleph_omega=2^(aleph_0)$, то
$aleph_omega^(aleph_0)=2^(aleph_0 dot aleph_0)=2^(aleph_0)=aleph_omega$, в то
время как в силу следствия~@cor-limit-aleph-power-increase
$aleph_omega^(aleph_0)>aleph_omega$.

В заключение этого параграфа подсчитаем мощность множества
$
  P_frak(n) lr((M))={X subset M: overline(overline(X))=frak(n)},
  quad "где" overline(overline(M))=frak(m).
$
Для конечных $frak(m)$ и $frak(n)$ она равна $binom(frak(m), frak(n))$.

#theorem(choice: true)[
  Если $M$ — бесконечное множество мощности $frak(m)$ и
  $frak(n)<=overline(overline(M))$, то
  $overline(overline(P_frak(n) lr((M))))=frak(m)^frak(n)$.
] <thm-fixed-cardinality-subsets>
#proof[
  При $frak(n)=0$ семейство $P_0 lr((M))$ состоит из пустого множества, и обе
  стороны равны единице. Далее предполагаем $frak(n)>0$. Пусть $Z$ —
  фиксированное множество мощности $frak(n)$. Каждому $X in P_frak(n) lr((M))$
  соответствует непустое семейство $C(X)$ взаимно однозначных функций
  $f in M^Z$, для которых $f^1 lr((Z))=X$. Очевидно, $C(X') inter C(X'')=0$ для
  $X'!=X''$. С помощью аксиомы выбора получаем, что мощность множества
  $P_frak(n) lr((M))$ не превышает $overline(overline(M^Z))=frak(m)^frak(n)$. С
  другой стороны, каждой функции $f in M^Z$ поставим в соответствие множество
  $ A_f={chevron.l z,f(z) chevron.r: (z in Z)}, $
  мощность которого равна $frak(n)$, поскольку $overline(overline(Z))=frak(n)$.
  Более того, $A_f subset Z times M$ и
  $overline(overline(Z times M))=frak(n) dot frak(m)=frak(m)$. Если $f'!=f''$,
  например $f' lr((z_0))!=f'' lr((z_0))$, то $A_(f')!=A_(f'')$, так как
  $chevron.l z_0,f' lr((z_0)) chevron.r in A_(f')-A_(f'')$. Тогда
  $overline(overline(P_frak(n) lr((Z times M))))>=frak(m)^frak(n)$, откуда
  $overline(overline(P_frak(n) lr((M))))>=frak(m)^frak(n)$, ибо множества
  $P_frak(n) lr((Z times M))$ и $P_frak(n) lr((M))$ равномощны.
]

#corollary(choice: true)[
  Если $overline(overline(M))=frak(m)>=frak(a)$, то множество
  ${X subset M: overline(overline(X))<frak(m)}$ имеет мощность
  $sum_(frak(n)<frak(m)) frak(m)^frak(n)$.
] <cor-smaller-cardinality-subsets>
