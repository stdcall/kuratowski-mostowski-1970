#import "statements.typ": folio
#import "statements.typ": corollary, proof, theorem
#import "indexing.typ": ix

== Степенная иерархия кардинальных чисел <sec-power-cardinal-hierarchy>
#ix("Степенная иерархия кардинальных чисел")

В §~@sec-aleph-arithmetic мы показали, что сложение и умножение алефов очень
просты и по существу сводятся к сравнению алефов. Столь же просты сложение и
умножение произвольных кардинальных чисел, если мы принимаем аксиому выбора,
причем (как было показано в §~@sec-cardinal-laws-choice) даже очень специальные
законы арифметики кардинальных чисел, записанные при помощи операций сложения и
умножения, влекут аксиому выбора. Вместе с тем, как было показано в
§~@sec-aleph-powers, возведение в степень алефов не просто даже при условии
принятия аксиомы выбора. В этом параграфе мы рассмотрим класс кардинальных
чисел, для которых законы возведения в степень относительно просты. В следующей
главе мы обсудим гипотезу, согласно которой все бесконечные кардинальные числа
принадлежат этому классу. На стр.~#folio[@eq-cumulative-type-hierarchy] мы
определили по индукции множества $R_alpha$:
$
  R_0=0, quad R_(alpha+1)=2^(R_alpha), \
  R_lambda=union.big_(xi<lambda) R_xi, quad lambda "— предельное число".
$
Обозначим $a_xi=overline(overline(R_(omega+xi)))$. Кардинальные числа $a_xi$
образуют так называемую степенную иерархию кардинальных чисел.
#ix(
  "ξ-е число из степенной иерархии кардинальных чисел",
  kind: "symbols",
  display: [$a_xi$ — $xi$-е число из степенной иерархии кардинальных чисел],
)
Чтобы вывести арифметические законы для этих чисел, перечислим сначала ряд
свойств множеств $R_alpha$.

#theorem[
  (a) $R_alpha subset R_beta$ для $alpha<beta$; (b)
  $X in R_beta arrow X subset R_beta$.
] <thm-cumulative-hierarchy-transitive>
#proof[
  Проведем индукцию по $beta$. Достаточно показать, что если $beta_0>=0$ и
  теорема верна для $beta<beta_0$, то она верна для $beta_0$. Случай $beta_0=0$
  очевиден. Если $beta_0=beta+1$ и $alpha<beta_0$, то $alpha<=beta$ и по условию
  $R_alpha subset R_beta$, а в силу (b) $R_beta subset R_(beta+1)$. Если
  $beta_0$ — предельное число и $alpha<beta_0$, то $R_alpha subset R_(beta_0)$,
  так как по определению $R_(beta_0)=union.big_(xi<beta_0) R_xi$. Утверждение
  (a) доказано. Если $X in R_(beta_0)$, то $beta_0!=0$ и либо $beta_0=beta+1$,
  либо $beta_0$ — предельное число. В первом случае $X in 2^(R_beta)$, т.~е.
  $X subset R_beta$ и, значит, $X subset R_(beta_0)$ в силу (a). Во втором
  случае существует такое число $beta<beta_0$, что $X in R_beta$. По
  предположению индукции $X subset R_beta$, тогда в силу (a)
  $X subset R_(beta_0)$. Утверждение (b) доказано.
]

#theorem[$R_alpha times R_alpha subset R_(alpha+2)$.] <thm-cumulative-hierarchy-pairs>
#proof[
  Элементами множества $R_alpha times R_alpha$ служат пары
  $chevron.l X,Y chevron.r$, где $X,Y in R_alpha$. Так как
  ${X,Y} subset R_alpha$ и ${X} subset R_alpha$, то ${X,Y} in R_(alpha+1)$ и
  ${X} in R_(alpha+1)$, откуда ${{X},{X,Y}} subset R_(alpha+1)$, а тогда
  ${{X},{X,Y}} in R_(alpha+2)$.
]
Аналогично доказывается #theorem[
  Если $alpha$ — предельное число, то $R_alpha times R_alpha subset R_alpha$.
] <thm-limit-hierarchy-pairs>

#theorem[
  $R_alpha supset N_alpha$, где $N_alpha$ есть $alpha$-е порядковое число в
  смысле фон Неймана.
] <thm-hierarchy-contains-ordinals>
#proof[
  Если $alpha=0$, то $R_alpha=N_alpha=0$. Если $R_alpha supset N_alpha$, то
  $N_alpha in 2^(R_alpha)=R_(alpha+1)$, а потому ${N_alpha} subset R_(alpha+1)$.
  Так как $N_alpha subset R_alpha$, то
  $N_alpha union {N_alpha} subset R_alpha union R_(alpha+1)=R_(alpha+1)$, т.~е.
  $N_(alpha+1) subset R_(alpha+1)$. Если $alpha$ — предельное порядковое число и
  теорема верна для $xi<alpha$, то
  $N_alpha subset union.big_(xi<alpha) R_xi=R_alpha$, поскольку
  $N_alpha=union.big_(xi<alpha) N_xi$.
]

#theorem[
  Все множества $R_n$ для $n<omega$ конечны, причем $overline(overline(R_0))=0$
  и $overline(overline(R_(n+1)))=2^(overline(overline(R_n)))$; $a_0=aleph_0$.
] <thm-hereditarily-finite-countable>
#proof[
  Первое утверждение следует по индукции из определений. Для доказательства
  второго достаточно показать, что существует взаимно однозначное отображение
  $nu_n$ множества $R_n$ в $N$, причем $nu_(n+1)$ является продолжением
  отображения $nu_n$. Положим $nu_0=0$ и для $X in R_(n+1)$ пусть
  $nu_(n+1) lr((X))=nu_n lr((X))$, если $X in R_n$. Если же $X in R_(n+1)-R_n$,
  то пусть $nu_(n+1) lr((X))=sum_(j<k) 2^(nu_n lr((Y_j)))$, где
  $Y_0,Y_1,dots,Y_(k-1)$ — элементы множества $X$, упорядоченные так, что
  $nu_n lr((Y_(j-1)))<nu_n lr((Y_j))$ для $1<=j<k$. В частности,
  $nu_1 lr((0))=0$ как сумма по пустому множеству. Легко показать, что функция
  $nu_n$ взаимно однозначна и $nu_(n+1)$ — ее продолжение.
]

#theorem[
  $a_(alpha+1)=2^(a_alpha)$; $a_alpha<a_beta$ для $alpha<beta$.
] <thm-power-hierarchy-increasing>
Эта теорема следует из определений и
теоремы~@thm-cumulative-hierarchy-transitive.

#theorem[$a_alpha^2=a_alpha$.] <thm-power-hierarchy-square>
#proof[
  Для $alpha=0$ теорема очевидна. Если она верна для $beta$, а $alpha=beta+1$,
  то она также верна и для $alpha$, поскольку
  $a_alpha=overline(overline(R_(omega+beta+1)))=2^(a_beta)$ и, значит,
  $a_alpha^2=2^(a_beta+a_beta)$, откуда $a_alpha^2=a_alpha$, ибо
  $a_beta<=a_beta+a_beta<=a_beta^2=a_beta$. Если $alpha$ — предельное порядковое
  число, то по теореме~@thm-limit-hierarchy-pairs $a_alpha^2<=a_alpha$, а так
  как $a_alpha^2>=a_alpha$, то $a_alpha^2=a_alpha$.
]

#corollary[
  $a_alpha+a_beta=a_alpha a_beta=a_(max(alpha, beta))$.
] <cor-power-hierarchy-maximum>
Это можно получить из теоремы~@thm-power-hierarchy-square тем же способом, что и
аналогичное утверждение для алефов (см.
стр.~#folio[@cor-aleph-sum-product-maximum]).

#theorem(choice: true)[
  Если $alpha$ — ненулевое предельное порядковое число, то
  $a_alpha=sum_(xi<alpha) a_xi$.
] <thm-power-hierarchy-limit-sum>
#proof[
  С одной стороны,
  $
    a_alpha=overline(overline(union.big_(xi<alpha) R_(omega+xi)))
    <=sum_(xi<alpha) overline(overline(R_(omega+xi)))=sum_(xi<alpha) a_xi.
  $
  С другой стороны, $a_alpha=a_alpha dot a_alpha>=a_alpha dot overline(alpha)$
  по теореме~@thm-hierarchy-contains-ordinals, поскольку
  $overline(overline(N_alpha))=overline(alpha)$. Но так как
  $ a_alpha dot overline(alpha)>=sum_(xi<alpha) a_xi, $
  то теорема доказана в силу теоремы Кантора—Бернштейна.
]
*Замечание.* В теореме~@thm-power-hierarchy-limit-sum используется аксиома
выбора, так как этой аксиомы требует само определение бесконечной суммы
кардинальных чисел. Теперь мы установим некоторые законы возведения в степень
кардинальных чисел $a_xi$.

#theorem[
  Если $alpha<=beta$, то $a_alpha^(a_beta)=a_(beta+1)$.
] <thm-power-hierarchy-large-exponent>
#proof[
  $
    a_(beta+1)=2^(a_beta)<=a_alpha^(a_beta)<=(2^(a_alpha))^(a_beta)
    =2^(a_alpha dot a_beta)=2^(a_beta)=a_(beta+1).
  $
]
#theorem[
  Если $alpha+1>beta$, то $a_(alpha+1)^(a_beta)=a_(alpha+1)$.
] <thm-power-hierarchy-successor-base>
#proof[
  $ a_(alpha+1)^(a_beta)=2^(a_alpha dot a_beta)=2^(a_alpha)=a_(alpha+1). $
]
Чтобы получить полное описание степеней чисел $a_xi$, необходимо иметь еще
выражения для $a_alpha^(a_beta)$, когда $alpha$ — предельное число и
$beta<alpha$. Оказывается, что для таких степеней нет простых выражений.
Некоторые, очень отрывочные сведения о них будут даны в
следствии~@cor-power-hierarchy-powers, а сейчас мы установим связь между
иерархией алефов и иерархией степеней.

#theorem(choice: true)[
  Если $lambda$ — предельное порядковое число $>=0$, то #math.equation(
    block: true,
    numbering: "(1)",
    $aleph_(lambda+n)<=a_(lambda+n)
    quad "для" n=0,1,2,dots.$,
  ) <eq-aleph-below-power-hierarchy>
] <thm-aleph-below-power-hierarchy>
#proof[
  Предположим, что существуют числа $lambda$ и $n$, для которых неравенство
  @eq-aleph-below-power-hierarchy нарушается. Среди этих чисел $lambda$ есть
  наименьшее $lambda_0$. Существует также наименьшее $n_0$, для которого при
  $lambda=lambda_0$ и $n=n_0$ неравенство @eq-aleph-below-power-hierarchy не
  верно. Случай $lambda_0=0$ и $n_0=0$ невозможен, так как
  $aleph_0=frak(a)=a_0$. Покажем, что $n_0=0$. Допустим, что это не так, т.~е.
  $n_0=n_1+1$. Тогда по определению $n_0$
  $ aleph_(lambda_0+n_1)<=a_(lambda_0+n_1), $
  откуда по @eq-hartogs-choice-bound, стр.~#folio[@eq-hartogs-choice-bound],
  $ aleph(aleph_(lambda_0+n_1))<=2^(a_(lambda_0+n_1)) $
  и, следовательно,
  $ aleph(aleph_(lambda_0+n_1))<=a_(lambda_0+n_1+1)=a_(lambda_0+n_0). $
  Но так как $aleph(aleph_(lambda_0+n_1))=aleph_(lambda_0+n_1+1)
  =aleph_(lambda_0+n_0)$ (см. стр.~@pg-hartogs-aleph-successor), то
  $ aleph_(lambda_0+n_0)<=a_(lambda_0+n_0), $
  что противоречит выбору $n_0$. Итак, $n_0=0$. Каждое порядковое число
  $xi<lambda_0$ можно представить в виде $gamma+n$, где $gamma$ — предельное
  число, меньшее $lambda_0$ (теорема~@th-ordinal-limit-finite-tail
  §~@sec-transfinite-sequences гл.~@chapter-well-orders). Тогда по определению
  числа
  $lambda_0$
  $ aleph_xi=aleph_(gamma+n)<=a_(gamma+n)<a_(lambda_0), $
  откуда
  $ sum_(xi<lambda_0) aleph_xi<=overline(lambda_0) dot a_(lambda_0), $
  и по теоремам~@thm-hierarchy-contains-ordinals и @thm-power-hierarchy-square
  $ sum_(xi<lambda_0) aleph_xi<=a_(lambda_0)^2=a_(lambda_0). $
  Так как $aleph_(lambda_0)=sum_(xi<lambda_0) aleph_xi$, то
  $aleph_(lambda_0)<=a_(lambda_0)$, что противоречит выбору $lambda_0$. Таким
  образом, предположение, что существуют такие $lambda$ и $n$, для которых
  @eq-aleph-below-power-hierarchy неверно, ведет к противоречию.
]
Теорема~@thm-aleph-below-power-hierarchy дает для алефов оценку сверху при
помощи степенной иерархии. Оценить числа $a_xi$ при помощи алефов невозможно
даже для $xi=1$. #metadata(none) <pg-powers-aleph-index>
Из теоремы Цермело следует, что для каждого порядкового числа $alpha$ существует
такое порядковое число $pi(alpha)$, что $a_alpha=aleph_(pi(alpha))$. Из аксиом
теории множеств можно получить только отрывочные сведения о числах $pi(alpha)$.
Легко доказывается

#theorem(
  choice: true,
)[$alpha<beta arrow pi(alpha)<pi(beta)$.] <thm-power-aleph-index-increasing>
#theorem(choice: true)[
  Функция $pi$ непрерывна (на каждом множестве вида $W(alpha)$).
] <thm-power-aleph-index-continuous>
#proof[
  Пусть $alpha$ — ненулевое предельное порядковое число и
  $lambda=lim_(xi<alpha) pi(xi)$. В силу теоремы~@thm-aleph-cofinal-sum
  §~@sec-aleph-arithmetic
  $ aleph_lambda=sum_(xi<alpha) aleph_(pi(xi))=sum_(xi<alpha) a_xi=a_alpha, $
  откуда $lambda=pi(alpha)$.
]
Из теоремы~@thm-power-aleph-index-continuous легко вывести #corollary(
  choice: true,
)[
  Если $alpha$ — предельное порядковое число $!=0$, то
  $italic("cf")(alpha)<=pi(alpha)$.
] <cor-power-index-cofinality-bound>
Действительно, пусть $italic("cf")(alpha)=delta$ и $phi$ — такая возрастающая
последовательность типа $omega_delta$, что $alpha=lim_(xi<omega_delta) phi(xi)$.
Тогда
$ pi(alpha)=lim_(xi<omega_delta) pi(phi(xi))=lim_(xi<omega_delta) psi(xi), $
причем суперпозиция $psi=pi compose phi$ также возрастает. Следовательно,
$pi(alpha)>=omega_delta>=delta$.

#theorem(choice: true)[
  Если $pi(gamma+1)$ не является предельным числом, то $pi(gamma+1)>gamma$; если
  $pi(gamma+1)$ — предельное число, то $italic("cf")(pi(gamma+1))>gamma$.
] <thm-successor-power-index-cofinality>
#proof[
  Первое утверждение очевидно, поскольку $pi$ — возрастающая функция. Пусть
  теперь $pi(gamma+1)$ — предельное число и $delta=italic("cf")(pi(gamma+1))$.
  Если $delta<=gamma$, то в силу следствия~@cor-limit-aleph-power-increase
  §~@sec-aleph-powers $aleph_(pi(gamma+1))<aleph_(pi(gamma+1))^(aleph_gamma)$,
  т.~е.
  $
    a_(gamma+1)<a_(gamma+1)^(aleph_gamma)=2^(a_gamma aleph_gamma)
    =2^(a_gamma)=a_(gamma+1),
  $
  что невозможно. Поэтому $delta>gamma$, что и требовалось доказать.
]
С помощью чисел $pi(alpha)$ вычислим степени $a_alpha^(aleph_beta)$, где $alpha$
— предельное порядковое число.

#theorem(choice: true)[
  Если $alpha>0$ — предельное порядковое число, то
  $
    a_alpha^(aleph_beta)=cases(
      a_alpha & "если" beta<italic("cf")(alpha),
      a_(alpha+1) & "если" italic("cf")(alpha)<=beta<=pi(alpha).
    )
  $
] <thm-power-hierarchy-aleph-exponents>
#proof[
  Пусть $beta<italic("cf")(alpha)$. Очевидно, достаточно показать, что
  $a_alpha^(aleph_beta)<=a_alpha$. По теореме~@thm-tarski-power-recursion
  §~@sec-aleph-powers
  $
    aleph_(pi(alpha))^(aleph_beta)=sum_(xi<alpha) aleph_(pi(xi))^(aleph_beta)
    <=sum_(xi<alpha) aleph_(pi(xi+1))^(aleph_beta).
  $
  Последнюю сумму можно разбить на две: к одной $sum'$ отнести числа $xi$, для
  которых $pi(xi+1)<=beta$, а к другой $sum''$ — для которых $beta<pi(xi+1)$. По
  теореме~@thm-aleph-power-large-exponent §~@sec-aleph-powers $xi$-е слагаемое
  суммы $sum'$ равно $2^(aleph_beta)$, и так как
  $aleph_beta<=a_beta<a_(italic("cf")(alpha))<=a_alpha$, то
  $ sum'<=overline(beta) dot a_alpha<=a_beta dot a_alpha=a_alpha. $
  $xi$-е слагаемое суммы $sum''$ равно
  $a_(xi+1)^(aleph_beta)=2^(a_xi dot aleph_beta)
  <=2^(a_xi dot a_(xi+1))=a_(xi+2)$, поскольку
  $aleph_beta<aleph_(pi(xi+1))=a_(xi+1)$. Таким образом,
  $ sum''<=sum_(xi<alpha) a_(xi+2)<=a_alpha dot overline(alpha)=a_alpha, $
  откуда
  $ a_alpha^(aleph_beta)<=a_alpha+a_alpha=a_alpha. $
  Предположим теперь, что $phi$ — возрастающая последовательность типа
  $omega_(italic("cf")(alpha))=gamma$, сходящаяся к $alpha$, и
  $italic("cf")(alpha)<=beta<=pi(alpha)$. Тогда
  $
    a_alpha^(aleph_beta)<=a_alpha^(aleph_(pi(alpha)))=a_alpha^(a_alpha)
    <=2^(a_alpha^2)=a_(alpha+1).
  $
  С другой стороны,
  $
    a_(alpha+1)=2^(a_alpha)=2^(aleph_(pi(alpha)))
    =2^(sum_(xi<gamma) aleph_(pi(phi_xi)))
    =product_(xi<gamma) 2^(aleph_(pi(phi_xi))) \
    =product_(xi<gamma) a_(phi_xi+1)<=a_alpha^(overline(gamma))
    =a_alpha^(aleph_(italic("cf")(alpha)))<=a_alpha^(aleph_beta),
  $
  и теорема доказана.
]

#corollary(choice: true)[
  Если $alpha$ — ненулевое предельное порядковое число, то
  $
    a_alpha^(a_beta)=cases(
      a_alpha & "если" pi(beta)<italic("cf")(alpha),
      a_(alpha+1) & "если" italic("cf")(alpha)<=pi(beta)<=pi(alpha),
      a_(beta+1) & "если" alpha<=beta.
    )
  $
] <cor-power-hierarchy-powers>
Из этого следствия видно, почему нельзя вывести общие формулы для степеней
$a_alpha^(a_beta)$. Мы не знаем характера функции $pi$.
