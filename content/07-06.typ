#import "indexing.typ": ix
#import "statements.typ": ed-note, proof

== Степени порядковых чисел <sec-ordinal-powers>

#block(breakable: false)[
  Определим возведение в степень по трансфинитной индукции:

  #math.equation(block: true, numbering: "(1)", $gamma^0=1,$)
  <eq-ordinal-power-zero>

  #math.equation(
    block: true,
    numbering: "(1)",
    $gamma^(xi+1)=gamma^xi dot gamma,$,
  )
  <eq-ordinal-power-successor>

  #math.equation(
    block: true,
    numbering: "(1)",
    $gamma^lambda=lim_(xi<lambda) gamma^xi quad (gamma>1),$,
  )
  <eq-ordinal-power-limit>
]

где $lambda$ — ненулевое предельное число. При $alpha>0$ полагаем $0^alpha=0$ и
$1^alpha=1$ (см. пример~@example-ordinal-power §~@sec-transfinite-recursion).

Число $gamma^alpha$ называется #ix("Степень", sub: "порядкового числа")
_степенью_ числа $gamma$, $gamma$ — _основанием степени_ и $alpha$ —
_показателем степени_. Непосредственно из определения следует, что степень —
возрастающая функция, т. е.

#math.equation(
  block: true,
  numbering: "(1)",
  $alpha<beta arrow gamma^alpha<gamma^beta, quad gamma>1.$,
)
<eq-ordinal-power-strict-monotonicity>

Докажем, что

#math.equation(
  block: true,
  numbering: "(1)",
  $gamma^(xi+eta)=gamma^xi dot gamma^eta.$,
)
<eq-ordinal-power-addition>

Случаи $gamma=0,1$ проверяются непосредственно. Далее считаем $gamma>1$. Для
данного числа $xi$ пусть $B$ будет множеством тех $zeta in W(eta+1)$, для
которых $gamma^(xi+zeta)=gamma^xi dot gamma^zeta$. Покажем, что если
$zeta<=eta$, то

#math.equation(
  block: true,
  numbering: n => "(*)",
  [#counter(math.equation).update(n => (
      n - 1
    ))$W(zeta) subset B arrow zeta in B.$],
)
<eq-ordinal-power-induction-step>

Возможны три случая: (I) $zeta=0$; (II) $zeta$ — не есть предельное число и
(III) $zeta$ — предельное число $>0$. В случае (I) $zeta in B$, поскольку
$gamma^(xi+0)=gamma^xi=gamma^xi dot 1=gamma^xi dot gamma^0$. В случае (II)
$zeta=zeta_1+1$, где $zeta_1 in W(zeta)$, тогда $zeta_1 in B$ по определению
множества $B$. Тогда $gamma^(xi+zeta_1)=gamma^xi dot gamma^(zeta_1)$, а потому

$
  gamma^(xi+zeta)=gamma^(xi+(zeta_1+1))=gamma^((xi+zeta_1)+1)
  =gamma^(xi+zeta_1) dot gamma=(gamma^xi dot gamma^(zeta_1)) dot gamma = \
  =gamma^xi dot (gamma^(zeta_1) dot gamma)=gamma^xi dot gamma^(zeta_1+1)
  =gamma^xi dot gamma^zeta,
$

откуда $zeta in B$. Наконец, в случае (III) $xi+zeta$ — предельное число,
значит,

$ gamma^(xi+zeta)=lim_(alpha<xi+zeta) gamma^alpha. $

Применяя теорему @th-ordinal-limit-cofinal-substitution
§~@sec-transfinite-sequences к функциям $phi(alpha)=gamma^alpha$ и
$psi(alpha)=xi+alpha$, получаем

$
  lim_(alpha<xi+zeta) gamma^alpha=lim_(alpha<zeta) gamma^(xi+alpha),
  quad "или" quad gamma^(xi+zeta)=lim_(alpha<zeta) gamma^(xi+alpha).
$

Так как $alpha in W(zeta)$ для $alpha<zeta$, то $alpha in B$, т. е.
$gamma^(xi+alpha)=gamma^xi dot gamma^alpha$. Следовательно,

$
  gamma^(xi+zeta)=lim_(alpha<zeta) (gamma^xi dot gamma^alpha)
  =gamma^xi lim_(alpha<zeta) gamma^alpha=gamma^xi dot gamma^zeta,
$

откуда $zeta in B$.

Таким образом, импликация @eq-ordinal-power-induction-step доказана. Из нее по
индукции следует, что $B=W(eta+1)$, т. е. $eta in B$, и равенство
@eq-ordinal-power-addition доказано.

#math.equation(
  block: true,
  numbering: "(1)",
  $(gamma^xi)^eta=gamma^(xi dot eta).$,
)
<eq-ordinal-power-multiplication>

Доказательство аналогично доказательству @eq-ordinal-power-addition. Случаи
$gamma=0,1$ и $xi=0$ непосредственны; далее $gamma>1$, $xi>0$. Пусть $B$ —
множество тех $zeta in W(eta+1)$, для которых $(gamma^xi)^zeta=gamma^(xi zeta)$.
Достаточно показать, что верна импликация @eq-ordinal-power-induction-step.
Рассмотрим, как и раньше, случаи (I)–(III). В случае (I) $zeta in B$, ибо
$(gamma^xi)^0=1=gamma^0=gamma^(xi dot 0)$.

В случае (II) $zeta=zeta_1+1$, причем $(gamma^xi)^(zeta_1)=gamma^(xi zeta_1)$,
откуда

$
  (gamma^xi)^zeta=(gamma^xi)^(zeta_1+1)=(gamma^xi)^(zeta_1) gamma^xi
  =gamma^(xi zeta_1) gamma^xi=gamma^(xi zeta_1+xi)
  =gamma^(xi(zeta_1+1))=gamma^(xi zeta),
$

т. е. $zeta in B$. И, наконец, если $zeta$ — предельное число $>0$, то

$
  (gamma^xi)^zeta=lim_(alpha<zeta) (gamma^xi)^alpha
  =lim_(alpha<zeta) gamma^(xi alpha).
$

В силу теоремы @th-ordinal-limit-cofinal-substitution
§~@sec-transfinite-sequences

$
  lim_(alpha<zeta) gamma^(xi alpha)=lim_(eta<xi zeta) gamma^eta=gamma^(xi zeta),
$

следовательно, $zeta in B$, и равенство @eq-ordinal-power-multiplication
доказано.

#math.equation(block: true, numbering: "(1)", $gamma>1 arrow gamma^xi>=xi.$)
<eq-ordinal-power-dominates-exponent>

Это легко получить из @eq-ordinal-power-strict-monotonicity с помощью теоремы
@th-well-order-increasing-extensive §~@sec-transfinite-induction.

Операция возведения в степень позволяет найти критические числа функции
$p(xi)=alpha dot xi$ при $alpha>1$ (см. §~@sec-ordinal-arithmetic). #metadata((
  kind: "passage",
)) <pg-multiplication-fixed-points>
Критическими числами будут, в частности, все порядковые числа вида
$alpha^(omega+sigma)$, где $sigma$ — произвольное порядковое число.#ed-note[В
  оригинале эти числа объявлены всеми критическими числами. Однако при $alpha=2$
  число $omega dot 3$ критическое, поскольку $2 dot (omega dot 3)=omega dot 3$,
  и не имеет вида $2^(omega+sigma)=omega dot 2^sigma$. Поэтому сохранено
  достаточное условие.] Действительно,

$
  p(alpha^(omega+sigma))=alpha dot alpha^(omega+sigma)
  =alpha^(1+(omega+sigma))=alpha^((1+omega)+sigma)=alpha^(omega+sigma).
$



Согласно @eq-ordinal-power-limit и @eq-ordinal-power-strict-monotonicity,
функция $f(xi)=gamma^xi$ при $gamma>1$ возрастает и непрерывна на каждом
множестве $W(alpha)$ и, значит, по теореме
@th-normal-operation-unbounded-fixed-points §~@sec-transfinite-sequences имеет
критические числа. Согласно этой теореме, их можно получить как пределы
последовательностей $alpha_n$, где $alpha_0$ — произвольное число и
$alpha_(n+1)=gamma^(alpha_n)+1$.

Например, взяв $gamma=omega$, $alpha_0=1$, можно использовать исходную итерацию
без добавления единицы; получим

$
  alpha_1=omega, quad alpha_2=omega^omega, quad alpha_3=omega^(omega^omega), dots
$

Предел этой последовательности

$ epsilon=lim_(n<omega) alpha_n $
<pg-first-epsilon-number>

является наименьшим критическим числом функции $omega^xi$, т. е. наименьшим из
порядковых чисел, для которых

#math.equation(block: true, numbering: "(1)", $omega^epsilon=epsilon.$)
<eq-epsilon-number>

Числа $epsilon$, для которых выполняется @eq-epsilon-number, называются #ix(
  "Порядковое число",
  sub: "эпсилоновое",
)_эпсилоновыми_.

*Упражнения*

+ Пусть $lambda$ — предельное число. Показать, что если функция $phi$ непрерывна
  на множестве $W(lambda)$ и $phi(0)=1$, $phi(1)=gamma>1$,
  $phi(alpha+beta)=phi(alpha) dot phi(beta)$ для $alpha,beta,alpha+beta<lambda$,
  то $phi(xi)=gamma^xi$ для $xi<lambda$.
+ Показать, что если $omega^xi=alpha+beta$ и $beta!=0$, то $beta=omega^xi$.
+ Показать, что для каждого порядкового числа $alpha$ существует эпсилоново
  число, превышающее $alpha$.
