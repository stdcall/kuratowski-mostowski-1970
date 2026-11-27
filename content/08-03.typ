#import "statements.typ": fresh-par
#import "statements.typ": folio
#import "statements.typ": definition, proof, theorem
#import "indexing.typ": ix

== Начальные числа <sec-initial-ordinals>

#ix("Порядковое число", sub: "начальное")
Бесконечное порядковое число $phi$ называется _начальным_, если оно наименьшее
среди порядковых чисел $xi$, для которых $overline(xi)=overline(phi)$, т.~е.
#math.equation(
  block: true,
  numbering: "(1)",
  $gamma<phi arrow overline(gamma)<overline(phi).$,
) <eq-initial-ordinal-characterization>
Например, числа $omega$ и $Omega$ — начальные; мы будем обозначать их $omega_0$
и $omega_1$ в соответствии с обозначением начальных порядковых чисел, которое мы
введем в этом параграфе.
#ix(
  "начальные порядковые числа мощностей 𝔞 и ℵ₁",
  kind: "symbols",
  display: [$omega_0, omega_1$ — начальные порядковые числа мощностей $frak(a)$
    и $aleph_1$],
)

#theorem[
  Для каждого бесконечного кардинального числа $frak(m)$ тип $phi$ множества
  $Z(frak(m))$ (множества всех порядковых чисел $gamma$ мощности $<=frak(m)$)
  является начальным числом.
] <thm-hartogs-type-initial>
В самом деле, так как $xi<gamma in Z(frak(m))$ влечет $xi in Z(frak(m))$, то
$Z(frak(m))=W(phi)$ (см. стр.~#folio[@th-ordinal-initial-class]). Но так как
$phi in.not W(phi)$, то $phi in.not Z(frak(m))$, т.~е.
$not (overline(phi)<=frak(m))$. В силу неравенства $frak(m)>=overline(gamma)$
имеем $overline(phi)>overline(gamma)$, откуда следует
@eq-initial-ordinal-characterization. Аналогично доказывается более общая

#theorem[
  Тип $union.big_(x in X) Z(frak(m)_x)$, где $frak(m)_x>=frak(a)$ для каждого
  $x in X$, является начальным числом ($X$ — произвольное непустое множество).
] <thm-union-hartogs-types-initial>

Для данного начального числа $phi$ обозначим через $P(phi)$ множество начальных
чисел $psi<phi$ и положим
#ix(
  "множество всех начальных порядковых чисел ψ<φ",
  kind: "symbols",
  display: [$P(phi)$ — множество всех начальных порядковых чисел $psi < phi$],
)
#math.equation(
  block: true,
  numbering: "(1)",
  $iota(phi)=overline(P(phi)).$,
) <eq-initial-ordinal-index>
#ix("Индекс начального порядкового числа")
#ix(
  "индекс начального порядкового числа φ",
  kind: "symbols",
  display: [$iota(phi)$ — индекс начального порядкового числа $phi$],
)
#definition[
  Порядковое число $iota(phi)$ называется _индексом_ начального порядкового
  числа $phi$.
] <def-initial-ordinal-index>
#fresh-par[
  Очевидно, что $iota(omega)=0$, $iota(Omega)=1$.
]

#theorem[
  Если $phi$ и $psi$ — начальные числа, причем $psi<phi$, то
  $iota(psi)<iota(phi)$.
] <thm-initial-ordinal-index-increasing>
Действительно, по условию $psi in P(phi)$ и, следовательно, $P(psi)$ — отрезок
множества $P(phi)$, откуда $overline(P(psi))<overline(P(phi))$.

#theorem[
  Различным начальным числам соответствуют различные индексы.
] <thm-initial-ordinal-index-injective>
Теорема~@thm-initial-ordinal-index-injective следует из
теоремы~@thm-initial-ordinal-index-increasing.

#theorem[
  Каждое порядковое число $alpha$ является индексом некоторого начального числа.
] <thm-initial-ordinal-index-surjective>
#proof[
  Предположим, что нет такого начального числа, для которого $alpha$ будет
  индексом. Будем считать $alpha$ наименьшим числом, обладающим этим свойством.
  Покажем, что это противоречит теоремам~@thm-hartogs-type-initial и
  @thm-union-hartogs-types-initial. Действительно, если $alpha=beta+1$, то пусть
  $psi$ — такое начальное число, что $iota(psi)=beta$, и пусть
  $phi=overline(Z(overline(psi)))$. По теореме~@thm-hartogs-type-initial $phi$ —
  начальное число. Более того,
  $
    W(phi)=Z(overline(psi))=W(psi) union {gamma: (overline(gamma)=overline(psi))},
  $
  откуда $P(phi)=P(psi) union {psi}$. Следовательно,
  $iota(phi)=iota(psi)+1=alpha$. Рассмотрим теперь случай, когда $alpha$ —
  предельное число $>0$. По предположению каждому числу $xi<alpha$ соответствует
  одно (и по теореме~@thm-initial-ordinal-index-injective только одно)
  порядковое число $psi_xi$, для которого $iota(psi_xi)=xi$. Пусть
  $phi=overline(union.big_(xi<alpha) Z(overline(psi_xi)))$. По
  теореме~@thm-union-hartogs-types-initial $phi$ — начальное число. Более того,
  $psi_xi in P(phi)$ для $xi<alpha$. Наконец, если $psi in P(phi)$, то
  $psi in Z(overline(psi_xi))$ для некоторого $xi<alpha$, поэтому
  $psi<psi_(xi+1)$, что по теореме~@thm-initial-ordinal-index-increasing дает
  $iota(psi)<xi+1<alpha$. Значит число $psi$ принадлежит последовательности
  ${psi_xi}$, откуда $overline(P(phi))=alpha$, т.~е. $iota(phi)=alpha$.
]

Теорема~@thm-initial-ordinal-index-surjective дает возможность принять
#ix("Порядковое число", sub: ("начальное", "ωα"), display: [$omega_alpha$])
#ix(
  "начальное порядковое число индекса α",
  kind: "symbols",
  display: [$omega_alpha$ — начальное порядковое число, индекс которого равен
    $alpha$],
)
#definition[
  $omega_alpha$ — начальное порядковое число, индекс которого равен $alpha$,
  т.~е. $iota(omega_alpha)=alpha$.
] <def-initial-ordinal-enumeration>
#fresh-par[
  Таким образом, каждому порядковому числу мы поставили в соответствие некоторое
  начальное число. Каждое начальное число получило индекс, а различные начальные
  числа получили различные индексы. Легко доказать справедливость
  теорем~@thm-initial-ordinal-enumeration-increasing–@thm-initial-ordinal-enumeration-continuous.
]

#theorem[
  $(alpha<beta) equiv (omega_alpha<omega_beta) equiv
  (overline(omega_alpha)<overline(omega_beta))$.
] <thm-initial-ordinal-enumeration-increasing>
#theorem[
  $Z(overline(omega_alpha))=W(omega_(alpha+1))$, т.~е.
  $aleph(overline(omega_alpha))=overline(omega_(alpha+1))$ и
  $union.big_(xi<lambda) Z(overline(omega_xi))=W(omega_lambda)$, если $lambda$ —
  ненулевое предельное число.
] <thm-hartogs-initial-successor>
#theorem[
  Если $lambda$ — ненулевое предельное число, то
  $omega_lambda=lim_(xi<lambda) omega_xi$.
] <thm-initial-ordinal-enumeration-continuous>
Таким образом, функция $omega_xi$ непрерывна и потому число $omega_lambda$
конфинально $lambda$.

#theorem[
  Каждое начальное число $alpha$ имеет вид $omega^gamma$ для некоторого $gamma$.
] <thm-initial-ordinal-omega-power>
#proof[
  Для $alpha=0$ имеем $omega_0=omega^1$. Предположим теперь, что $alpha>0$ и
  $omega_alpha=omega^(gamma_1) dot n_1+omega^(gamma_2) dot n_2+dots+omega^(gamma_k) dot n_k$,
  где $gamma_1>gamma_2>dots>gamma_k$. В силу
  теоремы~@th-ordinal-expansion-comparison §~@sec-ordinal-expansions
  гл.~@chapter-well-orders #math.equation(
    block: true,
    numbering: "(1)",
    $omega^(gamma_1)<=omega_alpha<omega^(gamma_1)(n_1+1).$,
  ) <eq-initial-ordinal-cantor-bound>
  Так как $gamma_1!=0$, то $gamma_1=1+delta$ для некоторого $delta$, откуда
  $
    omega^(gamma_1)(n_1+1)=omega^(1+delta)(n_1+1)=omega dot omega^(delta)(n_1+1).
  $
  Мощность порядкового числа $xi eta$ равна мощности числа $eta xi$, поскольку
  первая — мощность множества $W(xi) times W(eta)$, а вторая — мощность
  множества $W(eta) times W(xi)$. Следовательно,
  $
    overline(omega^(gamma_1)(n_1+1))=overline((n_1+1) omega dot omega^delta)
    =overline(omega dot omega^delta)=overline(omega^(gamma_1))
  $
  и по @eq-initial-ordinal-cantor-bound
  $overline(omega_alpha)<=overline(omega^(gamma_1))$. Так как
  $omega^(gamma_1)<=omega_alpha$, то в силу
  @eq-initial-ordinal-characterization
  $ omega_alpha=omega^(gamma_1). $
]

#theorem[
  Каждое предельное порядковое число $lambda!=0$ конфинально начальному числу
  $alpha$ — наименьшему из порядковых чисел, которым конфинально $lambda$.
] <thm-cofinality-initial-ordinal>
#proof[
  Докажем, что наименьшее порядковое число $alpha$, которому конфинально
  $lambda$, является начальным числом. Пусть $gamma<alpha$. Достаточно доказать
  (см. @eq-initial-ordinal-characterization), что
  $overline(gamma)!=overline(alpha)$. Предположим противное, т.~е. что
  $overline(gamma)=overline(alpha)$. Тогда существует последовательность $phi$
  типа $gamma$, которая принимает в качестве значений все числа $xi<alpha$,
  т.~е. $alpha=lim_(xi<gamma) phi(xi)$. Отсюда по
  теореме~@th-arbitrary-limit-cofinality §~@sec-transfinite-recursion
  (гл.~@chapter-well-orders) следует, что число $alpha$ конфинально некоторому
  числу $beta<=gamma$, а тогда $lambda$ конфинально $beta$, что противоречит
  определению числа $alpha$.
]

#ix(
  "наименьший индекс начального числа, которому конфинально α",
  kind: "symbols",
  display: [$italic("cf")(alpha)$ — наименьшее из чисел $xi$, для которых
    предельное порядковое число $alpha$ конфинально $omega_xi$],
)
Для каждого предельного числа $alpha!=0$ обозначим через $italic("cf")(alpha)$
такое наименьшее число $xi$, что $alpha$ конфинально $omega_xi$. Например,
$
  italic("cf")(omega)=0, quad italic("cf")(Omega)=1, quad
  italic("cf")(omega_omega)=0, quad italic("cf")(omega_Omega)=1.
$
Очевидно, что для каждого ненулевого предельного числа $alpha$ #math.equation(
  block: true,
  numbering: "(1)",
  $italic("cf")(omega_alpha)<=alpha quad "и" quad italic("cf")(alpha)<=alpha,$,
) <eq-cofinality-index-bound>
поскольку $alpha<=omega_alpha$ и, значит, $alpha$ конфинально $omega_xi$ для
некоторого $xi<=alpha$. В §~@sec-aleph-arithmetic мы докажем
(теорема~@thm-successor-aleph-regular), что #math.equation(
  block: true,
  numbering: "(1)",
  $italic("cf")(omega_(alpha+1))=alpha+1.$,
) <eq-successor-initial-cofinality>
