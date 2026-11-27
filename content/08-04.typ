#import "statements.typ": corollary, proof, statement, theorem
#import "indexing.typ": ix

== Алефы и их арифметика <sec-aleph-arithmetic>

#ix("Алеф")
_Алефами_ называются мощности вполне упорядоченных бесконечных множеств, т.~е.
мощности порядковых чисел $>=omega$. По аксиоме выбора каждое бесконечное
кардинальное число есть алеф (следствие~@th-zermelo-well-ordering
§~@sec-zermelo-well-ordering гл.~@chapter-well-orders). Но многие теоремы об
алефах можно доказать без аксиомы выбора, в частности закон трихотомии. Для
каждого порядкового числа $alpha$ обозначим
#ix(
  "мощность начального числа индекса α",
  kind: "symbols",
  display: [$aleph_alpha$ — мощность начального числа индекса $alpha$],
)
$
  aleph_alpha=overline(omega_alpha), quad "т. е." quad
  aleph_alpha=overline(overline(W(omega_alpha))).
$
В частности, $aleph_0=frak(a)$, $aleph_1=overline(Omega)$
(определение~@def-aleph-one §~@sec-countable-ordinals). По
теореме~@thm-hartogs-initial-successor §~@sec-initial-ordinals #metadata((
  kind: "passage",
)) <pg-hartogs-aleph-successor>
$ aleph(aleph_alpha)=aleph_(alpha+1). $

#theorem[
  Если $alpha<beta$, то $aleph_alpha<aleph_beta$.
] <thm-aleph-enumeration-increasing>
Эта теорема вытекает из теоремы~@thm-initial-ordinal-enumeration-increasing
§~@sec-initial-ordinals.

#theorem[
  Если $frak(a)<=frak(m)<=aleph_alpha$, то $frak(m)$ — алеф.
] <thm-infinite-below-aleph-is-aleph>
Действительно, если $frak(a)<=frak(m)<=aleph_alpha$, то $frak(m)$ — мощность
вполне упорядоченного бесконечного множества.

#theorem[
  Кардинальное число $aleph_(alpha+1)$ непосредственно следует за $aleph_alpha$,
  т.~е. между $aleph_alpha$ и $aleph_(alpha+1)$ нет кардинального числа.
] <thm-successor-aleph-no-intermediate>
#proof[
  Если $aleph_alpha<frak(m)<aleph_(alpha+1)$, то $frak(m)$ — мощность
  подмножества множества $W(omega_(alpha+1))$, т.~е. некоторого вполне
  упорядоченного бесконечного множества. Следовательно, $frak(m)$ — алеф:
  $frak(m)=aleph_beta$. По теореме~@thm-aleph-enumeration-increasing
  $alpha<beta<alpha+1$, что невозможно.
]
Аналогично доказывается #theorem[
  Если $alpha$ — ненулевое предельное порядковое число и $aleph_xi<frak(m)$ для
  каждого $xi<alpha$, то $not (frak(m)<aleph_alpha)$.
] <thm-limit-aleph-no-intermediate>
Теоремы~@thm-successor-aleph-no-intermediate и @thm-limit-aleph-no-intermediate
показывают, что иерархия алефов в некотором смысле полна: между алефами нельзя
вставить новые кардинальные числа.

#theorem(note: [
  #ix("Гессенберг", kind: "names")
  Впервые эту теорему доказал Гессенберг @bib:Hessenberg1906, стр.~593.
])[
  $aleph_alpha^2=aleph_alpha$ для каждого $alpha$.
] <thm-aleph-square>
#proof[
  Пусть $xi<omega_alpha$ и $eta<omega_alpha$, причем $xi!=0$ или $eta!=0$.
  Разлагая числа $xi$ и $eta$ по основанию $omega$
  (теорема~@th-ordinal-base-expansion-unique §~@sec-ordinal-expansions
  гл.~@chapter-well-orders) и добавляя, где необходимо, члены с коэффициентами,
  равными $0$, представляем $xi$ и $eta$ единственным образом в виде
  #math.equation(
    block: true,
    numbering: "(1)",
    $
      xi=omega^(gamma_1) m_1+omega^(gamma_2) m_2+dots+omega^(gamma_k) m_k, \
      eta=omega^(gamma_1) n_1+omega^(gamma_2) n_2+dots+omega^(gamma_k) n_k,
    $,
  ) <eq-aleph-square-joint-expansion>
  где $gamma_1>gamma_2>dots>gamma_k$ и для каждого $i<=k$ либо $m_i>0$, либо
  $n_i>0$. По теореме~@thm-initial-ordinal-omega-power §~@sec-initial-ordinals
  найдется такое число $lambda$, что $omega_alpha=omega^lambda$. Так как
  $xi<omega_alpha$ и $eta<omega_alpha$, то из формул
  @eq-aleph-square-joint-expansion получаем $lambda>gamma_1$. Пусть
  $Phi(0, 0)=0$ и #math.equation(
    block: true,
    numbering: "(1)",
    $Phi(xi, eta)=omega^(gamma_1) J(m_1,n_1)+dots+omega^(gamma_k) J(m_k,n_k).$,
  ) <eq-aleph-square-pairing>
  Тем самым мы поставили в соответствие каждой паре чисел $xi$, $eta$, меньших
  $omega_alpha$, число $Phi(xi, eta)$, которое тоже меньше $omega_alpha$ (так
  как $gamma_1<lambda$), причем #math.equation(
    block: true,
    numbering: "(1)",
    $[Phi(xi, eta)=Phi(zeta, tau)] arrow (xi=zeta) and (eta=tau).$,
  ) <eq-aleph-square-injective>
  В самом деле, если $Phi(xi, eta)=0=Phi(zeta, tau)$, то $xi=eta=0=zeta=tau$.
  Если же $Phi(xi, eta)=Phi(zeta, tau)>0$, то $xi>0$ или $eta>0$ и $zeta>0$ или
  $tau>0$. Пусть разложения чисел $zeta$ и $tau$ имеют вид #math.equation(
    block: true,
    numbering: "(1)",
    $
      zeta=omega^(delta_1) p_1+omega^(delta_2) p_2+dots+omega^(delta_h) p_h, \
      tau=omega^(delta_1) q_1+omega^(delta_2) q_2+dots+omega^(delta_h) q_h,
    $,
  ) <eq-aleph-square-second-expansion>
  где для каждого $i<=h$ либо $p_i>0$, либо $q_i>0$. Тогда #math.equation(
    block: true,
    numbering: "(1)",
    $Phi(zeta, tau)=omega^(delta_1) J(p_1,q_1)+dots+omega^(delta_h) J(p_h,q_h).$,
  ) <eq-aleph-square-second-pairing>
  Так как все коэффициенты в разложениях @eq-aleph-square-pairing и
  @eq-aleph-square-second-pairing положительны, то в силу единственности
  разложений по данному основанию
  $
    h=k, quad gamma_i=delta_i, quad J(m_i,n_i)=J(p_i,q_i)
    quad "для" i=1,2,dots,k.
  $
  Тогда $m_i=p_i$ и $n_i=q_i$ для $i<=k$ и из разложений
  @eq-aleph-square-joint-expansion и @eq-aleph-square-second-expansion получаем
  $xi=zeta$ и $eta=tau$. Импликация @eq-aleph-square-injective доказана.
  Наконец, каждое число $theta<omega_alpha$ будет значением функции $Phi$.
  Действительно, если
  $
    theta=omega^(gamma_1) dot r_1+omega^(gamma_2) dot r_2+dots+omega^(gamma_k) r_k,
  $
  где $r_1,r_2,dots,r_k$ положительны, то достаточно в качестве $xi$ и $eta$
  взять порядковые числа @eq-aleph-square-joint-expansion, причем $m_i=K(r_i)$ и
  $n_i=L(r_i)$ для $i=1,2,dots,k$. Если же $theta=0$, то достаточно взять
  $xi=eta=0$. Таким образом, функция $Phi$ устанавливает взаимно однозначное
  соответствие между элементами множества $W(omega_alpha)$ и упорядоченными
  парами его элементов, откуда следует, что множества $W(omega_alpha)$ и
  $W(omega_alpha) times W(omega_alpha)$ равномощны, а это и требовалось
  доказать.
]

#corollary[
  $aleph_alpha+aleph_beta=aleph_(max(alpha, beta))=aleph_alpha aleph_beta$, где
  $max(alpha, beta)=alpha$, если $alpha>=beta$, и $max(alpha, beta)=beta$, если
  $beta>alpha$.
] <cor-aleph-sum-product-maximum>
#proof[
  Пусть $max(alpha, beta)=alpha$. Тогда $aleph_beta<=aleph_alpha$ и
  $
    aleph_alpha<=aleph_alpha+aleph_beta<=aleph_alpha+aleph_alpha
    <=2aleph_alpha<=aleph_alpha aleph_alpha=aleph_alpha,
  $
  $
    aleph_alpha<=aleph_alpha dot aleph_beta<=aleph_alpha dot aleph_alpha=aleph_alpha,
  $
  и следствие доказано в силу теоремы Кантора—Бернштейна.
]

#theorem[
  $overline(overline(W(omega_(alpha+1))-W(omega_alpha)))=aleph_(alpha+1)$.
] <thm-successor-aleph-tail-cardinality>
#proof[
  Пусть $W(omega_(alpha+1))=A$ и $W(omega_alpha)=B$. Разность $A-B$ будет вполне
  упорядоченным множеством. Эта разность бесконечна: иначе присоединение
  конечного множества к $B$ не изменило бы его бесконечной мощности и дало бы
  $aleph_(alpha+1)=aleph_alpha$. Поэтому ее мощность будет алефом, который мы
  обозначим через $aleph_gamma$. Так как $A=(A-B) union B$, то
  $aleph_(alpha+1)=aleph_gamma+aleph_alpha=aleph_(max(gamma, alpha))$, откуда
  $alpha+1=max(gamma, alpha)$. Но так как $alpha<alpha+1$, то $gamma=alpha+1$.
]

#statement([Лемма], choice: true)[
  $overline(overline(union.big_(t in T) F_t))<=sum_(t in T) overline(overline(F_t))$,
  где $F$ — произвольная функция, принимающая в качестве значений множества.
] <lemma-union-cardinality-below-sum>
Действительно, #math.equation(
  block: true,
  numbering: "(1)",
  $sum_(t in T) overline(overline(F_t))
  =overline(overline({chevron.l t,x chevron.r: (t in T) and (x in F_t)})),$,
) <eq-tagged-union-cardinality>
а множество $union.big_(t in T) F_t$ можно получить из
${chevron.l t,x chevron.r: (t in T) and (x in F_t)}$ с помощью функции $f$,
определенной формулой $f(chevron.l t,x chevron.r)=x$, и поэтому его мощность не
превосходит мощности последнего множества (теорема~@thm-image-cardinality-bound
§~@sec-cardinal-inequalities гл.~@chapter-cardinal-numbers).

#theorem(choice: true)[
  $italic("cf")(omega_(alpha+1))=alpha+1$.
] <thm-successor-aleph-regular>
#proof[
  Пусть $beta=italic("cf")(omega_(alpha+1))$. Тогда порядковое число
  $omega_(alpha+1)$ конфинально $omega_beta$, т.~е. существует трансфинитная
  последовательность $phi$ типа $omega_beta$, предел которой равен
  $omega_(alpha+1)$. Отсюда следует, что если $xi<omega_(alpha+1)$, то найдется
  такое порядковое число $zeta<omega_beta$, что $xi<phi(zeta)$, а это значит,
  что #math.equation(
    block: true,
    numbering: "(1)",
    $W(omega_(alpha+1)) subset union.big_(zeta<omega_beta) W(phi(zeta)).$,
  ) <eq-successor-aleph-cofinal-cover>
  Так как $overline(overline(W(omega_beta)))=aleph_beta$ и для каждого
  $zeta<omega_beta$ $overline(overline(W(phi(zeta))))<aleph_(alpha+1)$, т.~е.
  $overline(overline(W(phi(zeta))))<=aleph_alpha$, то в силу
  леммы~@lemma-union-cardinality-below-sum и теоремы~@thm-cardinal-sum-bound
  гл.~@chapter-cardinal-numbers с учетом @eq-successor-aleph-cofinal-cover
  получаем
  $
    aleph_(alpha+1)=overline(overline(W(omega_(alpha+1))))
    <=overline(overline(union.big_(zeta<omega_beta) W(phi(zeta))))
    <=sum_(zeta<omega_beta) overline(overline(W(phi(zeta))))
    <=aleph_beta dot aleph_alpha=aleph_(max(alpha, beta)).
  $
  Следовательно, $alpha+1<=max(alpha, beta)$ и, значит, $alpha+1<=beta$, но так
  как одновременно $italic("cf")(omega_(alpha+1))<=alpha+1$, или $beta<=alpha+1$
  (см. @eq-cofinality-index-bound §~@sec-initial-ordinals), то $beta=alpha+1$.
]

#theorem(choice: true)[
  Для произвольного $alpha$ #math.equation(
    block: true,
    numbering: "(1)",
    $sum_(xi<=alpha) aleph_xi=aleph_alpha.$,
  ) <eq-aleph-inclusive-sum>
] <thm-aleph-inclusive-sum>
#proof[
  Так как $(xi<=alpha) arrow aleph_xi<=aleph_alpha$ и
  $overline(overline({xi: xi<=alpha}))<=aleph_alpha$, то по
  теореме~@thm-cardinal-sum-bound §~@sec-generalized-cardinal-sums
  гл.~@chapter-cardinal-numbers
  $ sum_(xi<=alpha) aleph_xi<=aleph_alpha dot aleph_alpha=aleph_alpha, $
  откуда следует @eq-aleph-inclusive-sum, поскольку
  $ aleph_alpha<=sum_(xi<=alpha) aleph_xi. $
]

#theorem(choice: true)[
  Если $alpha=beta+1$, то #math.equation(
    block: true,
    numbering: "(1)",
    $sum_(xi<alpha) aleph_xi=aleph_beta.$,
  ) <eq-aleph-successor-sum>
  Если же $alpha$ — предельное порядковое число $>0$, то #math.equation(
    block: true,
    numbering: "(1)",
    $sum_(xi<alpha) aleph_xi=aleph_alpha.$,
  ) <eq-aleph-limit-sum>
] <thm-aleph-strict-sum>
#proof[
  Пусть $alpha=beta+1$. Тогда $(xi<alpha) equiv (xi<=beta)$ и по
  @eq-aleph-inclusive-sum
  $ sum_(xi<alpha) aleph_xi=sum_(xi<=beta) aleph_xi=aleph_beta. $
  Пусть теперь $alpha$ — предельное число. Тогда
  $ W(omega_alpha)=union.big_(xi<alpha) W(omega_xi). $
  Следовательно (см. лемму~@lemma-union-cardinality-below-sum),
  $
    aleph_alpha=overline(overline(W(omega_alpha)))
    =overline(overline(union.big_(xi<alpha) W(omega_xi)))
    <=sum_(xi<alpha) overline(overline(W(omega_xi)))=sum_(xi<alpha) aleph_xi,
  $
  откуда получаем равенство @eq-aleph-limit-sum, так как по
  @eq-aleph-inclusive-sum
  $ sum_(xi<alpha) aleph_xi<=aleph_alpha. $
]
Аналогично доказывается более общая #theorem(choice: true)[
  Если $alpha$ — ненулевое предельное порядковое число, $phi$ — возрастающая
  трансфинитная последовательность типа $alpha$ и
  $lambda=lim_(xi<alpha) phi(xi)$, то
  $ sum_(xi<alpha) aleph_(phi(xi))=aleph_lambda. $
] <thm-aleph-cofinal-sum>

*Замечание.* Интересно, что $aleph_1$ и вообще любой алеф $aleph_n$ можно
определить без помощи понятий кардинальных и порядковых чисел. Чтобы
сформулировать соответствующую теорему, назовем множество $A$, содержащееся в
декартовом произведении $X^n=X times X times dots times X$, _конечным в
направлении $k$-й оси_, если для каждого элемента
$(x_1,dots,x_(k-1),x_(k+1),dots,x_n)$ из $X^(n-1)$ множество
$ {x_k: (x_1,dots,x_(k-1),x_k,x_(k+1),dots,x_n) in A} $
конечно (другими словами, каждая прямая, параллельная $k$-й оси, пересекает $A$
в конечном числе точек).

#theorem(note: [

  Теорема~@thm-finite-axis-aleph-characterization принадлежит #ix(
    "Серпинский",
    kind: "names",
  )Серпинскому @bib:Sierpinski1951a, см. также #ix(
    "Куратовский К.",
    kind: "names",
  )Куратовский @bib:Kuratowski1951. Дальнейшие обобщения дает #ix(
    "Сикорский",
    kind: "names",
  )Сикорский @bib:Sikorski1951.
])[
  Для того чтобы множество $X$ имело мощность $<=aleph_n$ ($n$ — конечное число
  $>=0$), необходимо и достаточно, чтобы $X^(n+2)$ можно было представить в виде
  $A_1 union dots union A_(n+2)$, где множество $A_k$ конечно в направлении
  $k$-й оси.
] <thm-finite-axis-aleph-characterization>
