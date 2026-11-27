#import "statements.typ": example
#import "indexing.typ": ix
#import "statements.typ": definition, ed-note, proof, theorem
#let least = math.op("min", limits: true)
#let nsum = math.op("(+)")
#let nprod = math.op("(·)")

== Разложения порядковых чисел по произвольному основанию <sec-ordinal-expansions>

Возведение в степень можно использовать для представления порядковых чисел в
виде, напоминающем представление натуральных чисел в десятичной системе. Сначала
докажем вспомогательную теорему.

#theorem[
  Если $gamma>1$ и $1<=alpha<gamma^xi$, то существуют такие $eta$, $beta$ и
  $rho$, что

  $
    alpha=gamma^eta beta+rho, quad 0<=eta<xi, quad beta<gamma, quad rho<gamma^eta.
  $
]
<th-ordinal-leading-term>

#proof[
  Пусть $zeta$ — наименьшее из порядковых чисел, для которых $alpha<gamma^zeta$.
  Очевидно, что $0<zeta<=xi$. Если бы число $zeta$ было предельным, то было бы
  $gamma^zeta=lim_(lambda<zeta) gamma^lambda$ и $gamma^lambda<=alpha$ для
  $lambda<zeta$. Отсюда $gamma^zeta<=alpha$, что противоречит определению числа
  $zeta$. Значит, $zeta=eta+1$, где

  $ 0<=eta<xi, quad gamma^eta<=alpha<gamma^(eta+1). $

  По теореме @th-ordinal-division §~@sec-ordinal-arithmetic существуют такие
  порядковые числа $beta$ и $rho$, что

  $ alpha=gamma^eta beta+rho, quad rho<gamma^eta. $

  Если $beta>=gamma$, то $alpha>=gamma^eta gamma+rho>=gamma^(eta+1)$, что
  невозможно. Следовательно, $beta<gamma$ и тогда $beta$, $eta$ и $rho$
  удовлетворяют всем условиям теоремы.
]

#theorem[
  Если $gamma>1$, $1<=alpha<gamma^eta$, то существуют такое натуральное число
  $n$ и такие последовательности $beta_1,beta_2,dots,beta_n$ и
  $eta_1,eta_2,dots,eta_n$, что

  #math.equation(
    block: true,
    numbering: "(1)",
    $alpha=gamma^(eta_1) beta_1+gamma^(eta_2) beta_2+dots+gamma^(eta_n) beta_n,$,
  )
  <eq-ordinal-base-expansion>

  #math.equation(
    block: true,
    numbering: "(1)",
    $eta>eta_1>eta_2>dots>eta_n, quad 0<beta_i<gamma quad "для" i=1,2,dots,n.$,
  )
  <eq-ordinal-expansion-conditions>
]
<th-ordinal-base-expansion-exists>

#proof[
  Теорема доказывается так же, как теорема @th-ordinal-euclidean-algorithm
  §~@sec-ordinal-arithmetic. Определяем по индукции последовательности $phi$,
  $psi$, $theta$ так, что

  $
    phi_0=alpha, quad psi_0=least_xi (alpha<gamma^xi), quad theta_0=0, \
    phi_j=gamma^(psi_(j+1)) theta_(j+1)+phi_(j+1), \
    phi_(j+1)<gamma^(psi_(j+1)), quad psi_(j+1)<psi_j, quad theta_(j+1)<gamma,
    quad "если" phi_j!=0, \
    phi_(j+1)=psi_(j+1)=theta_(j+1)=0, quad "если" phi_j=0.
  $

  Такие последовательности существуют в силу теоремы об определении по индукции
  и теоремы @th-ordinal-leading-term. Очевидно, что $phi_j=0$, начиная с
  некоторого $j$.

  Обозначим $n^*=least_j (phi_j=0)$, $n=n^*$, и пусть $eta_j=psi_j$,
  $beta_j=theta_j$ для $1<=j<=n^*$.
]

Формула @eq-ordinal-base-expansion для чисел $beta_j$ и $eta_j$, удовлетворяющих
условиям @eq-ordinal-expansion-conditions, называется #ix(
  "Разложение",
  sub: "порядкового числа по основанию γ",
)_разложением числа $alpha$ по основанию $gamma$_. Числа $beta_j$ называются
#ix("Цифра разложения порядкового числа")_цифрами_, а числа $eta_j$ — #ix(
  "Показатель степени разложения порядкового числа",
)_показателями степеней_ этого разложения.

Если $gamma=2$, то все цифры равны 0 или 1 (причем можно опускать слагаемые, в
которых цифры равны 0). Если $gamma=omega$, то цифрами будут все натуральные
числа.

*Примеры.* $alpha=omega^2+omega dot 5+9$ является разложением числа $alpha$ по
основанию $omega$. Чтобы разложить то же число по основанию 2, достаточно
заметить, что $omega=lim_(n<omega) 2^n=2^omega$. Тогда
$omega^2=(2^omega)^2=2^(omega dot 2)$, $omega dot 5=2^(omega+2)+2^omega$, откуда

$ omega^2+omega dot 5+9=2^(omega dot 2)+2^(omega+2)+2^omega+2^3+2^0. $

Тем же способом получаем

$ omega^omega=2^(omega^2). $

Для эпсилоновых чисел разложением по основанию $omega$ будет
$epsilon=omega^epsilon$, и представить их в виде @eq-ordinal-base-expansion с
$gamma=omega$ и показателями степеней, меньшими их самих, невозможно.

Два числа, представленные в виде @eq-ordinal-base-expansion, можно сравнивать по
величине благодаря следующей теореме.

#theorem[
  Если $eta>xi_1>dots>xi_p$ и $gamma>theta_n$ для $n<=p$, то

  $
    gamma^eta>gamma^(xi_1) theta_1+gamma^(xi_2) theta_2+dots+gamma^(xi_p) theta_p.
  $
]
<th-ordinal-lower-terms-bound>

#proof[
  По условию $eta>=xi_1+1$ и $gamma-theta_1>0$, откуда

  $
    gamma^eta>=gamma^(xi_1) gamma
    =gamma^(xi_1) theta_1+gamma^(xi_1)(gamma-theta_1)
    >=gamma^(xi_1) theta_1+gamma^(xi_1).
  $

  Так как $gamma^(xi_1)>=gamma^(xi_2) gamma$, то
  $gamma^(xi_1)>=gamma^(xi_2) theta_2+gamma^(xi_2)$, а потому

  $ gamma^eta>=gamma^(xi_1) theta_1+gamma^(xi_2) theta_2+gamma^(xi_2). $

  Повторяя этот процесс $p$ раз, получаем

  $
    gamma^eta>=gamma^(xi_1) theta_1+gamma^(xi_2) theta_2+dots+gamma^(xi_p) theta_p+gamma^(xi_p),
  $

  а так как $gamma^(xi_p)>0$, то теорема доказана.
]

#theorem[
  Если

  $
    alpha=gamma^(eta_1) beta_1+dots+gamma^(eta_(i-1)) beta_(i-1)+gamma^(eta_i) beta_i+dots+gamma^(eta_n) beta_n, \
    zeta=gamma^(eta_1) beta_1+dots+gamma^(eta_(i-1)) beta_(i-1)+gamma^(xi_i) theta_i+dots+gamma^(xi_p) theta_p,
  $

  где

  $
    eta_1>eta_2>dots>eta_n, quad eta_(i-1)>xi_i>dots>xi_p, \
    0<beta_1,dots,beta_n<gamma, quad 0<theta_i,dots,theta_p<gamma
  $

  и $gamma^(eta_i) beta_i!=gamma^(xi_i) theta_i$, то

  $ (alpha>zeta) equiv (eta_i>xi_i) or [(eta_i=xi_i) and (beta_i>theta_i)]. $
]
<th-ordinal-expansion-comparison>

#proof[
  Пусть $eta_i>xi_i$. По теореме @th-ordinal-lower-terms-bound

  $
    gamma^(eta_i) beta_i+dots+gamma^(eta_n) beta_n>=gamma^(eta_i)
    >gamma^(xi_i) theta_i+gamma^(xi_(i+1)) theta_(i+1)+dots+gamma^(xi_p) theta_p,
  $

  откуда $alpha>zeta$, так как по @eq-ordinal-addition-right-strict
  §~@sec-ordinal-arithmetic

  $
    alpha=gamma^(eta_1) beta_1+dots+gamma^(eta_(i-1)) beta_(i-1)+gamma^(eta_i) beta_i+dots+gamma^(eta_n) beta_n> \
    >gamma^(eta_1) beta_1+dots+gamma^(eta_(i-1)) beta_(i-1)+gamma^(xi_i) theta_i+dots+gamma^(xi_p) theta_p=zeta.
  $

  Пусть теперь $eta_i=xi_i$ и $beta_i>theta_i$. По теореме
  @th-ordinal-lower-terms-bound

  $
    gamma^(eta_i)(beta_i-theta_i)>=gamma^(eta_i)
    >gamma^(xi_(i+1)) theta_(i+1)+dots+gamma^(xi_p) theta_p,
  $

  откуда

  $
    gamma^(eta_i) theta_i+gamma^(eta_i)(beta_i-theta_i)
    >gamma^(xi_i) theta_i+gamma^(xi_(i+1)) theta_(i+1)+dots+gamma^(xi_p) theta_p,
  $

  или

  $
    gamma^(eta_i) beta_i>gamma^(xi_i) theta_i+gamma^(xi_(i+1)) theta_(i+1)+dots+gamma^(xi_p) theta_p.
  $

  Тогда тем более

  $
    gamma^(eta_i) beta_i+dots+gamma^(eta_n) beta_n>gamma^(xi_i) theta_i+dots+gamma^(xi_p) theta_p,
  $

  откуда $alpha>zeta$.

  И, наконец, если либо $eta_i<xi_i$, либо $eta_i=xi_i$ и $beta_i<theta_i$, то с
  помощью аналогичных рассуждений получаем $alpha<zeta$, и теорема доказана.
]

Эта теорема показывает, что разложения порядковых чисел обладают такими же
свойствами, как разложения натуральных чисел по произвольному основанию.
Сравнивая два числа по величине, принимают во внимание первые неравные слагаемые
их разложений и сравнивают показатели степеней. Если показатели равны,
сравнивают коэффициенты.

#theorem[Разложение порядкового числа по данному основанию единственно.]
<th-ordinal-base-expansion-unique>

#proof[
  По теореме @th-ordinal-expansion-comparison, если

  $
    gamma^(eta_1) beta_1+dots+gamma^(eta_n) beta_n=gamma^(xi_1) theta_1+dots+gamma^(xi_p) theta_p, \
    eta_1>dots>eta_n, quad xi_1>dots>xi_p, \
    0<beta_1,dots,beta_n<gamma, quad 0<theta_1,dots,theta_p<gamma,
  $

  то $n=p$ и $eta_k=xi_k$, $beta_k=theta_k$ для $k<=n$.
]

Теорема @th-ordinal-expansion-comparison позволяет установить связь между
понятием степени порядковых чисел, введенным в §~@sec-ordinal-powers, и понятием
антилексикографического порядка, введенным в §~@sec-lexicographic-order
гл.~@chapter-linear-orders.

#theorem[
  Степень $gamma^eta$ представляет собой порядковый тип множества функций,
  принадлежащих антилексикографически упорядоченному множеству
  $W(gamma)^(W(eta))$ и отличных от нуля лишь в конечном числе точек. При этом
  сравнивается наибольшая координата, в которой функции различны.#ed-note[При
    лексикографическом порядке, напечатанном в оригинале, функции $e_n$
    единичного носителя ${n}$ из $W(2)^(W(omega))$ образуют убывающий ряд
    $e_0>e_1>dots$. Поэтому тот порядок не вполне упорядочен.]
]
<th-ordinal-power-finite-support>


#proof[
  Случаи $gamma=0,1$ непосредственны; далее $gamma>1$. Согласно теореме
  @th-ordinal-predecessors-type §~@sec-ordinal-numbers,
  $gamma^eta=overline(W(gamma^eta))$. Каждому числу $alpha in W(gamma^eta)$
  соответствует единственное разложение

  $ gamma^(eta_1) beta_1+dots+gamma^(eta_n) beta_n, $

  где $eta>eta_1>dots>eta_n$ и $0<beta_1,dots,beta_n<gamma$. При $alpha=0$
  разложение пусто. Этому разложению в свою очередь можно сопоставить функцию
  $f_alpha in W(gamma)^(W(eta))$, заданную равенствами

  $
    f_alpha lr((eta_i))=beta_i quad "для" i=1,2,dots,n, \
    f_alpha lr((xi))=0 quad "для" xi!=eta_1,eta_2,dots,eta_n.
  $

  Обратно, каждой функции $g in W(gamma)^(W(eta))$, отличной от нуля лишь в
  конечном числе точек, соответствует порядковое число $alpha in W(gamma^eta)$,
  для которого $g=f_alpha$.

  Наконец, из теоремы @th-ordinal-expansion-comparison следует, что при
  антилексикографическом порядке в множестве $W(gamma)^(W(eta))$ элемент
  $f_alpha$ предшествует элементу $f_zeta$ тогда и только тогда, когда
  $alpha<zeta$.
]

В качестве другого применения разложений вида @eq-ordinal-base-expansion
установим характеристическое свойство степеней числа $omega$.

#definition(numbered: false)[
  Порядковое число $rho$ называется _остатком_ числа $alpha$, если $rho!=0$ и
  существует такое порядковое число $sigma$, что $alpha=sigma+rho$.
]
<def-nonzero-ordinal-remainder>

#theorem[
  Для того чтобы каждый остаток числа $alpha!=0$ равнялся $alpha$, необходимо и
  достаточно, чтобы число $alpha$ было степенью числа $omega$.
]
<th-additively-indecomposable-ordinals>

#proof[
  Если каждый остаток числа $alpha$ равен $alpha$, то в разложении

  $ alpha=omega^(eta_1) beta_1+omega^(eta_2) beta_2+dots+omega^(eta_n) beta_n $

  $n=1$ и $beta_1=1$, т. е. $alpha=omega^(eta_1)$.

  Обратно, пусть $alpha=omega^beta$ и $rho$ — остаток числа $alpha$. Для
  некоторого числа $sigma$

  #math.equation(
    block: true,
    numbering: "(1)",
    $alpha=sigma+rho quad "и" quad sigma<alpha, quad "т. е." sigma<omega^beta.$,
  )
  <eq-additive-indecomposability-remainder>

  Если $sigma=0$, то сразу $rho=alpha$; далее $sigma>0$. Разложим $sigma$ по
  основанию $omega$:

  $ sigma=omega^eta n+omega^(eta_1) n_1+dots+omega^(eta_k) n_k. $

  Тогда $eta<beta$, т. е. $eta+1<=beta$. Обозначим
  $tau=omega^beta-omega^(eta+1)$. Получаем

  $
    omega^beta<=sigma+omega^beta<=omega^(eta)(n+1)+omega^beta
    =omega^(eta)(n+1)+omega^(eta+1)+tau= \
    =omega^(eta)(n+1+omega)+tau=omega^eta omega+tau=omega^(eta+1)+tau=omega^beta,
  $

  откуда $omega^beta=sigma+omega^beta$, т. е. $alpha=sigma+alpha$. В силу
  @eq-additive-indecomposability-remainder $sigma+rho=sigma+alpha$, а потому
  $rho=alpha$, и теорема доказана.
]

При помощи разложений по основанию $omega$ можно определить на порядковых числах
две операции, называемые #ix("Сумма", sub: "натуральная порядковых чисел")
_натуральным сложением_ и #ix(
  "Произведение",
  sub: "натуральное порядковых чисел",
) _натуральным умножением_#footnote[См. #ix(
    "Гессенберг",
    kind: "names",
  )Гессенберг @bib:Hessenberg1906[стр. 591–594].]. Эти операции имеют больше
аналогий со сложением и умножением натуральных чисел, чем сложение и умножение
порядковых чисел, которые мы до сих пор рассматривали.

Чтобы определить эти операции, рассмотрим числа

$
  alpha=omega^(eta_1) n_1+omega^(eta_2) n_2+dots+omega^(eta_k) n_k, \
  beta=omega^(zeta_1) m_1+omega^(zeta_2) m_2+dots+omega^(zeta_l) m_l.
$

Дополняя эти разложения степенями с коэффициентами, равными нулю, добьемся того,
чтобы в каждом разложении встречались одни и те же степени числа $omega$:

#math.equation(
  block: true,
  numbering: "(1)",
  $alpha=omega^(xi_1) p_1+omega^(xi_2) p_2+dots+omega^(xi_h) p_h,$,
)
<eq-natural-sum-first-aligned-expansion>

#math.equation(
  block: true,
  numbering: "(1)",
  $beta=omega^(xi_1) q_1+omega^(xi_2) q_2+dots+omega^(xi_h) q_h.$,
)
<eq-natural-sum-second-aligned-expansion>

_Натуральной суммой_ $alpha$ и $beta$ называется число

#ix("натуральная сумма", kind: "symbols", display: [$alpha nsum beta$ —
  натуральная сумма порядковых чисел])
$
  alpha nsum beta=omega^(xi_1)(p_1+q_1)+omega^(xi_2)(p_2+q_2)+dots+omega^(xi_h)(p_h+q_h),
$

а _натуральным произведением_ #ix(
  "натуральное произведение",
  kind: "symbols",
  display: [$alpha nprod beta$ — натуральное произведение порядковых чисел],
)$alpha nprod beta$ называется число, получающееся в результате формального
умножения разложений @eq-natural-sum-first-aligned-expansion и
@eq-natural-sum-second-aligned-expansion как многочленов относительно $omega$:
умножая две степени числа $omega$, берем натуральную сумму показателей степеней
и располагаем одночлены по уменьшению показателей. #ix(
  "Сложение",
  sub: "натуральное порядковых чисел",
)#ix("Умножение", sub: "натуральное порядковых чисел")Натуральное сложение и
натуральное умножение коммутативны.

#example[
  Натуральная сумма может отличаться от обычной, например
] <example-natural-versus-ordinal-sum>

$
  [omega^2+omega+1] nsum [omega^3+omega]=omega^3+omega^2+omega dot 2+1, \
  [omega^2+omega+1]+[omega^3+omega]=omega^3+omega.
$

#example(breakable: false)[
  $[omega^2+omega+1] nprod [omega^3+omega]=omega^5+omega^4+omega^3 dot 2+omega^2+omega$.
] <example-natural-product-polynomials>

#example(breakable: false)[
  $
    [omega^(omega+1)+omega^omega+1] nprod [omega^(omega+1)+omega^omega+omega]= \
    =omega^(omega dot 2+2)+omega^(omega dot 2+1) dot 2+omega^(omega dot 2)
    +omega^(omega+2)+omega^(omega+1) dot 2+omega^omega+omega.
  $
] <example-natural-product-transfinite-exponents>

#example[
  Разложения @eq-natural-sum-first-aligned-expansion и
  @eq-natural-sum-second-aligned-expansion можно переписать в виде
] <example-natural-sum-expansions>

$
  alpha=omega^(xi_1) p_1 nsum omega^(xi_2) p_2 nsum dots nsum omega^(xi_h) p_h, \
  beta=omega^(xi_1) q_1 nsum omega^(xi_2) q_2 nsum dots nsum omega^(xi_h) q_h.
$

*Упражнения*

+ Показать, что сумма $alpha nsum beta$ возрастает с ростом как $alpha$, так и
  $beta$.
+ Показать, что для каждого порядкового числа $gamma$ существует не более
  конечного числа таких пар $alpha,beta$, что $alpha nsum beta=gamma$.
+ Доказать, что если $xi<omega^(omega^alpha)$ и $eta<omega^(omega^alpha)$, то
  $xi dot eta<omega^(omega^alpha)$. Обратно, если число $zeta>2$ таково, что

  #math.equation(
    block: true,
    numbering: "(1)",
    $(xi<zeta) dot (eta<zeta) arrow (xi dot eta<zeta),$,
  )
  <eq-multiplicatively-indecomposable-ordinal>

  то существует такое $alpha$, что $zeta=omega^(omega^alpha)$.

*Замечание.* Числа $zeta$, удовлетворяющие условию
@eq-multiplicatively-indecomposable-ordinal при любых $xi$ и $eta$, называются
#ix("Порядковое число", sub: "главное для умножения")#ix(
  "Главные числа умножения",
)_главными числами умножения_#footnote[Главные числа для других операций
  определил и исследовал #ix("Джекобсталь", kind: "names")Джекобсталь
  @bib:Jacobsthal1909.].
