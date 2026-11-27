#import "indexing.typ": ix
#import "statements.typ": ed-note, proof, theorem
#import "02-defs.typ": all, some
#let least = math.op("min", limits: true)
#let oplim = math.op("Lim", limits: true)
#let cont = math.op("Cont")

== Трансфинитные последовательности <sec-transfinite-sequences>

Порядковое число называется #ix("Порядковое число", sub: "предельное")
_предельным числом_, если оно не имеет предшественника. Таким образом, 0 —
предельное число.

#theorem[
  Каждое порядковое число можно представить в виде $lambda+n$, где $lambda$ —
  предельное число, а $n$ — натуральное.
]
<th-ordinal-limit-finite-tail>

#proof[
  Пусть $alpha$ — порядковое число, $A$ — множество типа $alpha$. Если $A$ пусто
  или не имеет последнего элемента, то $alpha$ предельно и $alpha=alpha+0$;
  поэтому можно считать, что $A$ имеет последний элемент. Множество вида
  $A-O(a)$ назовем #ix("Остаток", sub: "множества") _остатком_ множества $A$.
  Очевидно, что

  $ A-O(a_1) subset A-O(a_2) equiv (a_1>a_2) or (a_1=a_2). $

  Отсюда следует, что не существует монотонно возрастающей последовательности
  различных остатков и, значит, найдется только конечное число таких $m in N$,
  что существуют остатки мощности $m$. Если $n$ — наибольшее из этих чисел, а
  $A-O(a)$ есть остаток мощности $n$, то отрезок $O(a)$ не имеет последнего
  элемента и, следовательно, $overline(O(a))$ — предельное число $lambda$.
  Отсюда $alpha=lambda+n$, что и требовалось доказать.
]

#ix("Последовательность", sub: "трансфинитная")_Трансфинитной
последовательностью типа $alpha$_, или _$alpha$-последовательностью_, называется
функция $phi$, определенная на $W(alpha)$. Если значениями этой
последовательности (называемыми также _членами $alpha$-последовательности_)
служат порядковые числа и из $gamma<beta<alpha$ следует $phi(gamma)<phi(beta)$,
то эта последовательность называется #ix("Последовательность", sub: (
  "трансфинитная",
  "возрастающая",
))_возрастающей_.

Пусть $phi$ обозначает $lambda$-последовательность порядковых чисел, где
$lambda$ — предельное число. По теореме @th-ordinal-set-bounded
§~@sec-ordinal-numbers существуют порядковые числа, большие каждого из чисел
$phi(gamma)$, где $gamma<lambda$. Наименьшее из них (см. §~@sec-ordinal-numbers,
следствие @th-ordinal-least-excluded) называется #ix(
  "Предел",
  sub: "трансфинитной последовательности",
)_пределом_ последовательности $phi(gamma)$ для $gamma<lambda$ и обозначается
#ix("lim φ", kind: "symbols", display: [$lim_(gamma<lambda) phi(gamma)$ — предел
  последовательности $phi(gamma)$ для
  $gamma<lambda$])$lim_(gamma<lambda) phi(gamma)$. Например,

$ omega=lim_(n<omega) n=lim_(n<omega) n^2. $

Говорят, что $lambda$ #ix("Порядковое число", sub: "конфинальное")_конфинально_
предельному числу $alpha$, если $lambda$ — предел возрастающей
$alpha$-последовательности:

#math.equation(block: true, numbering: "(1)", $lambda=lim_(xi<alpha) phi(xi).$)
<eq-ordinal-cofinal-limit>

Очевидно, что порядковое число, конфинальное предельному порядковому числу, само
будет предельным числом.

Связь этого определения с определением конфинальности множеств устанавливает

#theorem[
  Для того чтобы порядковое число $lambda$ было конфинальным предельному числу
  $alpha$, необходимо и достаточно, чтобы множество $W(lambda)$ содержало
  конфинальное ему подмножество типа $alpha$.
]
<th-ordinal-cofinal-suborder>

#proof[
  Пусть $A$ — такое подмножество множества $W(lambda)$, что $overline(A)=alpha$
  и $A$ конфинально $W(lambda)$. Для каждого $xi<alpha$ существует такое
  порядковое число $phi(xi) in A$, что множество
  ${eta:(eta in A) and (eta<phi(xi))}$ имеет тип $xi$. Последовательность
  $phi(xi)$ возрастает и $phi(xi)<lambda$ для $xi<alpha$, поскольку
  $phi(xi) in A subset W(lambda)$. Если $mu<lambda$, то существует такое
  $eta in A$, что $mu<eta$, так как множества $A$ и $W(lambda)$ конфинальны. Для
  этого $eta$ существует $xi<alpha$, удовлетворяющее $phi(xi)=eta$.
  Следовательно, $mu<phi(xi)$, а потому $lambda$ — наименьшее число, большее
  всех $phi(xi)$, и равенство @eq-ordinal-cofinal-limit доказано.

  Обратно, пусть выполняется @eq-ordinal-cofinal-limit. Обозначим через $A$
  множество всех членов последовательности $phi$. Таким образом, $eta<lambda$
  для $eta in A$, следовательно, поскольку $lambda$ — предельное число,
  существует такое $xi in W(lambda)$, что $eta<xi$. С другой стороны, если
  $xi in W(lambda)$, то $xi<lambda$ и (по определению предела) существует такое
  $xi prime<alpha$, что $xi<phi(xi prime)$, т. е. в $A$ есть число больше $xi$.
  Значит, множества $A$ и $W(lambda)$ конфинальны и $overline(A)=alpha$.
]

Из определения предела следует, что

#math.equation(
  block: true,
  numbering: "(1)",
  $lim_(gamma<lambda) phi(gamma)>phi(gamma) quad "для" gamma<lambda$,
)
<eq-ordinal-limit-strict-bound>

и

#math.equation(
  block: true,
  numbering: "(1)",
  ${all_(gamma<lambda) [mu>phi(gamma)]} equiv {mu>=lim_(gamma<lambda) phi(gamma)}.$,
)
<eq-ordinal-limit-least-bound>

#theorem[
  Если $phi$ и $psi$ — возрастающие трансфинитные последовательности, $lambda$ —
  предельное число и $xi=lim_(gamma<lambda) psi(gamma)$, то

  $ lim_(delta<xi) phi(delta)=lim_(gamma<lambda) phi(psi(gamma)). $
]
<th-ordinal-limit-cofinal-substitution>

#proof[
  Если $gamma<lambda$, то, согласно @eq-ordinal-limit-strict-bound,
  $psi(gamma)<xi$ и (снова по @eq-ordinal-limit-strict-bound)
  $phi(psi(gamma))<lim_(delta<xi) phi(delta)$. Применяя
  @eq-ordinal-limit-least-bound, получаем

  #math.equation(
    block: true,
    numbering: "(1)",
    $lim_(gamma<lambda) phi(psi(gamma))<=lim_(delta<xi) phi(delta).$,
  )
  <eq-cofinal-substitution-upper-bound>

  Если $delta<xi$, то в силу @eq-ordinal-limit-least-bound $psi(gamma)>=delta$
  для некоторого числа $gamma<lambda$. Так как последовательность $phi$
  возрастает, то $phi(psi(gamma))>=phi(delta)$, откуда
  $lim_(gamma<lambda) phi(psi(gamma))>phi(delta)$. Снова применяя
  @eq-ordinal-limit-least-bound, получаем

  $ lim_(gamma<lambda) phi(psi(gamma))>=lim_(delta<xi) phi(delta). $

  Одновременное выполнение этого неравенства и неравенства
  @eq-cofinal-substitution-upper-bound доказывает теорему.
]

Из этой теоремы следует, что если предельное число $eta$ конфинально предельному
числу $xi$, а $xi$ конфинально предельному числу $lambda$, то $eta$ конфинально
$lambda$.

Трансфинитная последовательность $phi$ типа $alpha$ #ix(
  "Последовательность",
  sub: ("трансфинитная", "непрерывная"),
)_непрерывна_, если для каждого ненулевого предельного числа
$lambda<alpha$#ed-note[Непрерывность требуется в ненулевых предельных точках.
  Пустой предел равен 0, тогда как обычная непрерывная возрастающая операция
  $xi arrow alpha+xi$ при $xi=0$ имеет значение $alpha$.]

$ phi(lambda)=lim_(gamma<lambda) phi(gamma). $


#theorem[
  Пусть $phi$ — возрастающая непрерывная трансфинитная последовательность типа
  $alpha$. Для данного $gamma<alpha$ положим

  #math.equation(
    block: true,
    numbering: "(1)",
    $kappa_gamma=lim_(n<omega) gamma_n, quad "где" gamma_0=gamma " и " gamma_(n+1)=phi(gamma_n)+1.$,
  )
  <eq-normal-sequence-iteration>

  Тогда $phi(kappa_gamma)=kappa_gamma$ (если $kappa_gamma<alpha$ и
  $gamma_n<alpha$ для $n=1,2,dots$).#ed-note[В исходной итерации отсутствовало
    $+1$. При принятом здесь строгом определении предела постоянная
    последовательность нулей имеет предел 1. Например, возрастающая непрерывная
    операция $phi(0)=0$, $phi(xi)=omega^xi$ при $xi>0$ даёт из $gamma_0=0$
    постоянный ряд, но $phi(1)=omega!=1$. Добавление единицы делает ряд строго
    возрастающим; последовательности $gamma_n$ и $phi(gamma_n)$ имеют общий
    предел. Аналогичная поправка внесена в доказательство теоремы
    @th-normal-operation-unbounded-fixed-points.]
]
<th-normal-sequence-fixed-point>


#proof[
  Согласно @eq-normal-sequence-iteration,
  $kappa_gamma>gamma_(n+1)>phi(gamma_n)$, откуда по
  @eq-ordinal-limit-least-bound

  $
    kappa_gamma>=lim_(n<omega) phi(gamma_n)
    =phi(lim_(n<omega) gamma_n)=phi(kappa_gamma).
  $

  С другой стороны, $kappa_gamma<=phi(kappa_gamma)$, так как последовательность
  $phi$ возрастает (см. теорему @th-well-order-increasing-extensive
  §~@sec-transfinite-induction).
]

Порядковое число $xi$, для которого $phi(xi)=xi$, называется #ix(
  "Порядковое число",
  sub: "критическое",
)_критическим числом_ последовательности $phi$. Теорема
@th-normal-sequence-fixed-point гласит, что если $gamma$ принадлежит области
определения возрастающей непрерывной последовательности $phi$, то существует
критическое число этой последовательности, превосходящее $gamma$, если только
последовательность $phi$ определена для достаточно больших порядковых чисел.

Так как нет множества всех порядковых чисел, то нет и трансфинитной
последовательности всех порядковых чисел. Но в то же время существуют такие
высказывательные функции $Phi(eta, xi)$ (например, $xi=eta+1$), имеющие по
крайней мере две свободные переменные, что _для каждого порядкового числа $eta$
найдется одно и только одно число $xi$, удовлетворяющее $Phi(eta, xi)$_. Таким
образом, каждая такая высказывательная функция определяет операцию на порядковых
числах. Для этих операций можно определить много понятий и доказать много
теорем, аналогичных теоремам о трансфинитных последовательностях. Сформулируем
аналог теоремы @th-normal-sequence-fixed-point для операций.

Пусть $Phi$ — высказывательная функция, содержащая свободные переменные
$x,y,p_1,dots,p_k$. (Мы не исключаем случая $k=0$, когда $Phi$ имеет только две
свободные переменные.) Для простоты переменные $p_j$ будем опускать. Порядковые
числа будем обозначать строчными греческими буквами.

Обозначим

#ix("Π(Φ)", kind: "symbols", display: [$Pi{Phi}$ — высказывательная функция
  «$Phi$ определяет операцию»])
#math.equation(
  block: true,
  numbering: "(1)",
  $Pi{Phi}=all_x some_y all_z [Phi(x, y) and Phi(x, z) equiv (z=y)],$,
)
<eq-operation-schema>

#ix("R(Φ)", kind: "symbols", display: [$R{Phi}$ — операция, определённая
  посредством $Phi$, является возрастающей])
#math.equation(
  block: true,
  numbering: "(1)",
  $R{Phi}=all_xi some_zeta Phi(xi, zeta) and
  all_(xi,eta,zeta,tau) [Phi(xi, eta) and Phi(zeta, tau) and (xi<zeta) arrow (eta<tau)],$,
)
<eq-increasing-operation-schema>

#ix("Lim{Φ}", kind: "symbols", display: [$oplim_(xi<lambda){Phi}$ — предел
  операции, определённой посредством $Phi$])
#math.equation(
  block: true,
  numbering: "(1)",
  $oplim_(xi<lambda){Phi}=least_mu all_(xi<lambda) all_zeta [Phi(xi, zeta) arrow (zeta<mu)],$,
)
<eq-operation-limit-schema>

#ix("Cont(Φ)", kind: "symbols", display: [$cont{Phi}$ — операция, определённая
  посредством $Phi$, непрерывна])
#math.equation(
  block: true,
  numbering: "(1)",
  $cont{Phi}=all_lambda [lr((lambda " — ненулевое предельное число")) \
    arrow Phi(lambda, oplim_(xi<lambda){Phi})].$,
)
<eq-continuous-operation-schema>

Высказывательная функция @eq-operation-schema читается: _$Phi$
определяет операцию_. Эта функция эквивалентна конъюнкции высказывательных
функций

$
  all_x some_y Phi(x, y) quad "и" quad
  all_(x,y,z) [Phi(x, y) and Phi(x, z) arrow (y=z)],
$

которую мы часто будем записывать в виде $all_x some_y ! Phi(x, y)$, #ix(
  "существует единственный",
  kind: "symbols",
  display: [$some_y !$ — существует единственный элемент $y$],
)$some_y !$ — квантор _существует единственный элемент $y$_.

Высказывательная функция @eq-increasing-operation-schema означает, что
_операция, определенная посредством $Phi$, — возрастающая_, а
@eq-continuous-operation-schema — что _эта операция непрерывна_. В формуле
@eq-operation-limit-schema вводится обозначение предела этой операции. Если не
существует числа $mu$, удовлетворяющего высказывательной функции, стоящей справа
от символа #ix("min", kind: "symbols", display: [$least_mu Phi(mu)$ — наименьшее
  порядковое число $mu$, удовлетворяющее $Phi(mu)$, или 0, если такого числа
  нет])$least_mu$, то мы полагаем его равным нулю.

#theorem[
  $
    Pi{Phi} and R{Phi} and cont{Phi} arrow
    all_gamma some_xi [(gamma<xi) and Phi(xi, xi)].
  $
]
<th-normal-operation-unbounded-fixed-points>

#proof[
  Теорема доказывается аналогично теореме @th-normal-sequence-fixed-point.
  Определим по индукции последовательность порядковых чисел

  $ gamma_0=gamma, quad gamma_(n+1)=least_xi (Phi(gamma_n, xi))+1. $

  Число $xi=oplim_(n<omega){gamma_n}$ будет искомым порядковым числом.
]

В §~@sec-transfinite-recursion мы будем пользоваться следующей теоремой об
операциях.

#theorem(breakable: false)[
  $
    Pi{Phi} arrow all_alpha some_phi !
    [(phi " есть " alpha "-последовательность") and all_(xi<alpha) (Phi(xi, phi_xi))].
  $
]
<th-operation-restriction-sequence>

#proof[
  По аксиоме замены существует множество ${⟨xi,y⟩:(xi<alpha) and Phi(xi, y)}$.
  Это и есть требуемая последовательность, единственность которой очевидна.
]

Теорему @th-operation-restriction-sequence можно записать в виде
$Pi{Phi} arrow Pi{Psi}$, где $Psi$ — высказывательная функция
$(phi " есть " alpha "-последовательность") and all_(xi<alpha) Phi(xi, phi_xi)$.
Единственную последовательность $phi$, удовлетворяющую $Psi(alpha, phi)$, будем
обозначать символом #ix("Cα{Φ}", kind: "symbols", display: [$C_alpha{Phi}$ —
  последовательность, определённая операцией $Phi$])$C_alpha{Phi}$.

Здесь следует отметить, что определения
@eq-operation-schema–@eq-continuous-operation-schema, а также теоремы
@th-normal-operation-unbounded-fixed-points и @th-operation-restriction-sequence
являются схемами. Для каждой высказывательной функции $Phi$ мы получаем свои
определения и теоремы.
