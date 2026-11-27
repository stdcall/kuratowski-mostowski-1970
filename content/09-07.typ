#import "statements.typ": fresh-par
#import "statements.typ": (
  corollary, definition, ed-note, exercise-numbers, proof, theorem,
)
#import "indexing.typ": ix
#import "02-defs.typ": all, some

#block(breakable: false)[
  == Множества $eta_xi$ <sec-eta-sets>

  Здесь мы покажем, как можно использовать гипотезу континуума для решения
  следующей проблемы теории линейного порядка#footnote[Эту проблему поставил и
    решил #ix("Хаусдорф", kind: "names")Хаусдорф @bib:Hausdorff1914[стр. 181].
    Данная здесь конструкция принадлежит #ix(
      "Серпинский",
      kind: "names",
    )Серпинскому @bib:Sierpinski1949.]: верно ли, что для каждого кардинального
  числа $frak(m)$ существует такое линейно упорядоченное множество $H$ мощности
  $frak(m)$, что каждое линейно упорядоченное множество мощности $<= frak(m)$
  подобно некоторому подмножеству множества $H$? Для $frak(m) = aleph_0$
  положительный ответ на эту проблему мы нашли в гл.~@chapter-linear-orders.
]

#definition(numbered: false)[
  #ix("Множество", sub: "ηξ", display: [$eta_xi$])Линейно упорядоченное
  множество $H$ (произвольной мощности) называется _множеством $eta_xi$_, если
  $H != 0$ и для любых двух его подмножеств $A$ и $B$ мощности $< aleph_xi$, для
  которых #math.equation(
    block: true,
    numbering: "(1)",
    $
      (a in A) and (b in B) arrow.r (a < b),
    $,
  ) <eq-eta-separated-subsets>
  существуют такие элементы $u,v,w in H$, что #math.equation(
    block: true,
    numbering: "(1)",
    $
      (u < v < w) and all_(a in A) (u < a < v) and all_(b in B) (v < b < w).
    $,
  ) <eq-eta-interpolation>
] <def-eta-set>

#fresh-par[
  Множества $eta_0$ — это плотные множества без первого и последнего элементов.
]

#theorem(choice: true)[
  Если $H$ — множество $eta_xi$, а $X$ — линейно упорядоченное множество
  мощности $<= aleph_xi$, то $X$ подобно некоторому подмножеству из $H$.
] <th-eta-set-order-universality>

#proof[
  Для конечного $X$ утверждение следует из плотности и отсутствия концов у $H$.
  Пусть $overline(overline(X)) = aleph_alpha$, $alpha <= xi$, и $tau$ —
  последовательность типа $omega_alpha$, все члены которой различны и в
  совокупности дают $X$. Пусть, кроме того, $chi$ — последовательность (типа
  $omega_gamma$), все члены которой различны и в совокупности дают $H$.

  Определим по трансфинитной индукции такую последовательность элементов из $H$,
  что множество ее членов подобно $X$. Эта конструкция почти дословно повторяет
  конструкцию, использованную в аналогичной ситуации множеств типа $eta$.

  Положим для $rho < omega_alpha$
  $
    phi_rho = min {zeta < omega_gamma:
      all_(eta < rho) {(chi_zeta != chi_(phi(eta))) and
        [(tau_rho prec_X tau_eta) equiv (chi_zeta prec_H chi_(phi(eta)))]}},
  $
  где знаки $prec_X$ и $prec_H$ обозначают отношения «меньше» в множествах $X$ и
  $H$ соответственно. Функцию $min$ надо при этом понимать так, что
  $min_zeta A(zeta) = 0$, если $not A(zeta)$ для каждого $zeta$.

  Покажем по индукции, что $phi_rho != phi_eta$ для $eta < rho < omega_alpha$.
  Обозначим
  $ C = {rho < omega_alpha: all_(eta < rho) (phi_rho != phi_eta)} $
  и предположим, что $rho < omega_alpha$ и $W(rho) subset C$. Чтобы показать,
  что $rho in C$, достаточно показать, что найдется такой элемент $a in H$, что
  для всех $eta < rho$
  $
    a != chi_(phi(eta)) quad "и" quad
    (a prec_H chi_(phi(eta))) equiv (tau_rho prec_X tau_eta).
  $

  Для этого рассмотрим множества
  $
    A = {chi_(phi(eta)): (eta < rho) and (tau_eta prec_X tau_rho)}, \
    B = {chi_(phi(eta)): (eta < rho) and (tau_rho prec_X tau_eta)}.
  $
  Эти множества имеют мощность $<= overline(rho) < overline(omega_alpha)
  <= aleph_xi$ и удовлетворяют условию @eq-eta-separated-subsets, а потому
  существуют элементы $u,v,w$, удовлетворяющие условию @eq-eta-interpolation.
  Положим
  $
    a = cases(
      w & "если" B = 0,
      u & "если" A = 0 "и" B != 0,
      v & "если" (A != 0) and (B != 0)
    ).
  $

  Так как $phi_0 = 0$, то из полученного выше следует, что
  $ chi_(phi(rho)) prec_H chi_(phi(eta)) equiv tau_rho prec_X tau_eta, $
  и теорема доказана.
]

Построим теперь множество $eta_xi$, считая $omega_xi$ регулярным порядковым
числом (см. упражнение~@ex-singular-eta-upgrade в конце этого параграфа).

Пусть $H_xi$ — упорядоченное лексикографически множество тех последовательностей
$phi in {0,1}^(W(omega_xi))$, для которых найдется такое число
$kappa < omega_xi$, что $phi_kappa = 1$ и $phi_sigma = 0$ для $sigma > kappa$.

#theorem[
  Если $omega_xi$ — регулярное порядковое число, то $H_xi$ — множество $eta_xi$.
] <th-regular-eta-order-construction>

#proof[
  Пусть $A$ и $B$ — подмножества из $H_xi$ мощности $< aleph_xi$, а $alpha$,
  $beta$ — последовательности типов $lambda,delta < omega_xi$ соответственно,
  все члены которых различны и в совокупности дают соответственно множества $A$
  и $B$. Предположим, что $A$ и $B$ удовлетворяют условию
  @eq-eta-separated-subsets. Пусть $<$ обозначает отношение лексикографического
  порядка.

  Для каждого $rho < lambda$ член $alpha_rho$ сам будет последовательностью типа
  $omega_xi$ из нулей и единиц и найдется такой индекс
  $kappa = kappa(rho) < omega_xi$, что $alpha_(rho,kappa(rho)) = 1$ и
  $alpha_(rho,sigma) = 0$ для $sigma > kappa(rho)$. Этот индекс $kappa$ назовем
  критическим индексом для последовательности $alpha_rho$. Аналогично для
  последовательности $beta_sigma$, $sigma < delta$, критический индекс для
  $beta_sigma$ будем обозначать $ell(sigma)$.

  В силу регулярности числа $omega_xi$ последовательность критических индексов
  для $alpha_rho$, $rho < lambda$, не конфинальна $omega_xi$. Поэтому найдется
  такое порядковое число $zeta < omega_xi$, что $kappa(rho) < zeta$ для всех
  $rho < lambda$. Положим $phi_gamma = 0$ для $gamma != zeta$ и $phi_zeta = 1$.
  Тогда $phi in H_xi$ и $phi < alpha_rho$ для всех $rho < lambda$. Аналогично
  найдется такое порядковое число $zeta' < omega_xi$, что $ell(sigma) < zeta'$
  для всех $sigma < delta$. Если $psi_gamma = 1$ для $gamma <= zeta'$ и
  $psi_gamma = 0$ для $gamma > zeta'$, то $psi in H_xi$ и $beta_sigma < psi$ для
  всех $sigma < delta$.

  Для доказательства теоремы осталось построить такую последовательность
  $theta in H_xi$, что $alpha_rho < theta < beta_sigma$ для всех $rho < lambda$
  и $sigma < delta$.

  Сначала построим по трансфинитной индукции последовательность $theta^*$ типа
  $omega_xi$, которая не обязательно принадлежит $H_xi$, но
  $ alpha_rho <= theta^* <= beta_sigma quad "для" rho < lambda, sigma < delta. $

  Пусть $gamma < omega_xi$ и $phi in {0,1}^(W(gamma))$. Положим
  $F(phi,gamma) = 1$, если найдется такое порядковое число $rho < lambda$, что
  $phi|_gamma = alpha_rho|_gamma$, $alpha_(rho,gamma) = 1$, и
  $F(phi,gamma) = 0$, если такого $rho$ нет.

  Из теоремы о трансфинитной индукции следует, что существует такая
  последовательность $theta^*$ типа $omega_xi$, что
  $ theta_gamma^* = F(theta^*|_gamma,gamma) quad "для" gamma < omega_xi. $
  Таким образом,
  $
    (theta_gamma^* = 1) equiv some_(rho < lambda)
    [all_(epsilon < gamma) (alpha_(rho,epsilon) = theta_epsilon^*) and
      (alpha_(rho,gamma) = 1)].
  $

  Если $alpha_rho > theta^*$, то найдется такое порядковое число
  $gamma < omega_xi$, что $alpha_(rho,gamma) = 1$, $theta_gamma^* = 0$ и
  $alpha_(rho,epsilon) = theta_epsilon^*$ для $epsilon < gamma$. По построению
  последовательности $theta^*$ тогда $theta_gamma^* = 1$, что невозможно.
  Следовательно, $alpha_rho <= theta^*$ для каждого $rho < lambda$.

  Если $theta^* > beta_sigma$, то найдется такое порядковое число
  $gamma < omega_xi$, что $theta_gamma^* = 1$, $beta_(sigma,gamma) = 0$ и
  $theta_epsilon^* = beta_(sigma,epsilon)$ для $epsilon < gamma$. По построению
  последовательности $theta^*$ тогда $alpha_rho|_gamma = theta^*|_gamma$ и
  $alpha_(rho,gamma) = 1$ для некоторого $rho < lambda$, откуда
  $alpha_rho > beta_sigma$, что противоречит нашему предположению.

  Перестроим теперь последовательность $theta^*$ так, чтобы получить нужную
  последовательность $theta$. Рассмотрим два случая.

  _Случай I. Для каждого $gamma_0 < omega_xi$ существуют такие числа
  $gamma > gamma_0$, что $theta_gamma^* = 1$._ Тогда $theta^* in.not H_xi$ и,
  следовательно, $alpha_rho < theta^* < beta_sigma$ для произвольных
  $rho < lambda$ и $sigma < delta$. Пусть $gamma_0$ — такое порядковое число,
  что $theta_(gamma_0)^* = 1$. Положим $theta_gamma = theta_gamma^*$ для
  $gamma <= gamma_0$ и $theta_gamma = 0$ для $gamma > gamma_0$. Очевидно, что
  для каждого $gamma_0$ полученная последовательность $theta$ принадлежит
  $H_xi$. Покажем, что можно выбрать $gamma_0$ так, что последовательность
  $theta$ будет искомой.

  Пусть $gamma_0 > max(zeta, zeta')$. Так как $theta^* < beta_sigma$, то
  найдутся такие порядковые числа $epsilon$, что
  $theta_epsilon^* != beta_(sigma,epsilon)$, а для наименьшего такого числа
  $epsilon_0$ будет $theta_(epsilon_0)^* = 0$ и $beta_(sigma,epsilon_0) = 1$.
  Таким образом, $epsilon_0 <= zeta'$ (поскольку $beta_(sigma,epsilon) = 0$ для
  $epsilon > zeta'$) и, значит, $theta_(epsilon_0) < beta_(sigma,epsilon_0)$ и
  $theta_epsilon = beta_(sigma,epsilon)$ для $epsilon < epsilon_0$.
  Следовательно, $theta < beta_sigma$.

  Для каждого $rho < lambda$ найдется такое порядковое число $epsilon_0(rho)$,
  что $alpha_(rho,epsilon_0(rho)) = 0$, $theta_(epsilon_0(rho))^* = 1$ и
  $alpha_(rho,gamma) = theta_gamma^*$ для всех $gamma < epsilon_0(rho)$. Выберем
  $gamma_0 > epsilon_0(rho)$ для всех $rho < lambda$. Полученная
  последовательность $theta$ удовлетворяет, очевидно, условию
  $alpha_rho < theta$ для $rho < lambda$.

  _Случай II. Существует такое число $gamma_0 < omega_xi$, что
  $theta_gamma^* = 0$ для $gamma > gamma_0$._ Возьмем
  $gamma_1 > max(gamma_0, zeta, zeta')$ и перестроим последовательность
  $theta^*$ так, чтобы $theta_gamma = theta_gamma^*$ для $gamma != gamma_1$,
  $theta_(gamma_1) = 1$. Легко проверить, что полученная последовательность
  принадлежит $H_xi$ и удовлетворяет условию $alpha_rho < theta < beta_sigma$.

  Если одна из сторон пуста, нижнюю или верхнюю границу для $theta$ выберем
  после его построения, пользуясь уже установленной неограниченностью $H_xi$
  снизу и сверху. Тем самым элементы $u,v,w$ можно выбрать с $u < v < w$ и с
  независимыми условиями для обеих сторон, как в @eq-eta-interpolation.
]

#theorem(choice: true)[
  $overline(overline(H_(alpha+1))) = 2^(aleph_alpha)$. Если $xi$ — ненулевое
  предельное порядковое число, то
  $overline(overline(H_xi)) = sum_(alpha < xi) 2^(aleph_alpha)$. Кроме того,
  $overline(overline(H_0)) = aleph_0$.
] <th-eta-construction-cardinality>

#proof[
  Пусть $xi = alpha + 1$ и $gamma_0 < omega_xi$. Множество $Z_(gamma_0)$
  последовательностей $phi in {0,1}^(W(omega_xi))$, для которых
  $phi_(gamma_0) = 1$ и $phi_gamma = 0$ при $gamma > gamma_0$, имеет мощность
  $<= 2^(aleph_alpha)$. Так как
  $H_xi = union.big_(gamma_0 < omega_xi) Z_(gamma_0)$, то
  $
    overline(overline(H_xi)) <= 2^(aleph_alpha) dot overline(omega_xi)
    = 2^(aleph_alpha) dot aleph_(alpha+1)
    <= 2^(aleph_alpha) dot 2^(aleph_alpha) = 2^(aleph_alpha).
  $

  Так как мощность множества $Z_(omega_alpha)$ равна $2^(aleph_alpha)$ и
  $Z_(omega_alpha) subset H_xi$, то
  $overline(overline(H_xi)) = 2^(aleph_alpha)$.

  Второе утверждение теоремы доказывается аналогично. При $xi = 0$ имеются
  счетно много конечных двоичных начальных отрезков, и их продолжения нулями
  дают все $H_0$; множество $H_0$ бесконечно. Поэтому его мощность равна
  $aleph_0$.
]

#corollary(choice: true)[
  Если число $frak(m) = aleph_xi$ сильно недостижимо, то существует множество
  $eta_xi$ мощности $frak(m)$.
] <cor-inaccessible-eta-order>

Действительно, для таких $xi != 0$ будет
$sum_(alpha < xi) 2^(aleph_alpha) = aleph_xi$. При $xi = 0$ используется
множество $H_0$ мощности $aleph_0$.

#corollary[
  Если $2^(aleph_alpha) = aleph_(alpha+1)$, то существует множество
  $eta_(alpha+1)$ мощности $aleph_(alpha+1)$.
] <cor-gch-successor-eta-order>

Это следует непосредственно из теорем @th-regular-eta-order-construction и
@th-eta-construction-cardinality.

Можно доказать, что если $2^(aleph_alpha) > aleph_(alpha+1)$, то никакое
множество $eta_(alpha+1)$ не имеет мощности $aleph_(alpha+1)$. С другой стороны,
для порядковых чисел $xi$, для которых число $omega_xi$ не регулярно, мощность
множества $eta_xi$ всегда больше $aleph_xi$. Эти результаты вытекают из теоремы
(доказанной #ix("Хаусдорф", kind: "names")Хаусдорфом), утверждающей, что каждое
множество $eta_(alpha+1)$ содержит подмножество мощности
$2^(aleph_alpha)$#footnote[
  Простое доказательство этой теоремы см. #ix(
    "Серпинский",
    kind: "names",
  )Серпинский @bib:Sierpinski1949. Интересные алгебраические применения множеств
  $eta_1$ см. #ix(
    "Эрдёш",
    kind: "names",
  )Эрдёш, #ix("Гилман", kind: "names")Гилман и #ix(
    "Хенриксен",
    kind: "names",
  )Хенриксен @bib:Erdos1955. Применение к логике дает #ix(
    "Кочен",
    kind: "names",
  )Кочен @bib:Kochen1961.].

=== Упражнения

#set enum(numbering: exercise-numbers.with((
  "1": <hint-eta-order-uniqueness>,
  "4": <hint-eta-ultrapower>,
)))

+ #metadata(none) <ex-eta-order-uniqueness>
  (#ix("Хаусдорф", kind: "names")Хаусдорф) Любые два множества $eta_xi$ мощности
  $aleph_xi$ изоморфны.

  #metadata(none) <hint-eta-order-uniqueness>
  #link(<ex-eta-order-uniqueness>)[_Указание._] Воспользуйтесь рассуждениями,
  аналогичными доказательству теоремы~@th-countable-dense-order-uniqueness
  §~@sec-types-omega-eta-lambda гл.~@chapter-linear-orders.
+ Если $H$ — множество $eta_xi$, а $H'$ — плотное в нем подмножество, то $H'$ —
  также множество $eta_xi$.
+ #metadata("exercise") <ex-singular-eta-upgrade>
  Если $omega_xi$ не является регулярным порядковым числом, то каждое множество
  $eta_xi$ есть в то же время множество $eta_(xi+1)$.
+ #metadata(none) <ex-eta-ultrapower>
  (#ix("Кочен", kind: "names")Кочен) Если $overline(R) = eta$, а $bold(I)$ —
  простой неглавный идеал в семействе $2^N$, то приведенное прямое произведение
  $R^N slash bold(I)$ имеет тип $eta_1$.

  #metadata(none) <hint-eta-ultrapower>
  #link(<ex-eta-ultrapower>)[_Указание._] Пусть $f_n$ и $g_m$ $(n,m in N)$ —
  такие элементы из $R^N$, что ${i: f_n(i) >= g_m(i)} in bold(I)$ для любых
  $n,m$. Существенный шаг доказательства заключается в построении такой
  последовательности $h in R^N$, что множества ${i: f_n(i) >= h(i)}$ и
  ${i: h(i) >= g_m(i)}$ принадлежат $bold(I)$. Если $f_n(i) <= f_(n+1)(i)$ и
  $g_(m+1)(i) < g_m(i)$ для всех $n,m,i in N$, то выбираем убывающую
  последовательность множеств $X_j$, не принадлежащих $bold(I)$ и таких, что
  $X_0 = N$, $inter.big_j X_j = 0$, и полагаем для $i in X_j - X_(j+1)$
  $ h(i) = 1/2 [f_(K(j))(i) + g_(L(j))(i)]. $

  Если последовательности $f_n$ и $g_m$ не удовлетворяют указанным неравенствам,
  то изменяем их так, чтобы получить функции, принадлежащие одному и тому же
  классу $mod bold(I)$ и удовлетворяющие требуемым неравенствам. Например,
  монотонность можно получить, полагая $f'_0(i) = f_0(i)$,
  $f'_(n+1)(i) = max(f'_n(i), f_n(i))$ и аналогично для $g_m$.
  #ed-note[$K,L$ — координаты обратного спаривания из
    гл.~@chapter-natural-numbers §~@sec-pairing-functions: $J(K(j),L(j)) = j$.
    Для явной диагонализации отождествим $R$ с рациональными числами. Не меняя
    представителей, положим для $j >= 1$
    $X_j = {i >= j: all_(n,m <= j) (f_n(i) < g_m(i))}$, $X_0 = N$. Дополнения
    этих убывающих множеств принадлежат $bold(I)$, а их пересечение пусто. На
    слое $X_j - X_(j+1)$ при $j >= 1$ положим
    $h(i) = 1/2 [max_(n <= j) f_n(i) + min_(m <= j) g_m(i)]$; на $X_0 - X_1$ —
    произвольно. Для фиксированных $n,m$ требуемые строгие неравенства верны на
    $X_k$ при $k >= max(1, n, m)$, поэтому множества нарушений принадлежат
    $bold(I)$. Авторская замена на конечный максимум сама по себе не сохраняет
    класс каждого исходного $f_n$.]
