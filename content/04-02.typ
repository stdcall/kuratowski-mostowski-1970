#import "statements.typ": folio
#import "indexing.typ": ix
#import "02-defs.typ": all, primed-equation, some
#import "04-defs.typ": lowerlim, setlim, upperlim

== Операции на бесконечных последовательностях множеств <sec-set-sequence-operations>

Здесь мы рассмотрим один частный случай, когда область определения функции $F$
совпадает с $N$, т.~е. функция $F$ представляет собой бесконечную
последовательность множеств. По аналогии с рядами и бесконечными произведениями
вещественных чисел будем писать
$
  union.big_n F_n, "или" union.big_(n=0)^infinity F_n,
  "или" F_0 union F_1 union dots "вместо" union.big_(n in N) F_n; \
  inter.big_n F_n, "или" inter.big_(n=0)^infinity F_n,
  "или" F_0 inter F_1 inter dots "вместо" inter.big_(n in N) F_n.
$

Из формул @eq-indexed-union-intersection-comprehension
§~@sec-infinite-unions-intersections непосредственно получаем

#math.equation(
  block: true,
  numbering: "(1)",
  $
    union.big_(n=0)^infinity {x: Phi(n, x)}
    = {x: some_(n=0)^infinity Phi(n, x)}, \
    inter.big_(n=0)^infinity {x: Phi(n, x)}
    = {x: all_(n=0)^infinity Phi(n, x)},
  $,
) <eq-sequence-comprehension>

где $Phi(n, x)$~— высказывательная функция двух переменных, причем множество
значений первой переменной ограничено множеством $N$, а второй~— некоторым
множеством $X$.

Кроме операций бесконечного сложения и умножения, рассмотрим еще операции

#ix("Предел", sub: "верхний")#ix(
  "верхний предел",
  kind: "symbols",
  display: [$upperlim_(n -> infinity) F_n$ — верхний предел последовательности
    $F_0, F_1, dots$],
)$upperlim_(n -> infinity) F_n$~— _верхний предел_ последовательности
$F_0, F_1, dots$,

#ix("Предел", sub: "нижний")#ix(
  "нижний предел",
  kind: "symbols",
  display: [$lowerlim_(n -> infinity) F_n$ — нижний предел последовательности
    $F_0, F_1, dots$],
)$lowerlim_(n -> infinity) F_n$~— _нижний предел_ последовательности
$F_0, F_1, dots$,

определяемые равенствами
$
  upperlim_(n -> infinity) F_n
  = inter.big_(n=0)^infinity union.big_(k=0)^infinity F_(n+k), quad
  lowerlim_(n -> infinity) F_n
  = union.big_(n=0)^infinity inter.big_(k=0)^infinity F_(n+k).
$

Легко видеть, что элемент $x$ принадлежит $upperlim_(n -> infinity) F_n$ тогда и
только тогда, когда он принадлежит бесконечному числу множеств $F_n$, и
принадлежит $lowerlim_(n -> infinity) F_n$ тогда и только тогда, когда он
принадлежит $F_n$ для почти всех значений $n$, т.~е. для всех, кроме конечного
числа.

Очевидно, что (см. @eq-quantifier-interchange,
стр.~#folio[@eq-quantifier-interchange])

#math.equation(
  block: true,
  numbering: "(1)",
  $
    lowerlim_(n -> infinity) F_n subset upperlim_(n -> infinity) F_n.
  $,
) <eq-set-liminf-limsup-inclusion>

#ix("Предел", sub: "последовательности")#ix(
  "Последовательность",
  sub: "сходящаяся",
)#ix("предел", kind: "symbols", display: [$setlim_(n -> infinity) F_n$ — предел
  последовательности $F_0, F_1, dots$])Если знак включения в
@eq-set-liminf-limsup-inclusion можно заменить знаком равенства, т.~е. если
верхний и нижний пределы совпадают, то их общее значение обозначают
$setlim_(n -> infinity) F_n$ и называют _пределом_ последовательности
$F_0, F_1, dots$, а саму последовательность называют _сходящейся_.

Терминология эта аналогична терминологии, которой пользуются в теории
вещественных чисел. Чтобы подчеркнуть эту аналогию, введем понятие
характеристической функции данного множества#footnote[См. Валле #ix(
    "Валле-Пуссен",
    kind: "names",
  )Пуссен @bib:ValleePoussin1936.].

#ix(
  "Функция",
  sub: "характеристическая",
  target: <eq-characteristic-function>,
)Пусть дано множество $1$ и $X subset 1$. _Характеристической функцией_
множества $X$ называется функция

#math.equation(
  block: true,
  numbering: "(1)",
  $
    f_X lr((x)) = cases(1 & "если" x in X, 0 & "если" x in 1 - X).
  $,
) <eq-characteristic-function>

Легко видеть, что для сходимости последовательности множеств $F_0, F_1, dots$
(являющихся подмножествами данного множества $1$) необходимо и достаточно, чтобы
последовательность характеристических функций этих множеств сходилась к
характеристической функции множества $setlim_(n -> infinity) F_n$.

Понятие сходимости последовательности множеств обнаруживает очень интересные
аналоги с классическим понятием сходимости числовых последовательностей, если
симметрическую разность $minus.dot$ двух множеств рассматривать как модуль
разности двух чисел#footnote[См. #ix(
    "Марчевский",
    kind: "names",
  )Марчевский @bib:Marczewski1948a.]. Докажем, что условия

#math.equation(
  block: true,
  numbering: "(1)",
  $
    upperlim_(n -> infinity) (F_n minus.dot A) = 0,
  $,
) <eq-set-convergence-symmetric-difference>
#primed-equation(
  <eq-set-convergence-symmetric-difference>,
  $
    setlim_(n -> infinity) F_n = A
  $,
) <eq-set-convergence-limit>

равносильны. В самом деле, условие @eq-set-convergence-symmetric-difference
означает, что элемент $x$ принадлежит $F_n minus.dot A$ не более чем для
конечного числа значений $n$. Другими словами, для каждого $x$ существует такое
$n_0$, что из $n > n_0$ следует

#math.equation(
  block: true,
  numbering: "(1)",
  $
    x in F_n equiv x in A.
  $,
) <eq-eventual-set-membership>

Пусть $x in upperlim_(n -> infinity) F_n$, т.~е. $x in F_n$ для бесконечного
числа значений $n$. Из @eq-eventual-set-membership следует, что $x in A$ и
$x in F_n$ для всех $n > n_0$, т.~е. $x in lowerlim_(n -> infinity) F_n$. Таким
образом, из @eq-set-convergence-symmetric-difference следует

#math.equation(
  block: true,
  numbering: "(1)",
  $
    upperlim_(n -> infinity) F_n subset A subset lowerlim_(n -> infinity) F_n,
  $,
) <eq-set-limit-sandwich>

откуда в силу @eq-set-liminf-limsup-inclusion получаем
@eq-set-convergence-limit.

Обратно, если выполнено условие @eq-set-limit-sandwich и $x in A$, то
$x in lowerlim_(n -> infinity) F_n$. Значит, $x in F_n$ для $n > n_0$. Если же
$x in.not A$, то $x in.not upperlim_(n -> infinity) F_n$ и тогда $x in.not F_n$
для $n > n_0$. Таким образом, из @eq-set-limit-sandwich следует, что
@eq-eventual-set-membership выполняется для каждого $x$ и $n > n_0$.

Докажем еще несколько более специальных правил, относящихся к перестановке
символов $inter.big$ и $union.big$ и замене двух подряд идущих операций
$inter.big$ или $union.big$ одной такой операцией.

Пусть функция $F$ определена на множестве $N times N$, функция $F'$~— на
множестве $N^N times N^N$ и $F''$~— на множестве $N times N^N$, причем
значениями этих функций являются множества. Будем пользоваться символами,
введенными на
стр.~#folio[@thm-pairing-bijection]–#folio[@thm-infinite-sequences-flattening].

#math.equation(
  block: true,
  numbering: "(1)",
  $
    union.big_m union.big_n F_(m,n) = union.big_p F_(K(p),L(p)); quad
    inter.big_m inter.big_n F_(m,n) = inter.big_p F_(K(p),L(p)).
  $,
) <eq-double-sequence-flattening>

Докажем только первое из этих равенств. Второе доказывается аналогично. Ясно,
что $F_(K(p),L(p)) subset union.big_m union.big_n F_(m,n)$, поэтому
$union.big_p F_(K(p),L(p)) subset union.big_m union.big_n F_(m,n)$. С другой
стороны, если $x in union.big_m union.big_n F_(m,n)$, то $x in F_(m,n)$ для
каких-то $m$, $n$, а тогда $x in F_(K(p),L(p))$, где $p = J(m,n)$.

Справедлива также формула

#math.equation(
  block: true,
  numbering: "(1)",
  $
    inter.big_m union.big_n F_(m,n)
    = union.big_(phi in N^N) inter.big_m F_(m,phi(m)).
  $,
) <eq-countable-distributivity-numerical-indices>

В самом деле, $F_(m,phi(m)) subset union.big_n F_(m,n)$, поэтому
$inter.big_m F_(m,phi(m)) subset inter.big_m union.big_n F_(m,n)$, откуда в силу
произвольности $phi$
$
  union.big_phi inter.big_m F_(m,phi(m))
  subset inter.big_m union.big_n F_(m,n).
$

Если $x in inter.big_m union.big_n F_(m,n)$, то для каждого $m in N$ существует
такое $n$, что $x in F_(m,n)$. Полагая $phi(m) = min_n (x in F_(m,n))$, получаем
$x in inter.big_m F_(m,phi(m))$, следовательно
$x in union.big_phi inter.big_m F_(m,phi(m))$.

Тем же методом, что и @eq-double-sequence-flattening, можно доказать равенства

#math.equation(
  block: true,
  numbering: "(1)",
  $
    union.big_phi union.big_psi F'_(phi,psi)
    = union.big_theta F'_(K^* lr((theta)),L^* lr((theta))); \
    inter.big_phi inter.big_psi F'_(phi,psi)
    = inter.big_theta F'_(K^* lr((theta)),L^* lr((theta))).
  $,
) <eq-double-baire-family-flattening>

Далее

#math.equation(
  block: true,
  numbering: n => "(°" + str(n) + ")",
  $
    inter.big_m union.big_phi F''_(m,phi)
    = union.big_phi inter.big_m F''_(m,phi^((m))).
  $,
) <eq-countable-distributivity-baire-indices>

В самом деле, $phi^((m)) in N^N$, поэтому
$F''_(m,phi^((m))) subset union.big_phi F''_(m,phi)$, откуда
$inter.big_m F''_(m,phi^((m))) subset inter.big_m union.big_phi F''_(m,phi)$.
Для доказательства обратного включения возьмем
$x in inter.big_m union.big_phi F''_(m,phi)$ и положим
$Z_m = {phi: x in F''_(m,phi)}$. Так как $Z_m != 0$ для каждого $m in N$, то
существует функция выбора $h$ для семейства всех множеств $Z_m$. Полагая
$h(Z_m) = f(m)$, получаем, что $f(m) in N^N$ и $x in F''_(m,f(m))$ для каждого
$m in N$.

Из теоремы~@thm-infinite-sequences-flattening
стр.~#folio[@thm-infinite-sequences-flattening] следует, что существует такая
последовательность $phi in N^N$, что $phi^((m)) = f(m)$ для каждого $m in N$.
Тогда $x in F''_(m,phi^((m)))$ для каждого $m in N$, т.~е.
$
  x in inter.big_m F''_(m,phi^((m)))
  subset union.big_phi inter.big_m F''_(m,phi^((m))).
$

Выведем теперь из
@eq-double-sequence-flattening–@eq-countable-distributivity-baire-indices
формулу

#math.equation(
  block: true,
  numbering: n => "(°" + str(n) + ")",
  $
    union.big_psi inter.big_m union.big_phi inter.big_n G_(psi,phi,m,n)
    = union.big_theta inter.big_p
    G_(K^* lr((theta)),(L^* lr((theta)))^((K(p))),K(p),L(p)),
  $,
) <eq-fourfold-baire-operation-reduction>

которая нам пригодится в гл.~@chapter-descriptive-set-theory. Здесь $G$~—
функция четырех переменных, определенная на декартовом произведении
$N^N times N^N times N times N$, а значениями ее являются множества.

Заменяя $F''_(m,phi)$ в равенстве @eq-countable-distributivity-baire-indices на
$inter.big_n G_(psi,phi,m,n)$ (где $psi$~— произвольная, но фиксированная
последовательность), получаем
$
  inter.big_m union.big_phi inter.big_n G_(psi,phi,m,n)
  = union.big_phi inter.big_m inter.big_n G_(psi,phi^((m)),m,n).
$

Таким образом, левая часть равенства @eq-fourfold-baire-operation-reduction
равна
$union.big_psi union.big_phi inter.big_m inter.big_n G_(psi,phi^((m)),m,n)$. С
помощью @eq-double-sequence-flattening и @eq-double-baire-family-flattening
получаем из этого выражения правую часть равенства
@eq-fourfold-baire-operation-reduction.

=== Упражнения

+ Доказать, что характеристическая функция (определенная формулой
  @eq-characteristic-function) обладает следующими свойствами: a)
  $f_0 lr((x)) = 0$, b) $f_1 lr((x)) = 1$, c)
  $f_(-X) lr((x)) = 1 - f_X lr((x))$, d)
  $f_(A inter B) lr((x)) = f_A lr((x)) dot f_B lr((x))$, e)
  $f_(A-B) lr((x)) = f_A lr((x)) - f_(A inter B) lr((x))$.
+ Если $F_0 subset F_1 subset F_2 subset dots$, то
  $union.big_(n=0)^infinity F_n = setlim_(n -> infinity) F_n$.
+ Если $F_0 supset F_1 supset F_2 supset dots$, то
  $inter.big_(n=0)^infinity F_n = setlim_(n -> infinity) F_n$.
+ Если $F_0 = 1$, то
  $
    1 = (F_0 - F_1) union (F_1 - F_2) union (F_2 - F_3)
    union dots union inter.big_(n=0)^infinity F_n.
  $
  Если, кроме того, $F_0 supset F_1 supset F_2 supset dots$, то
  $
    (F_1 - F_2) union (F_3 - F_4) union dots union inter.big_(n=0)^infinity F_n
    = 1 - [(F_0 - F_1) union (F_2 - F_3) union dots].
  $
+ Если $k_1 < k_2 < dots$, то
  $
    lowerlim_(n -> infinity) F_n subset lowerlim_(n -> infinity) F_(k_n),
    quad upperlim_(n -> infinity) F_(k_n) subset upperlim_(n -> infinity) F_n.
  $
+ Если $inter.big_(n=1)^infinity A_n inter inter.big_(n=1)^infinity B_n = 0$, то
  $
    inter.big_(n=1)^infinity A_n
    subset union.big_(n=1)^infinity [A_n inter (B_(n-1) - B_n)],
    quad "где" B_0 = 1.
  $
+ $union.big_(n=1)^infinity A_n = union.big_(n=1)^infinity B_n$, где $B_1 = A_1$
  и $B_n = A_n - (A_1 union dots union A_(n-1))$ для $n > 1$.
+ Если $union.big_n inter.big_m B_(n,m) = A = inter.big_m union.big_n C_(n,m)$ и
  $union.big_(n,m) C_(n,m+1) subset union.big_n C_(n,m)$, то
  $
    A = setlim_(n -> infinity) A_n, quad "где"
    A_n = union.big_(k=1)^infinity (B_(k,1) inter dots inter B_(k,n))
    inter (C_(1,k) union dots union C_(n,k)).
  $
+ Доказать, что a) $lowerlim (-A_n) = -(upperlim A_n)$, b)
  $upperlim (-A_n) = -(lowerlim A_n)$, c)
  $lowerlim (A_n inter B_n) = lowerlim A_n inter lowerlim B_n$, d)
  $upperlim (A_n union B_n) = upperlim A_n union upperlim B_n$, e)
  $inter.big_(n=1)^infinity A_n subset lowerlim A_n
  subset upperlim A_n subset union.big_(n=1)^infinity A_n$, f)
  $lowerlim A_n union lowerlim B_n subset lowerlim (A_n union B_n)$, g)
  $upperlim (A_n inter B_n) subset upperlim A_n inter upperlim B_n$, h)
  $A minus.dot lowerlim A_n subset upperlim (A minus.dot A_n)$,
  $A minus.dot upperlim A_n subset upperlim (A minus.dot A_n)$,

  и показать, что обратные включения неверны.
+ #ix("Функция", sub: "непрерывная")Функцию $f$, сопоставляющую множествам
  множества, называют _непрерывной_, если для каждой сходящейся
  последовательности
  $F_1, F_2, dots$
  $ f (setlim_(n -> infinity) F_n) = setlim_(n -> infinity) f(F_n). $

  Доказать непрерывность функций $X union Y$, $X inter Y$, $-X$ и вообще функций
  $union.big_n F_n$, $inter.big_n F_n$ относительно каждой компоненты.
+ #ix("Марчевский", kind: "names") (Марчевский) Доказать, что последовательность
  $F_n$ сходится, если
  $ inter.big_i (F_(m_i) minus.dot F_(n_i)) = 0 $
  для каждой последовательности пар $chevron.l m_i, n_i chevron.r$, для которой
  $lim_(i -> infinity) m_i = lim_(i -> infinity) n_i = infinity$.
+ Если $K$~— семейство таких подмножеств множества $N$, что их дополнение до $N$
  конечно, то $D_K lr((F)) = lowerlim F_n$. Если $K$~— семейство бесконечных
  подмножеств множества $N$, то $D_K lr((F)) = upperlim F_n$ (см.
  §~@sec-infinite-unions-intersections,
  упражнение~@ex-generalized-set-operation). Используя эти результаты, обобщить
  операции $upperlim$, $lowerlim$ на случай, когда аргумент представляет собой
  функцию, определенную на произвольном множестве $T$ (не обязательно на
  множестве $N$).
