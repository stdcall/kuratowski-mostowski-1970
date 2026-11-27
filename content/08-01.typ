#import "statements.typ": fresh-par
#import "statements.typ": exercise-numbers
#import "statements.typ": corollary, definition, proof, theorem
#import "indexing.typ": ix

Цель настоящей главы — показать применение теории вполне упорядоченных множеств
в арифметике кардинальных чисел.

#import "book-style.typ": section-note
#section-note(<sec-countable-ordinals>)[Эти числа #ix(
    "Кантор",
    kind: "names",
  )Кантор называл _числами второго класса_ (к первому классу Кантор относил
  конечные числа).]
== Порядковые числа мощности $frak(a)$ <sec-countable-ordinals>

#ix("Числа второго класса", target: <sec-countable-ordinals>) Мощностью
порядкового числа $xi$ называется мощность произвольного упорядоченного
множества типа $xi$. Это кардинальное число обозначается $overline(xi)$. Таким
образом,
#ix("мощность порядкового числа ξ", kind: "symbols", display: [$overline(xi)$ —
  мощность порядкового числа $xi$])
$ overline(xi)=overline(overline(W(xi))). $
Порядковые числа мощности $frak(a)$ можно определить как типы вполне
упорядоченных счетных множеств. Отсюда непосредственно следует

#theorem[
  Существует множество всех порядковых чисел мощности $frak(a)$.
] <thm-countable-ordinals-form-set>

#ix(
  "наименьшее несчетное порядковое число",
  kind: "symbols",
  display: [$Omega$ — наименьшее несчетное порядковое число],
)
#definition[
  $Omega$ — наименьшее из порядковых чисел, превышающих все порядковые числа
  мощности $frak(a)$. Это число существует в силу
  следствия~@th-ordinal-least-excluded §~@sec-ordinal-numbers
  гл.~@chapter-well-orders.
] <def-first-uncountable-ordinal>

#theorem[
  $(xi<Omega) equiv (overline(xi)<=frak(a))$.
] <thm-countable-ordinal-bound>
#proof[
  Если $overline(xi)<=frak(a)$, то $xi<Omega$ по
  определению~@def-first-uncountable-ordinal. Обратно, если $xi<Omega$, то
  найдется такое число $zeta$, что $xi<=zeta$ и $overline(zeta)=frak(a)$, откуда
  $overline(xi)<=overline(zeta)=frak(a)$.
]

#ix("мощность порядкового числа Ω", kind: "symbols", display: [$aleph_1$ —
  мощность порядкового числа $Omega$])
#definition[
  $aleph_1=overline(Omega)$#footnote[
    $aleph$ (алеф) — первая буква еврейского алфавита.
  ], т.~е. $aleph_1=overline(overline(W(Omega)))$.
] <def-aleph-one>
#fresh-par[
  Полагая в теореме~@thm-countable-ordinal-bound $xi=Omega$, получаем
  $not (aleph_1<=frak(a))$, а так как очевидно, что $frak(a)<=aleph_1$, то
  отсюда вытекает
]

#corollary[$aleph_1>frak(a)$.] <cor-aleph-one-uncountable>
Таким образом, множество чисел $xi$, для которых $overline(xi)<=frak(a)$, т.~е.
множество $W(Omega)$, несчетно.

#theorem[
  Если $frak(m)<aleph_1$, то $frak(m)<=frak(a)$.
] <thm-no-cardinal-between-countable-aleph-one>
Другими словами, _между $frak(a)$ и $aleph_1$ нет кардинальных чисел_.
#proof[
  Пусть $frak(m)<aleph_1$. Существует такое множество $M subset W(Omega)$, что
  $overline(overline(M))=frak(m)$. Обозначим $overline(M)=xi$. Тогда
  $xi<=Omega$. Но $xi!=Omega$, потому что в противном случае было бы
  $overline(xi)=overline(Omega)$, т.~е. $frak(m)=aleph_1$. Значит, $xi<Omega$ и
  по теореме~@thm-countable-ordinal-bound $overline(xi)<=frak(a)$, а потому
  $frak(m)<=frak(a)$.
]

Для порядковых чисел $xi<Omega$ принцип индукции имеет следующий вид.
#ix("Принцип", sub: "индукции для порядковых чисел")
#ix("Семейство множеств", sub: "индуктивное")
#theorem[
  Пусть множество $A$ порядковых чисел удовлетворяет условиям
  #enum(numbering: "(I)")[
    $0 in A$,
  ][
    $(xi in A) arrow (xi+1) in A$,
  ][
    если $phi$ — возрастающая последовательность и $phi(n) in A$ для $n in N$,
    то $[lim_n phi(n)] in A$.
  ]
  Тогда $W(Omega) subset A$.
] <thm-countable-ordinal-induction>
#proof[
  Предположим противное и обозначим через $alpha$ такое наименьшее порядковое
  число, что $alpha<Omega$ и $alpha in.not A$. По (I) $alpha!=0$. Если $alpha$ —
  не предельное число, т.~е. $alpha=xi+1$, то в силу (II) $xi in A$ влечет
  $alpha in A$, что противоречит определению $alpha$. Пусть $alpha$ — предельное
  число. Так как $overline(alpha)<=frak(a)$, то существует отношение $R$, вполне
  упорядочивающее множество натуральных чисел $N$ в тип $alpha$. Определим по
  индукции последовательность $k_0,k_1,dots$ натуральных чисел: $k_0$ — первый
  элемент множества $N$ относительно $R$ и $k_(n+1)$ — наименьшее среди чисел
  $k>k_n$, для которых $overline(O_R lr((k_n)))<overline(O_R lr((k)))$, где
  $O_R lr((k))$ — отрезок множества $N$, определяемый числом $k$. Так как
  $alpha$ — предельное число, то такое $k$ существует.

  Пусть $phi(n)=overline(O_R lr((k_n)))$. Тогда $phi(n)<phi(n+1)$. Кроме того,
  $phi(n)<alpha$ для $n=0,1,2,dots$, поскольку $O_R lr((k_n))$ — отрезок
  множества типа $alpha$. Если $xi<alpha$, то найдется такое число $m$, что
  $overline(O_R lr((m)))=xi$. Можно считать $m>k_0$: в порядке типа $alpha$ выше
  любой точки имеется бесконечно много точек, поэтому номер одной из них больше
  $k_0$. Если мы заменили $m$ такой точкой, то $overline(O_R lr((m)))>=xi$.
  Выберем $n$ так, чтобы $k_n<m<=k_(n+1)$. По выбору $k_(n+1)$ имеем
  $O_R lr((m)) subset O_R lr((k_(n+1)))$, поэтому $xi<=phi(n+1)$. Следовательно,
  $alpha=lim_(n<omega) phi(n)$. Так как $phi(n)<alpha$, то $phi(n) in A$ для
  $n=0,1,2,dots$ и по (III) $alpha in A$. А это снова противоречит определению
  числа $alpha$, и потому наше предположение неверно.
]
Очевидно, что множество $W(Omega)$ удовлетворяет условиям (I) и (II). На самом
деле для $W(Omega)$ верна даже более общая

#theorem[
  Если $xi<Omega$ и $eta<Omega$, то $xi+eta<Omega$ и $xi dot eta<Omega$.
] <thm-countable-ordinal-arithmetic>
Действительно, $overline(eta+xi)=overline(eta)+overline(xi)$ и
$overline(xi dot eta)=overline(xi) dot overline(eta)$. Так как
$overline(xi)<=frak(a)$ и $overline(eta)<=frak(a)$, то
$overline(xi+eta)<=frak(a)$ и $overline(xi dot eta)<=frak(a)$ (ибо
$frak(a)+frak(a)=frak(a)=frak(a) dot frak(a)$).

С помощью аксиомы выбора покажем, что множество $W(Omega)$ удовлетворяет условию
(III). #theorem(choice: true)[
  Если $phi(1)<phi(2)<dots$ и $phi(n)<Omega$, то $lim_(n<omega) phi(n)<Omega$.
] <thm-countable-supremum-countable-ordinals>
Действительно, пусть $alpha=lim_(n<omega) phi(n)$. Тогда
$W(alpha)=union.big_n W(phi(n))$. Множество $W(alpha)$, будучи суммой счетного
числа счетных множеств, счетно. Значит, $alpha<Omega$.

Пусть $F_alpha$ — множество, определенное на стр.~@pg-borel-families. #theorem(
  choice: true,
)[
  Семейство $F_Omega$ совпадает с семейством $B$ борелевских множеств (т.~е. с
  наименьшим $sigma$-аддитивным и $sigma$-мультипликативным семейством,
  содержащим все замкнутые множества).
] <thm-borel-hierarchy-omega-one>
#proof[
  Трансфинитной индукцией по $alpha$ легко показать, что $F_alpha subset B$ для
  каждого $alpha$ (в частности, для $alpha=Omega$). Остается доказать, что
  семейство $F_Omega$ $sigma$-аддитивно и $sigma$-мультипликативно. Сначала
  заметим, что каждый член $F_Omega$ уже принадлежит некоторому $F_eta$,
  $eta<Omega$. По определению $F_Omega$ он является пересечением
  последовательности множеств из предшествующих семейств. Наименьшие индексы
  этих множеств ограничены некоторым четным $eta<Omega$ по теореме
  @thm-countable-supremum-countable-ordinals, причем $eta$ можно выбрать строго
  больше всех этих индексов. Тогда пересечение принадлежит $F_eta$. Обозначим
  через $X$ такую последовательность множеств, что $X_n in F_Omega$ для каждого
  $n$. Тогда для каждого $n$ существует такое порядковое число $alpha_n$, что
  $X_n in F_(alpha_n)$. Для определенности возьмем $alpha_0$ наименьшим числом,
  для которого $X_0 in F_(alpha_0)$, а при $n>0$ будем считать $alpha_n$
  наименьшим порядковым числом, превышающим $alpha_(n-1)$, из всех, для которых
  $X_n in F_(alpha_n)$. По теореме~@thm-countable-supremum-countable-ordinals
  найдется такое число $beta$, что $alpha_n<beta<Omega$ для каждого $n$. Более
  того, можно считать $beta$, например, нечетным. Тогда
  $
    union.big_n X_n in (union.big_(gamma<beta) F_gamma)_sigma
    =F_beta subset F_Omega quad "и" quad
    inter.big_n X_n in (union.big_(gamma<beta+1) F_gamma)_delta
    =F_(beta+1) subset F_Omega,
  $
  и теорема доказана.
]

*Упражнения*

#enum(numbering: exercise-numbers.with((
  "3": <hint-stabilizing-closed-chain>,
  "4": <hint-derivative-stabilization>,
  "5": <hint-cantor-bendixson-decomposition>,
  "6": <hint-power-set-ordinal-bound>,
)))[
  Доказать (не пользуясь аксиомой выбора), что если $alpha<Omega$ и
  $beta<Omega$, то $alpha^beta<Omega$.
][
  #text[♯] Пусть $Phi_alpha$ — семейство аналитически представимых функций
  класса $alpha$ (см. стр.~@pg-analytic-function-classes). Доказать, что сумма
  $union.big_(alpha<Omega) Phi_alpha$ будет наименьшим из семейств функций
  вещественного переменного, удовлетворяющих условиям:
  #enum(numbering: "(I)")[
    каждая непрерывная функция принадлежит этому семейству;
  ][
    если $f_n$ принадлежит этому семейству для $n in N$ и
    $f(x)=lim_(n arrow infinity) f_(n)(x)$ для каждого $x$, то $f$ также
    принадлежит этому семейству.
  ]
  Обсудить роль аксиомы выбора в доказательстве этого утверждения.
][
  #metadata("exercise") <ex-stabilizing-closed-chain>
  Если ${X_alpha}_(alpha<Omega)$ — последовательность типа $Omega$ замкнутых
  множеств пространства $cal(E)$ или $N^N$ и $X_alpha supset X_beta$ для всех
  $alpha<beta<Omega$, то существует такое число $beta<Omega$, что
  $X_alpha=X_beta$ для всех $alpha>=beta$.

  #metadata(none) <hint-stabilizing-closed-chain>
  @ex-stabilizing-closed-chain[_Указание:_] Обозначьте через $N_0,N_1,N_2,dots$
  счетную базу окрестностей рассматриваемого пространства: для каждой точки $x$
  и каждой ее открытой окрестности $U$ найдется $N_m$ с $x in N_m subset U$.
  Если стабилизации нет, выделите строго убывающую подпоследовательность длины
  $Omega$ и далее обозначайте ее члены теми же буквами $X_alpha$. Поставьте в
  соответствие порядковому числу $alpha$, для которого $X_alpha!=X_(alpha+1)$,
  наименьшее из чисел $m$, для которых
  $N_m inter X_alpha!=0=N_m inter X_(alpha+1)$, и покажите, что различным
  $alpha$ соответствуют различные натуральные числа.
][
  #metadata("exercise") <ex-derivative-stabilization>
  Доказать, что если $A$ — произвольное подмножество в $cal(E)$ (или $N^N$), то
  в трансфинитной последовательности его производных (см.
  пример~@example-transfinite-derivative §~@sec-transfinite-recursion
  гл.~@chapter-well-orders) существует такой член $A^((beta))$, что
  $A^((beta))=A^((alpha))$ для $alpha>=beta$ и $beta<Omega$.

  #metadata(none) <hint-derivative-stabilization>
  @ex-derivative-stabilization[_Указание:_] Используйте
  упражнение~@ex-stabilizing-closed-chain и то, что все множества $A^((alpha))$
  замкнуты.
][
  #metadata("exercise") <ex-cantor-bendixson-decomposition>
  #ix("Теорема", sub: "Кантора—Бендиксона")
  Доказать следующую теорему #ix("Бендиксон", kind: "names")Кантора—Бендиксона:
  каждое замкнутое множество $A subset cal(E)$ (или $A subset N^N$) представляет
  собой сумму счетного множества и совершенного множества.

  #metadata(none) <hint-cantor-bendixson-decomposition>
  @ex-cantor-bendixson-decomposition[_Указание:_] Покажите, что разность $A-A'$
  счетна (см. упражнение~@ex-isolated-points-countable §~@sec-countable-sets
  гл.~@chapter-cardinal-numbers).
  #text[♯]
][
  #metadata("exercise") <ex-power-set-ordinal-bound>
  Показать (не пользуясь аксиомой выбора), что $2^(2^frak(a))>=aleph_1$.

  #metadata(none) <hint-power-set-ordinal-bound>
  @ex-power-set-ordinal-bound[_Указание:_] Разложите множество $2^(N times N)$ в
  сумму $Z union union.big_(xi<Omega) Z_xi$, где $Z_xi$ — множество отношений,
  вполне упорядочивающих свои поля в тип $xi$, а $Z$ — множество отношений, не
  вполне упорядочивающих свои поля.
]
