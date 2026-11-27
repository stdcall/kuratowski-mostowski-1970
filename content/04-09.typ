#import "statements.typ": example
#import "book-style.typ": diagram-intro
#import "indexing.typ": ix
#import "02-defs.typ": all
#import "04-defs.typ": setlim
#import "diagrams/04-09-inverse-system.typ": inverse-square
#let inverselim = math.op($limits(upright("Lim"))_arrow.l$, limits: true)

#block(breakable: false)[
  == Обратные системы и их пределы <sec-inverse-systems-limits>

  Пусть даны

  #enum(
    numbering: "a)",
    [произвольное множество $X$,],
    [упорядоченное (или квазиупорядоченное) отношением $<=$ множество $T$,],
  )
]

#enum(
  numbering: "a)",
  start: 3,
  [функция $F in (2^X)^T$, такая, что $F_t subset X$ для каждого $t in T$,],
  [функция $f in product_(t_0<=t_1) F_(t_0)^(F_(t_1))$, которую можно записать в
    виде

    #math.equation(
      block: true,
      numbering: "(1)",
      $
        f_(t_0 t_1) in F_(t_0)^(F_(t_1)), quad "или" quad
        f_(t_0 t_1): F_(t_1) arrow.r F_(t_0), quad "где" t_0 <= t_1.
      $,
    ) <eq-inverse-system-maps>
  ],
)

Пусть функция $f$ удовлетворяет условиям

#math.equation(
  block: true,
  numbering: "(1)",
  $
    f_(t_0 t_1) compose f_(t_1 t_2) = f_(t_0 t_2),
    quad "где" t_0 < t_1 < t_2,
  $,
) <eq-inverse-system-composition>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    f_(t t) "для каждого" t in T "является равенством."
  $,
) <eq-inverse-system-identity>

#ix("Обратная система")#ix("Предел", sub: "обратный обратной системы")#ix(
  "обратный предел",
  kind: "symbols",
  display: [$F_infinity$, $inverselim bold(U)$,
    $setlim_(t_0<t_1) (F_t,f_(t_0 t_1))$ — обратный предел обратной системы
    $bold(U)$],
)Система $bold(U) = (X,T,F,f)$ называется _обратной системой_. _Обратным
пределом_ этой системы, обозначаемым
$
  F_infinity, quad inverselim bold(U) quad "или" quad
  setlim_(t_0<t_1) (F_t,f_(t_0 t_1)),
$
называется подмножество произведения $product_(t in T) F_t$, состоящее из таких
элементов $phi$, что

#math.equation(
  block: true,
  numbering: "(1)",
  $
    f_(t_0 t_1) lr([phi(t_1)]) = phi(t_0).
  $,
) <eq-inverselimit-compatibility>

Пусть $f_t$ обозначает $t$-ю координату функции $phi$, т.~е. функцию
$f_t: F_infinity arrow.r F_t$, определенную равенством

#math.equation(
  block: true,
  numbering: "(1)",
  $
    f_t lr((phi)) = phi(t).
  $,
) <eq-inverselimit-projection>

Тогда

#math.equation(
  block: true,
  numbering: "(1)",
  $
    f_(t_0 t_1) compose f_(t_1) = f_(t_0).
  $,
) <eq-inverselimit-projection-compatibility>

Если даны две обратные системы $(X,T,F,f)$, $(Y,T,G,g)$ и функция
$h in product_(t in T) G_t^(F_t)$, т.~е.
$ h_t: F_t arrow.r G_t, $
#diagram-intro[и диаграмма]

#inverse-square(
  $F_(t_0)$,
  $F_(t_1)$,
  $G_(t_0)$,
  $G_(t_1)$,
  $f_(t_0 t_1)$,
  $g_(t_0 t_1)$,
  $h_(t_0)$,
  $h_(t_1)$,
)

коммутативна, т.~е.
$
  h_(t_0) compose f_(t_0 t_1) = g_(t_0 t_1) compose h_(t_1),
  quad "если" t_0 <= t_1,
$
то можно так определить отображение
$ h_infinity: F_infinity arrow.r G_infinity, $
#diagram-intro[чтобы диаграмма]

#inverse-square(
  $F_t$,
  $F_infinity$,
  $G_t$,
  $G_infinity$,
  $f_t$,
  $g_t$,
  $h_t$,
  $h_infinity$,
)

для каждого $t in T$ была коммутативна. Для этого достаточно для каждого
$phi in F_infinity$ задать $psi = h_infinity lr((phi))$ условием
$ psi(t) = h_t lr((phi(t))). $

Легко доказать, что если $h_t$~— взаимно однозначное отображение множества $F_t$
на $G_t$ для каждого $t$, то $h_infinity$~— взаимно однозначное отображение
множества $F_infinity$ на $G_infinity$.

#example[
  Пусть множество $T$ упорядочено отношением равенства. Тогда
  $F_infinity = product_(t in T) F_t$.
] <example-discrete-inverse-system>

#example[
  Пусть множество $T$ направлено, $F_t = X$ для каждого $t in T$ и
  $f_(t_0 t_1): X arrow.r X$~— тождественное отображение. Тогда $F_infinity$
  является множеством всех констант $phi: T arrow.r X$.
] <example-constant-inverse-system>

Для доказательства заметим, что если $t_0 != t_1$, то существует такое $t_2$,
что $t_0 <= t_2$ и $t_1 <= t_2$. Отсюда $f_(t_0 t_2) lr([phi(t_2)]) = phi(t_2)$,
и тогда, согласно @eq-inverselimit-compatibility, $phi(t_0) = phi(t_2)$.
Аналогично $phi(t_1) = phi(t_2)$, поэтому $phi(t_0) = phi(t_1)$.

#example[
  Множество $Y^X$ всех отображений $alpha: X arrow.r Y$ можно с помощью операции
  сужения $alpha|_A$ представить как обратный предел множеств $Y^A$, где
  $A subset X$. Для этого надо в качестве направленного множества $T$ взять
  множество $2^X$, упорядоченное отношением включения, функцию $F$ задать
  равенством $F_A = Y^A$ для $A subset X$ и каждой паре $A_0 subset A_1$
  поставить в соответствие функцию $f_(A_0 A_1): Y^(A_1) arrow.r Y^(A_0)$,
  определенную равенством
  $ f_(A_0 A_1) lr((alpha)) = alpha|_(A_0), quad "где" alpha in Y^(A_1). $
] <example-function-space-limit>

Здесь роль множества $X$ в обратной системе играет множество $S$ всех сужений,
т.~е. $S = union.big_(A subset X) Y^A$.

Поставим в соответствие каждому элементу $alpha in Y^X$ элемент
$Phi(alpha) in product_A Y^A$, определенный условием
$ [Phi(alpha)]_A = alpha|_A. $

Легко проверить, что $Phi(alpha) in inverselim (S,2^X,F,f)$, т.~е.
$ Phi: Y^X arrow.r inverselim (S,2^X,F,f). $

При этом $Phi$ отображает $Y^X$ на все множество $inverselim (S,2^X,F,f)$.
Действительно, пусть $phi in inverselim (S,2^X,F,f)$. Тогда $phi_A in Y^A$ для
каждого $A subset X$. Определим $alpha in Y^X$ условием
$alpha(x) = phi_({x}) lr((x))$. Легко видеть, что $Phi(alpha) = phi$, т.~е.
$phi_A lr((x)) = phi_({x}) lr((x))$ для $x in A$.

Наконец, отображение $Phi$ взаимно однозначно. Действительно, если
$alpha_1 != alpha_2$, то существует такое $x_0$, что
$alpha_1 lr((x_0)) != alpha_2 lr((x_0))$, т.~е.
$alpha_1|_({x_0}) != alpha_2|_({x_0})$. Следовательно,
$ [Phi(alpha_1)]_({x_0}) != [Phi(alpha_2)]_({x_0}), $
так что $Phi(alpha_1) != Phi(alpha_2)$.

Следует отметить, что все эти рассуждения остаются в силе, если $X$ и $Y$~—
метрические пространства. Тогда $2^X$ будет семейством компактных подмножеств
пространства $X$, а $Y^A$~— семейством непрерывных отображений
$alpha: A arrow.r Y$.
