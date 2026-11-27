#import "statements.typ": folio
#import "statements.typ": topic
#import "statements.typ": proof, theorem

#let sequence = math.op($bold(F)$, limits: true)

== Отображение множества $N times N$ на $N$ и связанные с ним отображения <sec-pairing-functions>

Определим по индукции несколько важных отображений, которыми в дальнейшем будем
часто пользоваться.

#block(breakable: false)[
  #topic(numbered: true)[Отображение множества $N times N$ на $N$.] Положим для
  $x, y in N$
  $ J(x, y) = binom(x + y + 1, 2) + x. $
]

#theorem[
  Функция $J$ взаимно однозначно отображает множество $N times N$ на $N$.
] <thm-pairing-bijection>

#proof[
  Пусть $J(x, y) = J(a, b)$. Покажем сначала, что $x = a$. Если бы было $x > a$,
  т.~е. $x = a + r$, $r > 0$, то мы имели бы #math.equation(
    block: true,
    numbering: "(1)",
    $binom(a + r + y + 1, 2) + a + r = binom(a + b + 1, 2) + a,$,
  ) <eq-pairing-injective>
  откуда следовало бы, что $b > r + y$, так как при $x >= 1$ $binom(x, 2)$ —
  возрастающая функция. Значит, $b = r + y + s$, где $s > 0$. Подставив в
  @eq-pairing-injective и обозначив $c = a + r + y + 1$, мы получили бы
  $ binom(c, 2) + a + r = binom(c + s, 2) + a. $
  Но это невозможно, так как $a + r < c$, и, значит,
  $
    binom(c, 2) + a + r < binom(c, 2) + c = binom(c + 1, 2)
    <= binom(c + s, 2).
  $
  Аналогично доказывается, что не может быть $x < a$. Значит, $x = a$, и тогда
  $ binom(a + y + 1, 2) = binom(a + b + 1, 2). $
  Предположение $y < b$, т.~е. $b = y + t$, $t > 0$, ведет к противоречию
  $
    binom(a + b + 1, 2) >= binom(a + y + 2, 2)
    > binom(a + y + 1, 2).
  $
  Аналогично сводим к противоречию предположение $y > b$. Итак, взаимная
  однозначность функции $J$ доказана.

  Покажем теперь, что множество $Z$ значений функции $J$ совпадает с $N$. Из
  равенств $J(0, 0) = 0$ и $J(0, 1) = 1$ следует, что $0, 1 in Z$. Пусть
  $n in Z$. Это значит, что существуют $x in N$ и $y in N$, для которых
  $n = J(x, y)$. Если $y > 0$, то
  $
    n + 1 = J(x, y) + 1 = binom(x + y + 1, 2) + x + 1
    = J(x + 1, y - 1) in Z.
  $
  Если $y = 0$, то
  $
    n + 1 = binom(x + 1, 2) + x + 1 = binom(x + 2, 2)
    = J(0, x + 1) in Z.
  $
  Наконец, если $x = y = 0$, то $n = 0$ и $n + 1 = 1$, так что и здесь
  $n + 1 in Z$. Теорема @thm-pairing-bijection доказана.
]

#theorem[
  Существуют функции $K, L$, отображающие $N$ на $N$, для которых
  $J(K(x), L(x)) = x$. Эти функции удовлетворяют неравенствам #math.equation(
    block: true,
    numbering: "(1)",
    $K(x) <= x, quad L(x) <= x.$,
  ) <eq-pairing-projection-bounds>
] <thm-pairing-projections>

#proof[
  Существование функций $K$ и $L$ следует из теоремы
  @th-inverse-product-projections
  (стр.~#folio[@th-inverse-product-projections]), а неравенства
  @eq-pairing-projection-bounds выполняются, так как $x <= J(x, y)$,
  $y <= J(x, y)$.
]

*Замечание.* Интуитивный смысл функций $J, K, L$ становится ясным, если
расположить пары $chevron.l x, y chevron.r$ натуральных чисел в бесконечную
таблицу #math.equation(
  block: true,
  numbering: "(1)",
  $
    chevron.l 0, 0 chevron.r quad chevron.l 0, 1 chevron.r quad
    chevron.l 0, 2 chevron.r quad dots \
    chevron.l 1, 0 chevron.r quad chevron.l 1, 1 chevron.r quad
    chevron.l 1, 2 chevron.r quad dots \
    chevron.l 2, 0 chevron.r quad chevron.l 2, 1 chevron.r quad
    chevron.l 2, 2 chevron.r quad dots \
    dots,
  $,
) <eq-pairing-array>
а затем упорядочить их в последовательность #math.equation(
  block: true,
  numbering: "(1)",
  $
    chevron.l 0, 0 chevron.r, quad chevron.l 0, 1 chevron.r, quad
    chevron.l 1, 0 chevron.r, quad chevron.l 0, 2 chevron.r, quad
    chevron.l 1, 1 chevron.r, quad chevron.l 2, 0 chevron.r, quad dots
  $,
) <eq-pairing-enumeration>
Пара $chevron.l x, y chevron.r$ стоит в этой последовательности на месте
$J(x, y)$. Пара, стоящая на месте $n$, встречается в таблице @eq-pairing-array в
строке с номером $K(n) + 1$ и столбце с номером $L(n) + 1$.

#topic(numbered: true)[Отображение множества $N^(n+1)$ на $N$.] Определим по
индукции последовательность взаимно однозначных функций так, чтобы $k$-я функция
в этой последовательности, обозначаемая $tau_k$, взаимно однозначно отображала
множество $N^(k+1)$ на $N$. Отождествляя каждую одночленную последовательность с
ее единственным членом, положим
$
  tau_0 lr((x)) = x "для" x in N, \
  tau_(k+1) lr((e)) = J(tau_k lr((e |_(k'))), e_(k+1))
  "для" e in N^(k+2).
$

#theorem[
  Функция $tau_k$ взаимно однозначно отображает $N^(k+1)$ на $N$.
] <thm-finite-tuples-enumeration>

#proof[
  Для $k = 0$ теорема очевидна. Предположим, что она верна для $k$. Если
  $e in N^(k+2)$, то $e |_(k') in N^(k+1)$, откуда $tau_k lr((e |_(k'))) in N$ и
  по определению $tau_(k+1) lr((e)) in N$. Это означает, что функция $tau_(k+1)$
  отображает $N^(k+2)$ в $N$. Взаимная однозначность функции $tau_(k+1)$ следует
  из импликаций
  $
    [tau_(k+1) lr((e)) = tau_(k+1) lr((e^*))] arrow.r \
    arrow.r [(tau_k lr((e |_(k'))) = tau_k lr((e^* |_(k')))) and
      (e_(k+1) = e^*_(k+1))] arrow.r \
    arrow.r [(e |_(k') = e^* |_(k')) and (e_(k+1) = e^*_(k+1))]
    arrow.r (e = e^*).
  $
  Осталось доказать, что для каждого $n$ существует такая последовательность
  $e in N^(k+2)$, что $tau_(k+1) lr((e)) = n$. По предположению индукции
  существует такая последовательность $f in N^(k+1)$, что
  $tau_k lr((f)) = K(n)$. Искомой последовательностью $e$ будет
  последовательность, у которой первые $k + 1$ члены совпадают с $f$, а
  последним членом является $L(n)$. Действительно, для такой последовательности
  $e$
  $ tau_(k+1) lr((e)) = J(tau_k lr((f)), L(n)) = J(K(n), L(n)) = n. $
]

#topic(numbered: true)[Отображение множества всех конечных последовательностей
  натуральных чисел на $N$.] Обозначим для $e in N^(k+1)$
$ sigma_0 lr((e)) = J(k, tau_k lr((e))). $
Эта функция взаимно однозначно отображает множество всех непустых конечных
последовательностей натуральных чисел на множество $N$. Отсюда легко получается

#theorem[
  Существует функция $sigma$, отображающая взаимно однозначно множество $S$ всех
  конечных последовательностей натуральных чисел на множество $N$ и
  удовлетворяющая условию $sigma(0) = 0$.
] <thm-finite-sequences-enumeration>

Достаточно для непустых последовательностей $e$ положить
$sigma(e) = 1 + sigma_0 lr((e))$ и $sigma(0) = 0$.

#topic(numbered: true)[Отображение множества $N^(n+1) times N^(n+1)$ на
  $N^(n+1)$ и $N^N times N^N$ на $N^N$.] Пусть $n$ — натуральное число. Положим
для
$e, f in N^(n+1)$
$
  J' lr((e, f)) = sequence_(k <= n) [J(e_k, f_k)], \
  K' lr((e)) = sequence_(k <= n) [K(e_k)], quad
  L' lr((e)) = sequence_(k <= n) [L(e_k)].
$
Таким образом, если $e$ и $f$ — последовательности длины $n + 1$ с членами $e_k$
и $f_k$ соответственно, $k <= n$, то $J' lr((e, f))$ — последовательность длины
$n + 1$ с членами $J(e_k, f_k)$, $k <= n$, а $K' lr((e))$ и $L' lr((e))$ —
последовательности с членами $K(e_k)$ и $L(e_k)$, $k <= n$.

Аналогичные определения принимаем и для бесконечных последовательностей
натуральных чисел. Пусть $phi, psi in N^N$. Положим
$
  J^* lr((phi, psi)) = sequence_(k in N) [J(phi_k, psi_k)], \
  K^* lr((phi)) = sequence_(k in N) [K(phi_k)], quad
  L^* lr((phi)) = sequence_(k in N) [L(phi_k)].
$
Таким образом, $J^* lr((phi, psi))$ — бесконечная последовательность, у которой
$k$-й член равен $J(phi_k, psi_k)$, а $K^* lr((phi))$ и $L^* lr((phi))$ —
бесконечные последовательности, $k$-е члены которых соответственно равны
$K(phi_k)$ и $L(phi_k)$.

#theorem[
  Сужение функции $J'$ на множество $N^(n+1) times N^(n+1)$ взаимно однозначно
  отображает это множество на $N^(n+1)$. Функция $J^*$ взаимно однозначно
  отображает множество $N^N times N^N$ на $N^N$.
] <thm-pointwise-pairing-bijection>

#theorem[
  Для любого $e in N^(n+1)$ и любого $phi in N^N$
  $
    J' lr((K' lr((e)), L' lr((e)))) = e, quad
    J^* lr((K^* lr((phi)), L^* lr((phi)))) = phi.
  $
] <thm-pointwise-pairing-inverses>

Доказательства этих теорем оставляем читателю.

#topic(numbered: true)[Отображение множества $N^N$ на $(N^N)^N$.] Положим для
$k in N$ и
$phi in N^N$
$ phi^((k)) = sequence_(n in N) [phi_(J(k, n))], $
т.~е. $phi^((k))$ — последовательность $phi_(J(k, 0)), phi_(J(k, 1))$,
$phi_(J(k, 2)), dots$.

#theorem[
  Функция $M: phi arrow.r sequence_(k in N) [phi^((k))]$ (ставящая в
  соответствие последовательности $phi$ последовательность
  $phi^((0)), phi^((1)), phi^((2)), dots$) взаимно однозначно отображает
  множество $N^N$ на множество $(N^N)^N$.
] <thm-infinite-sequences-flattening>

#proof[
  Очевидно, что $M(phi) in (N^N)^N$ для каждого $phi in N^N$. Функция $M$
  взаимно однозначна, так как из равенства $M(phi) = M(psi)$ следует, что
  $phi^((k)) = psi^((k))$ для каждого натурального $k$. Тогда
  $phi_(J(k, m)) = psi_(J(k, m))$ для любых $k$ и $m$. В частности, для
  $k = K(n)$ и $m = L(n)$ имеем $phi_n = psi_n$ для всех $n$. Наконец, каждый
  элемент множества $(N^N)^N$ или, другими словами, каждую бесконечную
  последовательность $t$, членами $t_k$ которой являются элементы множества
  $N^N$ ($k$ — произвольное натуральное число), можно представить в виде
  $M(phi)$ при надлежащем выборе $phi$. В самом деле, если $phi$ задать
  равенством $phi_n = t_(K(n)) lr((L(n)))$, то $phi^((k))$ будет
  последовательностью с $n$-м членом
  $t_(K(J(k, n))) lr((L(J(k, n)))) = t_k lr((n))$, т.~е. $phi^((k)) = t_k$ для
  всех $k$. Следовательно, $M(phi) = t$.
]
