#import "statements.typ": example
#import "statements.typ": proof, theorem
#import "indexing.typ": ix
#import "02-defs.typ": all, some

== Определения по индукции <sec-recursive-definitions>

#ix("Определение по индукции")
Наиболее характерной особенностью арифметики натуральных чисел является
возможность определять понятия с помощью индукции. Простейший случай
представляет собой определение последовательности $phi$ (члены которой
принадлежат некоторому множеству $Z$), удовлетворяющей равенствам:

#math.equation(
  block: true,
  numbering: "a)",
  number-align: left + horizon,
  $phi(0) = z, quad phi(n') = e(phi(n), n),$,
) <eq-recursion-simple>

где $z in Z$, а $e$ — функция, отображающая $Z times N$ в $Z$. В более общем
случае рассматривают функцию $f$, отображающую в $Z$ декартово произведение
$Z times N times A$, и определяют функцию $phi in Z^(N times A)$,
удовлетворяющую равенствам

#math.equation(
  block: true,
  numbering: "a)",
  number-align: left + horizon,
  $phi(0, a) = g(a), quad phi(n', a) = f(phi(n, a), n, a),$,
) <eq-recursion-parameter>

где $g in Z^A$. Это — определение по индукции с параметром $a$, пробегающим
множество $A$.

Схемы @eq-recursion-simple и @eq-recursion-parameter соответствуют переходу «от
$n$ к $n + 1$», т.~е. значение $phi(n')$ (или $phi(n', a)$) зависит от значения
$phi(n)$ (или $phi(n, a)$). Значение $phi(n')$ может зависеть от всех значений
$phi(m)$, где $m <= n$ (т.~е. $m in n'$). В случае индукции с параметром
значение $phi(n', a)$ может зависеть от всех значений $phi(m, a)$, где $m <= n$;
или даже от всех значений $phi(m, b)$, где $b in A$ и $m <= n$. Таким образом,
мы приходим к следующим схемам определений по индукции:

#math.equation(
  block: true,
  numbering: "a)",
  number-align: left + horizon,
  $phi(0) = z, quad phi(n') = h(phi |_(n'), n),$,
) <eq-recursion-history>
#math.equation(
  block: true,
  numbering: "a)",
  number-align: left + horizon,
  $phi(0, a) = g(a), quad phi(n', a) = H(phi |_(n' times A), n, a).$,
) <eq-recursion-parameter-history>

В схеме @eq-recursion-history $z in Z$ и $h in Z^(C times N)$, где $C$ —
множество конечных последовательностей с членами из $Z$. В схеме
@eq-recursion-parameter-history $g in Z^A$ и $H in Z^(T times N times A)$, где
$T$ — множество функций со значениями в $Z$ и областью определения в
$N times A$#footnote[
  Схему (c) можно еще обобщить, полагая, что функция $h$ определена не на всем
  множестве $C times N$, а только на множестве пар вида
  $chevron.l c, n chevron.r$, где $c in Z^n$. Аналогично можно обобщить схему
  (d). Однако такие обобщения не играют большой роли.
].

=== Примеры определений по индукции

#example[
  Функция $m + n$:
  $ m + 0 = m, quad m + n' = (m + n)'. $
  Это определение попадает под схему @eq-recursion-parameter, где $Z = A = N$,
  $g(a) = a$ и $f(p, n, a) = p'$.
] <example-recursive-addition>

#example[
  Функция $binom(n, 2)$:
  $ binom(0, 2) = 0, quad binom(n', 2) = binom(n, 2) + n. $
  Это определение попадает под схему @eq-recursion-simple, где $Z = N$, $z = 0$,
  $e(p, n) = p + n$.
] <example-recursive-binomial>

#example[
  Пусть в схеме @eq-recursion-parameter $Z = A = X^X$, $g(a) = I_X$ и
  $f(u, n, a) = u compose a$. Тогда
  $ phi(0, a) = I_X, quad phi(n', a) = phi(n, a) compose a. $
  #ix("Функции", sub: "n-я итерация")
  #ix("n-я итерация функции", kind: "symbols", display: [$a^n$ — $n$-я итерация
    функции $a$])
  Функцию $phi(n, a)$ будем обозначать $a^n$ и называть $n$-й итерацией функции
  $a$. Таким образом, $a^0 lr((x)) = x$, $a^(n') lr((x)) = a^n lr((a(x)))$, где
  $x in X$, $a in X^X$, $n in N$.
] <example-iterated-function>

#example[
  Пусть $A = N^N$, и пусть в схеме @eq-recursion-parameter $g(a) = a_0$ и
  $f(u, n, a) = u + a_(n')$. Тогда
  $ phi(0, a) = a_0, quad phi(n', a) = phi(n, a) + a_(n'). $
  Функция $phi$, определенная по такой схеме, обозначается $sum_(i=0)^n a_i$.
  Аналогично определяется $product_(i=0)^n a_i$, $max_(i <= n) a_i$ и т.~п.
] <example-recurrent-sequence>

Очевидно, что схема @eq-recursion-parameter-history наиболее общая из всех
упомянутых здесь схем. Это означает, что при подходящем выборе функций $g$ и $H$
можно получить из @eq-recursion-parameter-history любую из схем (a)–(c).
Например, возьмем в качестве $H$ функцию, определенную равенством
$
  H(c, n, a) = f(c(n, a), n, a) "для" a in A, n in N,
  c in Z^(N times A);
$
получим из @eq-recursion-parameter-history схему @eq-recursion-parameter.

Покажем теперь, что схему @eq-recursion-parameter-history в свою очередь можно
свести к схеме @eq-recursion-simple. Пусть $g$ и $H$ — функции, принадлежащие
соответственно $Z^A$ и $Z^(T times N times A)$, и пусть $phi$ — функция,
удовлетворяющая схеме @eq-recursion-parameter-history. Покажем, что
последовательность $Psi$, заданную формулой $Psi_n = phi |_(n' times A)$, можно
определить схемой @eq-recursion-simple.

Очевидно, что $Psi_n in T$ для каждого $n$. Первый член последовательности $Psi$
равен $phi |_(0' times A)$, т.~е. множеству
$ z^* = {chevron.l chevron.l 0, a chevron.r, g(a) chevron.r: a in A}. $
Связь между $Psi_n$ и $Psi_(n')$ задается формулой
$ Psi_(n') = Psi_n union phi |_({n'} times A), $
причем второе слагаемое равно
$
  {chevron.l chevron.l n', a chevron.r, phi(n', a) chevron.r: a in A}
  = {chevron.l chevron.l n', a chevron.r,
    H(Psi_n, n, a) chevron.r: a in A}.
$
Отсюда видно, что последовательность $Psi$ можно определить схемой
@eq-recursion-simple, заменяя в этой схеме $Z$ на $T$, элемент $z$ множеством
$z^*$ и полагая
$
  e(c, n) = c union {chevron.l chevron.l n', a chevron.r,
    H(c, n, a) chevron.r: a in A}
$
для $c in T$ с областью определения $n' times A$; для остальных $c in T$ положим
$e(c, n) = c$.

Теперь докажем существование и единственность функции, удовлетворяющей
равенствам @eq-recursion-simple. Такая теорема позволит нам пользоваться
определениями по индукции по схеме @eq-recursion-simple. Согласно сделанному
выше замечанию, отсюда будет следовать существование функций, удовлетворяющих
равенствам (b), (c) и (d). Единственность этих функций доказывается так же, как
и для схемы @eq-recursion-simple, и в дальнейшем мы будем пользоваться
определениями по индукции по любой из схем (a)–(d).

#theorem[
  Если $Z$ — произвольное множество, $z in Z$ и $e in Z^(Z times N)$, то
  существует одна и только одна последовательность $phi$, удовлетворяющая
  равенствам @eq-recursion-simple.
] <thm-recursion-function>

#proof[
  *Единственность.* Пусть равенствам @eq-recursion-simple удовлетворяют две
  последовательности $phi_1$ и $phi_2$. Рассмотрим множество
  $K = {n: phi_1 lr((n)) = phi_2 lr((n))}$. Из @eq-recursion-simple следует, что
  множество $K$ индуктивно, поэтому $N subset K$ и $phi_1 = phi_2$.

  *Существование.* Пусть $Phi(z, n, t)$ — высказывательная функция
  $e(z, n) = t$, а $Psi(n, z, F)$ — высказывательная функция
  $
    (F "есть функция") and (D_"л" lr((F)) = n') and (F(0) = z) and \
    and all_(m in n) Phi(F(m), m, F(m')).
  $
  Другими словами, $F$ — функция, определенная на множестве чисел $<= n$, для
  которой $F(0) = z$ и $F(m') = e(F(m), m)$ для всех $m < n$.

  Докажем по индукции, что существует единственная функция $F_n$,
  удовлетворяющая $Psi(n, z, F_n)$. Единственность доказывается так же, как
  единственность последовательности $phi$. Докажем существование функции $F_n$.
  Для $n = 0$ достаточно взять в качестве $F_n$ множество
  ${chevron.l 0, z chevron.r}$. Если $n in N$ и $F_n$ удовлетворяет
  $Psi(n, z, F_n)$, то
  $F_(n') = F_n union {chevron.l n', e(F_n lr((n)), n) chevron.r}$
  удовлетворяет $Psi(n', z, F_(n'))$.

  В качестве $phi$ возьмем множество таких пар $chevron.l n, s chevron.r$, что
  $n in N$, $s in Z$ и
  $ some_F [Psi(n, z, F) and (s = F(n))]. $
  Так как $F$ — единственная функция, удовлетворяющая $Psi(n, z, F)$, то $phi$
  будет функцией. Для $n = 0$ имеем $phi(0) = F_0 lr((0)) = z$. Если $n in N$,
  то $phi(n') = F_(n') lr((n')) = e(F_n lr((n)), n)$ по определению функции
  $F_n$, откуда $phi(n') = e(phi(n), n)$. Теорема @thm-recursion-function
  доказана.
]

Часто определяются по индукции не одна, а одновременно несколько функций (со
значениями из одного и того же множества $Z$), например
$
                      phi(0) = z, & quad psi(0) = t, \
  phi(n') = f(phi(n), psi(n), n), & quad psi(n') = g(phi(n), psi(n), n),
$
где $z, t in Z$, $f, g in Z^(Z times Z times N)$.

Такое определение также сводится к предыдущим. Достаточно заметить, что для
последовательности $theta_n = chevron.l phi_n, psi_n chevron.r$ справедливы
формулы
$ theta_0 = chevron.l z, t chevron.r, quad theta_(n') = e(theta_n, n), $
где $e(u, n) = chevron.l f(K(u), L(u), n), g(K(u), L(u), n) chevron.r$, а $K$ и
$L$ — такие функции, что $K(chevron.l x, y chevron.r) = x$ и
$L(chevron.l x, y chevron.r) = y$ для $x, y in Z$. Таким образом, функция
$theta$ определена индуктивно по схеме @eq-recursion-simple. Определим теперь
функции $phi$ и $psi$ равенствами
$ phi(n) = K(theta_n) "и" psi(n) = L(theta_n). $

Теорему об определениях по индукции можно обобщить на случай операций.
Ограничимся только одним частным случаем. Пусть $Phi$ — такая высказывательная
функция, что
$ all_z all_(n in N) some_t Phi(z, n, t), $
$
  all_z all_(n in N) all_(t_1, t_2)
  [Phi(z, n, t_1) and Phi(z, n, t_2) arrow.r t_1 = t_2].
$

#theorem(note: [Теорема~@thm-recursion-operation является схемой: для каждой
  высказывательной функции получаем отдельную теорему.])[
  Для любого множества $S$ существует одна и только одна такая
  последовательность $phi$, что
  $ phi_0 = S "и" all_(n in N) Phi(phi_n, n, phi_(n')). $
] <thm-recursion-operation>

#proof[
  Единственность доказывается так же, как в теореме @thm-recursion-function.

  Для доказательства существования $phi$ рассмотрим высказывательную функцию
  $Psi^* lr((n, S, F))$
  $
    (F "есть функция") and (D_"л" lr((F)) = n') and (F(0) = S) and \
    and all_(m in n) Phi(F(m), m, F(m')).
  $
  Как и в теореме @thm-recursion-function, легко показать, что существует
  единственная функция $F_n$, удовлетворяющая $Psi^* lr((n, S, F_n))$. Чтобы и
  дальше следовать схеме доказательства теоремы @thm-recursion-function, мы
  должны быть уверены, что существует множество, содержащее все элементы вида
  $F_n lr((n))$, где $n in N$. В случае теоремы @thm-recursion-function таким
  множеством было $Z$, потому что область определения высказывательной функции
  $Phi$, которую мы тогда рассматривали, была ограничена множеством $Z$ (по
  последней переменной). Сейчас мы докажем существование требуемого множества
  $Z$ с помощью аксиомы замены VII.

  Из единственности функции $F_n$ следует, что высказывательная функция
  $ some_F [Psi^* lr((n, S, F)) and (y = F(n))] $
  удовлетворяет условиям аксиомы VII. Поэтому, согласно аксиоме VII, существует
  образ множества $N$, полученный при помощи этой высказывательной функции. Это
  и будет требуемое множество $Z$, содержащее все элементы вида $F_n lr((n))$.

  Дальше доказательство проводится так же, как в теореме
  @thm-recursion-function.
]

*Пример.* Пусть $Phi(S, t)$ — высказывательная функция $t = 2^S$. Для
произвольного множества $S$ существует такая последовательность $phi$, что
$phi_0 = S$ и $phi_(n') = 2^(phi_n)$ для каждого натурального $n$.
