#import "statements.typ": fresh-par
#import "statements.typ": folio
#import "indexing.typ": ix
#import "statements.typ": definition, proof, theorem
#import "02-defs.typ": all, some

== Функции, согласованные с данным отношением эквивалентности. Булевы факторкольца
<sec-compatible-functions-boolean-quotients>

Конструкция, которая будет описана в этом параграфе, играет важную роль в
абстрактной алгебре.

Пусть $R$ — отношение эквивалентности с полем $X$, $f$ — функция двух
переменных, принадлежащая $X^(X times X)$.

#definition(numbered: false)[Функция $f$ называется #ix(
    "Функция",
    sub: "согласованная с отношением",
  )_согласованной_ с $R$, если

  $
    all_(x,x_1,y,y_1)
    [(x R x_1) and (y R y_1) arrow.r (f(x,y) R f(x_1,y_1))].
  $
]
<def-compatible-function>

#fresh-par[
  Аналогично можно определить это понятие для функции большего числа переменных.
]

Так как $x R y equiv (x in y slash R) equiv (x slash R = y slash R)$, то можно
определить согласованность следующим способом: если $x in x_1 slash R$,
$y in y_1 slash R$, то $f(x,y) slash R = f(x_1,y_1) slash R$. Другими словами,
класс абстракции $f(x,y) slash R$ зависит только от классов абстракции
$x slash R$, $y slash R$, а не от самих элементов $x, y$. Отсюда следует, что
существует такая функция $phi$, определенная на множестве
$(X slash R) times (X slash R)$, что для произвольных
$x, y in X$

$ phi(x slash R, y slash R) = f(x,y) slash R. $

Этой функцией будет множество пар вида $⟨⟨k', k''⟩, k⟩$, где
$k, k', k'' in X slash R$ и

$ some_(x,y) [(x in k') and (y in k'') and (f(x,y) in k)]. $

Функция $phi$ называется #ix(
  "Функция",
  sub: "индуцированная посредством отношения",
)_индуцированной из $f$ посредством $R$_.

Функция $k in (X slash R)^X$, заданная равенством $k(x) = x slash R$, называется
#ix("Каноническое отображение")_каноническим отображением_ множества $X$ на
$X slash R$. Функция двух переменных $k^2$, заданная равенством
$k^(2)(x,y) = ⟨x slash R, y slash R⟩$, называется каноническим отображением
множества $X^2$ на $(X slash R)^2$.

Для функций трех и более переменных определения аналогичны.

#theorem(breakable: false)[
  Если функция $f in X^(X times X)$ согласована с отношением эквивалентности
  $R$, а функция $phi$ индуцирована из $f$ посредством $R$, то диаграмма
  #include "diagrams/02-08-quotient.typ"
  коммутативна.
]
<th-quotient-commutative-diagram>

#proof[
  Для любой пары $⟨x,y⟩ in X^2$

  $
    k compose f(x,y) = k(f(x,y)) = f(x,y) slash R, \
    phi compose k^(2)(x,y) = phi(k^(2)(x,y))
    = phi(x slash R, y slash R) = f(x,y) slash R,
  $

  откуда $k compose f = phi compose k^2$.
]

*Пример.* Пусть $X = bold(K)$ — тело множеств с единицей $U$, $bold(I)$ —
произвольный идеал в $bold(K)$, $R$ — отношение $eq.dot (mod bold(I))$ (см.
стр.~#folio[@eq-set-ideal-definition]). Множество $bold(K) slash R$ обозначается
#ix(
  "K/I",
  kind: "symbols",
  display: [$bold(K) slash bold(I)$ — булево факторкольцо],
)$bold(K) slash bold(I)$ и называется #ix(
  "Булево кольцо (алгебра)",
  sub: "факторкольцо",
)_булевым факторкольцом_.

Функции $f(X,Y) = X union Y$, $g(X,Y) = X inter Y$ и $h(X) = U - X$ согласованы
с отношением $eq.dot$ (см. упр. 4, стр.~@pg-ideal-compatible-operations).
Обозначим функции, индуцированные из $f, g$ и $h$ посредством $eq.dot$,
символами $or$, $and$ и $minus$ соответственно. Тогда

$
  (X slash R) or (Y slash R) = (X union Y) slash R, \
  (X slash R) and (Y slash R) = (X inter Y) slash R, \
  -(X slash R) = (U - X) slash R.
$

#theorem[
  Множество $bold(K) slash bold(I)$ является булевой алгеброй относительно
  операций $and$, $or$, $minus$ и элементов $0 slash R$ и $U slash R$ в качестве
  нулевого и единичного.
]
<th-boolean-quotient-algebra>

#proof[
  Достаточно показать, что операции $and$, $or$, $minus$ и элементы $0 slash R$
  и $U slash R$ удовлетворяют аксиомам (I)–(V′),
  стр.~#folio[@th-boolean-lattice-axioms]. Проверим, например, аксиому (I):
  пусть $a = X slash R$ и $b = Y slash R$; тогда $a or b = (X union Y) slash R$
  и $b or a = (Y union X) slash R$, откуда $a or b = b or a$. Остальные аксиомы
  проверяются аналогично.
]

*Замечание.* Справедливо равенство $0 slash R = bold(I)$, поскольку условия
$X eq.dot 0 (mod bold(I))$ и $X in bold(I)$ эквивалентны.

Свойства факторколец $bold(K) slash bold(I)$ во многом отличны от свойств колец
$bold(K)$. С помощью перехода от $bold(K)$ к $bold(K) slash bold(I)$ можно
получать новые интересные кольца.

*Упражнения*

+ Обобщить пример, принимая в качестве $bold(K)$ произвольное булево кольцо, а в
  качестве $bold(I)$ его подмножество, удовлетворяющее условиям
  примера~@example-boolean-ideal-equivalence на стр.~@pg-boolean-ideal-example.
+ Пусть $bold(K)$ — поле всех подмножеств бесконечного множества $U$, а
  $bold(I)$ — идеал, состоящий из всех конечных подмножеств. Показать, что
  каждый отличный от нуля элемент факторкольца $bold(K) slash bold(I)$ может
  быть представлен в виде $x or y$, где $x != bold(I)$ и $y != bold(I)$.
