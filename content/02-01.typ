#import "indexing.typ": ix
#import "02-defs.typ": all, primed-equation, some

== Высказывательные функции. Кванторы <sec-propositional-functions>

Эту главу, как и предыдущую, начнем некоторыми сведениями из логики.

В исчислении высказываний, изложенном в §~@sec-propositional-algebra, мы изучали
высказывания, имеющие фиксированные логические значения. Здесь мы займемся #ix(
  "Функция",
  sub: "высказывательная",
)#ix("Высказывательная функция")_высказывательными
функциями_#footnote[Высказывательные функции называют еще _пропозициональными
  функциями_. — _Прим. перев._], т.~е. выражениями, которые содержат предметные
переменные и превращаются в высказывания, если на место этих переменных
подставить названия произвольных элементов. Высказывательными функциями
являются, например,

$ x > 0, quad x^2 < 5, quad x #text[— непустое множество.] $

Примерами высказываний, полученных из этих функций с помощью подстановки,
являются $1 > 0$, $25 < 5$, множество простых чисел — непустое множество.

Говорят, что объект $a$ _удовлетворяет_ высказывательной функции $Phi(x)$, если
высказывание, полученное из $Phi(x)$ подстановкой вместо аргумента $x$ названия
предмета $a$, т.~е. высказывание $Phi(a)$, истинно.

Часто, употребляя высказывательные функции, мы будем полагать, что на место
переменной $x$ можно подставлять только названия элементов некоторого
фиксированного множества $A$. В этом случае говорят, что #ix(
  "Функция",
  sub: ("высказывательная", "с областью, ограниченной множеством"),
)_область определения высказывательной функции ограничена множеством_ $A$.
Например, область определения высказывательной функции $x > 0$ ограничена
множеством чисел (вещественных, натуральных, рациональных и т.~п.). Пример
высказывательной функции, область определения которой не ограничена, дает
функция $x = x$.

Если каждый элемент множества $A$ удовлетворяет высказывательной функции
$Phi(x)$, то это записываем выражением

$ all_(x in A) Phi(x) $

и читаем: _для каждого_ $x$, _принадлежащего_ $A$, _имеет место_ $Phi(x)$.

Для высказывательных функций с областью определения, ограниченной множеством
$A$, часто вместо $all_(x in A) Phi(x)$ пишут просто $all_x Phi(x)$.

Аналогично, если $Phi(x)$ — высказывательная функция с неограниченной областью
определения, то $all_x Phi(x)$ означает, что _для каждого_ $x$ _имеет место_
$Phi(x)$. Например, высказывание $all_x (x = x)$ истинно.

Выражения

$ some_(x in A) Phi(x) quad #text[и] quad some_x Phi(x) $

читаются соответственно: _для некоторого_ $x$, _принадлежащего_ $A$, _имеет
место_ $Phi(x)$ и _для некоторого_ $x$ _имеет место_ $Phi(x)$.

Символы $and.big$ и $or.big$ называются #ix("Кванторы")_кванторами_; $and.big$ —
#ix("⋀", kind: "symbols", display: [$and.big$ — квантор всеобщности])_квантор
всеобщности_, $or.big$ — #ix("⋁", kind: "symbols", display: [$or.big$ — квантор
  существования])_квантор существования_#footnote[Вместо символов $and.big$,
  $or.big$ употребляются и другие символы, например, $(forall x)$ или $(x)$ для
  квантора всеобщности и $(exists x)$ или $(E x)$ для квантора существования.].
Таким образом, кванторы являются логическими операторами, позволяющими из
высказывательных функций от одной переменной образовать высказывания и, более
общо, из высказывательной функции от $n$ переменных — высказывательную функцию
от $n - 1$ переменной.

Везде в дальнейшем мы полагаем, что $A != 0$. Если $A$ содержит конечное число
элементов $a_1, dots, a_n$, то утверждение, что каждый элемент множества $A$
удовлетворяет функции $Phi(x)$, очевидно, эквивалентно конъюнкции высказываний
$Phi(a_1), dots, Phi(a_n)$, а утверждение, что некоторый элемент множества $A$
удовлетворяет $Phi(x)$, эквивалентно дизъюнкции этих высказываний:

$ all_(x in A) Phi(x) equiv [Phi(a_1) and dots and Phi(a_n)], $
$ some_(x in A) Phi(x) equiv [Phi(a_1) or dots or Phi(a_n)]. $

Поэтому квантор всеобщности можно назвать _обобщенным логическим произведением_,
а квантор существования — _обобщенной логической суммой_.

В случае, когда множество $A$ пустое, принимаем

$ all_(x in 0) Phi(x) equiv V, quad some_(x in 0) Phi(x) equiv F. $

Справедливы следующие теоремы (логические законы):

#math.equation(
  block: true,
  numbering: "(1)",
  $
    #text(emph[Если]) a in A, #text(emph[то]) quad
    all_(x in A) Phi(x) arrow.r Phi(a) quad #text(emph[и]) quad
    Phi(a) arrow.r some_(x in A) Phi(x).
  $,
) <eq-quantifier-instantiation>

Вторая формула означает, что для доказательства существования вида
$some_(x in A) Phi(x)$ достаточно найти предмет $a$, принадлежащий множеству $A$
и удовлетворяющий $Phi(x)$. Такие доказательства существования будем называть
#ix("Доказательство", sub: "эффективное") _эффективными_.

Далее,

#math.equation(
  block: true,
  numbering: "(1)",
  $
    all_x [Phi(x) and Psi(x)] equiv [all_x Phi(x) and all_x Psi(x)],
  $,
) <eq-quantifier-conjunction>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    some_x [Phi(x) or Psi(x)] equiv [some_x Phi(x) or some_x Psi(x)].
  $,
) <eq-quantifier-disjunction>

Таким образом, квантор всеобщности дистрибутивен относительно конъюнкции, а
квантор существования — относительно дизъюнкции.

#math.equation(
  block: true,
  numbering: "(1)",
  $
    [all_x Phi(x) or all_x Psi(x)] arrow.r all_x [Phi(x) or Psi(x)],
  $,
) <eq-universal-disjunction-implication>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    some_x [Phi(x) and Psi(x)] arrow.r
    [some_x Phi(x) and some_x Psi(x)].
  $,
) <eq-existential-conjunction-implication>

На простых примерах легко убедиться, что обратные импликации, вообще говоря,
неверны. Квантор всеобщности не является дистрибутивным относительно дизъюнкции,
а квантор существования — относительно конъюнкции.

#math.equation(
  block: true,
  numbering: "(1)",
  $
    not [all_x Phi(x)] equiv some_x [not Phi(x)],
  $,
) <eq-not-universal>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    not [some_x Phi(x)] equiv all_x [not Phi(x)].
  $,
) <eq-not-existential>

Законы @eq-not-universal и @eq-not-existential называются
#ix("Законы", sub: "де Моргана")
_законами #ix("Морган де", kind: "names")де Моргана для высказывательных
функций_. Из них следуют эквивалентности

#primed-equation(
  <eq-not-universal>,
  $
    not all_x [not Phi(x)] equiv some_x Phi(x),
  $,
) <eq-existence-by-contradiction>
#primed-equation(
  <eq-not-existential>,
  $
    not some_x [not Phi(x)] equiv all_x Phi(x).
  $,
) <eq-universal-by-contradiction>

Таким образом, квантор существования можно выразить при помощи квантора
всеобщности, а квантор всеобщности — при помощи квантора существования.

Первая из этих эквивалентностей утверждает, что доказательство высказывания
$some_x Phi(x)$ можно получить, сводя к противоречию допущение
$all_x not Phi(x)$. Такие доказательства существования, проводимые достаточно
часто, не являются, вообще говоря, эффективными, так как они не дают никакого
способа нахождения предмета, удовлетворяющего высказывательной функции $Phi(x)$.

Высказывания можно считать высказывательными функциями без аргументов. Поэтому
очевидно, что

#math.equation(block: true, numbering: "(1)", $all_x p equiv p,$)
<eq-universal-constant>
#math.equation(block: true, numbering: "(1)", $some_x p equiv p.$)
<eq-existential-constant>

Легко убедиться, что

#math.equation(
  block: true,
  numbering: "(1)",
  $
    all_x [p or Phi(x)] equiv [p or all_x Phi(x)],
  $,
) <eq-universal-constant-disjunction>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    some_x [p and Phi(x)] equiv [p and some_x Phi(x)].
  $,
) <eq-existential-constant-conjunction>

С помощью известной из исчисления высказываний формулы
$[p arrow.r Phi(x)] equiv [not p or Phi(x)]$ легко получить из
@eq-universal-constant-disjunction

#math.equation(
  block: true,
  numbering: "(1)",
  $
    [p arrow.r all_x Phi(x)] equiv all_x [p arrow.r Phi(x)].
  $,
) <eq-universal-implication-consequent>

Заметим, что

#math.equation(
  block: true,
  numbering: "(1)",
  $
    [(all_x Phi(x)) arrow.r p] equiv some_x [Phi(x) arrow.r p].
  $,
) <eq-universal-implication-antecedent>

Действительно, левая часть, согласно @eq-not-universal, эквивалентна дизъюнкции
$some_x not Phi(x) or p$, т.~е. в силу @eq-existential-constant — дизъюнкции
$some_x not Phi(x) or some_x p$. Квантор существования можно вынести за знак
дизъюнкции, согласно @eq-quantifier-disjunction, и получить
$some_x [not Phi(x) or p]$, или $some_x [Phi(x) arrow.r p]$.

Высказывательные функции могут содержать не один, а несколько аргументов,
например:

$ x > y, quad x in X, quad x^2 + y^2 + z^2 != 0. $

Высказывательные функции от двух переменных будем обозначать символами
$Phi(x, y), Psi(x, y), dots$

Законы @eq-quantifier-instantiation–@eq-universal-implication-antecedent верны и
для высказывательных функций от нескольких аргументов. Вместо $p$ в законах
@eq-not-existential–@eq-universal-implication-antecedent можно взять
произвольную высказывательную функцию, не содержащую переменной $x$.

Приведем еще несколько законов для высказывательных функций от двух переменных:

#math.equation(
  block: true,
  numbering: "(1)",
  $
    all_x all_y Phi(x, y) equiv all_y all_x Phi(x, y),
  $,
) <eq-universal-commutation>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    some_x some_y Phi(x, y) equiv some_y some_x Phi(x, y).
  $,
) <eq-existential-commutation>

Таким образом, порядок, в котором записаны два подряд идущих квантора
всеобщности или существования, не существен. Обычно будем писать $all_(x y)$
вместо $all_x all_y$ и $some_(x y)$ вместо $some_x some_y$.

#math.equation(
  block: true,
  numbering: "(1)",
  $
    [all_x Phi(x) or all_x Psi(x)]
    equiv all_x all_y [Phi(x) or Psi(y)]
    equiv all_(x y) [Phi(x) or Psi(y)],
  $,
) <eq-universal-separated-disjunction>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    [some_x Phi(x) and some_x Psi(x)]
    equiv some_x some_y [Phi(x) and Psi(y)]
    equiv some_(x y) [Phi(x) and Psi(y)].
  $,
) <eq-existential-separated-conjunction>

Для доказательства @eq-universal-separated-disjunction подставим в
@eq-universal-constant-disjunction вместо $p$ выражение $all_y Psi(y)$ и
заметим, что

$ all_y Psi(y) or Phi(x) equiv all_y [Psi(y) or Phi(x)] $

в силу того же закона @eq-universal-constant-disjunction. Доказательство
@eq-existential-separated-conjunction аналогично.

#math.equation(
  block: true,
  numbering: "(1)",
  $
    some_x all_y Phi(x, y) arrow.r all_y some_x Phi(x, y).
  $,
) <eq-quantifier-interchange>

Действительно, дважды применяя @eq-quantifier-instantiation, получаем
$all_y Phi(x, y) arrow.r Phi(x, y)$ и $Phi(x, y) arrow.r some_x Phi(x, y)$.
Импликации эти верны для произвольных $x$ и $y$, поэтому

$ all_x all_y [all_y Phi(x, y) arrow.r some_x Phi(x, y)]. $

Применяя теперь @eq-universal-implication-consequent и
@eq-universal-implication-antecedent, получаем @eq-quantifier-interchange.

♯ В качестве примера на применение закона @eq-quantifier-interchange обсудим
различие между равномерной и обычной сходимостями последовательности функций.
Согласно определению предела, высказывание
$all_x [lim_(n arrow.r infinity) f_n lr((x)) = f(x)]$ эквивалентно высказыванию

$
  all_(epsilon > 0) all_x some_k all_n
  abs(f_(n+k) lr((x)) - f(x)) < epsilon.
$

Переставляя кванторы $all_x$ и $some_k$, получаем определение равномерной
сходимости; эта перестановка приводит к тому, что $k$ становится независимым от
$x$ (и зависит только от $epsilon$), что непосредственно видно из приведенного
выше выражения с переставленными кванторами. ♯

#metadata((kind: "passage")) <pg-quantifier-diagram>
Следующая диаграмма содержит целый ряд дальнейших утверждений о перестановке
кванторов:

#include "diagrams/02-01-quantifiers.typ"

Можно убедиться на примерах, что ни одну из приведенных здесь импликаций нельзя
заменить обратной.

В теории множеств исходными понятиями являются _множество_ и _отношение
принадлежности_ (см. с.~@pg-primitive-notions), поэтому важную роль в ней играют
высказывательные функции, построенные при помощи операций исчисления
высказываний и кванторов из высказывательных функций вида

#math.equation(
  block: true,
  numbering: n => "(I)",
  $
    Z(x) quad (#text[т.~е.] x #text[есть множество]),
    quad x in y, quad x = y.
  $,
) <eq-set-theory-atomic-functions>
#counter(math.equation).update(18)

#metadata((kind: "passage")) <pg-formation-rules>
Все эти высказывательные функции будем называть _высказывательными функциями
общей теории множеств_. Класс всех таких функций обозначим через #ix(
  "ℜ",
  kind: "symbols",
  display: [$frak(R)$ — класс высказывательных функций общей теории множеств],
)$frak(R)$. Для него выполняются следующие правила (их можно рассматривать как
индуктивное определение класса $frak(R)$):

A) Высказывательные функции @eq-set-theory-atomic-functions и все
высказывательные функции аналогичного вида, отличающиеся от
@eq-set-theory-atomic-functions только выбором букв $x, y$, которые можно
заменить произвольными символами, различными или совпадающими, принадлежат
классу $frak(R)$.

B) Если $Phi$ и $Psi$ — высказывательные функции из класса $frak(R)$, то
$Phi or Psi$, $Phi and Psi$, $Phi arrow.r Psi$, $Phi equiv Psi$, $not Phi$ также
принадлежат $frak(R)$.

C) Если $Phi$ принадлежит $frak(R)$, то и высказывательные функции $some_x Phi$
и $all_x Phi$ (а также те, в которых буква $x$ заменена произвольной другой
буквой) принадлежат $frak(R)$.

D) Каждая высказывательная функция из класса $frak(R)$ получается с помощью
конечного числа применений правил (A)–(C).

Высказывательные функции, о которых говорится в п. (A), называются #ix(
  "Атомарные функции класса ℜ",
)_атомарными_ для класса $frak(R)$.

#metadata((kind: "passage")) <pg-extra-atomic-predicates>
Если расширить список атомарных высказывательных функций, сохранив правила (B),
(C) и (D), то получим классы более широкие, чем $frak(R)$. Например, добавим к
$frak(R)$ новые атомарные высказывательные функции

$ x P y, quad x Q y, quad dots, $

причем буквы $x, y, dots$ можно заменить произвольными другими. Тогда получим
класс _высказывательных функций общей теории множеств с дополнительными
первичными понятиями_ $P, Q, dots$ Этот класс будем обозначать #ix(
  "ℜ[P,Q,…]",
  kind: "symbols",
  display: [$frak(R)[P, Q, dots]$ — класс высказывательных функций общей теории
    множеств с дополнительными первичными понятиями $P, Q, dots$],
)$frak(R) [P, Q, dots]$. Высказывательные функции этого класса будут
употребляться в тех местах нашего изложения, в которых, кроме первичных понятий
$Z$ и $in$, мы будем допускать другие первичные понятия.
