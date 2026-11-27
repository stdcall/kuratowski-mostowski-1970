#import "statements.typ": folio
#import "indexing.typ": ix
#import "statements.typ": theorem
#import "02-defs.typ": all, some

== Декартовы произведения. Отношения <sec-cartesian-products-relations>

#ix("Декартово произведение", sub: "множеств")_Декартовым произведением_
множеств $X$ и $Y$ называется множество всех упорядоченных пар $⟨x, y⟩$, где
$x in X$ и $y in Y$.

Докажем существование такого множества. Если $x in X$ и $y in Y$, то
${x, y} subset X union Y$ и ${x} subset X union Y$, откуда

$ ⟨x, y⟩ = {{x}, {x, y}} in 2^(2^(X union Y)). $

Множество

$
  {t in T: some_(x in X) some_(y in Y) (t = ⟨x, y⟩)},
  quad #text[где] quad T = 2^(2^(X union Y)),
$

существующее в силу аксиом IV, VI′ и теоремы @th-binary-union-existence
§~@sec-elementary-axiom-consequences, содержит в качестве элемента каждую
упорядоченную пару $⟨x, y⟩$, где $x in X$ и $y in Y$, причем никаких других
элементов оно не содержит. Следовательно, оно и является декартовым
произведением множеств $X$ и $Y$.

Так как существует не более одного множества, содержащего в качестве элементов
все пары $⟨x, y⟩$, где $x in X$ и $y in Y$, и только такие пары, то декартово
произведение двух множеств определяется ими однозначно. Обозначим его #ix(
  "X×Y",
  kind: "symbols",
  display: [$X times Y$ — декартово произведение множеств $X$ и $Y$],
)$X times Y$.

Если $X = 0$ или $Y = 0$, то очевидно, что $X times Y = 0$.

Удобно употреблять для декартовых произведений геометрический язык: элементы
множества $X times Y$ называют #ix(
  "Точка",
  sub: "декартова произведения",
)_точками_, множества $X$ и $Y$ — _осями координат_. Если $z = ⟨x, y⟩$, то $x$
называют _абсциссой_, а $y$ — _ординатой_ точки $z$. Эта терминология возникла в
связи с тем, что множество точек плоскости представляет собой декартово
произведение $cal(E) times cal(E)$, где #ix(
  "ℰ",
  kind: "symbols",
  display: [$cal(E)$ — множество вещественных чисел],
)$cal(E)$ — множество вещественных чисел.

Некоторые свойства декартовых произведений аналогичны свойствам произведений
чисел. Например, выполняются законы дистрибутивности

$
  (X_1 union X_2) times Y = (X_1 times Y) union (X_2 times Y), \
  Y times (X_1 union X_2) = (Y times X_1) union (Y times X_2), \
  (X_1 - X_2) times Y = (X_1 times Y) - (X_2 times Y), \
  Y times (X_1 - X_2) = (Y times X_1) - (Y times X_2).
$

Докажем, например, первое из этих равенств:

$
  ⟨x, y⟩ in (X_1 union X_2) times Y
  &equiv (x in X_1 union X_2) and (y in Y) equiv \
  &equiv [(x in X_1) or (x in X_2)] and (y in Y) equiv \
  &equiv [(x in X_1) and (y in Y)] or [(x in X_2) and (y in Y)] equiv \
  &equiv (⟨x, y⟩ in X_1 times Y) or (⟨x, y⟩ in X_2 times Y) equiv \
  &equiv ⟨x, y⟩ in [(X_1 times Y) union (X_2 times Y)].
$

Аналогично доказывается закон дистрибутивности относительно обычного
произведения множеств:

$
  (X_1 inter X_2) times Y = (X_1 times Y) inter (X_2 times Y), \
  Y times (X_1 inter X_2) = (Y times X_1) inter (Y times X_2).
$

Наконец, декартово произведение монотонно для отношения «быть подмножеством»,
т.~е.

_если $Y != 0$, то_

#math.equation(
  block: true,
  numbering: n => "(*)",
  $
    (X_1 subset X_2) equiv
    [(X_1 times Y) subset (X_2 times Y)] and
    [(Y times X_1) subset (Y times X_2)].
  $,
) <eq-product-inclusion-cancellation>
#counter(math.equation).update(0)

Действительно, пусть $y in Y$. Так как

$
  (⟨x, y⟩ in X_i times Y) equiv (x in X_i) and (y in Y),
  quad i = 1, 2,
$

то

$
  (⟨x, y⟩ in (X_1 times Y)) arrow.r
  (⟨x, y⟩ in (X_2 times Y)),
$

если $X_1 subset X_2$, и потому $(X_1 times Y) subset (X_2 times Y)$.

Обратно, если $(X_1 times Y) subset (X_2 times Y)$, то

$
  (x in X_1) & arrow.r (x in X_1) and (y in Y)
               equiv (⟨x, y⟩ in (X_1 times Y)) arrow.r \
             & arrow.r (⟨x, y⟩ in (X_2 times Y))
               equiv (x in X_2) and (y in Y) arrow.r (x in X_2),
$

и, следовательно, $X_1 subset X_2$.

Вторая часть формулы @eq-product-inclusion-cancellation доказывается аналогично.

С помощью декартовых произведений можно совершать некоторые логические
преобразования. Например, формулы (см. стр.~#folio[@eq-universal-commutation])

$
  all_x all_y Phi(x, y) equiv all_(x y) Phi(x, y)
  equiv all_z Phi(z), \
  some_x some_y Phi(x, y) equiv some_(x y) Phi(x, y)
  equiv some_z Phi(z),
$

позволяют заменить два подряд записанных квантора (всеобщности или
существования) одним квантором с переменной $z = ⟨x, y⟩$, принимающей значения
из декартова произведения $X times Y$.

Подмножества декартовых произведений (т.~е. множества упорядоченных пар) будем
называть #ix("Отношение")_(двуместными) отношениями_.

Вместо $⟨a, b⟩ in R$, где $R$ означает отношение, будем часто писать #ix(
  "aRb",
  kind: "symbols",
  display: [$a R b$ — $a$ находится в отношении $R$ к $b$],
)$a R b$ и читать: _$a$ находится в отношении $R$ к $b$_ или _отношение $R$
имеет место между $a$ и $b$_.

#ix("Dл", kind: "symbols", display: [$D_"л"$ — левая область отношения])_Левой
областью_ $D_"л"$ (или просто _областью_) отношения $R$ назовем множество всех
первых элементов пар, принадлежащих $R$; #ix(
  "Dп",
  kind: "symbols",
  display: [$D_"п"$ — правая область отношения],
)_правой областью_ $D_"п"$ — множество вторых элементов этих пар. Правую область
отношения иногда называют _образом_, или _противообластью_, или _обратной
областью_. Сумму $F(R)$ обеих областей назовем #ix("Поле", sub: "отношения")#ix(
  "F(R)",
  kind: "symbols",
  display: [$F(R)$ — поле отношения $R$],
)_полем_ отношения $R$.

На геометрическом языке это означает, что $D_"л"$ — #ix(
  "Проекция",
  sub: "отношения",
)_проекция_ множества $R$ на ось $X$, а $D_"п"$ — проекция на ось $Y$. Таким
образом,

#math.equation(
  block: true,
  numbering: "(1)",
  $
    D_"л" = {x in X: some_y ⟨x, y⟩ in R}, quad
    D_"п" = {y in Y: some_x ⟨x, y⟩ in R}.
  $,
) <eq-relation-domains>

Эти формулы доказывают существование множеств $D_"л"$ и $D_"п"$.

Если $Phi(x, y)$ — высказывательная функция с переменными $x, y$, ограниченными
соответственно множествами $X$ и $Y$, то множество $R = {⟨x, y⟩: Phi(x, y)}$
является отношением. Очевидно, что $Phi(x, y) equiv x R y equiv ⟨x, y⟩ in R$. Из
@eq-relation-domains сразу следует

#theorem(numbered: false)[
  Проекция множества ${⟨x, y⟩: Phi(x, y)}$ на ось $X$ совпадает с множеством
  ${x: some_y Phi(x, y)}$.
]
<th-relation-projection>

#metadata((kind: "passage")) <pg-converse-relation>
Отношение ${⟨x, y⟩: y R x}$ называется #ix(
  "Отношение",
  sub: "обратное",
)_обратным_ к $R$ и обозначается #ix("Rᶜ", kind: "symbols", display: [$R^c$ —
  отношение, обратное к $R$])$R^c$. Очевидно, что
$D_"л" lr((R^c)) = D_"п" lr((R))$ и $D_"п" lr((R^c)) = D_"л" lr((R))$.

Отношение ${⟨x, y⟩: some_z (x S z and z R y)}$ называется #ix(
  "Отношений суперпозиция (композиция)",
)_суперпозицией (композицией)_ отношений $R$ и $S$ и обозначается #ix(
  "R∘S",
  kind: "symbols",
  display: [$R compose S$ — суперпозиция отношений $R$ и $S$],
)$R compose S$#footnote[Мы употребляем это обозначение вместо более
  естественного $S compose R$, так как при суперпозиции отображений принято
  записывать на втором месте символ операции, которая выполняется первой
  (например, $sin (log x)$).]. Очевидно, что
$D_"л" lr((R compose S)) subset D_"л" lr((S))$ и
$D_"п" lr((R compose S)) subset D_"п" lr((R))$.

Операция $compose$ ассоциативна. В самом деле,

$
  x (R compose S) compose T y
  &equiv some_z (x T z and z R compose S y)
  equiv some_z some_t (x T z and z S t and t R y) equiv \
  &equiv some_t some_z (x T z and z S t and t R y)
  equiv some_t [some_z (x T z and z S t) and t R y] equiv \
  &equiv some_t (x S compose T t and t R y)
  equiv x R compose (S compose T) y.
$

Из ассоциативности операции $compose$ следует, что в выражениях вида
$R compose S compose dots compose U$ можно опускать скобки.

Докажем еще равенство

$ (R compose S)^c = S^c compose R^c. $

Действительно,

$
  x (R compose S)^c y & equiv y R compose S x
                        equiv some_z (y S z and z R x) equiv \
                      & equiv some_z (x R^c z and z S^c y)
                        equiv x S^c compose R^c y.
$

Ряд других свойств операций $c$ и $compose$ даны в упражнениях.

♯ *Пример.* Пусть $X = Y = cal(E)$ (множество вещественных чисел). Множество
${⟨x, y⟩: x < y}$ представляет собой часть плоскости выше прямой $x = y$.
Множество ${⟨x, y⟩: y = x^2}$ — парабола, ее проекцией на ось $Y$ является
множество ${y: some_x (y = x^2)}$. ♯

*Упражнения*

+ Пусть $bold(A)$ — некоторое семейство подмножеств произведения $X times Y$.
  Обозначим через $F(Z)$ проекцию множества $Z$ (где $Z subset X times Y$) на
  ось $X$ и через $F(bold(A))$ семейство проекций всех множеств $Z in bold(A)$.
  Доказать, что
  $ F[S(bold(A))] = S[F(bold(A))], $
  т.~е. проекция суммы равна сумме проекций.
+ Показать на примере, что проекция произведения (двух множеств) может
  отличаться от произведения проекций.
+ Доказать равенства
  $
    (R union S)^c = R^c union S^c, quad
    (R inter S)^c = R^c inter S^c, quad (R^c)^c = R.
  $
+ Доказать, что
  $
    (R union S) compose T = (R compose T) union (S compose T), \
    T compose (R union S) = (T compose R) union (T compose S), \
    (R inter S) compose T subset (R compose T) inter (S compose T), \
    T compose (R inter S) subset (T compose R) inter (T compose S).
  $
+ Доказать, что $(X times Y)^c = Y times X$. Вычислить
  $(X times Y) compose (Z times T)$.
