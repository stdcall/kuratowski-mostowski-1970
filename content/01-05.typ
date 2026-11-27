#import "statements.typ": fresh-par
#import "statements.typ": exercise-numbers
#import "indexing.typ": ix

== Свойства симметрической разности <sec-symmetric-difference-properties>

Симметрическая разность $A minus.dot B$#footnote[Свойства симметрической
  разности подробно исследовал #ix("Стоун М.", kind: "names")Стоун
  @bib:Stone1936. См. также #ix("Хаусдорф", kind: "names")Хаусдорф
  @bib:Hausdorff1934[гл. X].] была определена в §~@sec-sets-operations формулой

#math.equation(
  block: true,
  numbering: n => "(0)",
  $
    A minus.dot B = (A - B) union (B - A).
  $,
) <eq-symmetric-difference-recalled>
#counter(math.equation).update(0)

Эта операция коммутативна и ассоциативна:

#math.equation(
  block: true,
  numbering: "(1)",
  $
    A minus.dot B = B minus.dot A,
  $,
) <eq-symmetric-difference-commutativity>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    A minus.dot (B minus.dot C) = (A minus.dot B) minus.dot C.
  $,
) <eq-symmetric-difference-associativity>

Равенство @eq-symmetric-difference-commutativity непосредственно следует из
@eq-symmetric-difference-recalled.

Для доказательства равенства @eq-symmetric-difference-associativity преобразуем
его левую и правую части (используя @eq-symmetric-difference-recalled):
$
  A minus.dot (B minus.dot C) & = A minus.dot [(B - C) union (C - B)] = \
                              & = {A - [(B - C) union (C - B)]}
                                union {[(B - C) union (C - B)] - A}.
$

Теперь с помощью @eq-sets-de-morgan, @eq-difference-union-distributivity,
@eq-difference-of-difference и @eq-difference-union-iteration
§~@sec-set-operation-laws получим
$
  A minus.dot (B minus.dot C) = \
  = {[A - (B - C)] inter [A - (C - B)]}
  union [(B - C) - A] union [(C - B) - A] = \
  = {[(A - B) union (A inter C)] inter [(A - C) union (A inter B)]}
  union \
  union [B - (C union A)] union [C - (B union A)] = \
  = [(A - B) inter (A - C)] union [(A - B) inter B]
  union [(A - C) inter C] union \
  union (A inter B inter C) union [B - (C union A)]
  union [C - (B union A)] = \
  = [A - (B union C)] union [B - (C union A)]
  union [C - (A union B)] union (A inter B inter C).
$

Таким образом, множество $A minus.dot (B minus.dot C)$ состоит из элементов,
принадлежащих или всем трем множествам $A$, $B$ и $C$, или только одному из них.

Чтобы привести к такому же виду и правую часть равенства
@eq-symmetric-difference-associativity, достаточно заметить, что в силу
@eq-symmetric-difference-commutativity
$ (A minus.dot B) minus.dot C = C minus.dot (A minus.dot B). $

Заменяя в выражении для $A minus.dot (B minus.dot C)$ буквы $A$, $B$, $C$ на
$C$, $A$, $B$, получаем
$
  (A minus.dot B) minus.dot C = \
  = [C - (A union B)] union [A - (B union C)]
  union [B - (C union A)] union (C inter A inter B) = \
  = [A - (B union C)] union [B - (C union A)]
  union [C - (A union B)] union (A inter B inter C).
$

Таким образом, ассоциативность операции $minus.dot$ доказана. Из
@eq-symmetric-difference-commutativity и @eq-symmetric-difference-associativity
следует, что, применяя операцию $minus.dot$ к конечному числу множеств, можно
опускать скобки, указывающие порядок действий.

Операция умножения дистрибутивна относительно $minus.dot$:

#math.equation(
  block: true,
  numbering: "(1)",
  $
    A inter (B minus.dot C) = (A inter B) minus.dot (A inter C).
  $,
) <eq-intersection-symmetric-difference>

В самом деле, согласно @eq-difference-intersection и
@eq-intersection-difference, §~@sec-set-operation-laws,
$
  A inter (B minus.dot C) & = A inter [(B - C) union (C - B)] = \
                          & = [(A inter B) - C] union [(A inter C) - B] \
                          & = [B inter (A - C)] union [C inter (A - B)] = \
                          & = {B inter [A - (A inter C)]}
                            union {C inter [A - (A inter B)]} = \
                          & = [(A inter B) - (A inter C)]
                            union [(A inter C) - (A inter B)] = \
                          & = (A inter B) minus.dot (A inter C).
$

Пустое множество является нулевым элементом (модулем) для операции $minus.dot$,
т.~е.

#math.equation(
  block: true,
  numbering: "(1)",
  $
    A minus.dot 0 = A.
  $,
) <eq-symmetric-difference-zero>

В самом деле, $(A - 0) union (0 - A) = A union 0 = A$.

Доказанные выше теоремы не позволяют заметить различия между операциями
$minus.dot$ и $union$. Такое различие становится заметным в последующих
теоремах. Прежде всего,

#math.equation(
  block: true,
  numbering: "(1)",
  $
    A minus.dot A = 0.
  $,
) <eq-symmetric-difference-self>

В самом деле,
$ A minus.dot A = (A - A) union (A - A) = 0. $

Операция сложения не имеет обратной. Выше мы видели, что операция вычитания
множеств не является обратной к сложению#footnote[
  Из того что операция вычитания не является обратной к сложению, конечно, еще
  не следует, что операция сложения не имеет обратной. Отсутствие операции,
  обратной к сложению, следует из того, что если $A$ не является подмножеством
  множества $C$, то вообще не существует такого множества $B$, что
  $A union B = C$; если же $A subset.eq C$ и $A$ непусто, то существует по
  крайней мере два таких множества $B_1$ и $B_2$, что $B_1 != B_2$ и
  $A union B_1 = A union B_2 = C$.~—
  _Прим. перев._
]. Но операция $minus.dot$ имеет обратную: для произвольных $A$ и $C$ существует
одно и только одно такое множество $B$, что $A minus.dot B = C$, а именно
$B = A minus.dot C$. Иначе говоря,

#math.equation(
  block: true,
  numbering: "(1)",
  $
    A minus.dot (A minus.dot C) = C,
  $,
) <eq-symmetric-difference-involution>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    (A minus.dot B = C) arrow.r (B = A minus.dot C).
  $,
) <eq-symmetric-difference-equation>

В самом деле, из @eq-symmetric-difference-associativity,
@eq-symmetric-difference-zero и @eq-symmetric-difference-self следует, что
$
  A minus.dot (A minus.dot C) = (A minus.dot A) minus.dot C
  = 0 minus.dot C = C minus.dot 0 = C,
$
что и доказывает @eq-symmetric-difference-involution. Если же
$A minus.dot B = C$, то $A minus.dot (A minus.dot B) = A minus.dot C$ и,
следовательно, $B = A minus.dot C$ в силу @eq-symmetric-difference-involution.

Таким образом, из @eq-symmetric-difference-involution и
@eq-symmetric-difference-equation следует, что операция $minus.dot$ имеет
обратную и этой обратной операцией является она сама.

#ix("Кольцо")#ix("Кольцо", sub: "коммутативное")В алгебре и теории чисел
изучаются совокупности объектов, обычно называемых _числами_, с определенными на
них двумя операциями $+$ и $dot$ (называемыми соответственно _сложением_ и
_умножением_), обладающими следующими свойствами:

#enum(
  numbering: "I.",
  [$x + y = y + x$.],
  [$(x + y) + z = x + (y + z)$.],
  [Существует число $0$, такое, что $x + 0 = x$.],
  [Для произвольных $x$ и $y$ существует единственное число $z = x - y$
    (_разность_), такое, что $y + z = x$.],
  [$x dot y = y dot x$.],
  [$x dot (y dot z) = (x dot y) dot z$.],
  [$x dot (y + z) = (x dot y) + (x dot z)$.],
)

#fresh-par[
  Такие совокупности называются _кольцами_ (точнее, _коммутативными кольцами_).
  Если существует число $1$, такое, что
]

#ix("Элемент", sub: ("единичный", "кольца"))
#enum(numbering: "I.", start: 8, [$x dot 1 = x$ для каждого $x$, то говорят, что
  #ix("Элемент", sub: ("единичный", "кольца"))_кольцо имеет единицу_.])

#fresh-par[
  Алгебраические вычисления в кольцах выполняются точно так же, как в обычной
  арифметике. При доказательствах правил счета в арифметике, относящихся к
  сложению, вычитанию и умножению, мы используем только тот факт, что числа
  образуют коммутативное кольцо с единицей.
]

Формулы @eq-symmetric-difference-commutativity–@eq-symmetric-difference-equation
показывают, что множества образуют кольцо (без единицы), если роль «суммы»
играет операция $minus.dot$, а роль «произведения»~— операция $inter$.
Особенностью этого кольца является то, что операция «вычитания» совпадает с
операцией «сложения» и, кроме того, «квадрат» каждого элемента равен этому
элементу.

Если в качестве основных операций принять операции $minus.dot$ и $inter$, то все
вычисления в алгебре множеств производятся точно так же, как в обычной
арифметике, но при этом можно опускать показатели степеней, а все коэффициенты
приводить по модулю 2 (т.~е. $2k A = 0$ и $(2k + 1) A = A$).

Этот факт имеет тем большее значение, что операции $union$ и $-$ можно выразить
через операции $minus.dot$ и $inter$, благодаря чему всю развитую в предыдущих
параграфах алгебру множеств можно истолковать в рамках арифметики введенного
выше кольца множеств. В самом деле, легко проверить равенства

#math.equation(
  block: true,
  numbering: "(1)",
  $
    A union B = A minus.dot B minus.dot (A inter B),
  $,
) <eq-union-via-symmetric-difference>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    A - B = A minus.dot (A inter B).
  $,
) <eq-difference-via-symmetric-difference>

Из @eq-union-via-symmetric-difference и @eq-difference-via-symmetric-difference
следует, что

#math.equation(
  block: true,
  numbering: "(1)",
  $
    "если множества" A "и" B "не пересекаются, то"
    A union B = A minus.dot B.
  $,
) <eq-disjoint-union-symmetric-difference>

Применение симметрической разности проиллюстрируем на следующем примере.

Пусть $X$~— множество и $bold(I)$~— непустое семейство его подмножеств (т.~е.
множество, элементами которого являются подмножества множества $X$),
удовлетворяющее условиям

#math.equation(
  block: true,
  numbering: "(1)",
  $
    (Y subset Z) and (Z in bold(I)) arrow.r (Y in bold(I)), quad
    (Y in bold(I)) and (Z in bold(I)) arrow.r (Y union Z in bold(I)).
  $,
) <eq-set-ideal-definition>

#ix("Идеал")#ix("Множества", sub: "равные по модулю I")#ix(
  "равенство по модулю",
  kind: "symbols",
  display: [$A ≐ B (mod bold(I))$ — множества $A$ и $B$ равны по модулю
    $bold(I)$],
)Семейство, для которого выполнены эти условия, называется _идеалом_. О двух
подмножествах $A$ и $B$ множества $X$ говорят, что они _равны по модулю_
$bold(I)$, если $A minus.dot B in bold(I)$. Это записывается в виде
$ A ≐ B (mod bold(I)) $
или просто $A ≐ B$, если идеал $bold(I)$ зафиксирован.

Поскольку $0 in bold(I)$, то в силу @eq-symmetric-difference-self
$ A ≐ A, $
т.~е. отношение $≐$ рефлексивно. Из @eq-symmetric-difference-commutativity
следует, что
$ (A ≐ B) arrow.r (B ≐ A), $
т.~е. отношение $≐$ симметрично. Наконец, из тождества
$(A minus.dot B) = (A minus.dot C) minus.dot (B minus.dot C)$
следует, что $A minus.dot B subset (A minus.dot C) union (B minus.dot C)$,
поскольку симметрическая разность двух множеств содержится в их сумме. Тогда в
силу @eq-set-ideal-definition
$ (A ≐ B) and (B ≐ C) arrow.r (A ≐ C), $
т.~е. отношение $≐$ транзитивно.

Если заменить в некоторых из предыдущих определений знак $=$ знаком $≐$, получим
новые понятия. Например, два множества $A$ и $B$ #ix(
  "Множества",
  sub: ("непересекающиеся", "по модулю I"),
)называются _непересекающимися по модулю_ $bold(I)$, если $A inter B ≐ 0$ (ср.
стр.~@pg-disjoint-sets); множество $A$ является #ix(
  "Подмножество",
  sub: "по модулю I",
)_подмножеством множества_ $B$ _по модулю_ $bold(I)$, если $A - B ≐ 0$, и т.~п.

=== Упражнения

#set enum(numbering: exercise-numbers.with((:)))

+ Множество $A_1 minus.dot dots minus.dot A_n$ содержит те и только те элементы,
  которые принадлежат нечетному числу множеств $A_1, dots, A_n$.
+ #metadata("exercise") <ex-symmetric-difference-cardinality>
  Доказать, что если множества $A_1, dots, A_n$ конечные и множество $A$
  содержит $N(A)$ элементов, то
  $
    N(A_1 minus.dot A_2 minus.dot dots minus.dot A_n)
    &= sum_i N(A_i) - 2 sum_(i<j) N(A_i inter A_j) \
    &+ 4 sum_(i<j<k) N(A_i inter A_j inter A_k) \
    &- 8 sum_(i<j<k<l) N(A_i inter A_j inter A_k inter A_l) + dots
  $
+ (#ix("Хаусдорф", kind: "names")Хаусдорф) Доказать, что
  $
    (A_1 union A_2 union dots union A_n)
    minus.dot (B_1 union B_2 union dots union B_n)
    \
    subset (A_1 minus.dot B_1) union (A_2 minus.dot B_2)
    union dots union (A_n minus.dot B_n), \
    (A_1 inter A_2 inter dots inter A_n)
    minus.dot (B_1 inter B_2 inter dots inter B_n)
    \
    subset (A_1 minus.dot B_1) union (A_2 minus.dot B_2)
    union dots union (A_n minus.dot B_n).
  $
+ #metadata((kind: "passage")) <pg-ideal-compatible-operations>
  Доказать, что для произвольного идеала $bold(I)$ условие $A ≐ B$ влечет за
  собой
  $
    A union C ≐ B union C, quad A inter C ≐ B inter C, quad
    A - C ≐ B - C, quad C - A ≐ C - B.
  $
+ Для произвольного вещественного числа $t$ обозначим через $[t]$ наибольшее
  целое число, не превосходящее $t$. Пусть $A_t$~— множество рациональных чисел
  вида $[n t]/n$, $n = 1, 2, dots$. Доказать, что если идеал $bold(I)$ составлен
  из всех конечных подмножеств множества рациональных чисел, то
  $not [A_x ≐ A_y (mod bold(I))]$ и $A_x inter A_y ≐ 0 (mod bold(I))$ для
  иррациональных $x, y > 0$, $x != y$.
