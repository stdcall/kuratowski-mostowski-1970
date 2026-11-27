#import "indexing.typ": ix

== Включение. Пустое множество <sec-inclusion-empty-set>

#ix("Подмножество")
#ix("Отношение", sub: "включения")
#ix("включение", kind: "symbols", display: [$subset$ — отношение включения])
Множество $A$ называется _подмножеством_ множества $B$, если каждый элемент
множества $A$ принадлежит множеству $B$. В этом случае мы пишем $A subset B$ или
$B supset A$ и говорим, что множество $A$ _содержится в_ $B$. Отношение $subset$
называется _отношением включения_.

Из этого определения следует эквивалентность

#math.equation(
  block: true,
  numbering: "(1)",
  $
    {(x in A arrow.r x in B) "для каждого" x} equiv A subset B.
  $,
) <eq-inclusion-definition>

Очевидно, что из $A = B$ следует $A subset B$, но не обратно.

#ix("Подмножество", sub: "собственное")
Если $A subset B$ и $A != B$, то мы говорим, что $A$~— _собственное
подмножество_ множества $B$. Если $A$~— подмножество множества $B$ и $B$~—
подмножество множества $A$, то $A = B$, т.~е.
$ (A subset B) and (B subset A) arrow.r (A = B), $
потому что по определению для каждого $x$
$ x in A arrow.r x in B quad "и" quad x in B arrow.r x in A, $
откуда следует, что $x in A equiv x in B$, и $A = B$ в силу аксиомы
@ax-extensionality.

#ix("Отношение", sub: "транзитивное", target: <eq-inclusion-transitivity>)
Легко доказать, что если $A$~— подмножество множества $B$, а $B$~— подмножество
множества $C$, то $A$~— подмножество множества $C$:

#math.equation(
  block: true,
  numbering: "(1)",
  $
    (A subset B) and (B subset C) arrow.r (A subset C),
  $,
) <eq-inclusion-transitivity>

т.~е. отношение включения _транзитивно_.

Сумма двух множеств содержит каждое слагаемое, произведение двух множеств
содержится в каждом сомножителе:

#math.equation(
  block: true,
  numbering: "(1)",
  $
    A subset A union B, quad B subset A union B,
  $,
) <eq-union-inclusions>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    A inter B subset A, quad A inter B subset B.
  $,
) <eq-intersection-inclusions>

В самом деле, из закона $p arrow.r (p or q)$ следует, что для каждого $x$
$ x in A arrow.r [(x in A) or (x in B)] $
и, согласно @eq-membership-union из §~@sec-sets-operations,
$ x in A arrow.r x in (A union B), $
а следовательно, по @eq-inclusion-definition $A subset A union B$. Второе
утверждение в @eq-union-inclusions доказывается аналогично, а для доказательства
@eq-intersection-inclusions используется закон $(p and q) arrow.r p$.

Из @eq-membership-difference §~@sec-sets-operations следует включение
$ A - B subset A. $

Таким образом, разность двух множеств содержится в уменьшаемом.

Отношение включения можно определить при помощи отношения равенства и одной из
операций $union$ или $inter$. А именно справедливы эквивалентности

#math.equation(
  block: true,
  numbering: "(1)",
  $
    (A subset B) equiv (A union B = B) equiv (A inter B = A).
  $,
) <eq-inclusion-union-intersection>

В самом деле, если $A subset B$, то $x in A arrow.r x in B$ для каждого $x$ и в
тогда в силу закона $(p arrow.r q) arrow.r [(p or q) arrow.r q]$
$ [(x in A) or (x in B)] arrow.r (x in B), $
что доказывает, что $A union B subset B$. С другой стороны,
$B subset A union B$, значит $A union B = B$.

Обратно, если $A union B = B$, то, согласно @eq-union-inclusions, $A subset B$.

Вторая часть формулы @eq-inclusion-union-intersection доказывается аналогично.

Из аксиомы @ax-difference следует, что если существует хотя бы одно множество
$A$, то существует множество $A - A$, не содержащее ни одного элемента. Такое
множество единственно. В самом деле, если бы было два таких множества $Z_1$ и
$Z_2$, то для каждого $x$ эквивалентность
$ x in Z_1 equiv x in Z_2 $
была бы истинна, так как оба ее члена ложны. Тогда $Z_1 = Z_2$ в силу аксиомы
@ax-extensionality.

#metadata((kind: "passage")) <pg-empty-set>
#ix("Множество", sub: "пустое")
#ix("пустое множество", kind: "symbols", display: [$0$ — пустое множество])
Единственное множество, не содержащее ни одного элемента, называется _пустым
множеством_ и обозначается символом $0$. Для каждого $x$
$ x in.not 0, $
или
$ (x in 0) equiv F. $

Поскольку импликация с ложной посылкой истинна, для каждого $x$ верна импликация
$x in 0 arrow.r x in A$, откуда
$ 0 subset A. $

Таким образом, пустое множество является подмножеством любого множества.

Из формулы @eq-membership-union §~@sec-sets-operations следует, что
$
  x in (A union 0) equiv (x in A) or (x in 0)
  equiv (x in A) or F equiv x in A,
$
так как $p or F equiv p$. Отсюда заключаем, что $A union 0 = A$, а из закона
$not F equiv V$
$ A - 0 = A. $

#metadata((kind: "passage")) <pg-disjoint-sets>
#ix("Множества", sub: "непересекающиеся")
Равенство $A inter B = 0$ означает, что множества $A$ и $B$ не имеют общих
элементов, или, другими словами, _не пересекаются_.

Равенство $B - A = 0$ означает, что $B subset A$.

Роль пустого множества в теории множеств аналогична роли числа нуль в алгебре.
Без множества $0$ операции умножения и вычитания множеств не всегда были бы
выполнимы, что впоследствии привело бы к значительным трудностям при
вычислениях.
