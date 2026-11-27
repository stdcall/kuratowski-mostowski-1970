#import "statements.typ": exercise-numbers
#import "indexing.typ": ix

== Законы сложения, умножения и вычитания <sec-set-operation-laws>

Операции сложения, умножения и вычитания множеств имеют много общих свойств с
операциями сложения, умножения и вычитания чисел. В этом параграфе приведем
важнейшие из них, а также докажем несколько теорем, указывающих на различие
между алгеброй множеств и арифметикой#footnote[
  Теоремы, приведенные в §~@sec-set-operation-laws, были доказаны английским
  математиком #ix("Буль", kind: "names")Дж.~Булем (1813–1864), работы которого
  положили начало исследованиям в области математической логики.
].

=== Законы коммутативности

#math.equation(
  block: true,
  numbering: "(1)",
  $
    A union B = B union A, quad A inter B = B inter A.
  $,
) <eq-sets-commutativity>

Эти законы непосредственно следуют из законов коммутативности для дизъюнкции и
конъюнкции.

=== Законы ассоциативности

#math.equation(
  block: true,
  numbering: "(1)",
  $
    A union (B union C) = (A union B) union C, quad
    A inter (B inter C) = (A inter B) inter C.
  $,
) <eq-sets-associativity>

Доказательство основано на законах ассоциативности для дизъюнкции и конъюнкции.

Формулы @eq-sets-commutativity и @eq-sets-associativity означают, что сумма
(произведение) конечного числа множеств не зависит ни от порядка выполнения
сложения (умножения), ни от того, складываем ли мы по очереди отдельные
слагаемые (умножаем сомножители) или разбиваем на отдельные группы и их
складываем (умножаем), а потом складываем суммы (умножаем произведения) этих
отдельных групп. Например,
$
  A union {B union [C union (D union E)]}
  &= [A union (D union C)] union (B union E) = \
  &= (E union C) union [B union (A union D)].
$

Отсюда следует, что при сложении или умножении конечного числа множеств можно
опускать скобки, указывающие порядок действий.

=== Законы дистрибутивности

#math.equation(
  block: true,
  numbering: "(1)",
  $
    A inter (B union C) = (A inter B) union (A inter C), \
    A union (B inter C) = (A union B) inter (A union C).
  $,
) <eq-sets-distributivity>

Доказательство основано на известных нам из §~@sec-propositional-algebra законах
дистрибутивности: конъюнкции относительно дизъюнкции и дизъюнкции относительно
конъюнкции.

Первый из законов дистрибутивности полностью аналогичен закону дистрибутивности
в арифметике. Как и в арифметике, из этого закона следует, что для того чтобы
перемножить две суммы, надо перемножить каждое слагаемое первой суммы на каждое
слагаемое второй и сложить все полученные таким образом произведения:
$
  (A union B union dots union H) inter (X union Y union dots union T) &= \
  = (A inter X) union (A inter Y) union dots union (A inter T)
  &union (B inter X) union (B inter Y) union dots \
  union (B inter T) union dots union (H inter X) union (H inter Y)
  &union dots union (H inter T).
$

Второй закон дистрибутивности не имеет своего соответствия в арифметике.

=== Законы идемпотентности

#math.equation(
  block: true,
  numbering: "(1)",
  $
    A union A = A, quad A inter A = A.
  $,
) <eq-sets-idempotence>

Доказательство получается непосредственно из законов идемпотентности
$(p or p) equiv p$, $(p and p) equiv p$.

Докажем несколько законов для операции вычитания.

#math.equation(
  block: true,
  numbering: "(1)",
  $
    A union (B - A) = A union B.
  $,
) <eq-union-difference>

В самом деле, из формул @eq-membership-union и @eq-membership-difference
§~@sec-sets-operations следует
$ x in [A union (B - A)] equiv (x in A) or [(x in B) and not (x in A)], $
откуда по закону дистрибутивности дизъюнкции относительно конъюнкции
$
  x in [A union (B - A)]
  &equiv [(x in A) or (x in B)] and [(x in A) or not (x in A)] equiv \
  &equiv (x in A) or (x in B),
$
поскольку $(x in A) or not (x in A) equiv V$, а сомножитель $V$ можно в
произведении опускать. Таким образом, мы получили
$ x in [A union (B - A)] equiv x in (A union B), $
что и доказывает формулу @eq-union-difference.

Из этой формулы следует, что вычитание множеств не является операцией, обратной
сложению. Если, например, $A$~— множество четных чисел, а $B$~— множество чисел,
делящихся на 3, то множество $A union (B - A)$ отличается от $B$, потому что оно
содержит все четные числа.

Но если $A subset B$, то (согласно @eq-union-difference и
@eq-inclusion-union-intersection §~@sec-inclusion-empty-set)
$A union (B - A) = B$, как и в арифметике.

Далее,

#math.equation(
  block: true,
  numbering: "(1)",
  $
    A - B = A - (A inter B).
  $,
) <eq-difference-intersection>

В самом деле,
$
  x in A - (A inter B) &equiv (x in A) and not (x in A inter B) equiv \
  &equiv (x in A) and not [(x in A) and (x in B)] equiv \
  &equiv (x in A) and [not (x in A) or not (x in B)] equiv \
  &equiv [(x in A) and not (x in A)] or [(x in A) and not (x in B)] equiv \
  &equiv F or [(x in A) and not (x in B)] equiv \
  &equiv [(x in A) and not (x in B)] equiv x in A - B.
$

Закон дистрибутивности умножения относительно вычитания имеет в алгебре множеств
вид

#math.equation(
  block: true,
  numbering: "(1)",
  $
    A inter (B - C) = (A inter B) - C.
  $,
) <eq-intersection-difference>

Он получается из эквивалентности
$
  x in A inter (B - C) & equiv [(x in A) and (x in B) and not (x in C)] equiv \
                       & equiv [(x in A inter B) and not (x in C)] equiv \
                       & equiv x in (A inter B) - C.
$

Из равенства @eq-intersection-difference следует, что
$
  A inter (B - A) = (A inter B) - A = (B inter A) - A =
  B inter (A - A) = B inter 0 = 0,
$
т.~е.
$ A inter (B - A) = 0. $

#ix("Законы", sub: "де Моргана")#ix("Морган де", kind: "names")Законы де Моргана
в алгебре множеств имеют вид

#math.equation(
  block: true,
  numbering: "(1)",
  $
    A - (B inter C) = (A - B) union (A - C), \
    A - (B union C) = (A - B) inter (A - C).
  $,
) <eq-sets-de-morgan>

Доказательство основано на законах де #ix("Морган де", kind: "names")Моргана
алгебры высказываний.

Приведем без доказательства следующие равенства:

#math.equation(
  block: true,
  numbering: "(1)",
  $
    (A union B) - C = (A - C) union (B - C),
  $,
) <eq-difference-union-distributivity>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    A - (B - C) = (A - B) union (A inter C),
  $,
) <eq-difference-of-difference>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    A - (B union C) = (A - B) - C,
  $,
) <eq-difference-union-iteration>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    (A subset B) and (C subset D) arrow.r [(A union C) subset (B union D)],
  $,
) <eq-union-monotonicity>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    (A subset B) and (C subset D) arrow.r [(A inter C) subset (B inter D)],
  $,
) <eq-intersection-monotonicity>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    (A subset B) and (C subset D) arrow.r [(A - D) subset (B - C)].
  $,
) <eq-difference-monotonicity>

Импликации @eq-union-monotonicity–@eq-difference-monotonicity иллюстрируют
аналогию между отношением включения и отношением «не больше» в арифметике. Из
@eq-difference-monotonicity легко получить импликацию

#math.equation(
  block: true,
  numbering: "(1)",
  $
    (C subset D) arrow.r [(A - D) subset (A - C)],
  $,
) <eq-difference-antitonicity>

которая имеет свой аналог в арифметике:
$ x <= y arrow.r [(z - y) <= (z - x)]. $

=== Упражнения

#set enum(numbering: exercise-numbers.with((
  "1": <hint-union-cardinality>,
)))

+ #metadata("exercise") <ex-union-cardinality>
  Доказать равенство $N(A union B) = N(A) + N(B) - N(A inter B)$, где $N(X)$~—
  число элементов множества $X$ (предполагается, что оно конечное).

  #metadata(none) <hint-union-cardinality>
  @ex-union-cardinality[_Указание._] Выразить $N(A - B)$ через $N(A)$ и
  $N(A inter B)$.
+ #metadata("exercise") <ex-inclusion-exclusion>
  Обобщить результат упражнения~@ex-union-cardinality следующим образом:
  $
    N(A_1 union dots union A_n) &= sum_i N(A_i) - sum_(i<j) N(A_i inter A_j) \
    &quad + sum_(i<j<k) N(A_i inter A_j inter A_k) - dots,
  $
  причем индексы суммирования пробегают значения от 1 до $n$ и в каждом
  слагаемом расположены в возрастающем порядке.
+ Используя результат упражнения~@ex-inclusion-exclusion, доказать, что при
  $n>=1$ количество целых чисел $k$, для которых $0<=k<n$ и которые взаимно
  просты с $n$, равно
  $ n (1 - 1/p_1)(1 - 1/p_2) dots (1 - 1/p_r), $
  где $p_1, p_2, dots, p_r$~— все различные простые множители числа $n$.
