#import "statements.typ": fresh-par
#import "statements.typ": folio
#import "indexing.typ": ix
#import "statements.typ": definition, ed-note, proof, theorem
#import "02-defs.typ": all

== Расширение упорядоченного множества до полной решетки <sec-order-completion>

Покажем, что каждое упорядоченное множество $A$ можно рассматривать как часть
полной решетки (а именно такой, в которой выполняются основные законы алгебры
множеств), и рассмотрим аналогичную проблему для булевых колец. Для этого введем
сначала общее понятие вложения одной реляционной системы в другую.

#definition[
  #ix("Реляционная система", sub: "подсистема")Реляционная система
  $chevron.l A,R chevron.r$ называется _подсистемой_ системы
  $chevron.l B,S chevron.r$, если $A subset B$ и
  $all_(x,y in A) [x R y equiv x S y]$ (т.~е. $R = (A times A) inter S$).
] <def-relational-subsystem>

#definition[
  #ix("Реляционная система", sub: "расширение")Система $chevron.l B,S chevron.r$
  называется _расширением_ системы $chevron.l A,R chevron.r$, если существует
  подсистема $chevron.l B_1,S_1 chevron.r$ системы $chevron.l B,S chevron.r$,
  изоморфная $chevron.l A,R chevron.r$.
] <def-relational-extension>

#fresh-par[
  В последнем случае говорят также, что система $chevron.l A,R chevron.r$ #ix(
    "Реляционная система",
    sub: "изоморфное погружение",
  )_погружается_ в систему $chevron.l B,S chevron.r$ и функция, устанавливающая
  изоморфизм систем $chevron.l A,R chevron.r$ и $chevron.l B_1,S_1 chevron.r$,
  _погружает_ $chevron.l A,R chevron.r$ в $chevron.l B,S chevron.r$.
]

#theorem[
  Каждое упорядоченное множество $A$ можно погрузить в семейство всех
  подмножеств некоторого множества (упорядоченное отношением включения) и,
  значит, в некоторое полное атомарное булево кольцо.
] <th-order-powerset-embedding>

#proof[
  Обозначим
  $ O(a) = {x: x <= a}, quad a in A. $

  Из транзитивности отношения $<=$ следует, что
  $ a <= b arrow.r O(a) subset O(b). $

  Так как $a in O(a)$, то $O(a) subset O(b) arrow.r a in O(b) arrow.r a <= b$.
  Таким образом,
  $ a <= b equiv O(a) subset O(b), $
  откуда
  $ O(a) = O(b) arrow.r a = b. $

  Следовательно, функция $a arrow.r O(a)$ погружает $A$ в семейство множеств
  $O(a)$, упорядоченное отношением включения. Это семейство, очевидно, можно
  расширить до семейства $2^X$, где $X = union.big_(a in A) O(a)$.
]

Расширение, описанное в теореме @th-order-powerset-embedding, не сохраняет,
вообще говоря, верхних граней, т.~е. из равенства $a = b or c$ не следует,
вообще говоря, $O(a) = O(b) union O(c)$. Займемся теперь вопросом, можно ли
расширить множество $A$ до полной решетки с сохранением граней.

Пусть функция $phi$ погружает упорядоченную систему
$chevron.l A, <=_A chevron.r$ в упорядоченную систему
$chevron.l B, <=_B chevron.r$.

#definition[
  Погружение $phi$ _сохраняет верхние грани_, если для каждого множества $T$ и
  каждой функции $f in A^T$, для которой существует $or.big_(t in T) f_t$,
  существует также $or.big_(t in T) phi(f_t)$ и
  $phi(or.big_(t in T) f_t) = or.big_(t in T) phi(f_t)$.
] <def-bounds-preserving-embedding>

#fresh-par[
  Аналогично для нижних граней.
]

Построим теперь расширение упорядоченного множества до полной решетки с
сохранением граней. Пусть $A$~— множество, упорядоченное отношением $<=$. Для
произвольного множества $X subset A$ положим
$
  X^+ = {a in A: all_(x in X) (x <= a)}, quad
  X^- = {a in A: all_(x in X) (a <= x)}.
$

Из этих определений непосредственно следует, что

#math.equation(
  block: true,
  numbering: "(1)",
  $
    (X subset Y) arrow.r (X^+ supset Y^+) and (X^- supset Y^-);
  $,
) <eq-upper-lower-bounds-antitone>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    Z subset Z^(+-) quad "и" quad Z subset Z^(-+)
    quad "для любого" Z subset A.
  $,
) <eq-cut-closure-extensivity>

В самом деле, по определению
$ (z in Z) and (z' in Z^+) arrow.r (z <= z'), $
поэтому
$ (z in Z) arrow.r all_(z' in Z^+) (z <= z') arrow.r (z in Z^(+-)). $

Доказательство второго утверждения аналогично.

#math.equation(
  block: true,
  numbering: "(1)",
  $
    Z^(+-+) = Z^+ quad "и" quad Z^(-+-) = Z^-.
  $,
) <eq-cut-closure-reduction>

Включение $Z^+ subset Z^(+-+)$ следует из @eq-cut-closure-extensivity. Пусть
$a in Z^(+-+)$, тогда $all_(z in Z^(+-)) (z <= a)$ и тем более
$all_(z in Z) (z <= a)$, поскольку $Z subset Z^(+-)$. Таким образом, $a in Z^+$.

Второе равенство доказывается аналогично.

Введем теперь для упорядоченных множеств понятие _сечения_.

#ix("Сечение")#ix("Нижний класс сечения")#ix("Верхний класс сечения")#ix(
  "сечение",
  kind: "symbols",
  display: [$chevron.l X,Y chevron.r$ — сечение упорядоченного множества],
)Пара множеств $chevron.l X,Y chevron.r$ называется _сечением_ упорядоченного
множества $A$, если $X^+ = Y$ и $Y^- = X$. Множество $X$ называется _нижним
классом_, а $Y$~— _верхним классом_ сечения.

Из этого определения следует, что

#math.equation(
  block: true,
  numbering: "(1)",
  $
    (x in X) and (y in Y) arrow.r (x <= y).
  $,
) <eq-cut-lower-upper-comparison>

В самом деле, каждый элемент множества $X^+$ находится в отношении $>=$ к
каждому элементу множества $X$.

Далее, в силу @eq-cut-closure-reduction

#math.equation(
  block: true,
  numbering: "(1)",
  $
    "каждая пара вида" chevron.l Z^-,Z^(-+) chevron.r
    "и каждая пара вида" \
    chevron.l Z^(+-),Z^+ chevron.r "являются сечениями. Любое сечение можно" \
    "представить в любом из этих видов."
  $,
) <eq-canonical-cut-forms>

Наконец, по определению сечения

#metadata((kind: "page-target")) <pg-cut-extremal-closure>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    "пара" chevron.l {a}^-,{a}^+ chevron.r, "где" a in A,
    "является сечением."
  $,
) <eq-principal-cut>

#ix(
  "порядок сечений",
  kind: "symbols",
  display: [$chevron.l X,Y chevron.r <= chevron.l U,V chevron.r$ — отношение
    порядка для сечений],
)Введем отношение порядка между сечениями:
$ chevron.l X,Y chevron.r <= chevron.l U,V chevron.r equiv X subset U. $

Для проверки того, что отношение $<=$ здесь действительно~— отношение порядка,
докажем, что

#math.equation(
  block: true,
  numbering: "(1)",
  $
    chevron.l X,Y chevron.r <= chevron.l U,V chevron.r equiv V subset Y.
  $,
) <eq-cut-order-upper-classes>

Пусть $X subset U$ и $v in V$. Если $x in X$, то $x in U = V^-$, а потому
$x <= v$. Отсюда $v in X^+ = Y$ и, значит, $V subset Y$. Аналогично доказывается
обратная импликация.

#ix("семейство сечений", kind: "symbols", display: [$frak(P)$ — семейство всех
  сечений упорядоченного множества])Обозначим через $frak(P)$ семейство всех
сечений.

#metadata((kind: "page-target")) <pg-minimal-order-extension>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    frak(P) "— полная решетка."
  $,
) <eq-cut-lattice-completeness>

Пусть $frak(L) subset frak(P)$. Обозначим
$
  S = union.big_(chevron.l X,X^+ chevron.r in frak(L)) X, quad
  T = union.big_(chevron.l X^-,X chevron.r in frak(L)) X.
$

Сечение $chevron.l S^(+-),S^+ chevron.r$ является наименьшей верхней гранью
множества $frak(L)$. Действительно, $S subset S^(+-)$, следовательно,
$chevron.l X,X^+ chevron.r <= chevron.l S^(+-),S^+ chevron.r$
для каждого сечения $chevron.l X,X^+ chevron.r in frak(L)$. Если
$chevron.l X,X^+ chevron.r <= chevron.l U,V chevron.r$ для каждого
$chevron.l X,X^+ chevron.r in frak(L)$, то $X subset U$, а потому $S subset U$.
Отсюда $S^+ supset U^+ = V$, и тогда
$chevron.l S^(+-),S^+ chevron.r <= chevron.l U,V chevron.r$.

Аналогично доказывается, что сечение $chevron.l T^-,T^(-+) chevron.r$ является
наибольшей нижней гранью множества $frak(L)$.

#math.equation(
  block: true,
  numbering: "(1)",
  $
    "Функция" f(x) = chevron.l {x}^-,{x}^+ chevron.r
    "погружает" A "в" frak(P) \
    "с сохранением граней."
  $,
) <eq-cut-embedding-bounds-preserving>

#proof[
  Из определений следует, что
  $ x <= y equiv {x}^- subset {y}^- equiv f(x) <= f(y). $

  Возьмем $x = or.big_(t in T) phi_t$ в множестве $A$. Тогда $phi_t <= x$, а
  потому $f(phi_t) <= f(x)$ для всех $t in T$.

  Пусть сечение $chevron.l X,Y chevron.r$ таково, что
  $f(phi_t) <= chevron.l X,Y chevron.r$ для всех $t in T$. Тогда
  ${phi_t}^- subset X$, а так как $phi_t in {phi_t}^-$, то $phi_t in X$. Значит,
  $phi_t <= y$ для любого $y in Y$, откуда следует, что $x <= y$. Поэтому
  $x in Y^- = X$, откуда ${x}^- subset X$ и $f(x) <= chevron.l X,Y chevron.r$.
  Таким образом, $f(x) = or.big_t f(phi_t)$ в множестве $frak(P)$.

  Для нижней грани доказательство аналогично.
]

Из @eq-cut-embedding-bounds-preserving следует

#theorem[
  Каждое упорядоченное множество $A$ можно расширить с сохранением граней до
  полной решетки $frak(P)$#footnote[Метод доказательства
    теоремы~@th-dedekind-macneille-completion восходит к #ix(
      "Дедекинд",
      kind: "names",
    )Дедекинду @bib:Dedekind1888, который ввел понятие сечения (для линейно
    упорядоченных множеств) и применил его для определения вещественных чисел.
    Обобщение на произвольные упорядоченные множества дал #ix(
      "Макнейл",
      kind: "names",
    )Макнейл @bib:McNeille1937. Новые результаты в этой области приведены в
    статье #ix("Брунс", kind: "names")Брунса @bib:Bruns1962.].#ed-note[
    Построение вещественных чисел с помощью сечений изложено в другой работе
    Дедекинда — «Stetigkeit und irrationale Zahlen» (1872),
    #link(
      "https://rcin.org.pl/Content/142099/PDF/WA35_176311_15883-3_Art5.pdf#page=9",
    )[§~@sec-sigma-closed-families]
    (@bib:Dedekind1872). Авторская ссылка сохранена.]
] <th-dedekind-macneille-completion>

#ix("Минимальное расширение упорядоченного множества")Построенную выше решетку
$frak(P)$ называют _минимальным расширением_ упорядоченного множества $A$.

Займемся более подробно случаем, когда $A$~— булево кольцо.

Сначала заметим, что если $Z_1$ и $Z_2$~— произвольные подмножества
упорядоченного множества $A$, то

#math.equation(
  block: true,
  numbering: "(1)",
  $
    (Z_1 union Z_2)^+ = Z_1^+ inter Z_2^+, quad
    (Z_1 union Z_2)^- = Z_1^- inter Z_2^-.
  $,
) <eq-union-upper-lower-bounds>

Пусть теперь $A$~— решетка. Докажем, что _если_ $Y_1$ _и_ $Y_2$~— _верхние
классы двух сечений в_ $A$, _то_ $Y_1 inter Y_2$~— _множество всех элементов
вида_ $y_1 or y_2$, _где_ $y_i in Y_i$ _для_ $i = 1,2$.

В самом деле, $y_1 or y_2 >= y_i$ и, значит, $y_1 or y_2 in Y_i$ для $i = 1,2$.
Кроме того, $y in Y_1 inter Y_2 arrow.r y = y or y$, причем первое слагаемое
можно считать элементом множества $Y_1$, а второе~— элементом множества $Y_2$.

Аналогично доказывается, что _если_ $X_1$ _и_ $X_2$~— _нижние классы двух
сечений в_ $A$, _то_ $X_1 inter X_2$~— _множество всех элементов вида_
$x_1 and x_2$, _где_ $x_i in X_i$ _для_ $i = 1,2$.

Из этих замечаний и равенств @eq-union-upper-lower-bounds получаем, что _если_
$A$~— _решетка и_ $chevron.l X_1,Y_1 chevron.r$, $chevron.l X_2,Y_2 chevron.r$~—
_два ее сечения, то_

#math.equation(
  block: true,
  numbering: "(1)",
  $
    (X_1 union X_2)^+ = Y_1 inter Y_2
    = {y_1 or y_2: (y_1 in Y_1) and (y_2 in Y_2)}, \
    (Y_1 union Y_2)^- = X_1 inter X_2
    = {x_1 and x_2: (x_1 in X_1) and (x_2 in X_2)}.
  $,
) <eq-cut-class-finite-operations>

Из определения граней в решетке $frak(P)$ (см. доказательство утверждения
@eq-cut-lattice-completeness) следует, что для любого упорядоченного множества
$A$ и любых двух его сечений

#math.equation(
  block: true,
  numbering: "(1)",
  $
    chevron.l X_1,Y_1 chevron.r or chevron.l X_2,Y_2 chevron.r
    = chevron.l (X_1 union X_2)^(+-),(X_1 union X_2)^+ chevron.r = \
    = chevron.l (Y_1 inter Y_2)^-,Y_1 inter Y_2 chevron.r,
  $,
) <eq-cut-lattice-join>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    chevron.l X_1,Y_1 chevron.r and chevron.l X_2,Y_2 chevron.r
    = chevron.l (Y_1 union Y_2)^-,(Y_1 union Y_2)^(-+) chevron.r = \
    = chevron.l X_1 inter X_2,(X_1 inter X_2)^+ chevron.r.
  $,
) <eq-cut-lattice-meet>

Наконец, пусть $A$~— _булево кольцо с единицей_ и $Z^* = {-z: z in Z}$ для
произвольного множества $Z subset A$.

#math.equation(
  block: true,
  numbering: "(1)",
  $
    "Если" chevron.l X,Y chevron.r "— сечение в" A, "то"
    chevron.l Y^*,X^* chevron.r "— также сечение в" A.
  $,
) <eq-complementary-cut>

Доказательство этого утверждения оставляем читателю.

#theorem[
  Минимальное расширение булева кольца с единицей является булевым кольцом.
] <th-boolean-completion>

#proof[
  Пусть $frak(P)$~— минимальное расширение булева кольца $A$ с единицей.
  Достаточно показать, что $frak(P)$~— дистрибутивная решетка с нулем $O$ и
  единицей $I$ и для каждого сечения $chevron.l X,Y chevron.r in frak(P)$
  существует такое сечение $chevron.l X_1,Y_1 chevron.r in frak(P)$, что

  #math.equation(
    block: true,
    numbering: "(1)",
    $
      chevron.l X,Y chevron.r and chevron.l X_1,Y_1 chevron.r = O, quad
      chevron.l X,Y chevron.r or chevron.l X_1,Y_1 chevron.r = I
    $,
  ) <eq-cut-complement-laws>

  (см. теорему на стр.~#folio[@th-complemented-distributive-lattice]).

  Очевидно, что нулем в $frak(P)$ является сечение
  $O = chevron.l {o},A chevron.r$, а единицей~— сечение
  $I = chevron.l A,{i} chevron.r$. Сечение $chevron.l Y^*,X^* chevron.r$,
  определенное в @eq-complementary-cut, удовлетворяет условиям
  @eq-cut-complement-laws. Действительно, нижний класс сечения
  $chevron.l X,Y chevron.r and chevron.l Y^*,X^* chevron.r$
  есть $X inter Y^*$ (см. @eq-cut-lattice-meet). Единственный элемент этого
  множества~— $o$, поскольку
  $
    a in X inter Y^* arrow.r (a in X) and (-a in Y)
    arrow.r (a <= -a) arrow.r a = o.
  $

  Это доказывает первое из равенств @eq-cut-complement-laws, второе доказывается
  аналогично.

  Осталось доказать закон дистрибутивности. Так как
  $ (a and c) or (b and c) <= (a or b) and c $
  для каждой решетки, достаточно показать, что если
  $chevron.l X_1,Y_1 chevron.r$, $chevron.l X_2,Y_2 chevron.r$ и
  $chevron.l U,V chevron.r$~— три сечения в $A$, то
  $
    (chevron.l X_1,Y_1 chevron.r or chevron.l X_2,Y_2 chevron.r)
    and chevron.l U,V chevron.r <= \
    <= (chevron.l X_1,Y_1 chevron.r and chevron.l U,V chevron.r)
    or (chevron.l X_2,Y_2 chevron.r and chevron.l U,V chevron.r).
  $

  Используя @eq-cut-lattice-join и @eq-cut-lattice-meet, сводим это неравенство
  к виду
  $
    (Y_1 inter Y_2)^- inter U
    subset [(X_1 inter U)^+ inter (X_2 inter U)^+]^-,
  $
  или, согласно @eq-cut-class-finite-operations и определению множеств $Z^+$ и
  $Z^-$:

  #math.equation(
    block: true,
    numbering: "(1)",
    $
      [(a in U) and all_(y_1 in Y_1,y_2 in Y_2) (a <= y_1 or y_2) \
        and all_(x_1 in X_1,x_2 in X_2,u in U)
        (b >= x_1 and u) and (b >= x_2 and u)] arrow.r (a <= b).
    $,
  ) <eq-cut-distributivity-reduction>

  Предположим теперь, что элементы $a$ и $b$ удовлетворяют посылке импликации
  @eq-cut-distributivity-reduction. Тогда $b >= x_1 and a$ для любого
  $x_1 in X_1$, откуда $-a or b >= x_1$. В силу произвольности $x_1$ элемент
  $y = -a or b$ принадлежит $Y_1$. Аналогично $y in Y_2$. Так как $a$
  удовлетворяет посылке импликации @eq-cut-distributivity-reduction, то
  $a <= y or y = y = -a or b$ и $a <= a and (-a or b) = a and b <= b$. Это
  доказывает импликацию @eq-cut-distributivity-reduction, а вместе с ней теорему
  @th-boolean-completion.
]
