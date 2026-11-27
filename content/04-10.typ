#import "statements.typ": folio
#import "indexing.typ": ix
#import "statements.typ": definition, proof, theorem
#import "02-defs.typ": all

== Бесконечные операции в решетках и булевых кольцах <sec-infinite-lattice-operations>

Утверждения, доказанные в предыдущих параграфах этой главы, можно рассматривать
как теоремы о решетке $2^X$ (см. §~@sec-lattices). Как мы знаем, эта решетка
полна и является булевой алгеброй. Естественно возникает вопрос, можно ли
обобщить теоремы §~@sec-infinite-unions-intersections на произвольные решетки,
полные решетки, булевы кольца.

Предположим сначала, что $K$~— произвольное упорядоченное множество и
$f in K^T$. Тогда справедливы теоремы, аналогичные
теоремам~@th-indexed-extremal-properties–@th-indexed-commutativity
§~@sec-infinite-unions-intersections.

#theorem[
  Наименьшая верхняя грань $g = or.big_(t in T) f_t$ (наибольшая нижняя грань
  $d = and.big_(t in T) f_t$), если она существует, является единственным
  элементом множества $K$, удовлетворяющим условиям
  $
    all_(t in T) (f_t <= g), quad
    all_(t in T) (f_t <= a) arrow.r (g <= a)
  $
  (соответственно
  $
    all_(t in T) (d <= f_t), quad
    all_(t in T) (a <= f_t) arrow.r (a <= d)).
  $
] <th-supremum-infimum-characterization>

#theorem[
  Если $T = union.big_(u in U) H_u$ и для каждого $u in U$ существует наименьшая
  верхняя грань $g_u = or.big_(t in H_u) f_t$, и если существует наименьшая
  верхняя грань $g = or.big_(t in T) f_t$, то существует наименьшая верхняя
  грань $or.big_(u in U) g_u$ и она равна $g$. Аналогично для наибольших нижних
  граней.
] <th-lattice-generalized-associativity>

#theorem[
  Если $phi$~— перестановка множества $T$ и существует наименьшая верхняя грань
  $g = or.big_(t in T) f_t$, то существует также наименьшая верхняя грань
  $or.big_(t in T) f_(phi(t))$ и она равна $g$. Аналогично для наибольших нижних
  граней.
] <th-lattice-generalized-commutativity>

Теорема @th-supremum-infimum-characterization непосредственно следует из
определения наименьшей верхней и наибольшей нижней граней. Теоремы
@th-lattice-generalized-associativity и @th-lattice-generalized-commutativity
доказываются точно так же, как теоремы @th-indexed-associativity и
@th-indexed-commutativity §~@sec-infinite-unions-intersections.

Для произвольного упорядоченного множества можно доказать утверждение,
аналогичное утверждению @eq-indexed-basic-inclusions
§~@sec-infinite-unions-intersections.

#theorem[
  Если существуют грани $g = or.big_(t in T) f_t$ и $d = and.big_(t in T) f_t$,
  то $d <= f_t <= g$ для всех $t in T$.
] <th-lattice-basic-bounds>

Формулы @eq-indexed-intersection-pairwise–@eq-fixed-intersection-indexed-union
§~@sec-infinite-unions-intersections не имеют аналогов в произвольных
упорядоченных множествах.

#theorem[
  Если $K$~— решетка, $p,q in K^T$ и существуют наименьшие верхние грани
  $g_1 = or.big_(t in T) p_t$ и $g_2 = or.big_(t in T) q_t$, то существует
  наименьшая верхняя грань $or.big_(t in T) (p_t or q_t)$ и она равна
  $g_1 or g_2$. Аналогично для наибольших нижних граней.
] <th-lattice-join-pairwise>

#proof[
  В самом деле, $g_1 or g_2 >= p_t or q_t$ для любого $t in T$. Если
  $all_(t in T) (x >= p_t or q_t)$, то $all_(t in T) (x >= p_t)$. Поэтому
  $x >= g_1$ и аналогично $x >= g_2$, откуда $x >= g_1 or g_2$.
]

Условие, что $K$~— решетка, мы использовали в самой формулировке теоремы. Для
произвольного упорядоченного множества мы не смогли бы говорить о $p_t or q_t$ и
$g_1 or g_2$.

#theorem[
  Если $K$~— решетка и существуют наименьшие верхние грани $or.big_(t in T) f_t$
  и $or.big_(t in T) (a and f_t)$, то
  $ or.big_(t in T) (a and f_t) <= a and or.big_(t in T) f_t. $
  Аналогично для наибольших нижних граней.
] <th-lattice-infinite-distributive-inequality>

#proof[
  В самом деле, $a and f_t <= a$ и $a and f_t <= f_t <= or.big_(t in T) f_t$ для
  любого $t in T$; поэтому $a and f_t <= a and or.big_(t in T) f_t$, откуда
  следует утверждение теоремы.
]

Неравенство в теореме @th-lattice-infinite-distributive-inequality нельзя
заменить равенством даже в случае полных решеток Брауэра. Вместе с тем верна

#theorem[
  Если $K$~— булево кольцо и существует наименьшая верхняя грань
  $or.big_(t in T) f_t$, то для произвольного $a in K$ существует наименьшая
  верхняя грань $or.big_(t in T) (a and f_t)$ и она равна
  $a and or.big_(t in T) f_t$. Аналогично для наибольшей нижней грани.
] <th-boolean-infinite-distributivity>

#proof[
  Так как $a and f_t <= a and or.big_(t in T) f_t$ для каждого $t in T$, то
  достаточно показать, что если $all_(t in T) (a and f_t <= x)$, то
  $a and or.big_(t in T) f_t <= x$. Положим $g=or.big_(t in T) f_t$. Так как
  $f_t <= g$, из условия следует, что $f_t=(f_t-a) or (a and f_t) <= (g-a) or x$
  для произвольного $t in T$. Отсюда $g <= (g-a) or x$, следовательно,
  $ a and g <= a and ((g-a) or x) = a and x <= x. $
]

#ix("Законы", sub: "де Моргана")Наконец, для булевых колец с единицей верна
теорема де #ix(
  "Морган де",
  kind: "names",
)Моргана.

#theorem[
  Если существует наименьшая верхняя грань $g = or.big_(t in T) f_t$, то
  существует грань $and.big_(t in T) (-f_t)$ и она равна $-g$. Аналогично для
  наибольшей нижней грани.
] <th-boolean-infinite-de-morgan>

#proof[
  Так как $f_t <= g$, то $-g <= -f_t$ для каждого $t in T$. Если $x <= -f_t$ для
  каждого $t in T$, то $f_t <= -x$, а потому $g <= -x$ и $x <= -g$, откуда
  $and.big_(t in T) (-f_t) = -g$.
]

Проведенный выше анализ показывает, что все основные теоремы
§~@sec-infinite-unions-intersections можно обобщить на случай полных булевых
колец. Для неполных колец эти теоремы верны при условии, что все верхние и
нижние грани, встречающиеся в условиях теорем, существуют. Интересно отметить,
что, хотя в законе дистрибутивности не содержится знака дополнения (теорема
@th-boolean-infinite-distributivity), он может не выполняться в других решетках.
Еще более интересно складываются обстоятельства для обобщенного закона
дистрибутивности, сформулированного в теореме @th-complete-set-distributivity
§~@sec-infinite-unions-intersections. Мы покажем, что булевы кольца вида $2^X$
являются в принципе единственными булевыми кольцами, для которых этот закон
выполняется.

Сначала дадим два определения.

#definition[
  #ix("Булево кольцо (алгебра)", sub: "дистрибутивное")Булево кольцо $K$
  называется _дистрибутивным_, если оно полно и для каждого множества $M$,
  каждой функции $f: M arrow.r K$ и каждого разбиения
  $M = union.big_(u in U) T_u$ на сумму непустых множеств

  #math.equation(
    block: true,
    numbering: "(1)",
    $
      and.big_(u in U) or.big_(t in T_u) f_t
      = or.big_(Y in bold(K)) and.big_(t in Y) f_t,
    $,
  ) <eq-complete-boolean-distributivity>

  где

  #math.equation(
    block: true,
    numbering: "(1)",
    $
      bold(K) = {Y in 2^M: all_(u in U) (Y inter T_u != 0)}.
    $,
  ) <eq-complete-boolean-distributivity-transversals>
] <def-completely-distributive-boolean-algebra>

#definition[
  #ix("Атом булева кольца")Элемент $a$ называется _атомом_ булева кольца $K$,
  если $a in K$, $a != o$ и $x < a arrow.r x = o$. #ix(
    "Булево кольцо (алгебра)",
    sub: "атомарное",
  )Кольцо $K$ называется _атомарным_, если для каждого элемента $x != o$
  существует по крайней мере один такой атом $a$, что $a <= x$.
] <def-atomic-boolean-algebra>

#theorem[
  Каждое полное и атомарное булево кольцо $K$ изоморфно телу $2^A$ всех
  подмножеств множества $A$ его атомов, а именно существует такое взаимно
  однозначное отображение $Phi$ множества $K$ на $2^A$, что

  #math.equation(
    block: true,
    numbering: "(1)",
    $
      Phi(or.big_(t in T) f_t) = union.big_(t in T) Phi(f_t),
    $,
  ) <eq-atomic-boolean-representation-joins>
  #math.equation(
    block: true,
    numbering: "(1)",
    $
      Phi(and.big_(t in T) f_t) = inter.big_(t in T) Phi(f_t)
    $,
  ) <eq-atomic-boolean-representation-meets>

  для любого множества $T$ и любой функции $f in K^T$#footnote[
    См. #ix("Тарский", kind: "names")Тарский @bib:Tarski1935.].
] <th-complete-atomic-boolean-representation>

#proof[
  Обозначим
  $ Phi(x) = {a in A: a <= x}, quad x in K. $

  Эта формула задает функцию, определенную на $K$, значениями которой служат
  подмножества множества $A$. Очевидно, что
  $ x <= y arrow.r Phi(x) subset Phi(y). $

  Функция $Phi$ взаимно однозначна. В самом деле, пусть $x$ и $y$~— элементы
  кольца $K$, $x triangle y != o$. Так как кольцо атомарно, то существует такой
  атом $a$, что $a <= x triangle y$. Из неравенств $a and x <= a$ и
  $a and y <= a$ следует, что
  $ a and x = o quad "или" quad a and x = a $
  и
  $ a and y = o quad "или" quad a and y = a. $

  Из равенств $a and x = o$ и $a and y = o$ следует, что
  $
    a = a and (x triangle y) = (a and x) triangle (a and y)
    = o triangle o = o,
  $
  т.~е. $a = o$, что противоречит определению @def-atomic-boolean-algebra.
  Равенства $a and x = a$ и $a and y = a$ дают
  $
    a = a and (x triangle y) = (a and x) triangle (a and y)
    = a triangle a = o,
  $
  что снова противоречит определению @def-atomic-boolean-algebra.

  Таким образом, или $a and x = o$ и $a and y = a$, или $a and x = a$ и
  $a and y = o$. В первом случае $a ≰ x$ и $a <= y$, во втором $a <= x$ и
  $a ≰ y$. Значит, или $a in Phi(y) - Phi(x)$, или $a in Phi(x) - Phi(y)$, в
  обоих случаях $Phi(x) != Phi(y)$.

  Пусть $f in K^T$. Если $a in union.big_(t in T) Phi(f_t)$, то существует такое
  $t in T$, что $a in Phi(f_t)$, откуда $a <= f_t <= or.big_(t in T) f_t$, а
  потому $a in Phi(or.big_(t in T) f_t)$. Итак, мы доказали, что

  #math.equation(
    block: true,
    numbering: "(1)",
    $
      union.big_(t in T) Phi(f_t) subset Phi(or.big_(t in T) f_t).
    $,
  ) <eq-atomic-boolean-representation-join-forward>

  Пусть теперь $a in Phi(or.big_(t in T) f_t)$, т.~е.
  $a <= or.big_(t in T) f_t$. Если $a and f_t = o$ для каждого $t$, то
  $a = a - (a and f_t) = a - f_t$ и, значит,
  $
    a = and.big_(t in T) (a - f_t) = a - or.big_(t in T) f_t
    = a - (a and or.big_(t in T) f_t) = a - a = o,
  $
  так как $a and or.big_(t in T) f_t = a$. Но это противоречит тому, что
  $a in A$. Следовательно, существует такое $t in T$, что $o != a and f_t <= a$,
  т.~е. $a <= f_t$, а потому $a in Phi(f_t) subset union.big_(t in T) Phi(f_t)$.

  Итак, включение
  $ Phi(or.big_(t in T) f_t) subset union.big_(t in T) Phi(f_t) $
  доказано. Вместе с @eq-atomic-boolean-representation-join-forward оно дает
  равенство @eq-atomic-boolean-representation-joins.

  Еще проще доказывается равенство @eq-atomic-boolean-representation-meets:
  $
    a in Phi(and.big_(t in T) f_t)
    &equiv (a <= and.big_(t in T) f_t) equiv all_(t in T) (a <= f_t) equiv \
    &equiv all_(t in T) (a in Phi(f_t))
    equiv a in inter.big_(t in T) Phi(f_t).
  $

  Осталось показать, что каждое множество $X subset A$ можно представить в виде
  $Phi(x)$ для некоторого $x in K$. Положим
  $ T = X, quad f_t = t, quad x = or.big_(a in X) f_a $
  (эта верхняя грань существует, так как кольцо $K$ полно). Тогда в соответствии
  с @eq-atomic-boolean-representation-joins
  $ Phi(x) = union.big_(a in X) Phi(a) = union.big_(a in X) {a} = X, $
  поскольку $a$~— единственный атом, содержащийся в $a$, и, значит,
  $Phi(a) = {a}$.

  Теорема @th-complete-atomic-boolean-representation полностью доказана.
]

#theorem[
  Полное атомарное булево кольцо $K$ дистрибутивно.
] <th-atomic-boolean-complete-distributivity>

#proof[
  Согласно теореме @th-complete-atomic-boolean-representation, существует
  функция $Phi$, изоморфно отображающая $K$ на тело подмножеств некоторого
  множества $A$. По теореме @th-complete-set-distributivity
  §~@sec-infinite-unions-intersections из формулы
  @eq-complete-boolean-distributivity-transversals следует
  $
    inter.big_(u in U) union.big_(t in T_u) Phi(f_t)
    = union.big_(Y in bold(K)) inter.big_(t in Y) Phi(f_t),
  $
  откуда в силу @eq-atomic-boolean-representation-joins и
  @eq-atomic-boolean-representation-meets
  $
    Phi(and.big_(u in U) or.big_(t in T_u) f_t)
    = Phi(or.big_(Y in bold(K)) and.big_(t in Y) f_t).
  $

  Так как функция $Phi$ взаимно однозначна, то отсюда следует
  @eq-complete-boolean-distributivity.
]

#theorem[
  Полное дистрибутивное булево кольцо атомарно#footnote[См. #ix(
      "Тарский",
      kind: "names",
    )Тарский @bib:Tarski1935[стр. 195].].
] <th-complete-distributive-boolean-atomic>

#proof[
  Предположим, что $K$~— полное, дистрибутивное, но не атомарное кольцо, и пусть
  $a_0 != o$~— тот его элемент, который не содержит ни одного атома. Пусть
  $T_u = {u,-u}$ для $u in K$ и $f_t = t and a_0$ для $t in K$. Различные пары
  ${u,-u}$ образуют разбиение $K$; повторение каждого блока в индексированном
  семействе дважды не меняет граней и условия $Y inter T_u != 0$. Так как
  $K = union.big_(u in K) T_u$, то, согласно предположению, верно равенство
  @eq-complete-boolean-distributivity, где $M = K$, а $bold(K)$ определяется
  формулой @eq-complete-boolean-distributivity-transversals для $M = K$. Из
  определения множества $T_u$ следует, что
  $
    or.big_(t in T_u) f_t = f_u or f_(-u)
    = (a_0 and u) or (a_0 and -u) = a_0 and (u or -u) = a_0,
  $
  откуда
  $ and.big_(u in U) or.big_(t in T_u) f_t = a_0. $

  В силу @eq-complete-boolean-distributivity существует такое множество
  $Y_0 in bold(K)$, что $and.big_(t in Y_0) f_t != o$. Положим

  #math.equation(
    block: true,
    numbering: "(1)",
    $
      b = and.big_(t in Y_0) f_t = a_0 and and.big_(t in Y_0) t.
    $,
  ) <eq-complete-distributive-atom-candidate>

  Поскольку $a_0$ не содержит никакого атома, $b$ не будет атомом, т.~е.
  существует такой элемент $c$, что

  #math.equation(
    block: true,
    numbering: "(1)",
    $
      o != c <= b quad "и" quad c != b.
    $,
  ) <eq-complete-distributive-atom-contradiction>

  Согласно определению класса $bold(K)$ (см.
  @eq-complete-boolean-distributivity-transversals), $Y_0 inter T_c != 0$, т.~е.
  или $c in Y_0$, или $-c in Y_0$, откуда следует (согласно
  @eq-complete-distributive-atom-candidate), что или $b <= c$, или $b <= -c$. В
  первом случае получаем (учитывая, что $c <= b$) $b = c$, во втором $c <= -c$.
  Таким образом, или $c = b$, или $c = o$ вопреки
  @eq-complete-distributive-atom-contradiction. Полученное противоречие
  доказывает теорему.
]

♯ *Пример.* Булево кольцо $K$ плоских регулярно замкнутых множеств полно, но не
дистрибутивно.

Действительно, в гл.~@chapter-set-algebra
(стр.~#folio[@th-regular-closed-boolean-algebra]) мы доказали, что $K$ является
булевым кольцом с операциями $union$, $⊙$, $'$ и что в каждом отличном от нуля
элементе этого кольца содержится непустой и отличный от него элемент. Таким
образом, кольцо $K$ не атомарно. Из примеров~@example-regular-closed-join и
@example-regular-closed-meet (стр.~@pg-regular-closed-supremum) следует, что
кольцо $K$ полно, а тогда в силу теоремы
@th-complete-distributive-boolean-atomic оно не дистрибутивно.

Этот пример интересен тем, что он показывает, что не все законы алгебры множеств
переносятся на булевы кольца даже в случае полных колец#footnote[Более глубокие
  результаты о дистрибутивности в булевых алгебрах см. #ix(
    "Сикорский",
    kind: "names",
  )Сикорский @bib:Sikorski1961.

  В этом параграфе мы обобщили на булевы кольца операции сложения и умножения
  множеств. Аналогично и другие операции над множествами обобщались на случай
  булевых колец. Так, например, операцию декартова произведения обобщает
  операция, рассматриваемая #ix("Алгебры цилиндрические")в цилиндрических
  алгебрах, с теорией которых можно познакомиться по книге #ix(
    "Генкин",
    kind: "names",
  )Генкина @bib:Henkin1955.]. ♯

=== Упражнения

+ Доказать, что в полных атомарных кольцах верно равенство

  #math.equation(
    block: true,
    numbering: "(1)",
    $
      or.big_(u in U) and.big_(t in T_u) f_t
      = and.big_(Y in bold(K)) or.big_(t in Y) f_t,
    $,
  ) <eq-complete-boolean-distributivity-dual>

  двойственное равенству @eq-complete-boolean-distributivity, и что существуют
  полные кольца, в которых равенство @eq-complete-boolean-distributivity-dual не
  верно.
+ Привести пример такой решетки Брауэра $K$, что для некоторого множества $T$,
  некоторой функции $f in K^T$ и некоторого элемента
  $a in K$
  $ a and (or.big_(t in T) f_t) != or.big_(t in T) (a and f_t). $
+ Привести пример такой решетки Брауэра $K$, что для некоторого множества $T$,
  некоторой функции $f in K^T$ и некоторого элемента $a in K$ существует
  наименьшая верхняя грань $or.big_(t in T) f_t$, но не существует грани
  $or.big_t (a and f_t)$.
