#import "statements.typ": folio
#import "indexing.typ": ix
#import "statements.typ": ed-note, proof, theorem
#let Int = math.op("Int")

== Булевы алгебры <sec-boolean-algebras>

#ix("Алгебра", sub: "булева")#ix("Булево кольцо (алгебра)")#ix(
  "Халмош",
  kind: "names",
)#ix("Сикорский", kind: "names")В подавляющем большинстве сформулированных до
сих пор теорем о множествах знак $in$, обозначающий принадлежность элемента к
множеству, не встречается (хотя он и встречается в определениях и
доказательствах). В связи с этим представляет интерес обоснование, в виде
отдельной теории, той части алгебры множеств, в которой не используется
отношение $in$. В этой теории речь будет идти только о равенстве и неравенстве
некоторых объектов и о некоторых операциях на них. Определим их при помощи
аксиом таким образом, чтобы можно было доказать все приведенные в предыдущих
параграфах теоремы, в которых не встречается знак $in$. Теория, которую мы таким
образом получим, носит название _булевой алгебры_. Она находит применения во
многих разделах математики#footnote[
  Из многочисленных изложений этой теории отметим популярное изложение #ix(
    "Халмош",
    kind: "names",
  )Халмоша @bib:Halmos1963 и монографию #ix(
    "Сикорский",
    kind: "names",
  )Сикорского @bib:Sikorski1969.].

Пусть $K$~— произвольное множество, $triangle$ и $and$~— двуместные операции,
определенные на $K$ и со значениями из $K$, и, наконец, $o$~— выделенный элемент
множества $K$. Говорят, что $K$ является _булевым кольцом_ (или _булевой
алгеброй_#footnote[Алгеброй называется кольцо с единицей.~— _Прим. перев._]) по
отношению к этим операциям и к элементу $o$, если для произвольных
$a, b, c in K$ выполняются #ix("Аксиомы", sub: "булевой алгебры")следующие
равенства (аксиомы булевой алгебры):

#math.equation(
  block: true,
  numbering: "(1)",
  $
    a triangle b = b triangle a,
  $,
) <eq-boolean-addition-commutativity>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    a triangle (b triangle c) = (a triangle b) triangle c,
  $,
) <eq-boolean-addition-associativity>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    a triangle o = a,
  $,
) <eq-boolean-addition-zero>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    a triangle a = o,
  $,
) <eq-boolean-addition-self>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    a and b = b and a,
  $,
) <eq-boolean-multiplication-commutativity>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    a and (b and c) = (a and b) and c,
  $,
) <eq-boolean-multiplication-associativity>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    a and o = o,
  $,
) <eq-boolean-multiplication-zero>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    a and a = a,
  $,
) <eq-boolean-multiplication-idempotence>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    a and (b triangle c) = (a and b) triangle (a and c).
  $,
) <eq-boolean-distributivity>

#ix("Сумма", sub: "элементов булева кольца")#ix(
  "Разность",
  sub: "элементов булева кольца",
)#ix("сумма булева кольца", kind: "symbols", display: [$a or b$ — сумма
  элементов булева кольца])#ix(
  "разность булева кольца",
  kind: "symbols",
  display: [$a - b$ — разность элементов булева кольца],
)Сумму и разность элементов определяем формулами
$ a or b = a triangle [b triangle (a and b)], $
$ a - b = a triangle (a and b). $

#ix("Произведение", sub: "элементов булева кольца")#ix(
  "Разность",
  sub: ("элементов булева кольца", "симметрическая"),
)#ix(
  "симметрическая разность булева кольца",
  kind: "symbols",
  display: [$a triangle b$ — симметрическая разность элементов булева кольца],
)#ix("произведение булева кольца", kind: "symbols", display: [$a and b$ —
  произведение элементов булева кольца])#ix(
  "нуль булева кольца",
  kind: "symbols",
  display: [$o$ — нулевой элемент булева кольца],
)Элементы $a triangle b$ и $a and b$ называются _симметрической разностью_ и
_произведением_ элементов $a$ и $b$, а $o$~— нулевым элементом#footnote[Тот
  факт, что мы употребляем одни и те же символы для операций в булевой алгебре и
  для логических операций, не вызовет недоразумений.].

Примером булева кольца служит семейство всех подмножеств некоторого
фиксированного множества $1$, если операции $triangle$ и $and$ понимать как
теоретико-множественные операции симметрической разности и произведения, а за
элемент $o$ взять пустое множество. Мы сталкивались с такой интерпретацией
аксиом @eq-boolean-addition-commutativity–@eq-boolean-distributivity в
§~@sec-universe-complement#footnote[Здесь, как и в §~@sec-set-algebra-topology,
  наше изложение опирается не только на аксиомы теории множеств, но и на аксиомы
  булевой алгебры и частично на аксиомы топологии. Однако все теоремы можно
  вывести из аксиом теории множеств, приведенных в гл.~@chapter-axioms, трактуя
  аксиомы булевой алгебры как постулаты об операциях $triangle$, $and$ и
  элементе $o$, а аксиомы топологии~— как постулаты об операции замыкания.
  Аналогичное замечание относится и к §~@sec-lattices.].

Вместо семейства всех подмножеств множества $1$ можно рассматривать такое
непустое семейство $K$ его подмножеств, что симметрическая разность и
произведение двух множеств, принадлежащих $K$, тоже принадлежат $K$. Такое
семейство является булевым кольцом (относительно тех же операций, что и в
предыдущем примере). Каждое такое булево кольцо называется #ix(
  "Множеств",
  sub: "тело",
)_телом множеств_.

#ix("Булев многочлен")Введем понятие _булева многочлена_. Пусть
$x_1, x_2, dots$~— произвольные буквы. Символы

#enum(numbering: "(I)", [$o$,], [$x_1, x_2, dots$])

— многочлены; если $f$ и $g$~— многочлены, то

#enum(numbering: "(I)", start: 3, [$(f) triangle (g)$,], [$(f) and (g)$])

— тоже многочлены. Под многочленами мы понимаем просто последовательность
символов, которую можно получить по правилам (I)–(IV).

Пусть $K$~— булево кольцо, и пусть каждому символу $x_j$ поставлен в
соответствие некоторый элемент $a_j in K$. Определим (по индукции) значение
многочлена при данном соответствии. _Значением многочлена_ (I) пусть будет
нулевой элемент кольца $K$, а значениями многочленов (II)~— соответствующие им
элементы кольца $K$. Если значения многочленов $f$ и $g$~— элементы $a$ и $b$,
то значениями многочленов (III) и (IV) будут соответственно $a triangle b$ и
$a and b$.

#ix("Значение", sub: "булева многочлена")#ix(
  "значение многочлена",
  kind: "symbols",
  display: [$f_K lr((a_1, a_2, dots))$ — значение булева многочлена $f$],
)Значение многочлена $f$ на кольце $K$ обозначим $f_K lr((a_1, a_2, dots))$.
Очевидно, что $f_K lr((a_1, a_2, dots)) in K$.

#ix("преобразование многочлена", kind: "symbols", display: [$f tilde.op g$ —
  булев многочлен $f$ непосредственно преобразуется в $g$])Пусть многочлен $f$
имеет вид $dots (h') triangle (h'') dots$, а многочлен $g$~— вид
$dots (h'') triangle (h') dots$, $h'$ и $h''$~— многочлены, а точками обозначены
последовательности символов, одинаковые в многочленах $f$ и $g$. Тогда говорят,
что многочлен $g$ _непосредственно преобразуется_ в многочлен $f$ по аксиоме
@eq-boolean-addition-commutativity. Аналогично определяем непосредственное
преобразование по остальным аксиомам
@eq-boolean-addition-associativity–@eq-boolean-distributivity. Говорят, что
многочлен $g$ _преобразуется_ в $f$, если существует такая конечная
последовательность многочленов $f = f_1, f_2, dots, f_k = g$, что для каждого
$i$ $(1 <= i < k)$ многочлен $f_(i+1)$ непосредственно преобразуется в $f_i$ по
одной из аксиом. Это записывают $f tilde.op g$. Очевидно, что
$
  f tilde.op f, quad f tilde.op g arrow.r g tilde.op f, quad
  f tilde.op g tilde.op h arrow.r f tilde.op h.
$

Если $f tilde.op g$, то $f_K lr((a_1, a_2, dots)) = g_K lr((a_1, a_2, dots))$
для произвольного булева кольца $K$ и произвольных его элементов $a_j in K$.

Многочлены, получающиеся из $f_1 triangle dots triangle f_k$ (или
$f_1 and dots and f_k$) при помощи всевозможных расстановок скобок, взаимно
преобразуемы по аксиоме @eq-boolean-addition-associativity (или аксиоме
@eq-boolean-multiplication-associativity). Поэтому в этих многочленах мы всегда
будем опускать скобки. Не будем также обращать внимания на очередность
многочленов, связанных символами $triangle$ или $and$.

#theorem[
  Каждый многочлен можно преобразовать либо в $o$, либо в другой многочлен вида
  $s_1 triangle dots triangle s_h$, где каждый из многочленов $s$ имеет вид
  $x_(i_1) and x_(i_2) and dots and x_(i_t)$
  $(i_1 < i_2 < dots < i_t, t >= 1)$ и никакие два слагаемых $s_j$, $s_k$
  $(1 <= j < k <= h)$ не
  совпадают#footnote[Теорема~@th-boolean-polynomial-normal-form, как и
    приведенная ниже теорема~@th-boolean-polynomial-separation, является схемой:
    для каждого многочлена $f$ получаем отдельную теорему.].
] <th-boolean-polynomial-normal-form>

#proof[
  Теорема очевидна для многочленов (I) и (II). Допустим, что она верна для
  многочленов $f$ и $g$. Если $f tilde.op o$ (или $g tilde.op o$), то
  $(f) triangle (g) tilde.op g$ и $(f) and (g) tilde.op o$ (или
  $(f) triangle (g) tilde.op f$ и $(f) and (g) tilde.op o$) в силу
  @eq-boolean-addition-commutativity, @eq-boolean-addition-zero и
  @eq-boolean-multiplication-zero. Далее предположим, что
  $
    f tilde.op s_1 triangle s_2 triangle dots triangle s_h
    quad "и" quad g tilde.op t_1 triangle t_2 triangle dots triangle t_k.
  $

  Тогда
  $
    (f) triangle (g) tilde.op s_1 triangle s_2 triangle dots triangle s_h
    triangle t_1 triangle t_2 triangle dots triangle t_k.
  $

  Пользуясь аксиомами @eq-boolean-addition-zero и @eq-boolean-addition-self,
  опускаем повторяющиеся слагаемые и получаем для многочлена (III) нужный вид.

  В случае многочлена (IV) с помощью аксиом @eq-boolean-distributivity и
  @eq-boolean-multiplication-commutativity получаем
  $
    (f) and (g) & tilde.op (s_1 triangle dots triangle s_h) and t_1
                  triangle dots triangle [(s_1 triangle dots triangle s_h) and t_k]
                  tilde.op \
                & tilde.op (s_1 and t_1) triangle dots triangle (s_p and t_q)
                  triangle dots triangle (s_h and t_k).
  $

  По @eq-boolean-multiplication-commutativity и
  @eq-boolean-multiplication-idempotence каждый из многочленов $s_p and t_q$
  преобразуем в произведение отдельных переменных. Применяя редукцию, подобную
  описанной выше, представляем в нужном виде многочлен (IV), и теорема доказана.
]

#theorem[
  Пусть $K$~— тело всех подмножеств некоторого непустого множества $1$. Если
  $f$~— такой многочлен, что $not (f tilde.op o)$, то в $K$ существуют такие
  множества $A_1, A_2, dots$, что $f_K lr((A_1, A_2, dots)) != 0$.
] <th-boolean-polynomial-separation>

#proof[
  По теореме @th-boolean-polynomial-normal-form можно ограничиться случаем,
  когда $f$ имеет вид $s_1 triangle dots triangle s_h$, а каждый из многочленов
  $s_j$ является произведением букв $x_i$.

  Выберем среди слагаемых $s_j$ слагаемое $s$ наименьшей степени. Положим
  $A_i = 1$, если буква $x_i$ входит в $s$, и $A_i = 0$ в противном случае.
  Тогда значение $s$ равно $1$. Каждое другое слагаемое содержит букву, не
  входящую в $s$: иначе оно либо совпадало бы с $s$, либо имело бы меньшую
  степень. Поэтому значение каждого другого слагаемого равно $0$. Таким образом,
  $f_K lr((A_1, A_2, dots)) = 1 != 0$.#ed-note[
    При вынесении общего множителя в авторском доказательстве многочлен $g$
    может содержать константу $1$, которой нет среди образующих (I)–(IV).
    Например, из $x_1 triangle (x_1 and x_2)$ получается
    $x_1 and (1 triangle x_2)$. Поэтому индукция для $g$ требует дополнительного
    обоснования; приведенный аргумент его обходит.
  ]
]
#theorem[
  Каждое равенство вида $f = g$, истинное для произвольных подмножеств (или даже
  только для произвольных подмножеств некоторого фиксированного непустого
  множества), можно вывести из аксиом
  @eq-boolean-addition-commutativity–@eq-boolean-distributivity.
] <th-boolean-identities-completeness>

#proof[
  Если многочлен $f triangle g$ принимает значение $0$ для всех
  $A_1, A_2, dots$, содержащихся в непустом множестве $1$, то
  $f triangle g tilde.op o$ и, значит, $f tilde.op g$. Поэтому многочлен $g$
  можно получить из $f$ при помощи преобразований по аксиомам
  @eq-boolean-addition-commutativity–@eq-boolean-distributivity и общего
  логического правила, гласящего, что равные элементы можно заменять один
  другим.
]

Из этой теоремы мы заключаем, что тождества, выводимые из аксиом
@eq-boolean-addition-commutativity–@eq-boolean-distributivity, совпадают с
тождествами, истинными для произвольных множеств. Кроме того, эта теорема дает
способ, позволяющий механически проверить, выводимо ли из аксиом
@eq-boolean-addition-commutativity–@eq-boolean-distributivity равенство $f = g$.
Для этого достаточно преобразовать (методом, данным в доказательстве теоремы
@th-boolean-polynomial-normal-form) многочлен $f triangle g$ и проверить, равен
ли он $o$.

#ix("Отношение", sub: ("порядка", "в булевом кольце"))#ix(
  "порядок",
  kind: "symbols",
  display: [$<=$ — отношение порядка в булевом кольце],
)Введем _отношение порядка_ в булевом кольце:
$ (a <= b) equiv (a and b = a). $

#theorem[
  $(a <= b) equiv (a or b = b)$.
] <th-boolean-order-join>

#proof[
  Если $a and b = a$, то
  $a or b = a triangle b triangle (a and b) = a triangle b triangle a = b$.
  Обратно, если $a or b = b$, то $a triangle b triangle (a and b) = b$ и поэтому
  $a triangle b triangle b triangle (a and b)
  = b triangle b = o$, а, значит, $a triangle o triangle (a and b) = o$, откуда
  $a triangle a triangle (a and b) = a triangle o = a$ и
  $o triangle (a and b) = a$, т.~е. $a and b = a$.
]

#ix("Элемент", sub: ("единичный", "булева кольца"))#ix(
  "единица булева кольца",
  kind: "symbols",
  display: [$i$ — единица булева кольца],
)Элемент $i$ булева кольца $K$ называется _единицей_ кольца, если для всех его
элементов

#math.equation(
  block: true,
  numbering: "(1)",
  $
    a and i = a.
  $,
) <eq-boolean-unit>

Легко доказать, что _единица, если она существует, единственна_.

#ix("Дополнение", sub: "элемента булевой алгебры")В кольцах с единицей определим
_дополнение_ $-a$ элемента $a$:
$ -a = i triangle a. $

Аксиомы @eq-boolean-addition-commutativity–@eq-boolean-distributivity очень
удобны во многих вычислениях, но ими редко пользуются. В последующих теоремах мы
познакомимся с другой системой аксиом, которую обычно принимают за основу.
Ограничимся только булевыми кольцами с единицей.

#theorem[
  Если $K$~— булево кольцо с единицей, то для всех $a, b, c in K$ верны
  следующие равенства:

  #table(
    columns: 2,
    stroke: none,
    [I. $a or b = b or a$,], [I′. $a and b = b and a$,],
    [II. $a or (b or c) = (a or b) or c$,],
    [II′. $a and (b and c) = (a and b) and c$,],

    [III. $a or o = a$,], [III′. $a and i = a$,],
    [IV. $a or -a = i$,], [IV′. $a and -a = o$,],
    [V. $a and (b or c) = (a and b) or (a and c)$,],
    [V′. $a or (b and c) = (a or b) and (a or c)$.],
  )
] <th-boolean-lattice-axioms>

#proof[
  Равенства I, I′, II, II′, III, V, V′ истинны для произвольных множеств, а
  значит, следуют из аксиом
  @eq-boolean-addition-commutativity–@eq-boolean-distributivity. Равенство III′
  совпадает с @eq-boolean-unit. Докажем IV и IV′:
  $
    a and -a &= a and (i triangle a) &&"(по определению" -a ")" \
    &= a triangle (a and a) &&"(по" #[@eq-boolean-distributivity] "и"
    #[@eq-boolean-unit] ")" \
    &= a triangle a &&"(по" #[@eq-boolean-multiplication-idempotence] ")" \
    &= o &&"(по" #[@eq-boolean-addition-self] ")."
  $
  $
    a or -a &= a triangle (i triangle a)
    triangle [a and (i triangle a)] &&"(по определению суммы)" \
    &= a triangle (i triangle a) triangle o &&"(по IV′)" \
    &= (a triangle a) triangle i &&"(по"
    #[@eq-boolean-addition-commutativity] ","
    #[@eq-boolean-addition-associativity] ","
    #[@eq-boolean-addition-zero] ")" \
    &= o triangle i &&"(по" #[@eq-boolean-addition-self] ")" \
    &= i &&"(по" #[@eq-boolean-addition-zero] ")."
  $
]

Теорема @th-boolean-lattice-converse в некотором смысле обратна к теореме
@th-boolean-lattice-axioms.

#theorem[
  Если $K$~— множество, $o, i in K$, и в нем определены операции $and$, $or$,
  $-$, удовлетворяющие равенствам I–V′, то относительно операций $and$,
  $triangle$ $(a triangle b = (a and -b) or (b and -a))$ и элемента $o$ оно
  является булевым кольцом.
] <th-boolean-lattice-converse>

Доказательство нетрудно, носит вычислительный характер и предоставляется
читателю.

Равенства I–V′ очень часто принимают в качестве системы аксиом булевой алгебры.
В этой системе заслуживает внимания тот факт, что аксиомы I′–V′ можно получить
из I–V, меняя в них везде символ $and$ на $or$ и обратно.

В заключение приведем один интересный пример булева кольца.

Пусть $1$~— произвольное топологическое пространство с операцией замыкания
(§~@sec-set-algebra-topology, стр.~#folio[@eq-closure-union]). #ix(
  "Множество",
  sub: "регулярно замкнутое",
)Множество $A subset 1$ #metadata((kind: "passage")) <pg-regular-closed>
называется _регулярно замкнутым_, если
$ A = overline(Int(A)). $

Обозначим через $K$ семейство всех регулярно замкнутых множеств пространства
$1$. Очевидно, что $0$ и $1$ принадлежат $K$, поскольку
$
  overline(Int(0)) = overline(0) = 0
  quad "и" quad overline(Int(1)) = overline(1) = 1.
$

Если $A in K$, то $overline(A) = A$, так как
$ overline(A) = overline(overline(Int(A))) = overline(Int(A)) = A. $

Значит, каждое множество, принадлежащее $K$, замкнуто
(§~@sec-set-algebra-topology, стр.~@pg-closed-set). По теореме
@eq-closed-union-interior §~@sec-set-algebra-topology, если $A in K$ и $B in K$,
то
$
  A union B = overline(Int(A)) union overline(Int(B))
  = overline(Int(A union B)),
$
откуда $A union B in K$.

Положим для $A in K$ и $B in K$
$
  A ⊙ B = overline(Int(A inter B)), quad
  A' = overline(Int(-A)), quad
  A ○ B = (A ⊙ B') union (B ⊙ A').
$

Из формулы @eq-closure-interior-idempotence §~@sec-set-algebra-topology следует,
что если $A in K$ и $B in K$, то $A ⊙ B in K$, $A' in K$ и $A ○ B in K$.

#theorem[
  $K$ является булевым кольцом с единицей относительно операций $○$ и $⊙$.
] <th-regular-closed-boolean-algebra>

#proof[
  Достаточно показать, что операции $union$, $⊙$ и $'$ удовлетворяют аксиомам
  I–V′.

  Аксиомы I–III выполняются очевидно. Аксиома I′ следует из равенств
  $
    A ⊙ B = overline(Int(A inter B))
    = overline(Int(B inter A)) = B ⊙ A.
  $

  Так же легко проверить выполнение аксиомы III′:
  $ A ⊙ 1 = overline(Int(A inter 1)) = overline(Int(A)) = A. $

  Для проверки выполнения аксиомы II′ используем формулы
  @eq-interior-intersection и @eq-closure-intersection-inclusion
  §~@sec-set-algebra-topology:
  $ Int [(A ⊙ B) inter C] = Int(A ⊙ B) inter Int(C), $
  $
    A ⊙ B = overline(Int(A inter B))
    = overline(Int(A) inter Int(B))
    subset overline(Int(A)) inter overline(Int(B)) = A inter B,
  $
  откуда в силу @eq-interior-inclusion §~@sec-set-algebra-topology
  #math.equation(
    block: true,
    numbering: n => "(*)",
    $
      Int [(A ⊙ B) inter C] subset [(A ⊙ B) inter C]
      subset A inter B inter C subset (B inter C)
    $,
  ) <eq-regular-closed-product-inclusion>
  и, значит,
  $ Int {Int [(A ⊙ B) inter C]} subset Int(B inter C), $
  или (см. @eq-interior-idempotence §~@sec-set-algebra-topology)
  $
    Int [(A ⊙ B) inter C] subset Int(B inter C)
    subset overline(Int(B inter C)) = B ⊙ C.
  $

  Так как (по @eq-regular-closed-product-inclusion)
  $Int [(A ⊙ B) inter C] subset A$, то
  $ Int [(A ⊙ B) inter C] subset [A inter (B ⊙ C)], $
  откуда
  $
    Int {Int [(A ⊙ B) inter C]} subset Int [A inter (B ⊙ C)],
  $
  т.~е. $Int [(A ⊙ B) inter C] subset Int [A inter (B ⊙ C)]$. Замыкая обе части
  этого включения, получаем
  $
    overline(Int [(A ⊙ B) inter C])
    subset overline(Int [A inter (B ⊙ C)]),
  $
  или $[(A ⊙ B) ⊙ C] subset [A ⊙ (B ⊙ C)]$.

  Совершенно аналогично доказывается обратное включение. Таким образом,
  $(A ⊙ B) ⊙ C = A ⊙ (B ⊙ C)$.

  Рассмотрим теперь аксиому V. Имеем
  $
    A ⊙ (B union C) = overline(Int [A inter (B union C)])
    = overline(Int [(A inter B) union (A inter C)]).
  $

  Множества $A$, $B$ и $C$~— замкнуты, значит (см. @eq-closed-intersection
  §~@sec-set-algebra-topology) $overline(A inter B) = A inter B$,
  $overline(A inter C) = A inter C$. Согласно @eq-closed-union-interior
  §~@sec-set-algebra-topology,
  $
    overline(Int [(A inter B) union (A inter C)])
    = overline(Int(A inter B)) union overline(Int(A inter C))
    = (A ⊙ B) union (A ⊙ C).
  $

  Следовательно,
  $ A ⊙ (B union C) = (A ⊙ B) union (A ⊙ C). $

  Проверим аксиому V′. Очевидно, что
  $
    A union (B ⊙ C) = overline(Int(A)) union overline(Int(B inter C)).
  $

  Согласно @eq-closed-union-interior §~@sec-set-algebra-topology, правая часть
  этого равенства равна $overline(Int [A union (B inter C)])
  = overline(Int [(A union B) inter (A union C)])$, т.~е.
  $(A union B) ⊙ (A union C)$.

  Аксиома IV′ легко следует из утверждения @eq-interior-separation
  §~@sec-set-algebra-topology и замечания, что каждое регулярно замкнутое
  множество имеет вид $X^(-c-)$.

  И, наконец, аксиома IV. В силу @eq-closed-union-interior
  §~@sec-set-algebra-topology
  $
    A union A' = overline(Int(A)) union overline(Int(-A))
    = overline(Int(A union -A)),
  $
  поскольку $overline(A) = A$. Отсюда $A union A' = overline(Int(1)) = 1$.

  Теорема @th-regular-closed-boolean-algebra доказана.
]

♯ Возьмем в качестве $1$ плоскость. Очевидно, что каждый круг вместе с
ограничивающей его окружностью регулярно замкнут. А так как каждое непустое
множество вида $Int(A)$ всегда содержит некоторый круг, то отсюда мы можем
заключить, что булево кольцо $K$ плоских регулярно замкнутых множеств обладает
следующим свойством:

_Если_ $A in K$ _и_ $A != 0$, _то существует такое_ $B$, _что_ $B in K$,
$0 != B subset A$ _и_ $B != A$. ♯

=== Упражнения

+ #ix("Принцип", sub: "двойственности")Из каждого истинного в булевой алгебре
  равенства, записанного с помощью символов $o$, $i$ и операций $and$, $or$,
  $-$, можно, заменив $i$ на $o$, $o$ на $i$, $and$ на $or$ и $or$ на $and$,
  получить истинное равенство (_принцип двойственности_).
+ #ix("Хантингтон", kind: "names") (Хантингтон) Доказать, что аксиомы II и II′
  выводятся из аксиом I, I′, III–V, III′–V′.
