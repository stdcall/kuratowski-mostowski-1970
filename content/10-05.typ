#import "statements.typ": folio
#import "statements.typ": example
#import "statements.typ": corollary, ed-note, proof, statement-enum, theorem
#import "indexing.typ": ix
#import "02-defs.typ": all, some
#import "diagrams/10-06-projective-ladder.typ": projective-ladder
#let law(body) = figure(
  kind: "projective-law",
  supplement: none,
  numbering: "(I)",
  caption: none,
  statement-enum("projective-law", "(I)", body),
)
#let Id = math.op("Id")
#let E = $cal(E)$

== Проективные множества <sec-projective-sets>

Эти множества ввел #ix("Лузин Н. Н.", kind: "names")Лузин @bib:Luzin1953. Он
рассматривал их как обобщения аналитических множеств. Мы познакомимся с
основными определениями теории проективных множеств, причем сформулируем их при
достаточно общих предположениях. Из-за этой общности связь между аналитическими
и проективными множествами не будет столь заметна, но зато станет ясно значение
проективных множеств для математической теории определимости#footnote[
  Связь теории проективных множеств с логикой и понятием определимости
  установили #ix("Куратовский К.", kind: "names")Куратовский и #ix(
    "Тарский",
    kind: "names",
  )Тарский @bib:Kuratowski1931b.
]. #ix("Множество", sub: "проективное") #ix("Лузин Н. Н.", kind: "names") Пусть
$S$ — непустое множество. Для $X subset S^q$ и $Y subset S^r$ положим
$
  X ⊕ Y={chevron.l x_1,dots,x_q,y_1,dots,y_r chevron.r:
    (chevron.l x_1,dots,x_q chevron.r in X) or
    (chevron.l y_1,dots,y_r chevron.r in Y)},
$
$
  X ⊙ Y={chevron.l x_1,dots,x_q,y_1,dots,y_r chevron.r:
    (chevron.l x_1,dots,x_q chevron.r in X) and
    (chevron.l y_1,dots,y_r chevron.r in Y)}.
$
Назовем эти множества #ix("Сумма", sub: "свободная")_свободной суммой_ и #ix(
  "Произведение",
  sub: "свободное",
)_свободным произведением_ (через $chevron.l u_1,dots,u_q chevron.r$ обозначены
элементы из $S^q$; для $q=1$ мы отождествляем $u_1$ и
$chevron.l u_1 chevron.r$). #ix(
  "свободная сумма множеств X и Y",
  kind: "symbols",
  display: [$X ⊕ Y$ — свободная сумма множеств $X$ и $Y$],
)
#ix(
  "свободное произведение множеств X и Y",
  kind: "symbols",
  display: [$X ⊙ Y$ — свободное произведение множеств $X$ и $Y$],
)
Если $pi$ — перестановка множества ${1,dots,q}$ и $X subset S^q$, обозначим
через $X_pi$ множество
$
  {chevron.l x_1,dots,x_q chevron.r:
    chevron.l x_(pi(1)),dots,x_(pi(q)) chevron.r in X}
$
и будем говорить, что $X_pi$ получено из $X$ #ix("Перестановка координат")#ix(
  "Xπ",
  kind: "symbols",
  display: [$X_pi$ — множество, полученное из $X$ перестановкой координат],
)_перестановкой координат_. Для $1<=i<j<=q$ и $X subset S^q$ положим
$
  Id_(i j) X={chevron.l x_1,dots,x_(q-1) chevron.r:
    chevron.l x_1,dots,x_(j-1),x_i,x_j,dots,x_(q-1) chevron.r in X}
$
и будем говорить, что множество $Id_(i j) X$ получено из $X$ _идентификацией
$i$-й и $j$-й координат_.
#ix("Идентификация координат")
#ix("идентификация координат", kind: "symbols", display: [$Id_(i j) X$ —
  множество, полученное из $X$ идентификацией $i$-й и $j$-й координат])
И, наконец, для $1<=r<q$ обозначим через $P_r^q lr((X))$ множество
$
  {chevron.l x_1,dots,x_r chevron.r:
    some_(y_1,dots,y_(q-r))
    (chevron.l x_1,dots,x_r,y_1,dots,y_(q-r) chevron.r in X)},
$
т. е. $P_r^q lr((X))$ будет #ix("Проекция")#ix(
  "P_r^q(X)",
  kind: "symbols",
  display: [$P_r^q lr((X))$ — проекция множества $X$ на множество $S^r$],
)_проекцией_ множества $X$ на $S^r$. Отметим ряд простых законов для введенных
операций.

#law[
  $[P_r^q lr((X))]_pi=P_r^q lr((X_(pi')))$, где $pi'$ — перестановка множества
  ${1,dots,q}$, совпадающая с $pi$ на множестве ${1,2,dots,r}$ и с тождественной
  перестановкой на множестве ${r+1,dots,q}$.
] <law-projection-permutation>

#law[
  $P_(r-1)^(q-1) lr((Id_(i j)(X)))=Id_(i j) lr((P_r^q lr((X))))$ для
  $1<=i<j<=r<q$.
] <law-projection-identification>

#law[
  Если $X subset S$ и $Y subset S$, то
  $
    Id_(1 2)(X ⊕ Y)=X union Y quad "и" quad
    Id_(1 2)(X ⊙ Y)=X inter Y.
  $
  Вообще, если $X subset S^q$ и $Y subset S^q$, то
  $ Id_(1,q+1) Id_(2,q+2) dots Id_(q,2q)(X ⊕ Y)=X union Y, $
  $ Id_(1,q+1) Id_(2,q+2) dots Id_(q,2q)(X ⊙ Y)=X inter Y. $
] <law-diagonal-free-operations>

#law[
  Если $X subset S^q$, то
  $ (S^q-X)_pi=S^q-X_pi. $
] <law-complement-permutation>

#law[
  Если $X subset S^q$ и $1<=i<j<=q$, то
  $ Id_(i j)(S^q-X)=S^(q-1)-Id_(i j)(X). $
] <law-complement-identification>

#law[
  Если $X subset S^q$ и $Y subset S^r$, то
  $ (S^q-X) ⊕ (S^r-Y)=S^(q+r)-(X ⊙ Y), $
  $ (S^q-X) ⊙ (S^r-Y)=S^(q+r)-(X ⊕ Y). $
] <law-free-de-morgan>

#law[
  Если $Y$ — последовательность подмножеств из $S^r$ и $X subset S^q$, то
  $
    X ⊕ union.big_n Y_n=union.big_n (X ⊕ Y_n), quad
    (union.big_n Y_n) ⊕ X=union.big_n (Y_n ⊕ X),
  $
  $
    X ⊕ inter.big_n Y_n=inter.big_n (X ⊕ Y_n), quad
    (inter.big_n Y_n) ⊕ X=inter.big_n (Y_n ⊕ X).
  $
] <law-free-sum-distribution>

#law[
  При тех же условиях, что в @law-free-sum-distribution,
  $
    X ⊙ union.big_n Y_n=union.big_n (X ⊙ Y_n), quad
    (union.big_n Y_n) ⊙ X=union.big_n (Y_n ⊙ X),
  $
  $
    X ⊙ inter.big_n Y_n=inter.big_n (X ⊙ Y_n), quad
    (inter.big_n Y_n) ⊙ X=inter.big_n (Y_n ⊙ X).
  $
] <law-free-product-distribution>

Доказательства простые, и мы их опускаем.

Перейдем теперь к определению проективных классов. Пусть
$bold(K)_0 subset union.big_(q>0) 2^(S^q)$. Обозначим через $bold(K)_(0q)$
пересечение $bold(K)_0 inter 2^(S^q)$. Будем предполагать, что семейство
$bold(K)_0$ удовлетворяет (для произвольных $q,r>0$) следующим условиям:

+ #metadata(none) <pg-projective-base-conditions>
  $0 in bold(K)_(01)$ и $S in bold(K)_(01)$.
+ $bold(K)_(0q)$ представляет собой тело подмножеств из $S^q$.
+ Если $X in bold(K)_(0q)$ и $Y in bold(K)_(0r)$, то $X ⊕ Y in bold(K)_(0,q+r)$
  и $X ⊙ Y in bold(K)_(0,q+r)$.
+ Если $X in bold(K)_(0q)$ и $pi$ — перестановка чисел $1,2,dots,q$, то
  $X_pi in bold(K)_(0q)$.
+ Если $1<=i<j<=q$ и $X in bold(K)_(0q)$, то $Id_(i j) X in bold(K)_(0,q-1)$.

Семейство $bold(K)_0$, удовлетворяющее условиям (1)–(5), называется #ix(
  "База",
)_базой_.
#ix("База проективных классов")
Для произвольного семейства $bold(L) subset union.big_(q>0) 2^(S^q)$ обозначим
через #ix("P(L)", kind: "symbols", display: [$P(bold(L))$ — семейство проекций
  множеств из $bold(L)$])$P(bold(L))$ семейство проекций множеств из $bold(L)$,
т. е.
$
  P(bold(L))={Y: some_(q,r) some_X [(1<=r<q) and
      (X in bold(L) inter 2^(S^q)) and (Y=P_r^q lr((X)))]}.
$
Кроме того, пусть
$ C(bold(L))={Y: some_q some_X [(X in bold(L) inter 2^(S^q)) and (Y=S^q-X)]}, $
т. е. #ix("C(L)", kind: "symbols", display: [$C(bold(L))$ — семейство дополнений
  множеств из $bold(L)$])$C(bold(L))$ — семейство дополнений множеств из
$bold(L)$. Применяя к базе $bold(K)_0$ поочередно операции $P$ и $C$, получаем
_проективные классы относительно базы $bold(K)_0$_:
$ bold(K)_1=P(bold(K)_0), quad bold(K)_2=C(bold(K)_1), dots, $
$
  bold(K)_(2n+1)=P(bold(K)_(2n)), quad
  bold(K)_(2n+2)=C(bold(K)_(2n+1)), dots.
$
Семейство $bold(K)_n$ называется #ix(
  "Проективный класс",
  sub: "относительно базы",
)_$n$-м проективным классом относительно
$bold(K)_0$_, а сумма $union.big_n bold(K)_n=bold(K)_infinity$ — _семейством
проективных множеств относительно $bold(K)_0$_. Обозначим
$ bold(K)_(n,q)=bold(K)_n inter 2^(S^q). $

#theorem[Для всех $n in N$ и каждой базы $bold(K)_0$ семейство $bold(K)_n$
  удовлетворяет условиям (1) и (3)–(5).
] <thm-projective-class-operations>
#proof[
  Утверждение _семейство $bold(K)_n$ удовлетворяет условию (i)_ будем записывать
  коротко в виде $(i_n)$. Очевидно, что $(1_0) and (3_0) and (4_0) and (5_0)$.
  Предположим, что $n>=0$ и $(1_n) and (3_n) and (4_n) and (5_n)$. Покажем, что
  тогда $(1_(n+1)) and (3_(n+1)) and (4_(n+1)) and (5_(n+1))$.

  *Случай 1.* $n$ — четное число. Так как $0 subset S^2$ и $0 in bold(K)_n$ в
  силу $(1_n)$, то $0 in P(bold(K)_n)=bold(K)_(n+1)$, ибо $0=P_1^2 lr((0))$.
  Аналогично $S=P_1^2 lr((S^2))$ влечет $S in bold(K)_(n+1)$; здесь
  $S^2=S ⊙ S in bold(K)_n$ по $(3_n)$. Таким образом, $(1_(n+1))$. Утверждения
  $(4_(n+1))$ и $(5_(n+1))$ следуют из законов @law-projection-permutation и
  @law-projection-identification. Чтобы доказать $(3_(n+1))$, предположим, что
  $X=P_(q_1)^q lr((X^*))$ и $Y=P_(r_1)^r lr((Y^*))$, где $1<=q_1<q$, $1<=r_1<r$
  и $X^* in bold(K)_(n,q)$, $Y^* in bold(K)_(n,r)$. Тогда
  $ chevron.l x_1,dots,x_(q_1),y_1,dots,y_(r_1) chevron.r in X ⊕ Y $
  $
    equiv some_(u_1,dots,u_(q-q_1),v_1,dots,v_(r-r_1)) [
      (chevron.l x_1,dots,x_(q_1),u_1,dots,u_(q-q_1) chevron.r in X^*) or \
      (chevron.l y_1,dots,y_(r_1),v_1,dots,v_(r-r_1) chevron.r in Y^*)].
  $
  Так как утверждения $(1_n)$, $(3_n)$ и $(4_n)$ справедливы, то существуют
  множества $X'$ и $Y'$, принадлежащие $bold(K)_(n,q+r)$ и такие, что
  $
    chevron.l x_1,dots,x_(q_1),y_1,dots,y_(r_1),
    u_1,dots,u_(q-q_1),v_1,dots,v_(r-r_1) chevron.r in X'
  $
  $ equiv chevron.l x_1,dots,x_(q_1),u_1,dots,u_(q-q_1) chevron.r in X^*, $
  $
    chevron.l x_1,dots,x_(q_1),y_1,dots,y_(r_1),
    u_1,dots,u_(q-q_1),v_1,dots,v_(r-r_1) chevron.r in Y'
  $
  $ equiv chevron.l y_1,dots,y_(r_1),v_1,dots,v_(r-r_1) chevron.r in Y^*. $
  Сумма $X' union Y'=Z$ принадлежит $bold(K)_(n,q+r)$. Действительно, свободная
  сумма этих множеств принадлежит $bold(K)_(n,2(q+r))$, а обычную сумму получаем
  из свободной многократным применением операции $Id$ (закон
  @law-diagonal-free-operations), которая, согласно $(5_n)$, не выводит из
  $bold(K)_n$. Следовательно,
  $ chevron.l x_1,dots,x_(q_1),y_1,dots,y_(r_1) chevron.r in X ⊕ Y $
  $
    equiv some_(u_1,dots,u_(q-q_1),v_1,dots,v_(r-r_1)) [
      chevron.l x_1,dots,x_(q_1),y_1,dots,y_(r_1),
      u_1,dots,u_(q-q_1),v_1,dots,v_(r-r_1) chevron.r in Z],
  $
  т. е. $X ⊕ Y=P_(q_1+r_1)^(q+r) lr((Z)) in bold(K)_(n+1,q_1+r_1)$. Аналогично
  доказывается, что $X ⊙ Y in bold(K)_(n+1,q_1+r_1)$.

  *Случай 2.* $n$ — нечетное число. Утверждение $(1_(n+1))$ непосредственно
  следует из $(1_n)$, а $(3_(n+1))$ — из $(3_n)$ (в силу @law-free-de-morgan). В
  силу @law-complement-permutation и @law-complement-identification утверждения
  $(4_n)$ и $(5_n)$ влекут $(4_(n+1))$ и $(5_(n+1))$.
]
#theorem[Если $q>0$, то каждое из семейств $bold(K)_(n,q)$ является решеткой
  множеств, а семейства $bold(K)_infinity inter 2^(S^q)$ и
  $bold(K)_(n,q) inter bold(K)_(n+1,q)$ при нечетном $n$ и при $n=0$ — телами
  множеств.] <thm-projective-lattices>
#proof[
  Свободная сумма и свободное произведение двух множеств из
  $bold(K)_n inter 2^(S^q)$ принадлежат тому же классу. Применяя операцию $Id$,
  получаем обычную сумму и обычное произведение, а операция $Id$ не выводит из
  класса $bold(K)_n$. Следовательно, $bold(K)_n inter 2^(S^q)=bold(K)_(n,q)$ —
  решетка множеств. Семейство $bold(K)_infinity inter 2^(S^q)$ будет телом
  множеств, поскольку если $X in bold(K)_n inter 2^(S^q)$, то
  $S^q-X in bold(K)_(n+1) inter 2^(S^q)$ для нечетных $n$,
  $S^q-X in bold(K)_(n-1) inter 2^(S^q)$ для четных $n>0$ и
  $S^q-X in bold(K)_0 inter 2^(S^q)$ для $n=0$. Наконец, при нечетном $n$
  семейство $bold(K)_(n,q) inter bold(K)_(n+1,q)$ будет телом множеств,
  поскольку по доказанному оно является решеткой, а по определению взаимно
  дополнительных классов удовлетворяет условию
  $
    X in bold(K)_(n,q) inter bold(K)_(n+1,q)
    ==> S^q-X in bold(K)_(n,q) inter bold(K)_(n+1,q).
  $
  При $n=0$ пересечение равно исходному телу $bold(K)_(0,q)$ по
  теореме~@thm-projective-inclusions.
]
#theorem(breakable: false)[Между классами $bold(K)_n$ имеют место следующие
  отношения включения (знак $arrow.r$ стоит здесь вместо знака $subset$):
  #projective-ladder(extend-arrows: false)
] <thm-projective-inclusions>
#proof[
  Пусть $X in bold(K)_0 inter 2^(S^q)$. Тогда
  $X ⊙ S in bold(K)_0 inter 2^(S^(q+1))$ и
  $X=P_q^(q+1) lr((X ⊙ S)) in bold(K)_1$. Следовательно,
  $bold(K)_0 subset bold(K)_1$ и, беря дополнения, получаем
  $bold(K)_0=C(bold(K)_0) subset C(bold(K)_1)=bold(K)_2$. Рассуждая по индукции,
  предположим, что $bold(K)_(2n) subset bold(K)_(2n+2)$ и
  $bold(K)_(2n-1) subset bold(K)_(2n+1)$. Тогда
  $ bold(K)_(2n+1)=P(bold(K)_(2n)) subset P(bold(K)_(2n+2))=bold(K)_(2n+3), $
  откуда
  $ bold(K)_(2n+2)=C(bold(K)_(2n+1)) subset C(bold(K)_(2n+3))=bold(K)_(2n+4). $
  Таким образом, доказаны включения в верхнем и нижнем ряду нашей схемы.
  Включение $bold(K)_(2n) subset bold(K)_(2n+1)$ следует из того, что
  $bold(K)_(2n+1)=P(bold(K)_(2n)) supset bold(K)_(2n)$: каждое множество
  представляется проекцией своего свободного произведения с $S$. Применяя
  операцию взятия дополнения, получаем
  $C(bold(K)_(2n)) subset C(bold(K)_(2n+1))$, или
  $bold(K)_(2n-1) subset bold(K)_(2n+2)$ при $n>=1$.
]

Объясним теперь значение проективных классов для теории определимости множеств.
Пусть $Phi$ — высказывательная функция от $q>=1$ свободных переменных,
принимающих значения из множества $S$. Множество
$ Z_Phi={chevron.l x_1,dots,x_q chevron.r in S^q: Phi(x_1, dots, x_q)} $
называют #ix("График высказывательной функции")_графиком_ этой функции и
говорят, что _функция $Phi$ определяет множество $Z_Phi$_. Главная задача теории
проективных множеств заключается в исследовании, к каким проективным классам
принадлежат множества, определяемые различными высказывательными функциями.
Высказывательная функция $Phi$ называется #ix(
  "Высказывательная функция",
  sub: "проективная относительно базы",
)#ix("Функция", sub: (
  "высказывательная",
  "проективная относительно базы",
))_проективной относительно базы
$bold(K)_0$_, если $Z_Phi in bold(K)_infinity$. Функция $Phi$ называется
_высказывательной функцией класса $n$ относительно $bold(K)_0$_, если
$Z_Phi in bold(K)_n$. #theorem(note: [Теорема~@thm-projective-logical-operations
  является схемой: для каждой высказывательной функции мы получаем отдельную
  теорему.])[
  Если $Phi,Phi_1,Phi_2$ — высказывательные функции класса $n$, то

  #enum(
    numbering: "a)",
    [
      $Phi_1 and Phi_2$ и $Phi_1 or Phi_2$ — высказывательные функции класса
      $n$;
    ],
    [
      $not Phi$ — высказывательная функция класса $n+1$, если $n$ — нечетное
      число, класса $n-1$, если $n!=0$ — четное число, и класса $0$, если $n=0$;
    ],
    [
      $some_x Phi$ — высказывательная функция класса $n+1$, если $n$ четное, и
      класса $n$, если $n$ нечетное;
    ],
    [
      $all_x Phi$ — высказывательная функция класса $n$, если $n!=0$ четное,
      класса $n+3$, если $n$ нечетное, и класса $2$, если $n=0$.
    ],
  )


] <thm-projective-logical-operations>
#proof[
  Утверждение (b) следует из того, что $Z_(not Phi)$ — дополнение к $Z_Phi$; (c)
  — из того, что график функции $some_x Phi$ представляет собой проекцию графика
  функции $Phi$, а (d) следует из (b) и (c) по законам де Моргана. Для того
  чтобы доказать (a), предположим сначала, что высказывательные функции $Phi_1$
  и $Phi_2$ не имеют общих свободных переменных. Тогда графиком функции
  $Phi_1 or Phi_2$ будет $Z_(Phi_1) ⊕ Z_(Phi_2)$, графиком функции
  $Phi_1 and Phi_2$ будет $Z_(Phi_1) ⊙ Z_(Phi_2)$ и они оба принадлежат
  $bold(K)_n$. Если $Phi_1$ и $Phi_2$ имеют общие свободные переменные, то
  графики высказывательных функций $Phi_1 or Phi_2$ и $Phi_1 and Phi_2$
  получаются из свободной суммы и свободного произведения множеств $Z_(Phi_1)$ и
  $Z_(Phi_2)$ с помощью идентификации и перестановки координат.
]
Значение теоремы~@thm-projective-logical-operations в том, что она позволяет по
записи высказывательной функции определить ее проективный класс.

Приведем теперь примеры баз. Наиболее важный пример дает семейство всех
борелевских множеств конечной размерности. Если $S$ — топологическое
пространство, то множества $S^q$ ($q>=1$) также можно рассматривать как
топологические пространства (с тихоновской топологией). Пусть $bold(B)(S^q)$ —
семейство борелевских множеств пространства $S^q$ и
$ bold(B)=bold(B)(S)=union.big_(q>=1) bold(B)(S^q). $
#theorem(note: [Условие теоремы~@thm-borel-projective-base выполняется, в
  частности, для пространства $N^N$, где каждое открытое множество можно
  представить в виде суммы всех окрестностей вида $N_e$, содержащихся в нем, т.
  е. в виде суммы счетного числа замкнутых множеств. Аналогично для пространства
  $(N^N)^k$.])[
  Если каждое открытое множество каждого пространства $S^q$, $q>=1$, —
  борелевское, то семейство $bold(B)$ является базой.#ed-note[Условие о всех
    конечных степенях является достаточным условием для приведенного
    доказательства: уже проверка (2) использует борелевость открытых множеств
    $S^q$. В метрических пространствах открытые множества являются счетными
    суммами замкнутых, поэтому это условие выполнено.]
] <thm-borel-projective-base>
#proof[
  Условие (1) (стр.~@pg-projective-base-conditions) очевидно. Для доказательства
  (2) достаточно показать, что дополнение борелевского множества само будет
  борелевским. Пусть $bold(R)$ — семейство множеств $Z subset S^q$, дополнения
  которых борелевские. По условию теоремы семейство замкнутых подмножеств
  содержится в $bold(R)$. По законам де Моргана семейство $bold(R)$
  $sigma$-аддитивно и $sigma$-мультипликативно и, значит, содержит семейство
  борелевских множеств пространства $S^q$. Чтобы доказать (3), положим для
  $X subset S^q$
  $ U(X)={Y subset S^r: X ⊕ Y in bold(B)(S^(q+r))}, $
  $ V(X)={Y subset S^r: X ⊙ Y in bold(B)(S^(q+r))}. $
  Так как свободная сумма и свободное произведение двух замкнутых множеств
  замкнуты, то
  $ X in bold(F)_q ==> (bold(F)_r subset U(X)) and (bold(F)_r subset V(X)), $
  где $bold(F)_q$, $bold(F)_r$ — семейства замкнутых множеств пространств $S^q$,
  $S^r$ соответственно. Равенства @law-free-sum-distribution и
  @law-free-product-distribution, стр.~#folio[@law-free-sum-distribution],
  показывают, что семейства $U(X)$ и $V(X)$ $sigma$-аддитивны и
  $sigma$-мультипликативны и, значит,
  $
    X in bold(F)_q ==> (bold(B)(S^r) subset U(X)) and
    (bold(B)(S^r) subset V(X)).
  $
  Обозначим через $bold(U)$ семейство ${X subset S^q: bold(B)(S^r) subset U(X)}$
  и через $bold(V)$ семейство ${X subset S^q: bold(B)(S^r) subset V(X)}$. Тогда
  $bold(F)_q subset bold(U)$ и $bold(F)_q subset bold(V)$. Покажем, что
  семейства $bold(U)$ и $bold(V)$ $sigma$-аддитивны и $sigma$-мультипликативны.
  Предположим, что $X_i in bold(U)$ для $i in N$, т. е.
  $bold(B)(S^r) subset U(X_i)$, или $X_i ⊕ Y in bold(B)(S^(q+r))$ для каждого
  борелевского множества $Y subset S^r$. В силу равенств
  @law-free-sum-distribution и @law-free-product-distribution
  $
    (union.big_i X_i) ⊕ Y in bold(B)(S^(q+r)) quad "и" quad
    (inter.big_i X_i) ⊕ Y in bold(B)(S^(q+r))
  $
  для каждого $Y in bold(B)(S^r)$ и, значит, $union.big_i X_i in bold(U)$ и
  $inter.big_i X_i in bold(U)$. Следовательно, семейство $bold(U)$
  $sigma$-аддитивно и $sigma$-мультипликативно. Аналогично доказывается, что
  семейство $bold(V)$ $sigma$-аддитивно и $sigma$-мультипликативно. Так как оба
  эти семейства содержат семейство $bold(F)_q$ замкнутых множеств, то они
  содержат и семейство $bold(B)(S^q)$. Это означает, что
  $X ⊕ Y in bold(B)(S^(q+r))$ и $X ⊙ Y in bold(B)(S^(q+r))$ для любых множеств
  $X in bold(B)(S^q)$ и $Y in bold(B)(S^r)$. Условие (3) доказано. Условия (4) и
  (5) доказываются аналогично: обозначаем через $bold(W)'$ и $bold(W)''$
  семейства множеств $X in bold(B)(S^q)$, для которых $X_pi in bold(B)(S^q)$ и
  $Id_(i j) X in bold(B)(S^(q-1))$, и показываем, что эти семейства содержат
  $bold(F)_q$ и оба $sigma$-аддитивны и $sigma$-мультипликативны.
]
Множества, проективные относительно $bold(B)$, называются _проективными
множествами_. Нулевой проективный класс обычно обозначается через $bold(B)(S)$,
класс $2n-1$ через $bold(P)_(n)(S)$, а класс $2n$ — через $bold(C)_(n)(S)$
($n>=1$).
#ix("Проективный класс")
Из теоремы~@thm-borel-projective-base вытекает #corollary[Декартово произведение
  двух множеств, принадлежащих одному из классов $bold(B)(S)$, $bold(P)_(n)(S)$,
  $bold(C)_(n)(S)$ ($n>=1$), принадлежит тому же
  классу.] <cor-products-analytic-borel>
Действительно, декартово произведение совпадает со свободным произведением при
естественном отождествлении пары кортежей с их конкатенацией. #corollary[Если
  $f in (S^p)^(S^q)$ и график функции $f$ (т. е. множество
  $W={chevron.l x,y chevron.r in S^(p+q): f(x)=y}$) принадлежит классу
  $bold(P)_(n)(S)$, где $n>=1$, то
  $
    Y in bold(P)_(n)(S) ==> f^(-1)(Y) in bold(P)_(n)(S) quad "и" quad
    Y in bold(C)_(n)(S) ==> f^(-1)(Y) in bold(C)_(n)(S).
  $
] <cor-projective-preimages>
#proof[
  В силу эквивалентностей
  $
    x in f^(-1)(Y) equiv f(x) in Y
    equiv some_y [(f(x)=y) and (y in Y)]
  $
  $ equiv some_y [(chevron.l x,y chevron.r in W) and (y in Y)] $
  $f^(-1)(Y)$ есть проекция множества
  ${chevron.l x,y chevron.r: (chevron.l x,y chevron.r in W) and (y in Y)}$,
  которое получается из множеств $W$ и $Y$ с помощью операций взятия свободного
  произведения и идентификации аргументов и потому принадлежит классу
  $bold(P)_(n)(S)$. Так как $n>=1$, то $f^(-1)(Y)$ также принадлежит
  $bold(P)_(n)(S)$. Доказательство второй импликации аналогично и опирается на
  эквивалентность
  $ x in f^(-1)(Y) equiv not some_y [(f(x)=y) and (y in.not Y)]. $
]
#theorem(choice: true)[Если $S=(N^N)^k$, то класс $bold(P)_(1)(S)$ совпадает с
  классом аналитических множеств соответствующих конечных степеней $S$.
] <thm-first-projective-analytic>
Действительно, в этом случае проекция борелевского множества будет аналитическим
множеством и обратно (§~@sec-analytic-sets). *Замечание.* Теорема, аналогичная
теореме~@thm-first-projective-analytic, верна не только для пространства
$(N^N)^k$, но для любых полных сепарабельных пространств#footnote[
  Подробности теории проективных множеств для таких пространств можно найти в
  монографии #ix("Куратовский К.", kind: "names")Куратовского
  @bib:Kuratowski1966.
].

Приведем еще один пример базы. Множество $X subset N^q$ называется
_элементарным_, если существуют такие многочлены $f,g$ от $q$ переменных и с
натуральными коэффициентами, что
$
  chevron.l x_1,dots,x_q chevron.r in X
  equiv [f(x_1,dots,x_q)=g(x_1,dots,x_q)].
$
#ix("Множество", sub: "элементарное")
Пусть $bold(D)^q$ — наименьшее тело множеств из $N^q$, содержащее все
элементарные множества. #theorem[Семейство $bold(D)=union.big_(q>=1) bold(D)^q$
  является базой.] <thm-arithmetical-projective-base>
Доказательство этой теоремы мы опускаем. Множества, проективные относительно
$bold(D)$, образуют семейство _арифметически определимых множеств_. Они находят
многочисленные применения в математической логике#footnote[См. #ix(
    "Клини",
    kind: "names",
  )Клини @bib:Kleene1955.]. #ix("Клини", kind: "names") #ix(
  "Множество",
  sub: "арифметически определимое",
)

В заключение дадим примеры проективных множеств.

#example(aside: true)[
  Будем обозначать через $bold(G)$ семейство открытых множеств рассматриваемых
  пространств. Пусть $F$ — замкнутое множество, лежащее в плоскости (или, в
  более общем случае, $F subset E^n$). Говорят, что точка $p in F$ _линейно
  достижима_, если существует невырожденный отрезок $p q$, который, кроме точки
  $p$, не имеет ни одной общей точки с $F$. Если $A$ — множество линейно
  достижимых точек из $F$, а $|p-q|$ — расстояние между $p$ и $q$, то
  #ix("Точка", sub: "линейно достижимая")
  $
    A=F inter {p: some_q [(q!=p) and \
        all_r [((|p-r|+|r-q|=|p-q|) and (r!=p)) ==> not (r in F)]]}
  $
  $
    =F inter {p: some_q all_r [(q!=p) and \
        [(|p-r|+|r-q|!=|p-q|) or (r=p) or not (r in F)]]}.
  $
  Множество $A$ — проективное, поскольку каждая из высказывательных функций
  $
    Gamma(p, q) equiv (q=p), quad
    Delta(p, q, r) equiv [|p-r|+|r-q|=|p-q|],
  $
  $ Lambda(r) equiv (r in F) $
  проективная (переменные $p,q,r$ принимают в качестве значений элементы из
  $E^2$). Исходя из определения множества $A$, найдем его класс. Именно покажем,
  что $A$ — множество первого проективного класса. Так как каждое из множеств
  $
    {chevron.l p,q chevron.r: Gamma(p, q)}, quad
    {chevron.l p,q,r chevron.r: Delta(p, q, r)} quad "и" quad {r: Lambda(r)}
  $
  замкнуто, то множество ${chevron.l p,q,r chevron.r: Phi(p, q, r)}$, где
  $
    Phi(p, q, r) equiv (q!=p) and
    [(|p-r|+|r-q|!=|p-q|) or (r=p) or not (r in F)],
  $
  есть множество $bold(G)_delta$, ибо его можно представить в виде произведения
  открытого множества на сумму двух открытых и одного замкнутого множества.
  Действительно,
  $
    {chevron.l p,q,r chevron.r: Phi(p, q, r)}
    ={chevron.l p,q,r chevron.r: q!=p} inter
  $
  $
    lr(
      ({chevron.l p,q,r chevron.r: |p-r|+|r-q|!=|p-q|}
        union {chevron.l p,q,r chevron.r: r=p} \
        union {chevron.l p,q,r chevron.r: not (r in F)})
    ).
  $
  Множество ${chevron.l p,q chevron.r: all_r Phi(p, q, r)}$ есть множество
  $bold(G)_delta$#footnote[
    Это следует из того, что проекция замкнутого ограниченного множества
    пространства $E^n$ замкнута, а проекция произвольного замкнутого множества
    есть множество $bold(F)_sigma$. Для других пространств (например, $N^N$),
    как мы знаем из §~@sec-analytic-sets, это утверждение неверно.
  ], и тогда
  $
    A={p: some_q Psi(p, q)}, quad "где" quad
    Psi(p, q) equiv Lambda(p) and all_r Phi(p, q, r),
  $
  будет множеством первого проективного класса как проекция множества
  $bold(G)_delta$#footnote[
    Из этих рассуждений не следует, что класс определен точно, т. е. что его
    нельзя понизить. Но класс, действительно, нельзя понизить, так как
    существует замкнутое множество $F subset E^3$, для которого множество $A$ не
    будет борелевским. Это доказали #ix("Никодим", kind: "names")Никодим
    @bib:Nikodym1925 и #ix("Урысон П. С.", kind: "names")Урысон
    @bib:Urysohn1925.
  ]. ♯ #ix("Никодим", kind: "names") #ix("Урысон П. С.", kind: "names")
] <example-linearly-accessible-points>

#example[
  Пусть $alpha$ — двойная последовательность натуральных чисел (т. е.
  $alpha in N^(N times N)$), для которой
  ${chevron.l m,n,p chevron.r: alpha_(m n)=p}$ — арифметически определимое
  множество. Тогда множество
  $A={m: lim_(n arrow infinity) alpha_(m n)=+infinity}$ арифметически
  определимо. Действительно,
  $ m in A equiv all_p some_q all_n [n>q ==> alpha_(m n)>=p]. $
  Если вместо $x<=y$ писать $some_z [x+z=y]$, то эта формула примет вид
  $
    m in A equiv all_p some_q all_n some_(u,v)
    [(n+u=q) or (p+v=alpha_(m n))]
  $
  $
    equiv all_p some_q all_n all_w some_(u,v)
    [(w!=alpha_(m n)) or (n+u=q) or (p+v=w)].
  $
  Так как каждая из высказывательных функций $w!=alpha_(m n)$, $n+u=q$, $p+v=w$
  проективна относительно $bold(D)$, то и множество $A$ проективно относительно
  $bold(D)$. Если высказывательная функция $w=alpha_(m n)$ есть функция класса
  $bold(K)_0$ относительно $bold(D)$, то формула
  $
    m in A equiv all_p some_q not some_(n,u,v,w)
    [(w=alpha_(m n)) and (q+u+1=n) and (w+v+1=p)]
  $
  показывает с помощью теоремы~@thm-projective-logical-operations, что $A$
  принадлежит классу $bold(K)_6$ относительно $bold(D)$.#ed-note[В оригинале
    дана более сильная оценка $bold(K)_4$, но приведенная там формула ее не
    обосновывает. Здесь указана верхняя оценка, непосредственно следующая из
    исправленной формулы; вопрос об улучшении оценки при специальном условии на
    график не решается.]
] <example-divergence-arithmetical-sequences>
