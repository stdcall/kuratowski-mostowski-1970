#import "statements.typ": folio
#import "statements.typ": example
#import "indexing.typ": ix
#import "statements.typ": corollary, ed-note, proof, theorem
#import "02-defs.typ": all, some

== Приведенные декартовы произведения <sec-reduced-products>

Комбинируя операцию образования декартова произведения с операцией образования
классов абстракций, получаем новую операцию, которая нашла интересное применение
в математической логике#footnote[Эту операцию первым определил #ix(
    "Лось",
    kind: "names",
  )Лось @bib:Los1955. См. также #ix("Фрейне", kind: "names")Фрейне, #ix(
    "Морель",
    kind: "names",
  )Морель и #ix("Скотт", kind: "names")Скотт @bib:Frayne1962.].

Пусть $T$~— произвольное множество и $F$~— функция, определенная на $T$ и
принимающая в качестве значений непустые множества. Предположим также, что на
произведении $F_t times F_t$ определена функция $f_t$ со значениями в $F_t$ и
что $R_t$~— бинарное отношение над полем, содержащимся в $F_t$. Все дальнейшие
рассмотрения без труда переносятся на случай, когда число функций или отношений
больше 1.

#ix(
  "эквивалентность по модулю идеала",
  kind: "symbols",
  display: [$tilde.op_(bold(I))$ — эквивалентность по модулю идеала $bold(I)$],
)Пусть $bold(I)$~— идеал в $2^T$. Определим отношение $tilde.op_(bold(I))$ в
$P = product_(t in T) F_t$ формулой
$ f tilde.op_(bold(I)) g equiv {t: f(t) != g(t)} in bold(I). $

#theorem[
  Отношение $tilde.op_(bold(I))$ является отношением эквивалентности в $P$.
] <th-reduced-product-equivalence>

Рефлексивность отношения $tilde.op_(bold(I))$ следует из того, что
$0 in bold(I)$, симметричность очевидна, а транзитивность следует из того, что
для произвольных $f,g,h in P$
$ {t: f(t) != g(t)} subset {t: f(t) != h(t)} union {t: h(t) != g(t)}. $

#theorem[
  Декартово произведение $phi$ функций $f_t$ согласовано с отношением
  $tilde.op_(bold(I))$.
] <th-reduced-product-operation-compatible>

#proof[
  Необходимо показать, что если $e',e'',d',d'' in P$, то
  $
    (e' tilde.op_(bold(I)) e'') and (d' tilde.op_(bold(I)) d'')
    arrow.r [phi(e', d') tilde.op_(bold(I)) phi(e'', d'')].
  $

  Пусть $h' = phi(e', d')$, $h'' = phi(e'', d'')$ и $A = {t: h'(t) != h''(t)}$.
  Из определения $phi$ следует, что
  $
    h'(t) = f_t lr((e'(t),d'(t))) quad "и" quad
    h''(t) = f_t lr((e''(t),d''(t))).
  $

  Поэтому
  $ t in A arrow.r [e'(t) != e''(t)] or [d'(t) != d''(t)], $
  откуда
  $ A subset {t: e'(t) != e''(t)} union {t: d'(t) != d''(t)} in bold(I). $
]

Из теорем @th-reduced-product-equivalence,
@th-reduced-product-operation-compatible и следствий, приведенных в
§~@sec-equivalence-relations гл.~@chapter-axioms, вытекает, что существует
множество $P slash bold(I)$ классов абстракции отношения $tilde.op_(bold(I))$ в
$P$ и что в этом множестве определена операция $phi slash bold(I)$,
индуцированная из $phi$ с помощью отношения $tilde.op_(bold(I))$.

Определим отношение $rho slash bold(I)$ в $P slash bold(I)$ формулой
$
  chevron.l e slash bold(I), d slash bold(I) chevron.r in rho slash bold(I)
  equiv {t: chevron.l e(t),d(t) chevron.r in.not R_t} in bold(I),
$
где $e slash bold(I)$ и $d slash bold(I)$~— классы абстракции, содержащие
соответственно $e$ и $d$.

#ix("Декартово произведение", sub: "приведенное")Множество $P slash bold(I)$
называется _декартовым произведением множеств_ $F_t$, #ix(
  "Декартово произведение",
  sub: ("приведенное", "по модулю I"),
)_приведенным по модулю_ $bold(I)$ (короче, _приведенным_ $mod bold(I)$).
Аналогично функция $phi slash bold(I)$ (отношение $rho slash bold(I)$)
называется декартовым произведением функций $f_t$ (отношений $R_t$), приведенным
$mod bold(I)$.

Пусть $Phi(x, y, z)$~— произвольная высказывательная функция. Главную проблему в
теории приведенных произведений можно сформулировать так: зная множества
${t: Phi(F_t, f_t, R_t)}$, определить, когда множество $P slash bold(I)$,
функция $phi slash bold(I)$ и отношение $rho slash bold(I)$ удовлетворяют
высказывательной функции $Phi$.

Для решения этой проблемы рассмотрим более общую высказывательную функцию
$Phi(x, y, z, u_1, dots, u_k)$ произвольного числа переменных. Пусть
$e_1,dots,e_k in P$ и
$ A_Phi = {t: Phi(F_t, f_t, R_t, e_(1)(t), dots, e_(k)(t))}. $

(Очевидно, что множество $A_Phi$ зависит не только от $Phi$, но и от выбранных
элементов $e_1,dots,e_k$, но мы это не отмечаем в индексе при $A_Phi$ ради
простоты обозначений.)

Докажем, что справедливы утверждения (I)–(IV).

*(I)* $A_(Phi or Psi) in.not bold(I)
equiv (A_Phi in.not bold(I)) or (A_Psi in.not bold(I))$.

В самом деле, $A_(Phi or Psi) = A_Phi union A_Psi$ и потому (см.
@eq-set-ideal-definition, стр.~#folio[@eq-set-ideal-definition])
$
  A_(Phi or Psi) in bold(I)
  equiv (A_Phi in bold(I)) and (A_Psi in bold(I)),
$
откуда по закону де Моргана получаем (I).

*(°II)* _Если_ $Theta$~— _высказывательная функция вида_ $some_(u_k in x) Phi$,
_то_
$
  A_Theta in.not bold(I)
  equiv some_(e_k in P) [A_Phi in.not bold(I)].
$

В самом деле, пусть
$
  A_Theta = {t: Theta(F_t, f_t, R_t, e_(1)(t), dots, e_(k-1)(t))} in.not bold(I).
$

Для $t in A_Theta$ существует элемент $x in F_t$, удовлетворяющий
$ Phi(F_t, f_t, R_t, e_(1)(t), dots, e_(k-1)(t), x). $

Обозначим множество этих элементов $x$ через $X_t$ и положим $X_t = F_t$ для
$t in.not A_Theta$. Пусть $h$~— функция выбора для семейства всех множеств $X_t$
и $e_(k)(t)=h(X_t)$ для $t in T$. Тогда $e_k in P$ и для всех $t in A_Theta$

#math.equation(
  block: true,
  numbering: "(1)",
  $
    Phi(F_t, f_t, R_t, e_(1)(t), dots, e_(k)(t)),
  $,
) <eq-reduced-product-existential-witness>

откуда $A_Theta subset A_Phi$. Следовательно, $A_Phi in.not bold(I)$.

Обратно, если $A_Phi in.not bold(I)$, то @eq-reduced-product-existential-witness
выполняется для всех $t in A_Phi$. Тогда для этих $t$
$ Theta(F_t, f_t, R_t, e_(1)(t), dots, e_(k-1)(t)), $
откуда $t in A_Theta$. Поэтому $A_Phi subset A_Theta$ и
$A_Theta in.not bold(I)$.

#ix("Идеал", sub: "простой")Идеал $bold(I) != 2^T$ называется _простым_, если
для произвольного $X subset T$ либо $X in bold(I)$, либо $T - X in bold(I)$.

Для фиксированного $x in T$ пример простого идеала дает семейство
${X subset T: x in.not X}$. В гл.~@chapter-well-orders (пользуясь аксиомой
выбора) мы докажем, что любой собственный идеал можно расширить до простого
идеала.

*(III)* _Если идеал_ $bold(I)$ _простой и_ $Psi$~— _отрицание_ $not Phi$,
_то_
$ A_Psi in.not bold(I) equiv not (A_Phi in.not bold(I)). $

Действительно, $A_Psi = T - A_Phi$.

*(°IV)* _Если идеал_ $bold(I)$ _простой, то_
$
  A_(Phi and Psi) in.not bold(I)
  equiv (A_Phi in.not bold(I)) and (A_Psi in.not bold(I));
$
_если, кроме того,_ $Xi$ _обозначает_ $all_(u_k in x) Phi$, _то_
$ A_Xi in.not bold(I) equiv all_(e_k in P) [A_Phi in.not bold(I)]. $

Это утверждение следует из первых трех.

Доказанные утверждения дают следующее решение поставленной выше проблемы.

#ix("Высказывательная функция", sub: "элементарная")#ix("Функция", sub: (
  "высказывательная",
  "элементарная",
))Назовем высказывательную функцию $Phi(x, y, z, u_1, dots, u_k)$
_элементарной_, если она получается из высказывательных функций

#enum(
  numbering: n => ("а)", "б)", "в)").at(n - 1),
  [$u_i = u_j$,],
  [$y(u_i,u_j) = u_h$,],
  [$chevron.l u_i,u_j chevron.r in z$],
)

с помощью операций исчисления высказываний и кванторов $some_(u in x)$,
$all_(u in x)$.

#theorem(choice: true)[
  Если $bold(I)$~— простой идеал, $Phi(x, y, z, u_1, dots, u_k)$~— элементарная
  высказывательная функция и $e_1,dots,e_k$~— произвольные элементы из $P$, то

  #math.equation(
    block: true,
    numbering: "(1)",
    $
      Phi(
        P slash bold(I), phi slash bold(I), rho slash bold(I),
        e_1 slash bold(I), dots, e_k slash bold(I)
      ) equiv \
      equiv {t: Phi(F_t, f_t, R_t, e_(1)(t), dots, e_(k)(t))} in.not bold(I).
    $,
  ) <eq-los-transfer>
] <th-los-transfer>

#footnote[Теорема~@th-los-transfer является схемой: для каждой высказывательной
  функции получаем отдельную теорему.]

#proof[
  Если $Phi$~— одна из функций вида а), б), в), то @eq-los-transfer в этом
  случае верно. Действительно, левая часть эквивалентна
  $e_i slash bold(I) = e_j slash bold(I)$ в случае а),
  $phi slash bold(I) lr((e_i slash bold(I),e_j slash bold(I)))
  = e_h slash bold(I)$ в случае б),
  $chevron.l e_i slash bold(I),e_j slash bold(I) chevron.r in rho slash bold(I)$
  в случае в). Правая часть эквивалентна
  $
    {t: e_(i)(t) = e_(j)(t)} in.not bold(I) && "в случае а)," \
    {t: f_t lr((e_(i)(t),e_(j)(t))) = e_(h)(t)} in.not bold(I) && "в случае б)," \
    {t: chevron.l e_(i)(t),e_(j)(t) chevron.r in R_t} in.not bold(I) && "в случае в)."
  $

  Из определения множества $P slash bold(I)$, функции $phi slash bold(I)$,
  отношения $rho slash bold(I)$ и простого идеала следует, что левая и правая
  части в @eq-los-transfer эквивалентны.

  В силу утверждений (I)–(IV), если формула @eq-los-transfer справедлива для
  высказывательных функций $Phi$ и $Psi$, то она также справедлива для
  высказывательных функций, получающихся из $Phi$ и $Psi$ с помощью операций
  исчисления высказываний и кванторов $some_(u in x)$, $all_(u in x)$.

  Таким образом, теорема @th-los-transfer доказана.
]

#corollary(choice: true)[
  Если $bold(I)$~— простой идеал и высказывательная функция $Phi(x, y, z)$~—
  элементарная, то
  $
    Phi(P slash bold(I), phi slash bold(I), rho slash bold(I))
    equiv {t: Phi(F_t, f_t, R_t)} in.not bold(I).
  $
] <cor-los-sentences>

Это следует из теоремы @th-los-transfer, если высказывательная функция не
содержит переменных $u_1,dots,u_k$.

#corollary(choice: true)[
  Если $bold(I)$~— простой идеал, $Phi(x, y, z)$~— элементарная высказывательная
  функция и $Phi(F_t, f_t, R_t)$ для каждого $t$, то
  $Phi(P slash bold(I), phi slash bold(I), rho slash bold(I))$.
] <cor-ultraproduct-preserves-theories>

Это легко получить из предыдущего следствия с учетом того, что если $bold(I)$~—
простой идеал, то $T in.not bold(I)$.

Рассмотрим примеры, считая $bold(I)$ простым идеалом в $2^T$.

#example[
  Если отношения $R_t$ рефлексивны и транзитивны и удовлетворяют условиям
  $
    all_(x,y in F_t)
    {[(chevron.l x,y chevron.r in R_t) and (chevron.l y,x chevron.r in R_t)]
      arrow.r (x = y)}, \
    all_(x,y in F_t) [(chevron.l x,y chevron.r in R_t)
      or (chevron.l y,x chevron.r in R_t)],
  $
  то отношение $rho slash bold(I)$ удовлетворяет этим же условиям.
] <example-reduced-linear-orders>

#example(aside: true)[
  Если $F_t$~— тело с операцией сложения $f_t$ и операцией умножения $g_t$, то
  множество $P slash bold(I)$~— тело с операциями $phi slash bold(I)$ и
  $psi slash bold(I)$, где $phi$ и $psi$~— декартовы произведения операций $f_t$
  и $g_t$ соответственно.
] <example-ultraproduct-of-fields>

Аналогично, если каждое из множеств $F_t$~— упорядоченное тело с операциями
$f_t$ и $g_t$ и отношением порядка $R_t$, то $P slash bold(I)$~— упорядоченное
тело с операциями $phi slash bold(I)$ и $psi slash bold(I)$ и отношением порядка
$rho slash bold(I)$.

Эти утверждения получаются из следствия @cor-ultraproduct-preserves-theories,
если высказывательные функции «$X$~— тело с операциями $D$ и $M$» и «$X$~—
упорядоченное тело с операциями $D$ и $M$ и отношением порядка $R$» записать в
виде элементарных высказывательных функций $Phi(X, D, M)$ и $Phi_(1)(X,D,M,R)$
соответственно. ♯

Эти примеры показывают, что операция образования приведенного декартова
произведения позволяет получить из данного семейства моделей для произвольной
системы аксиом (которые можно выразить с помощью элементарных высказывательных
функций) новые модели для той же системы. Другие применения приведенных
декартовых произведений будут даны в гл.~@chapter-inaccessible-numbers.

=== Упражнения

+ Доказать, пользуясь леммой на стр.~#folio[@lem-maximal-centered-family], что
  существует простой идеал, содержащий произвольный данный идеал (не совпадающий
  со всем множеством $2^T$).
+ Если каждое из множеств $F_t$ является булевой алгеброй с операциями $or_t$,
  $and_t$, $-_t$ и элементами $0_t$, $1_t$ и для каждого $t$

  #math.equation(
    block: true,
    numbering: n => "(*)",
    $
      all_x {(x = 0_t) or some_(y,z)
        [(x = y or_t z) and (y != 0_t) and (z != 0_t)]},
    $,
  ) <eq-atomless-boolean-algebras>

  то множество $P slash bold(I)$ является булевой алгеброй с операциями
  $or slash bold(I)$, $and slash bold(I)$, $- slash bold(I)$ и элементами
  $xi slash bold(I)$, $i slash bold(I)$, где $or$, $and$, $-$ обозначают
  декартовы произведения операций $or_t$, $and_t$, $-_t$, а $xi$ и $i$~— такие
  функции, что $xi(t) = 0_t$ и $i(t) = 1_t$ для каждого $t$. Кроме того,
  $P slash bold(I)$ удовлетворяет условию @eq-atomless-boolean-algebras.
  Проверить, что для обычного декартова произведения условие
  @eq-atomless-boolean-algebras также выполняется.#ed-note[
    В издании предложено найти произведение, в котором
    @eq-atomless-boolean-algebras нарушается. Для любого ненулевого $x$ можно
    взять $y = z = x$, поэтому такое произведение невозможно.
  ]
