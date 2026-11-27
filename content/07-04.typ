#import "statements.typ": fresh-par
#import "statements.typ": example
#import "indexing.typ": ix
#import "statements.typ": ed-note, proof, theorem
#import "02-defs.typ": all, some
#let least = math.op("min", limits: true)
#let ind = math.op("Ind")
#let restrict(f, a) = $#f bar.v_(W(#a))$

== Определения по трансфинитной индукции <sec-transfinite-recursion>

Теория, изложенная в этом параграфе, аналогична теории определения по индукции в
арифметике натуральных чисел.

#ix("Теорема", sub: "об определении по трансфинитной индукции")#theorem(
  title: [об определении по трансфинитной индукции],
  note: [Частный случай этой теоремы сформулирован #ix(
      "Кантор",
      kind: "names",
    )Кантором @bib:Cantor1897[стр. 231].],
)[
  Пусть даны множество $Z$ и число $alpha$, и пусть $Phi$ — множество всех
  $xi$-последовательностей ($xi<=alpha$), значения которых принадлежат $Z$.
  Тогда для каждой функции $h in Z^Phi$ существует одна и только одна
  трансфинитная последовательность $f$, определенная на $xi<=alpha$ и такая, что

  #math.equation(
    block: true,
    numbering: "(1)",
    $f(xi)=h[restrict(f, xi)] quad "для каждого" xi<=alpha.$,
  )
  <eq-transfinite-recursion>
]
<th-transfinite-recursion>

#proof[
  Покажем сначала, что условию @eq-transfinite-recursion удовлетворяет не более
  одной последовательности $f$. Предположим, что $g$ — последовательность,
  определенная на множестве $W(alpha+1)$ и такая, что

  #math.equation(
    block: true,
    numbering: "(1)",
    $g(xi)=h[restrict(g, xi)] quad "для каждого" xi<=alpha.$,
  )
  <eq-transfinite-recursion-second-solution>

  Обозначим $B={xi:f(xi)=g(xi)}$. Если $xi<=alpha$ и $W(xi) subset B$, то
  $restrict(f, xi)=restrict(g, xi)$. Поэтому $f(xi)=g(xi)$ по
  @eq-transfinite-recursion и @eq-transfinite-recursion-second-solution, т. е.
  $xi in B$. Таким образом, $W(xi) subset B$ влечет $xi in B$. По принципу
  трансфинитной индукции тогда $W(alpha+1) subset B$, т. е. $f(xi)=g(xi)$ для
  каждого $xi<=alpha$, а это значит, что $f$ и $g$ совпадают.

  Докажем теперь, что функция $f$, удовлетворяющая условию
  @eq-transfinite-recursion, существует.

  Предположим противное, т. е. что для данного $alpha$ такой функции нет.
  Возьмем в множестве $W(alpha+1)$ наименьшее из порядковых чисел $alpha$,
  обладающих этим свойством. Для каждого $xi<alpha$ существует такая функция
  $f_xi$, что

  #math.equation(
    block: true,
    numbering: "(1)",
    $f_xi lr((gamma))=h[restrict(f_xi, gamma)] quad "для каждого" gamma<=xi.$,
  )
  <eq-transfinite-recursion-local-solution>

  В первой части теоремы мы доказали, что для данного $xi$ функция $f_xi$,
  удовлетворяющая @eq-transfinite-recursion-local-solution, единственна. Отсюда
  $restrict(f_xi, gamma+1)=f_gamma$ для $gamma<=xi$. Таким образом,
  $f_gamma lr((xi))=f_xi lr((xi))$, если $xi<gamma$. Следовательно,

  #math.equation(
    block: true,
    numbering: "(1)",
    $restrict(f_gamma, gamma)=restrict(f_xi, gamma) quad "для" gamma<=xi.$,
  )
  <eq-transfinite-recursion-compatible-restrictions>

  Положим

  #math.equation(
    block: true,
    numbering: "(1)",
    $f(xi)=f_xi lr((xi)) quad "для" xi<alpha quad "и" quad f(alpha)=h(C_alpha),$,
  )
  <eq-transfinite-recursion-glued-solution>

  где $C_alpha$ — такая $alpha$-последовательность, что
  $C_alpha lr((xi))=f_xi lr((xi))$ для $xi<alpha$. Функция $f$ удовлетворяет
  условию @eq-transfinite-recursion. Действительно, если $gamma<=xi<alpha$, то
  по
  @eq-transfinite-recursion-local-solution–@eq-transfinite-recursion-glued-solution

  #math.equation(
    block: true,
    numbering: "(1)",
    $f(gamma)=h[restrict(f_gamma, gamma)]=h[restrict(f_xi, gamma)]=f_xi lr((gamma)),$,
  )
  <eq-transfinite-recursion-gluing-check>

  откуда $restrict(f, xi)=restrict(f_xi, xi)$, и по
  @eq-transfinite-recursion-local-solution

  $ f(xi)=h[restrict(f_xi, xi)]=h[restrict(f, xi)] quad "для" xi<alpha. $

  Наконец, $f(alpha)=h[restrict(f, alpha)]$, поскольку
  $restrict(f, alpha)=C_alpha$ (в силу
  @eq-transfinite-recursion-glued-solution).
]

Применяя эту теорему, функцию $h$ часто определяют тремя формулами: первая дает
значение $h(phi)$ для последовательности $phi$ типа 0 (т. е. значение $h(0)$),
вторая — значение $h(phi)$ для последовательностей $phi in Phi$, тип которых не
является предельным числом (т. е. имеет вид $xi+1$), третья — значение $h(phi)$
для последовательностей, тип $lambda$ которых является ненулевым предельным
числом. Например, первая формула имеет вид

$ h(0)=A, $

вторая —

$ h(phi)=F(phi(xi)), $

третья —

$
  h(phi)=G(union.big_(eta<lambda) phi(eta)) quad "или" quad
  h(phi)=G(inter.big_(eta<lambda) phi(eta)),
$

где $F$ и $G$ — данные функции, а $A$ — данное множество; третья формула
применяется только при $lambda>0$.#ed-note[Пустое ограничение имеет тип 0 и уже
  обслуживается первой формулой $h(0)=A$. В предельной ветви значение
  $G(inter.big emptyset)$ или $G(union.big emptyset)$ не обязано совпадать с
  $A$.]

Тогда для последовательности $f$, существующей, согласно теореме
@th-transfinite-recursion, выполняются условия

$
  f(0)=A, \
  f(xi+1)=F(f(xi)), \
  f(lambda)=G(union.big_(eta<lambda) f(eta)) quad "или" quad
  f(lambda)=G(inter.big_(eta<lambda) f(eta)).
$

Обычно при применении теоремы @th-transfinite-recursion для доказательства
существования функции $f$ проверяют только эти три формулы.

#example(aside: true)[
  _Производная порядка $alpha$_#footnote[Напомним, что производная порядка 1, т.
    е. $A prime$, — это множество предельных точек множества $A$.]. Пусть $A$ —
  подмножество прямой (в общем случае $A subset cal(E)^n$). #ix(
    "Производная",
    sub: "порядка α",
  )Производная $A(alpha)$ порядка $alpha$ множества $A$ определяется по
  трансфинитной индукции формулами
] <example-transfinite-derivative>

$
  A^((0))=overline(A), quad A^((xi+1))=(A^((xi))) prime, quad
  A^((lambda))=inter.big_(gamma<lambda) A^((gamma)),
$

где $lambda$ — предельное число, не превосходящее $alpha$.

В этом случае $Z=2^overline(A)$, $h(0)=overline(A)$, $h(phi)=[phi(xi)] prime$,
если $phi$ имеет тип $xi+1$, и $h(phi)=inter.big_(gamma<lambda) phi(gamma)$,
если $phi$ имеет тип $lambda$ (предельный). ♯

#example[
  _Борелевские множества порядка $alpha$_#footnote[Борелевские множества ввел
    #ix("Борель", kind: "names")Борель @bib:Borel1898.]. #metadata((
    kind: "passage",
  )) <pg-borel-families>
  Определим семейство $bold(F)_alpha$ #ix(
    "Множества",
    sub: "борелевские порядка α",
  ) борелевских множеств порядка $alpha$ по трансфинитной индукции:
] <example-borel-hierarchy>

#enum(
  numbering: "(I)",
  [
    $bold(F)_0$ — семейство всех замкнутых множеств (данного пространства),
  ],
  [
    $bold(F)_xi=(union.big_(gamma<xi) bold(F)_gamma)_delta$ или
    $bold(F)_xi=(union.big_(gamma<xi) bold(F)_gamma)_sigma$ для $0<xi<=alpha$ в
    зависимости от четности или нечетности $xi$ (числа вида $lambda+n$, где
    $lambda$ — предельное число, называются #ix(
      "Порядковое число",
      sub: "четное",
    )_четными_, если $n$ четно, и #ix(
      "Порядковое число",
      sub: "нечетное",
    )_нечетными_, если $n$ нечетно). Определения символов $sigma$ и $delta$ см.
    в §~@sec-sigma-closed-families гл.~@chapter-infinite-operations.
  ],
)

#fresh-par[Тогда]

$
  h(0)=bold(F)_0 quad "и" quad h(phi)=(union.big_(gamma<xi) phi(gamma))_delta
  quad "или" quad h(phi)=(union.big_(gamma<xi) phi(gamma))_sigma
$

в зависимости от четности типа $xi$ последовательности $phi$.

Аналогично определяем семейство $bold(G)_alpha$:

#enum(
  numbering: "(I)",
  start: 3,
  [
    $bold(G)_0$ — семейство открытых множеств,
  ],
  [
    $bold(G)_xi=(union.big_(gamma<xi) bold(G)_gamma)_sigma$ или
    $bold(G)_xi=(union.big_(gamma<xi) bold(G)_gamma)_delta$ для $0<xi<=alpha$ в
    зависимости от четности $xi$.
  ],
)

#example(aside: true)[
  _Аналитически представимые функции класса $alpha$_#footnote[
    Этот класс функций исследовал #ix("Бэр", kind: "names")Бэр @bib:Baire1905.].
  #metadata((kind: "passage")) <pg-analytic-function-classes>
  #ix("Функция", sub: "аналитически представимая класса α")Множество этих
  функций, обозначаемое $Phi_alpha$, определяем по трансфинитной индукции:
] <example-baire-hierarchy>

#enum(
  numbering: "a)",
  [
    $Phi_0$ — множество всех непрерывных функций (вещественного переменного,
    принимающих вещественные значения),
  ],
  [
    $Phi_xi=(union.big_(gamma<xi) Phi_gamma)_lambda$ для $0<xi<=alpha$.
  ],
)

#fresh-par[
  В общем случае $Delta_lambda$ обозначает множество всех функций, являющихся
  пределами сходящихся последовательностей функций, принадлежащих классу
  $Delta$.
]

В нашем примере

$
  Z=2^(cal(E)^cal(E)), quad h(0)=Phi_0, quad
  h(phi)=(union.big_(gamma<xi) phi(gamma))_lambda,
$

где $xi$ — тип последовательности $phi$. ♯

В качестве еще одного примера применения теоремы @th-transfinite-recursion
докажем следующую теорему.

#theorem(note: [Функция $phi$ не предполагается возрастающей.])[
  Каждое предельное число вида $lambda=lim_(xi<alpha) phi(xi)$ конфинально
  некоторому числу $gamma<=alpha$.
]
<th-arbitrary-limit-cofinality>

#proof[
  По теореме @th-transfinite-recursion существует такая
  $alpha$-последовательность $psi$, что

  #enum(
    numbering: "(I)",
    [
      $psi(xi)$ — наименьшее число $zeta$, для которого $phi(xi)<zeta<lambda$ и
      $all_(eta<xi) psi(eta)<zeta$, если такое порядковое число существует;
    ],
    [
      $psi(xi)=lambda$, если такого порядкового числа нет.
    ],
  )

  #fresh-par[
    Рассмотрим два случая.
  ]

  #enum(
    numbering: "1.",
    [
      Не существует такого $xi<alpha$, что $psi(xi)=lambda$. Тогда согласно (I),
      последовательность $psi$ возрастает и (по индукции) $psi(xi)>phi(xi)$ для
      всех $xi$. Так как $lambda$ — наименьшее число, превышающее все $phi(xi)$,
      то $lim_(xi<alpha) psi(xi)=lambda$. Следовательно, $lambda$ конфинально
      $alpha$.
    ],
    [
      Существуют такие числа $xi<alpha$, что $psi(xi)=lambda$. Пусть $gamma$ —
      наименьшее из этих чисел, т. е. $psi(gamma)=lambda$ и $psi(eta)<lambda$
      для $eta<gamma$. Отсюда следует, что $gamma$ — предельное число.
      Действительно, если бы $gamma=delta+1$, то $psi(delta)<lambda$, и тогда
      существовало бы такое порядковое число $mu$, что $psi(delta)<mu<lambda$ и
      $phi(gamma)<mu<lambda$ вопреки тому, что $psi(gamma)=lambda$. В силу (I)
      $psi(xi_1)<psi(xi_2)$ для $xi_1<xi_2<gamma$, т. е. последовательность
      $restrict(psi, gamma)$ возрастает.

      Пусть $rho=lim_(xi<gamma) psi(xi)$. Покажем, что $rho=lambda$.
      Предположим, что $rho<lambda$. Число $rho$ больше всех $psi(eta)$ для
      $eta<gamma$, поэтому существует число $<lambda$, превосходящее
      $phi(gamma)$ и $psi(eta)$ для $eta<gamma$ (таким будет число, лежащее
      между большим из чисел $rho$, $phi(gamma)$ и числом $lambda$). А это
      противоречит тому, что $psi(gamma)=lambda$, значит, $rho>=lambda$. В то же
      время $rho<=lambda$, поскольку $psi(xi)<lambda$ для $xi<gamma$.
      Следовательно, $lambda=rho=lim_(xi<gamma) psi(xi)$, т. е. $lambda$
      конфинально $gamma$.
    ],
  )


]

Докажем для операций аналог теоремы @th-transfinite-recursion. Пусть $Phi$ —
высказывательная функция, имеющая по крайней мере две свободные переменные
$x,y,p_1,dots,p_k$. Обозначим через #ix(
  "M{Φ}",
  kind: "symbols",
  display: [$M{Phi}$ — $phi$ является индуктивной последовательностью типа
    $alpha+1$ для $Phi$],
)$M{Phi}$ вспомогательную высказывательную функцию (со свободными переменными
$alpha,phi,p_1,dots,p_k$)

$
  (phi " — трансфинитная последовательность типа " alpha+1) and \
  and all_(xi<=alpha) Phi(restrict(phi, xi), phi_xi),
$

которая читается _$phi$ — индуктивная последовательность типа $alpha+1$ для
$Phi$_.

*Лемма.*
$(beta<alpha) and M{Phi}(alpha,phi) arrow M{Phi}(beta,restrict(phi, beta+1))$.
<lem-inductive-sequence-restriction>

Действительно, если $phi$ — индуктивная последовательность типа $alpha+1$ для
$Phi$, то ее сужение $psi=restrict(phi, beta+1)$ удовлетворяет
$Phi(restrict(psi, xi), psi_xi)$ для каждого $xi<=beta$ и потому является
индуктивной последовательностью типа $beta+1$ для $Phi$.

Обозначим через #ix("Ind", kind: "symbols", display: [$ind{Phi}$ — операция,
  определённая трансфинитной индукцией])$ind{Phi}$ высказывательную функцию
$some_phi [M{Phi} and (phi_alpha=a)]$ со свободными переменными
$alpha,a,p_1,dots,p_k$.

Покажем, что с помощью высказывательной функции $ind{Phi}$ можно сформулировать
для операций теорему об определении по трансфинитной индукции. Для простоты
вместо $ind{Phi}$ будем писать $Psi$ (по поводу определения $C_alpha{Psi}$ см.
§~@sec-transfinite-sequences).

#theorem[
  #enum(
    numbering: "(I)",
    [
      $Pi{Phi} arrow Pi{Psi}$;
    ],
    [
      $Pi{Phi} and Psi(alpha, a) arrow Phi(C_alpha{Psi}, a)$.
    ],
  )


]
<th-transfinite-operation-recursion>

#proof[
  (I) Пусть $Pi{Phi}$ и $alpha$ — порядковое число. Теорема эквивалентна
  конъюнкции утверждений

  #math.equation(
    block: true,
    numbering: "(1)",
    $Psi(alpha, a_1) and Psi(alpha, a_2) arrow (a_1=a_2),$,
  )
  <eq-inductive-operation-unique>

  #math.equation(block: true, numbering: "(1)", $some_a Psi(alpha, a).$)
  <eq-inductive-operation-exists>

  Импликация @eq-inductive-operation-unique легко следует из импликации

  $ M{Phi}(alpha,phi prime) and M{Phi}(alpha,phi'') arrow (phi prime=phi''), $

  которую можно доказать, обозначив через $B$ множество
  ${xi<=alpha:phi'_xi=phi''_xi}$ и заметив, что $W(xi) subset B arrow xi in B$
  для всех $xi<=alpha$, т. е. $B=W(alpha+1)$.

  Утверждение @eq-inductive-operation-exists докажем методом от противного.
  Предположим, что существуют порядковые числа $alpha$, для которых
  $all_a not Psi(alpha, a)$. Следовательно, существует наименьшее $alpha$. Для
  каждого $beta<alpha$ существуют элемент $a_beta$ и индуктивная
  последовательность $phi^((beta))$ типа $beta+1$ для $Phi$, удовлетворяющая
  $Phi(restrict(phi^((beta)), xi), phi^((beta))_xi)$ для $xi<=beta$ и
  $phi^((beta))_beta=a_beta$. Согласно доказанной единственности, $phi^((beta))$
  и $a_beta$ определяются однозначно. По лемме
  $restrict(phi^((beta)), xi+1)=phi^((xi))$ для $xi<=beta$ и, значит,
  $a_xi=phi^((xi))_xi=phi^((beta))_xi$ для $xi<=beta$.

  Последовательность $overline(phi)$ типа $alpha$, определенная равенствами
  $overline(phi)(beta)=phi^((beta)) lr((beta))=a_beta$ для $beta<alpha$,
  удовлетворяет условию
  $restrict(overline(phi), beta)=restrict(phi^((beta)), beta)$ для каждого
  $beta<alpha$, поэтому
  $all_(beta<alpha) Phi(restrict(overline(phi), beta), overline(phi)_beta)$.
  Пусть $a$ — единственный элемент, удовлетворяющий $Phi(overline(phi), a)$.
  Последовательность $phi^*$, определенная равенствами
  $phi^*_xi=overline(phi)_xi$ для $xi<alpha$ и $phi^*_alpha=a$, имеет тип
  $alpha+1$ и является индуктивной последовательностью для $Phi$, т. е.
  $M{Phi}(alpha,phi^*)$. Так как $phi^*_alpha=a$, то $Psi(alpha, a)$, вопреки
  предположению. Утверждение (I) доказано.

  Для доказательства (II) предположим, что $Pi{Phi}$ и $Psi(alpha, a)$. Тогда
  существует последовательность $phi$ типа $alpha+1$, для которой
  $M{Phi}(alpha,phi)$ и $phi_alpha=a$.

  Достаточно показать, что $restrict(phi, alpha)=C_alpha{Psi}$, т. е.
  $Psi(xi, phi_xi)$ для каждого $xi<alpha$. А это непосредственно следует из
  леммы и единственности индуктивной последовательности.
]

Теорема @th-transfinite-operation-recursion является схемой: для каждой
высказывательной функции $Phi$ получаем отдельную теорему.

#counter(figure.where(kind: "example")).update(0)
#example[
  Пусть $Phi=Phi(C, Y, P)$ — высказывательная функция
] <example-cumulative-hierarchy>

$
  [(C " не есть трансфинитная последовательность") and (Y=0)] or \
  or [(C " — последовательность типа 0") and (Y=P)] or \
  or [(C " — последовательность типа " gamma+1) and (Y=2^(union.big_(xi<=gamma) C_xi))] or \
  or [(C " — последовательность типа " lambda ", где " \
      lambda " — ненулевое предельное число") and \
    and (Y=union.big_(xi<lambda) C_xi)].
$

Очевидно, что $all_C some_Y ! Phi(C, Y, P)$. Применяя схему, описанную в теореме
@th-transfinite-operation-recursion, получаем такую высказывательную функцию
$ind{Phi}$ со свободными переменными $alpha,P,Y$, что
$all_alpha some_Y ! ind{Phi}(alpha,Y,P)$. Единственное множество $Y$,
удовлетворяющее $ind{Phi}(alpha,Y,P)$, обозначим через #ix(
  "Rα",
  kind: "symbols",
  display: [$R_alpha$ — семейство множеств типа не выше $alpha$],
)$R_alpha lr((P))$. Из теоремы @th-transfinite-operation-recursion следует, что

#math.equation(
  block: true,
  numbering: "(1)",
  $R_0 lr((P))=P, quad R_(gamma+1) lr((P))=2^(union.big_(xi<=gamma) R_xi lr((P))),
  quad R_lambda lr((P))=union.big_(xi<lambda) R_xi lr((P)).$,
)
<eq-cumulative-type-hierarchy>

Если $P=0$, будем писать $R_alpha$ вместо $R_alpha lr((P))$ и называть это
множество #ix("Семейство множеств", sub: "типа не выше α")_семейством множеств
типа не выше $alpha$_#footnote[Это понятие типа ввел #ix(
    "Рассел",
    kind: "names",
  )Рассел. Объекты, не являющиеся множествами, он назвал объектами типа 0;
  множества, все элементы которых имеют тип $n$, — множествами типа $n+1$. #ix(
    "Рассел",
    kind: "names",
  )Рассел рассматривал только конечные типы и «однородные» множества, т. е.
  множества, все элементы которых имеют один и тот же тип. См. Рассел и #ix(
    "Уайтхед",
    kind: "names",
  )Уайтхед @bib:Russell1925.]. Эти множества более подробно будут изучаться в
§~@sec-power-cardinal-hierarchy гл.~@chapter-cardinal-arithmetic.

#example[
  Пусть $Phi=Phi(C, y, p)$ — высказывательная функция, задающая $y=0$, если $C$
  не есть трансфинитная последовательность порядковых чисел или $p$ не есть
  порядковое число. В остальных случаях она задает
] <example-ordinal-power>

$
  y=cases(
    1 & "при " C=0,
    C_gamma dot p & "если тип " C " равен " gamma+1,
    0 & "если тип " C " ненулевой предельный и " p=0,
    1 & "если тип " C " ненулевой предельный и " p=1,
    lim_(xi<lambda) C_xi & "если тип " C=lambda " ненулевой предельный и " p>=2.
  )
$

Очевидно, что $all_C some_y ! Phi(C, y, p)$, т. е. $Pi{Phi}$. Применяя схему
теоремы @th-transfinite-operation-recursion к этой высказывательной функции,
находим такую высказывательную функцию $ind{Phi}$, что
$all_alpha some_y ! ind{Phi}(alpha,y,p)$. Обозначая через #ix(
  "πα",
  kind: "symbols",
  display: [$pi^alpha$ — $alpha$-я степень порядкового числа $pi$],
)$pi^alpha$ единственное порядковое число $y$, для которого
$ind{Phi}(alpha,y,pi)$, получаем

#math.equation(
  block: true,
  numbering: "(1)",
  $pi^0=1, quad pi^(gamma+1)=pi^gamma dot pi, quad pi^lambda=lim_(xi<lambda) pi^xi
  quad (pi>=2, lambda>0).$,
)
<eq-recursive-ordinal-exponentiation>

Кроме того, $0^alpha=0$ и $1^alpha=1$ при $alpha>0$.#ed-note[
  Здесь предел — наименьшая строгая верхняя грань. Поэтому его нельзя применять
  к постоянным степеням оснований 0 и 1: например, $lim_(n<omega) 1^n=2$, тогда
  как $1^omega=1$. Случаи нулевого типа, ненулевого предельного типа и
  неординального параметра также отделены, чтобы определение задавало
  единственное значение.]

=== Упражнения

+ Показать, что при подходящем выборе высказывательной функции можно получить из
  теоремы @th-transfinite-operation-recursion теорему @th-transfinite-recursion.
+ Построить высказывательную функцию, определяющую отображение
  $alpha arrow a_alpha$ порядковых чисел в кардинальные числа так, что

  $ a_0=a, quad a_(gamma+1)=2^(a_gamma), quad a_lambda=sum_(xi<lambda) a_xi, $

  где $lambda$ — ненулевое предельное число.
