#import "statements.typ": folio
#import "statements.typ": example
#import "statements.typ": proof, theorem
#import "indexing.typ": ix

В этой и всех последующих главах мы будем использовать систему аксиом
$Sigma^circle.small (upright("TR"))$ (см. стр.~@pg-extended-axiom-system) и
аксиому VIII, сформулированную на стр.~#folio[@ax-relational-types]. Как обычно,
теоремы, не отмеченные знаком $circle.small$, доказываются без аксиомы выбора.

== Равномощность множеств. Кардинальные числа <sec-equinumerosity-cardinals>

Введем понятие равномощности множеств, одно из самых интересных и важных понятий
теории множеств#footnote[


  Впервые систематически исследовал понятие равномощности #ix(
    "Кантор",
    kind: "names",
  )Кантор @bib:Cantor1878; раньше него применял это понятие #ix(
    "Больцано",
    kind: "names",
  )Больцано @bib:Bolzano1911.
].

#ix("Множества", sub: "равномощные")
#ix("Множеств", sub: "равномощность")
#ix("равномощность множеств", kind: "symbols", display: [$A tilde B$ — множество
  $A$ равномощно множеству $B$])
*Определение.* Два множества $A$ и $B$ _равномощны_, если существует взаимно
однозначная функция $f$ с областью определения $A$ и множеством значений $B$. В
этом случае пишут $A tilde B$ и говорят, что $f$ устанавливает _равномощность
множеств $A$ и $B$_.

#example[
  Если $A$ — конечное множество, то множество $B$ равномощно множеству $A$ тогда
  и только тогда, когда $B$ имеет столько же элементов, что и $A$. Таким
  образом, понятие равномощности обобщает на произвольные множества понятие
  равночисленности конечных множеств.
] <example-finite-equinumerosity>

#example(aside: true)[
  Пусть $A$ — интервал $a_1 < x < a_2$, $B$ — интервал $b_1 < x < b_2$. Функция
  $ f(x) = (b_2 - b_1) / (a_2 - a_1) (x - a_1) + b_1 $
  взаимно однозначна и отображает множество $A$ на $B$. Следовательно,
  $A tilde B$. #text[♯]
] <example-intervals-equinumerous>

#theorem[
  Для произвольных множеств $A, B, C$ #math.equation(
    block: true,
    numbering: "(1)",
    $
      A tilde A, quad (A tilde B) arrow.r (B tilde A), \
      (A tilde B) and (B tilde C) arrow.r (A tilde C),
    $,
  ) <eq-equinumerosity-equivalence>
  т.~е. отношение равномощности рефлексивно, симметрично и транзитивно.
] <thm-equinumerosity-equivalence>

#proof[
  Равномощность множества $A$ самому себе устанавливает функция $I_A$
  (стр.~@pg-identity-function). Если функция $f$ устанавливает равномощность
  множеств $A$ и $B$, то функция $f^c$ устанавливает равномощность множеств $B$
  и $A$ (стр.~#folio[@th-inverse-function]). Если функция $f$ устанавливает
  равномощность множеств $A$ и $B$, а функция $g$ — равномощность множеств $B$ и
  $C$, то суперпозиция $g compose f$ устанавливает равномощность множеств $A$ и
  $C$ (теоремы~@th-function-composition и @th-injective-composition,
  стр.~#folio[@th-injective-composition]).
]

Верны следующие формулы: #math.equation(
  block: true,
  numbering: "(1)",
  $(A times B) tilde (B times A),$,
) <eq-equinumerous-swap>
#math.equation(
  block: true,
  numbering: "(1)",
  $(A times {a}) tilde A tilde A^({a}), quad {a}^A tilde {a},$,
) <eq-equinumerous-singleton>
#math.equation(
  block: true,
  numbering: "(1)",
  $[A times (B times C)] tilde [(A times B) times C],$,
) <eq-equinumerous-product-associative>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    (A_1 tilde B_1) and (A_2 tilde B_2)
    arrow.r [(A_1 times A_2) tilde (B_1 times B_2)],
  $,
) <eq-equinumerous-products>
#math.equation(
  block: true,
  numbering: "(1)",
  $(A tilde B) arrow.r (2^A tilde 2^B),$,
) <eq-equinumerous-power-sets>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    (A_1 tilde B_1) and (A_2 tilde B_2)
    and (A_1 inter A_2 = 0 = B_1 inter B_2) arrow.r \
    arrow.r (A_1 union A_2 tilde B_1 union B_2),
  $,
) <eq-equinumerous-disjoint-unions>
#math.equation(
  block: true,
  numbering: "(1)",
  $Y^(X times T) tilde (Y^X)^T,$,
) <eq-equinumerous-currying>
#math.equation(
  block: true,
  numbering: "(1)",
  $(Y times Z)^X tilde (Y^X times Z^X),$,
) <eq-equinumerous-power-product>
#math.equation(
  block: true,
  numbering: "(1)",
  $(A inter B = 0) arrow.r (Y^(A union B) tilde Y^A times Y^B).$,
) <eq-equinumerous-power-disjoint-union>

Мы опускаем доказательства формул @eq-equinumerous-swap–
@eq-equinumerous-disjoint-unions, так как они не сложны. Докажем формулы
@eq-equinumerous-currying–@eq-equinumerous-power-disjoint-union.

Пусть $f in Y^(X times T)$, т.~е. $f$ — функция двух переменных $x$ и $t$
(первая пробегает множество $X$, вторая — множество $T$), значения которой
принадлежат $Y$. Для каждого фиксированного $t$ функция $g_t$ (одной переменной
$x$), определенная равенством $g_t lr((x)) = f(x, t)$, отображает $X$ в $Y$,
т.~е. принадлежит множеству $Y^X$. Функция $F$, определенная равенством
$F(t) = g_t$, ставит в соответствие каждому $t in T$ элемент множества $Y^X$,
т.~е. $F in (Y^X)^T$.

Если $f_1$ и $f_2$ — две различные функции, принадлежащие множеству
$Y^(X times T)$, то и соответствующие им функции $F_1$ и $F_2$ также различны. В
самом деле, если $f_1 lr((x_0, t_0)) != f_2 lr((x_0, t_0))$, то элементы
$F_1 lr((t_0))$ и $F_2 lr((t_0))$ множества $Y^X$ различны.

Каждая функция $F in (Y^X)^T$ оказывается сопоставленной описанным выше способом
некоторой функции $f in Y^(X times T)$, а именно функции $f$, определенной
равенством $f(x, t) = g_t lr((x))$, где $g_t = F(t)$.

Таким образом, сопоставляя функции $f in Y^(X times T)$ функцию $F in (Y^X)^T$,
мы устанавливаем взаимно однозначное отображение множества $Y^(X times T)$ на
множество $(Y^X)^T$, т.~е. формула @eq-equinumerous-currying верна.

Чтобы доказать @eq-equinumerous-power-product, заметим, что если
$f in (Y times Z)^X$, то $f(x)$ для каждого $x in X$ является упорядоченной
парой $chevron.l g(x), h(x) chevron.r$, где $g(x) in Y$ и $h(x) in Z$. Отсюда
следует, что $g in Y^X$ и $h in Z^X$. Легко убедиться, что, сопоставляя функциям
$f$ пары $chevron.l g, h chevron.r$, мы устанавливаем взаимно однозначное
отображение множества $(Y times Z)^X$ на множество $Y^X times Z^X$.

Наконец, чтобы доказать @eq-equinumerous-power-disjoint-union, сопоставим каждой
функции $f in Y^(A union B)$ упорядоченную пару сужений
$chevron.l f |_A, f |_B chevron.r$. Легко убедиться, что при этом множество
$Y^(A union B)$ взаимно однозначно отображается на $Y^A times Y^B$.

Формулы @eq-equinumerous-swap и
@eq-equinumerous-currying–@eq-equinumerous-power-disjoint-union представляют
собой частные случаи следующих теорем.

#ix("Закон", sub: "коммутативности")
#theorem(title: [закон коммутативности])[
  Пусть $F in (2^A)^X$. Если $phi$ — перестановка множества $X$, то
  #math.equation(
    block: true,
    numbering: "(1)",
    $product_(x in X) F_x tilde product_(x in X) F_(phi(x)).$,
  ) <eq-product-permutation>
] <thm-product-commutativity>

#proof[
  Сопоставим каждой функции $f in product_x F_x$ суперпозицию
  $g = f compose phi$. Если $f_1 != f_2$, то $f_1 lr((x)) != f_2 lr((x))$ для
  некоторого $x in X$. Поэтому, полагая $y = phi^c lr((x))$, получаем
  $f_1 lr((phi(y))) != f_2 lr((phi(y)))$, или $g_1 lr((y)) != g_2 lr((y))$.
  Таким образом, соответствие, установленное равенством $g = f compose phi$,
  взаимно однозначно.

  Функция $g = f compose phi$ принадлежит декартову произведению
  $product_x F_(phi(x))$. В самом деле, если $x in X$, то
  $f(phi(x)) in F_(phi(x))$, т.~е. $g(x) in F_(phi(x))$.

  Наконец, каждую функцию, принадлежащую декартову произведению
  $product_x F_(phi(x))$, можно представить в виде $f compose phi$, где
  $f in product_x F_x$. Для этого достаточно взять $f$ равной $g compose phi^c$.
]

#ix("Закон", sub: "ассоциативности")
#theorem(title: [закон ассоциативности])[
  Пусть $F in (2^A)^X$. Если $X = union.big_(y in Y) T_y$ и все множества $T_y$
  попарно не пересекаются, то #math.equation(
    block: true,
    numbering: "(1)",
    $product_(x in X) F_x tilde product_(y in Y)
    (product_(x in T_y) F_x),$,
  ) <eq-product-associativity>
  #math.equation(
    block: true,
    numbering: "(1)",
    $A^X tilde product_(y in Y) (A^(T_y)).$,
  ) <eq-product-power-associativity>
] <thm-product-associativity>

#proof[
  Обозначим $G_y = product_(x in T_y) F_x$. Это множество таких функций $f$ с
  областью определения $T_y$, что $f(x) in F_x$, если $x in T_y$. Множество
  $product_(y in Y) G_y$ состоит из таких функций $g$ с областью определения
  $Y$, что $g(y) in G_y$, если $y in Y$. Значение $g(y)$ функции $g$ будем
  обозначать $g_y$. Это такая функция с областью определения $T_y$, что
  $g_y lr((x)) in F_x$.

  Сопоставим функции $g in product_(y in Y) G_y$ функцию $f$, заданную
  равенством #math.equation(
    block: true,
    numbering: n => "(I)",
    $f(x) = g_y lr((x)),$,
  ) <eq-product-associative-assembly>
  #counter(math.equation).update(n => n - 1)
  где $y$ — тот элемент множества $Y$, для которого $x in T_y$.

  Областью определения этой функции служит множество $X$ и $f(x) in F_x$ для
  каждого $x in X$. Следовательно, $f in product_(x in X) F_x$.

  Отображение, сопоставляющее функциям $g$ функции $f$, взаимно однозначно. В
  самом деле, если $g^((1)) != g^((2))$, то существует такой элемент $y in Y$,
  что $g_y^((1)) != g_y^((2))$, и потому существует такой элемент $x in T_y$,
  что $g_y^((1)) lr((x)) != g_y^((2)) lr((x))$. Тогда в силу
  @eq-product-associative-assembly $f^((1)) lr((x)) != f^((2)) lr((x))$.

  Осталось показать, что каждая функция $f in product_(x in X) F_x$ сопоставлена
  некоторой функции $g$. Для этого достаточно заметить, что функция $g$,
  значение которой в точке $y in Y$ равно
  $ g_y = f |_(T_y), $
  принадлежит декартову произведению $product_y G_y$ и удовлетворяет равенству
  @eq-product-associative-assembly.

  Для доказательства формулы @eq-product-power-associativity достаточно в
  @eq-product-associativity положить $F_x = A$ для каждого $x$.
]

#ix("Закон", sub: "возведения в степень декартова произведения")
#theorem(title: [закон возведения в степень декартова произведения])[
  Пусть $F in (2^A)^T$. Для каждого множества $H$ #math.equation(
    block: true,
    numbering: "(1)",
    $(product_(t in T) F_t)^H tilde product_(t in T) (F_t^H).$,
  ) <eq-product-exponentiation>
] <thm-product-exponentiation>

#proof[
  Зададим на множестве $T times H$ функцию $G_x$ равенством
  $G_(chevron.l t, h chevron.r) = F_t$. Декартово произведение можно представить
  в виде суммы попарно непересекающихся множеств двумя различными способами:
  $ T times H = union.big_(h in H) T_h = union.big_(t in T) H_t, $
  где $T_h$ — множество всех пар со вторым элементом $h$, а $H_t$ — множество
  всех пар с первым элементом $t$.

  Дважды применяя теорему @thm-product-associativity, получаем #math.equation(
    block: true,
    numbering: "(1)",
    $product_(x in T times H) G_x tilde
    product_(t in T) (product_(x in H_t) G_x),$,
  ) <eq-product-by-first-index>
  #math.equation(
    block: true,
    numbering: "(1)",
    $product_(x in T times H) G_x tilde
    product_(h in H) (product_(x in T_h) G_x).$,
  ) <eq-product-by-second-index>

  Для $x in H_t$ имеем $x = chevron.l t, h chevron.r$ и, значит, $G_x = F_t$,
  откуда
  $ product_(x in H_t) G_x = (F_t)^(H_t). $
  Так как $H_t tilde H$, то
  $
    (F_t)^(H_t) tilde F_t^H "и"
    product_(t in T) (F_t)^(H_t) tilde product_(t in T) (F_t^H).
  $
  Из @eq-product-by-first-index получаем #math.equation(
    block: true,
    numbering: "(1)",
    $product_(x in T times H) G_x tilde product_(t in T) (F_t^H).$,
  ) <eq-product-exponent-right>

  Сопоставляя при данном $h$ функции $g in product_(x in T_h) G_x$ функцию $f$,
  заданную равенством $f(t) = g(t, h)$, убеждаемся, что
  $ product_(x in T_h) G_x tilde product_(t in T) F_t, $
  а в силу @eq-product-by-second-index #math.equation(
    block: true,
    numbering: "(1)",
    $product_(x in T times H) G_x tilde (product_(t in T) F_t)^H.$,
  ) <eq-product-exponent-left>

  Формула @eq-product-exponentiation непосредственно следует из
  @eq-product-exponent-right и @eq-product-exponent-left.
]

Если множества $A$ и $B$ равномощны, то говорят, что они _имеют одинаковую
мощность_, или _одно и то же кардинальное число_. Разумеется, этим не
определяется понятие мощности множества, или его кардинального числа, а только
вводится новый термин для понятия равномощности#footnote[
  #ix("Кантор", kind: "names")
  Кантор определял мощность, или кардинальное число, множества $A$ как такое его
  свойство, которое остается после абстрагирования от качества элементов
  множества $A$ и от их порядка. Чтобы подчеркнуть этот двойной акт
  абстрагирования, #ix("Кантор", kind: "names")Кантор для обозначения мощности
  множества $A$ ввел символ $overline(overline(A))$.
]. В конечном счете этот термин не обязателен, поскольку теоремы теории множеств
можно сформулировать так, чтобы в них шла речь не о свойствах кардинальных чисел
(или мощностей), а об отношениях между ними, и эти отношения всегда можно
доказать при помощи понятия равномощности.

Однако многие теоремы теории множеств становятся более обозримыми, если они
сформулированы как теоремы о кардинальных числах. Это и оправдывает введение в
теорию множеств кардинальных чисел.

Легко доказывается

#theorem[
  Для того чтобы множества $A$ и $B$ были равномощны, необходимо и достаточно,
  чтобы реляционные системы $chevron.l A, A times A chevron.r$ и
  $chevron.l B, B times B chevron.r$ были изоморфны.
] <thm-cardinality-relational-type>

#ix("кардинальное число", kind: "symbols", display: [$overline(overline(A))$
  — кардинальное число (мощность) множества $A$])
#ix("Кардинальное число")
Реляционный тип системы $chevron.l A, A times A chevron.r$ будем обозначать
символом $overline(overline(A))$ и называть _кардинальным числом_, или
_мощностью_, множества $A$. Из теоремы @thm-cardinality-relational-type и
аксиомы VIII вытекает

#theorem[
  Для произвольных множеств $A$ и $B$ условия $A tilde B$ и
  $overline(overline(A)) = overline(overline(B))$ эквивалентны.
] <thm-equinumerosity-cardinality>

Эта теорема позволяет представлять результаты о равномощности множеств в виде
равенств кардинальных чисел.
