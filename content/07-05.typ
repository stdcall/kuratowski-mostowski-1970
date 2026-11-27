#import "indexing.typ": ix
#import "statements.typ": proof, theorem
#let least = math.op("min", limits: true)

#block(breakable: false)[
  == Арифметика порядковых чисел <sec-ordinal-arithmetic>

  Из определений, данных в гл.~@chapter-linear-orders,
  §~@sec-order-type-arithmetic, непосредственно следует#footnote[Определения и
    теоремы §§~@sec-ordinal-arithmetic–@sec-ordinal-expansions принадлежат #ix(
      "Кантор",
      kind: "names",
    )Кантору @bib:Cantor1883.]

  #theorem[
    #ix("Сумма", sub: "порядковых чисел")Сумма и #ix(
      "Произведение",
      sub: "порядковых чисел",
    )произведение двух порядковых чисел являются порядковыми числами.
  ]
  <th-ordinal-sum-product-closed>
]

Из примера~@example-sum-of-well-orders (§~@sec-transfinite-induction) следует

#theorem[
  Если множество индексов вполне упорядочено, то упорядоченная сумма порядковых
  чисел является порядковым числом.
]
<th-ordinal-well-ordered-sum>

Теорему @th-ordinal-sum-product-closed можно вывести из теоремы
@th-ordinal-well-ordered-sum. Действительно, взяв в качестве множества индексов
множество из двух элементов, получим утверждение о сумме двух порядковых чисел,
если же в качестве множества индексов взять множество типа $beta$, а все
слагаемые — типа $alpha$, получим утверждение о произведении $alpha beta$.

Докажем некоторые арифметические законы для сумм и произведений порядковых
чисел.

#ix("Закон", sub: ("монотонности", "первый", "для сложения"))Первый закон
монотонности для сложения:

#math.equation(
  block: true,
  numbering: "(1)",
  $(alpha<beta) arrow (gamma+alpha<gamma+beta).$,
)
<eq-ordinal-addition-right-strict>

#proof[
  Пусть $overline(C)=gamma$, $overline(B)=beta$ и $B inter C=0$. Так как
  $alpha<beta$, то множество $B$ содержит отрезок $A$ типа $alpha$.
  Упорядоченная сумма $C union A$ типа $gamma+alpha$ будет отрезком суммы
  $C union B$ типа $gamma+beta$. Следовательно,

  $ gamma+alpha<gamma+beta. $
]

В частности (для $alpha=0$),

#math.equation(
  block: true,
  numbering: "(1)",
  $(beta>0) arrow (gamma+beta>gamma),$,
)
<eq-ordinal-addition-positive-increment>

т. е. сумма двух отличных от 0 порядковых чисел всегда больше первого
слагаемого.

#ix("Закон", sub: ("монотонности", "второй", "для сложения"))Второй закон
монотонности для сложения:

#math.equation(
  block: true,
  numbering: "(1)",
  $(alpha<=beta) arrow (alpha+gamma<=beta+gamma).$,
)
<eq-ordinal-addition-left-monotone>

#proof[
  Пусть $overline(A)=alpha$, $overline(B)=beta$, $overline(C)=gamma$,
  $A subset B$ и $B inter C=0$. Применяя теорему @th-ordinal-suborder-bound
  §~@sec-ordinal-numbers к упорядоченным суммам $A union C$ и $B union C$,
  получаем @eq-ordinal-addition-left-monotone.
]

В частности,

#math.equation(block: true, numbering: "(1)", $beta+gamma>=gamma,$)
<eq-ordinal-sum-bound-second>

т. е. сумма двух порядковых чисел не меньше второго слагаемого. В то же время из
равенства $1+omega=omega$ следует, что она не обязательно больше второго
слагаемого (хотя первое слагаемое и не равно нулю).

#theorem[
  Если $alpha>=beta$, то существует точно одно такое порядковое число $gamma$,
  что $alpha=beta+gamma$.
]
<th-ordinal-subtraction-existence>

#proof[
  Пусть $overline(A)=alpha$, $B$ — отрезок в $A$ типа $beta$ или $B=A$, и
  $gamma=overline(A-B)$. Очевидно, $alpha=beta+gamma$. Для доказательства
  единственности $gamma$ предположим, что $beta+gamma_1=beta+gamma_2$. Из
  @eq-ordinal-addition-right-strict следует, что $not(gamma_1<gamma_2)$ и
  $not(gamma_2<gamma_1)$, а тогда по теореме @th-ordinal-trichotomy
  §~@sec-ordinal-numbers $gamma_1=gamma_2$.
]

Отсюда с учетом @eq-ordinal-addition-positive-increment получаем, что для того
чтобы уравнение $alpha=beta+x$ имело решение, необходимо и достаточно, чтобы
$alpha>=beta$. В то же время уравнение $alpha=x+beta$ не всегда имеет решение,
например, $omega!=x+2$ для любого порядкового числа $x$.

Теорема @th-ordinal-subtraction-existence дает возможность ввести следующее
определение:

#ix("Разность", sub: "порядковых чисел")_Разностью_ порядковых чисел $alpha$ и
$beta$ ($alpha>=beta$) называется такое единственное число $gamma$, что
$alpha=beta+gamma$. Это число обозначается $alpha-beta$. Таким образом,

#math.equation(block: true, numbering: "(1)", $alpha=beta+(alpha-beta).$)
<eq-ordinal-subtraction-definition>

Например, $omega-n=omega$, поскольку $n+omega=omega$, и $omega^2-omega=omega^2$,
поскольку $omega+omega^2=omega^2$.

#ix("Закон", sub: ("монотонности", "для вычитания"))Законы монотонности для
вычитания:

#math.equation(
  block: true,
  numbering: "(1)",
  $(alpha>alpha_1) arrow (alpha-beta>alpha_1-beta),$,
)
<eq-ordinal-subtraction-minuend-monotone>

#math.equation(
  block: true,
  numbering: "(1)",
  $(beta>beta_1) arrow (alpha-beta<=alpha-beta_1),$,
)
<eq-ordinal-subtraction-subtrahend-antitone>

причем для того чтобы вычитание было выполнимым, полагаем в
@eq-ordinal-subtraction-minuend-monotone $alpha_1>=beta$ и в
@eq-ordinal-subtraction-subtrahend-antitone $alpha>=beta$.

#proof[
  Предположим, что $alpha-beta<=alpha_1-beta$. Из
  @eq-ordinal-subtraction-definition и @eq-ordinal-addition-right-strict сразу
  получаем $alpha=beta+(alpha-beta)<=beta+(alpha_1-beta)=alpha_1$, вопреки
  условию $alpha>alpha_1$.

  Предположим теперь, что $alpha-beta>alpha-beta_1$. Из
  @eq-ordinal-subtraction-definition и @eq-ordinal-addition-right-strict
  получаем $alpha=beta+(alpha-beta)>beta+(alpha-beta_1)$, вопреки условию
  $beta>beta_1$, так как это условие с учетом @eq-ordinal-addition-left-monotone
  влечет $beta+(alpha-beta_1)>=beta_1+(alpha-beta_1)=alpha$, откуда
  $alpha>alpha$.
]

Равенство $omega-2=omega-3=omega$ показывает, что знак $<=$ в
@eq-ordinal-subtraction-subtrahend-antitone нельзя заменить знаком $<$.

#ix("Закон", sub: (
  "монотонности",
  "первый",
  "для умножения порядковых чисел",
))Первый закон монотонности для умножения:

#math.equation(
  block: true,
  numbering: "(1)",
  $(alpha<beta) arrow (gamma alpha<gamma beta) quad "для" gamma>0.$,
)
<eq-ordinal-product-right-strict>

#proof[
  Если $overline(B)=beta$ и $overline(C)=gamma$, то $gamma beta$ — тип декартова
  произведения $C times B$, упорядоченного антилексикографически. Пусть
  $overline(A)=alpha$ и $A$ — отрезок в $B$. Декартово произведение $C times A$
  с антилексикографическим порядком будет отрезком в $C times B$, а это и
  доказывает @eq-ordinal-product-right-strict.
]

#ix("Закон", sub: (
  "монотонности",
  "второй",
  "для умножения порядковых чисел",
))Второй закон монотонности для умножения:

#math.equation(
  block: true,
  numbering: "(1)",
  $(alpha<=beta) arrow (alpha gamma<=beta gamma).$,
)
<eq-ordinal-product-left-monotone>

#proof[
  Рассмотрим множества $A$, $B$, $C$ типов $alpha$, $beta$, $gamma$
  соответственно и пусть $A subset B$. Тогда $A times C subset B times C$, что и
  доказывает @eq-ordinal-product-left-monotone.
]

В силу равенства $1 dot omega=2 dot omega$ знак $<=$ в
@eq-ordinal-product-left-monotone нельзя заменить знаком $<$.

Закон дистрибутивности умножения относительно вычитания:

#math.equation(
  block: true,
  numbering: "(1)",
  $alpha(beta-gamma)=alpha beta-alpha gamma quad "для" beta>=gamma.$,
)
<eq-ordinal-product-subtraction>

#proof[
  Из закона дистрибутивности умножения относительно сложения
  (§~@sec-order-type-arithmetic) с учетом @eq-ordinal-subtraction-definition
  получаем $alpha beta=alpha[gamma+(beta-gamma)]=alpha gamma+alpha(beta-gamma)$,
  откуда следует @eq-ordinal-product-subtraction (по определению вычитания).
]

Докажем теперь теорему о делении порядковых чисел.

#theorem[
  Если $beta$ — порядковое число $>0$, то для каждого порядкового числа $alpha$
  существуют такие числа $gamma$ и $rho$, что

  #math.equation(
    block: true,
    numbering: "(1)",
    $alpha=beta gamma+rho quad "и" quad rho<beta,$,
  )
  <eq-ordinal-division-remainder>

  причем $gamma$ и $rho$ определяются однозначно.
]
<th-ordinal-division>

#proof[
  Так как $1<=beta$, то $alpha<=beta alpha$ в силу
  @eq-ordinal-product-left-monotone. Если $alpha=beta alpha$, то достаточно
  взять $gamma=alpha$ и $rho=0$. Поэтому предположим, что $alpha<beta alpha$.

  Произведение $beta alpha$ есть тип множества $B times A$, где
  $overline(B)=beta$, $overline(A)=alpha$. Так как $alpha<beta alpha$, то это
  множество содержит отрезок $O(⟨b,a⟩)$ типа $alpha$. Так как

  $ ⟨y,x⟩ in O(⟨b,a⟩) equiv {(x prec a) or [(x=a) and (y prec b)]}, $

  то

  $ O(⟨b,a⟩)=(B times O_A lr((a))) union (O_B lr((b)) times {a}), $

  причем каждый элемент первого слагаемого предшествует каждому элементу второго
  слагаемого. Первое слагаемое имеет тип
  $beta dot overline(O_A lr((a)))=beta gamma$, второе — тип
  $overline(O_B lr((b)))=rho$, а потому $alpha=beta gamma+rho$, где
  $gamma<alpha$, $rho<beta$. Таким образом, числа $gamma$ и $rho$,
  удовлетворяющие условию @eq-ordinal-division-remainder, существуют.

  Для доказательства единственности предположим, что

  #math.equation(
    block: true,
    numbering: "(1)",
    $beta gamma+rho=beta gamma_1+rho_1, quad rho<beta, quad rho_1<beta.$,
  )
  <eq-ordinal-division-two-solutions>

  Если $gamma>gamma_1$, то $gamma=gamma_1+(gamma-gamma_1)$ и

  #math.equation(
    block: true,
    numbering: "(1)",
    $beta gamma+rho=beta[gamma_1+(gamma-gamma_1)]+rho=beta gamma_1+beta(gamma-gamma_1)+rho.$,
  )
  <eq-ordinal-division-expansion>

  Так как $gamma-gamma_1>=1$, то по @eq-ordinal-product-right-strict

  #math.equation(block: true, numbering: "(1)", $beta(gamma-gamma_1)>=beta.$)
  <eq-ordinal-division-positive-quotient-difference>

  В силу @eq-ordinal-division-two-solutions и @eq-ordinal-division-expansion

  $ beta gamma_1+rho_1>=beta gamma_1+beta(gamma-gamma_1), $

  откуда в силу @eq-ordinal-division-positive-quotient-difference

  #math.equation(
    block: true,
    numbering: "(1)",
    $beta gamma_1+rho_1>=beta gamma_1+beta.$,
  )
  <eq-ordinal-division-contradiction-bound>

  Так как $beta>rho_1$, то по @eq-ordinal-addition-right-strict
  $beta gamma_1+beta>beta gamma_1+rho_1$, и из
  @eq-ordinal-division-contradiction-bound следует
  $beta gamma_1+rho_1>beta gamma_1+rho_1$.

  Итак, предположение $gamma>gamma_1$ привело к противоречию. Аналогично к
  противоречию приведет предположение $gamma_1>gamma$. Следовательно,
  $gamma_1=gamma$. Тогда из @eq-ordinal-division-two-solutions получаем
  $beta gamma+rho=beta gamma+rho_1$, откуда в силу
  @eq-ordinal-addition-right-strict $rho=rho_1$. Теорема @th-ordinal-division
  полностью доказана.
]

Число $gamma$ называется #ix("Частное", sub: "порядкового числа")_частным_, а
$rho$ — #ix("Остаток", sub: "порядкового числа")_остатком_.

Из теоремы @th-ordinal-division следует _алгоритм Евклида для порядковых чисел_.

#theorem[
  Для любых отличных от нуля порядковых чисел $alpha_0$ и $alpha_1$ существуют
  такие натуральное число $n>=1$ и последовательности
  $alpha_2,dots,alpha_n,beta_1,dots,beta_n$, что
  $alpha_1>alpha_2>dots>alpha_n>0$ и

  $
    alpha_0=alpha_1 beta_1+alpha_2, quad alpha_1=alpha_2 beta_2+alpha_3, dots, \
    alpha_(n-2)=alpha_(n-1) beta_(n-1)+alpha_n, quad alpha_(n-1)=alpha_n beta_n.
  $
]
<th-ordinal-euclidean-algorithm>

#proof[
  Согласно теореме @th-ordinal-division и теореме об определении по индукции,
  найдутся такие бесконечные последовательности $phi$ и $psi$, что

  $ phi_0=alpha_0, quad phi_1=alpha_1, quad psi_0=psi_1=1 $

  и для $j>=1$

  $
    phi_(j-1)=phi_j psi_(j+1)+phi_(j+1) quad "и" quad phi_(j+1)<phi_j,
    quad "если" phi_j!=0, \
    phi_(j+1)=psi_(j+1)=0, quad "если" phi_j=0.
  $

  Так как не существует бесконечно убывающей последовательности порядковых
  чисел, то начиная с некоторого места, все $phi_j$ равны нулю. Пусть
  $n prime=least_j (phi_j=0)$. Очевидно, $n prime>0$, ибо по условию $phi_0$ и
  $phi_1$ отличны от нуля. Для доказательства теоремы достаточно взять
  $n=n prime-1$, $alpha_j=phi_j$ для $2<=j<n prime$ и $beta_j=psi_(j+1)$ для
  $1<=j<=n$.
]

Выведем теперь несколько формул, в которых встречается операция взятия предела
(см. §~@sec-transfinite-sequences). Пусть $lambda$ — ненулевое предельное число,
а $phi$ — возрастающая $lambda$-последовательность. Тогда

#math.equation(
  block: true,
  numbering: "(1)",
  $lim_(xi<lambda) [alpha+phi(xi)]=alpha+lim_(xi<lambda) phi(xi).$,
)
<eq-ordinal-addition-continuous-right>

#proof[
  Обозначим $beta=lim_(xi<lambda) phi(xi)$. Если $xi<lambda$, то $phi(xi)<beta$
  и потому $alpha+phi(xi)<alpha+beta$. Пусть $zeta<alpha+beta$. Покажем, что
  существует такое число $xi<lambda$, что $zeta<alpha+phi(xi)$. Если
  $zeta<alpha$, то $zeta<alpha+phi(0)$. Если же $zeta>=alpha$, то
  $zeta=alpha+(zeta-alpha)$ и $zeta-alpha<(alpha+beta)-alpha=beta$. Отсюда
  $zeta-alpha<phi(xi)$ для некоторого $xi<lambda$, а поэтому
  $zeta<alpha+phi(xi)$. Таким образом, порядковое число $alpha+beta$ —
  наименьшее порядковое число, превышающее $alpha+phi(xi)$ для всех $xi<lambda$,
  и равенство @eq-ordinal-addition-continuous-right доказано.
]

При $alpha>0$ также

#math.equation(
  block: true,
  numbering: "(1)",
  $lim_(xi<lambda) [alpha dot phi(xi)]=alpha dot lim_(xi<lambda) phi(xi).$,
)
<eq-ordinal-product-continuous-right>

#proof[
  Обозначим $beta=lim_(xi<lambda) phi(xi)$, тогда $phi(xi)<beta$ для $xi<lambda$
  и потому $alpha dot phi(xi)<alpha dot beta$. Пусть $zeta<alpha dot beta$. По
  теореме @th-ordinal-division существуют такие порядковые числа $gamma$ и
  $rho$, что $zeta=alpha gamma+rho$ и $rho<alpha$. Если $gamma>=beta$, то
  $zeta>=alpha beta+rho>=alpha beta$, что противоречит выбору числа $zeta$.
  Следовательно, $gamma<beta$, откуда $gamma<=phi(xi)$ для некоторого
  $xi<lambda$. Тогда

  $
    zeta<=alpha dot phi(xi)+rho<=alpha dot phi(xi)+alpha
    =alpha dot [phi(xi)+1]
  $

  и

  $ zeta<=alpha dot phi(xi+1), $

  поскольку функция $phi$ по условию возрастает. Так как $lambda$ — предельное
  число, то $xi+1<lambda$, и неравенство $zeta<=alpha dot phi(xi+1)$ означает,
  что $zeta$ не больше некоторого числа вида $alpha dot phi(eta)$, где
  $eta<lambda$. Значит, $alpha beta$ — наименьшее порядковое число, превышающее
  $alpha dot phi(eta)$ для всех $eta<lambda$, и равенство
  @eq-ordinal-product-continuous-right доказано.
]

*Замечания.* Полагая $phi(xi)=xi$, получаем из @eq-ordinal-addition-right-strict
и @eq-ordinal-addition-continuous-right, что _функция $s(xi)=alpha+xi$
возрастает и непрерывна_ (на множестве $W(beta)$ для каждого $beta$). Из
@eq-ordinal-product-right-strict и @eq-ordinal-product-continuous-right следует,
что теми же свойствами при $alpha>0$ обладает функция $p(xi)=alpha dot xi$. В
силу теоремы @th-normal-sequence-fixed-point §~@sec-transfinite-sequences для
функций $s$ и $p$ существуют критические порядковые числа. Для $s$ таким числом
будет $xi=alpha dot omega$ и вообще каждое число вида $alpha dot omega+rho$, где
$rho$ — произвольное порядковое число. В самом деле,

$
  s(alpha dot omega+rho)=alpha+alpha dot omega+rho
  =alpha(1+omega)+rho=alpha dot omega+rho.
$

Критическим числом для $p$ будет, например, $lim_(n<omega) alpha^n$, где
$alpha^n=underbrace(alpha dot alpha dots alpha, n)$. Все критические числа
функции $p$ мы опишем в следующем параграфе.

=== Упражнения#footnote[Большой материал, связанный с этими упражнениями, можно
  найти в книгах Серпинского, в частности см. @bib:Sierpinski1965.]

+ Верно ли, что $lim [phi(xi)+psi(xi)]=lim phi(xi)+lim psi(xi)$?
+ Верно ли, что $lim [phi(xi) dot alpha]=[lim phi(xi)] dot alpha$?
+ Доказать, что если $alpha_1+beta_1=alpha+beta$ и $beta_1>beta$, то
  $alpha_1<alpha$.
+ Показать, что для произвольного $alpha$ существует только конечное число таких
  $beta$, что уравнение $alpha=xi+beta$ разрешимо относительно $xi$ (каждое из
  таких $beta$ называется #ix("Остаток", sub: "порядкового числа")_остатком
  числа $alpha$_).
+ Показать, что если последовательность $phi$ возрастает,
  $alpha=lim_(xi<lambda) phi(xi)$, $lambda>0$ и $alpha=phi(xi)+rho(xi)$, то
  существует такое $mu<lambda$, что функция $rho(xi)$ постоянна для
  $mu<xi<lambda$ и равна наименьшему ненулевому остатку числа
  $alpha$#footnote[См. #ix(
      "Гоборский",
      kind: "names",
    )Гоборский @bib:Hoborski1921.].
