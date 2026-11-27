#import "statements.typ": exercise-numbers
#import "indexing.typ": ix
#import "statements.typ": proof
#import "equations.typ": subequation
#let Int = math.op("Int")
#let Fr = math.op("Fr")

== Применение алгебры множеств к топологии <sec-set-algebra-topology>

#ix("Топология")Для иллюстрации применения развитого в предыдущих параграфах
исчисления в других отраслях математики рассмотрим здесь аксиомы общей топологии
и выведем из них, используя алгебру множеств, некоторые
следствия#footnote[Развитое в этом параграфе топологическое исчисление подробно
  описано в монографии #ix("Куратовский К.", kind: "names")Куратовского
  @bib:Kuratowski1966[гл. I]. Дальнейшие исследования этого исчисления,
  проведенные алгебраическими средствами, см. #ix(
    "Маккинси",
    kind: "names",
  )Маккинси и #ix("Тарский", kind: "names")Тарский @bib:McKinsey1944.

  В §~@sec-set-algebra-topology мы используем не только аксиомы I, A, B, C, но и
  аксиомы @eq-closure-union–@eq-closure-empty. Однако все приведенные ниже
  теоремы можно вывести из полной системы аксиом теории множеств, данной в
  гл.~@chapter-axioms, трактуя аксиомы @eq-closure-union–@eq-closure-empty как
  условия, наложенные на операцию замыкания.].

#ix("Пространство")#ix("Точка", sub: "топологического пространства")#ix(
  "Замыкание",
)#ix("замыкание", kind: "symbols", display: [$overline(A)$, $A^-$ — замыкание
  множества
  $A$])В общей топологии объектом исследования является непустое множество $1$,
называемое _пространством_, элементы которого называются _точками_. Каждому
подмножеству $A$ множества $1$ соответствует множество $overline(A)$, называемое
_замыканием_ множества $A$, также содержащееся в $1$.

#ix("Топологическое пространство")Пространство $1$ называется _топологическим
пространством_, если для него выполняются аксиомы (см. также
стр.~@pg-topology-by-closed-sets)

#math.equation(
  block: true,
  numbering: "(1)",
  $
    overline(A union B) = overline(A) union overline(B),
  $,
) <eq-closure-union>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    overline(overline(A)) = overline(A),
  $,
) <eq-closure-idempotence>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    A subset overline(A),
  $,
) <eq-closure-extensivity>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    overline(0) = 0.
  $,
) <eq-closure-empty>

#metadata((kind: "passage")) <pg-plane-limit-point>
#ix("Точка", sub: "предельная")
♯ Аксиомы @eq-closure-union–@eq-closure-empty выполняются, например, когда $1$
является множеством точек плоскости, а операция замыкания $overline(A)$ состоит
в добавлении к $A$ всех предельных точек этого множества, т.~е. таких точек $p$,
что произвольный круг с центром в $p$ содержит по крайней мере одну точку
множества $A$, отличную от $p$. Такую интерпретацию системы аксиом
@eq-closure-union–@eq-closure-empty будем в дальнейшем называть _естественной
интерпретацией_. ♯

Покажем, как из аксиом @eq-closure-union–@eq-closure-empty, пользуясь только
законами алгебры множеств, можно вывести различные свойства операции замыкания.

Имеем

#math.equation(
  block: true,
  numbering: "(1)",
  $
    1 = overline(1).
  $,
) <eq-closure-universe>

Действительно, для каждого $A$ верно $overline(A) subset 1$, а аксиома
@eq-closure-extensivity дает $1 subset overline(1)$.

Далее

#math.equation(
  block: true,
  numbering: "(1)",
  $
    overline(A) - overline(B) subset overline(A - B).
  $,
) <eq-closure-difference-inclusion>

Действительно, из $B union (A - B) = A union B$ по аксиоме @eq-closure-union
получаем $overline(B) union overline(A - B) = overline(A) union overline(B)$.
Отсюда $overline(A) subset overline(B) union overline(A - B)$ и, таким образом,
$
  overline(A) - overline(B)
  subset (overline(B) union overline(A - B)) - overline(B)
  = overline(A - B) - overline(B) subset overline(A - B).
$

Докажем импликацию

#math.equation(
  block: true,
  numbering: "(1)",
  $
    (A subset B) arrow.r (overline(A) subset overline(B)).
  $,
) <eq-closure-monotonicity>

Включение $A subset B$ эквивалентно равенству $A union B = B$, откуда по аксиоме
@eq-closure-union получаем $overline(A) union overline(B) = overline(B)$, а
значит, $overline(A) subset overline(B)$ (ср. §~@sec-inclusion-empty-set,
формула @eq-inclusion-union-intersection).

#math.equation(
  block: true,
  numbering: "(1)",
  $
    overline(A inter B) subset overline(A) inter overline(B).
  $,
) <eq-closure-intersection-inclusion>

В самом деле, поскольку $A inter B subset A$ и $A inter B subset B$, то в силу
@eq-closure-monotonicity $overline(A inter B) subset overline(A)$ и
$overline(A inter B) subset overline(B)$. Перемножая эти включения и учитывая
закон идемпотентности (§~@sec-set-operation-laws, формула @eq-sets-idempotence),
получаем @eq-closure-intersection-inclusion.

#math.equation(
  block: true,
  numbering: "(1)",
  $
    "Если" A = overline(A) "и" B = overline(B), "то"
    overline(A inter B) = A inter B.
  $,
) <eq-closed-intersection>

В самом деле, $A inter B subset overline(A inter B)$, согласно аксиоме
@eq-closure-extensivity, а
$overline(A inter B) subset overline(A) inter overline(B) = A inter B$, согласно
@eq-closure-intersection-inclusion и условию теоремы. Поэтому
$overline(A inter B) = A inter B$.

#metadata((kind: "passage")) <pg-closed-set>
#ix("Множество", sub: "замкнутое")Множество, совпадающее со своим замыканием,
называется _замкнутым_. Утверждение @eq-closed-intersection означает, что
произведение двух замкнутых множеств замкнуто, а формула @eq-closure-union~— что
сумма двух замкнутых множеств замкнута.

#ix("Множество", sub: "открытое")Дополнение замкнутого множества называется
_открытым_ множеством.

Из законов де Моргана следует, что сумма и произведение двух открытых множеств
открыты.

♯ При естественной интерпретации аксиом @eq-closure-union–@eq-closure-empty
_замкнутые множества~— это те, которые содержат все свои предельные точки_.
Открытые множества обладают следующим характерным свойством: если точка $p$
принадлежит открытому множеству $A$, то существует круг с центром в $p$,
полностью содержащийся в $A$. ♯

#ix("Множества", sub: "внутренность")#ix(
  "внутренность",
  kind: "symbols",
  display: [$Int(A)$ — внутренность множества $A$],
)Множество#footnote[Вместо $overline(A)$ иногда нам удобнее будет писать $A^-$.
  #ix("замыкание", kind: "symbols", display: [$overline(A)$, $A^-$ — замыкание
    множества $A$])]
$ Int(A) = 1 - overline(1 - A) = A^(c-c) $
будем называть _внутренностью_ множества $A$. Внутренность произвольного
множества, очевидно, открыта.

♯ При естественной интерпретации аксиом @eq-closure-union–@eq-closure-empty
множество $Int(A)$ состоит из всех таких точек $p$, для которых существует круг
с центром в $p$, полностью содержащийся в $A$. ♯

Докажем, что

#math.equation(
  block: true,
  numbering: "(1)",
  $
    Int(A) subset A.
  $,
) <eq-interior-inclusion>

Из аксиомы @eq-closure-extensivity получаем $A^c subset A^(c-)$, откуда,
используя формулу @eq-complement-antitonicity §~@sec-universe-complement, имеем
$ 1 - A^(c-) subset 1 - A^c, $
или
$ A^(c-c) subset A^(c c) = A. $

Из @eq-interior-inclusion, в частности, вытекает, что
$Int(Int(A)) subset Int(A)$. Это утверждение можно усилить. На самом деле
справедливо равенство

#math.equation(
  block: true,
  numbering: "(1)",
  $
    Int(Int(A)) = Int(A).
  $,
) <eq-interior-idempotence>

Действительно, из определения $Int(A)$ следует, что
$
  Int(A) = A^(c-c), quad Int(Int(A)) = [Int(A)]^(c-c)
  = [A^(c-c)]^(c-c).
$

Так как двойное применение операции дополнения можно опускать (закон двойного
дополнения), то
$ Int(Int(A)) = A^(c--c), $
а так как по аксиоме @eq-closure-idempotence $A^(c--) = A^(c-)$, то
$ Int(Int(A)) = A^(c-c) = Int(A). $

Докажем теперь, что

#math.equation(
  block: true,
  numbering: "(1)",
  $
    Int(A inter B) = Int(A) inter Int(B).
  $,
) <eq-interior-intersection>

По закону де Моргана имеем
$ (A inter B)^(c-c) = (A^c union B^c)^(-c). $

Применяя аксиому @eq-closure-union, получаем
$ Int(A inter B) = (A inter B)^(c-c) = (A^(c-) union B^(c-))^c, $
и, применяя второй закон де Моргана, заключаем, что
$ Int(A inter B) = A^(c-c) inter B^(c-c) = Int(A) inter Int(B). $

Из @eq-interior-intersection легко следует

#math.equation(
  block: true,
  numbering: "(1)",
  $
    A subset B arrow.r Int(A) subset Int(B).
  $,
) <eq-interior-monotonicity>

В самом деле, $A subset B$ равнозначно $A inter B = A$, откуда
$ Int(A) = Int(A inter B) = Int(A) inter Int(B) subset Int(B). $

Верна также формула

#math.equation(
  block: true,
  numbering: "(1)",
  $
    overline(Int(overline(Int(A)))) = overline(Int(A)).
  $,
) <eq-closure-interior-idempotence>

Действительно, согласно @eq-interior-inclusion,
$ Int(overline(Int(A))) subset overline(Int(A)), $
откуда, используя @eq-closure-monotonicity и аксиому @eq-closure-idempotence,
получаем

#subequation(
  base: <eq-closure-interior-idempotence>,
  sub: 1,
  $
    overline(Int(overline(Int(A)))) subset overline(Int(A)).
  $,
) <eq-closure-interior-idempotence-forward>

С другой стороны, в силу @eq-interior-idempotence, @eq-closure-extensivity и
@eq-interior-monotonicity
$ Int(A) = Int(Int(A)) subset Int(overline(Int(A))), $
откуда с учетом @eq-closure-monotonicity имеем

#subequation(
  base: <eq-closure-interior-idempotence>,
  sub: 2,
  $
    overline(Int(A)) subset overline(Int(overline(Int(A)))).
  $,
) <eq-closure-interior-idempotence-backward>

Выполнение включений @eq-closure-interior-idempotence-forward и
@eq-closure-interior-idempotence-backward одновременно означает справедливость
равенства @eq-closure-interior-idempotence.

Заменяя $Int(A)$ в @eq-closure-interior-idempotence на $A^(c-c)$, получаем

#math.equation(
  block: true,
  numbering: "(1)",
  $
    A^(c-c-c-c-) = A^(c-c-).
  $,
) <eq-complement-closure-reduction>

Подставляя $A^c$ вместо $A$ и применяя закон двойного дополнения,
находим#footnote[
  Формулу @eq-closure-complement-reduction доказал #ix(
    "Куратовский К.",
    kind: "names",
  )Куратовский @bib:Kuratowski1922b.]

#math.equation(
  block: true,
  numbering: "(1)",
  $
    A^(-c-c-c-) = A^(-c-).
  $,
) <eq-closure-complement-reduction>

Формулы @eq-complement-closure-reduction и @eq-closure-complement-reduction
показывают, что если к произвольному множеству применять поочередно операции
дополнения и замыкания, то получится только конечное число различных множеств.

Начав с операции дополнения, получим
$
  A, quad A^c, quad A^(c-), quad A^(c-c), quad A^(c-c-),
  quad A^(c-c-c), quad A^(c-c-c-), quad A^(c-c-c-c).
$

Следующим множеством было бы $A^(c-c-c-c-)$, но оно, согласно
@eq-complement-closure-reduction, совпадает с уже имеющимся множеством
$A^(c-c-)$.

Если же начнем с операции замыкания, то получим
$
  A, quad A^-, quad A^(-c), quad A^(-c-), quad A^(-c-c),
  quad A^(-c-c-), quad A^(-c-c-c).
$

Следующим множеством было бы $A^(-c-c-c-)$, но оно, согласно
@eq-closure-complement-reduction, совпадает с множеством $A^(-c-)$.

Таким образом, применяя операции дополнения и замыкания к произвольному
множеству $A$, можно получить не более 14 различных множеств.

В §~@sec-boolean-algebras нам потребуются утверждения @eq-interior-separation и
@eq-closed-union-interior.

#math.equation(
  block: true,
  numbering: "(1)",
  $
    "Если" B = X^(-c-), "то" Int [overline(Int(A - B)) inter B] = 0.
  $,
) <eq-interior-separation>

#proof[
  Очевидно, что $A - B subset B^c$, откуда в силу @eq-interior-monotonicity и
  @eq-closure-monotonicity
  $
    Int [overline(Int(A - B)) inter B]
    subset Int [overline(Int(B^c)) inter B].
  $

  Поэтому достаточно доказать, что
  $ Int [overline(Int(B^c)) inter B] = 0. $

  Так как $overline(Int(B^c)) = B^(c c-c-) = B^(-c-)
  = X^(-c--c-) = X^(-c-c-)$, то в силу @eq-interior-intersection,
  @eq-closure-complement-reduction и @eq-interior-inclusion
  $
    Int [overline(Int(B^c)) inter B] & = Int [overline(Int(B^c))] inter Int(B) = \
                                     & = X^(-c-c-c-c) inter B^(c-c) = X^(-c-c) inter B^(c-c)
                                       = B^c inter B^(c-c) = 0.
  $
]

#math.equation(
  block: true,
  numbering: "(1)",
  $
    "Если" A = overline(A) "или" B = overline(B), "то"
    overline(Int(A)) union overline(Int(B)) = overline(Int(A union B)).
  $,
) <eq-closed-union-interior>

#proof[
  Согласно @eq-interior-monotonicity, $Int(A) subset Int(A union B)$ и
  $Int(B) subset Int(A union B)$; значит,
  $Int(A) union Int(B) subset Int(A union B)$. Замыкая обе части этого включения
  и учитывая @eq-closure-union и @eq-closure-monotonicity, получаем

  #subequation(
    base: <eq-closed-union-interior>,
    sub: 1,
    $
      overline(Int(A)) union overline(Int(B)) subset overline(Int(A union B)).
    $,
  ) <eq-closed-union-interior-forward>

  Для доказательства обратного включения рассмотрим равенство
  $ A union B union [1 - (A union B)] = 1, $
  из которого следует (по аксиоме @eq-closure-extensivity)
  $ A union B union overline(1 - (A union B)) = 1, $
  откуда
  $ B union overline(1 - (A union B)) supset 1 - A. $

  Применяя операцию замыкания к обеим частям этого включения и учитывая, что
  $overline(B) = B$, находим
  $ B union overline(1 - (A union B)) supset overline(1 - A), $
  откуда
  $ [1 - overline(1 - A)] union B union overline(1 - (A union B)) = 1, $
  или
  $ Int(A) union B union overline(1 - (A union B)) = 1. $

  Из последнего равенства следует
  $ Int(A) union overline(1 - (A union B)) supset 1 - B $
  и, значит,
  $ overline(Int(A)) union overline(1 - (A union B)) supset overline(1 - B). $

  Прибавляя к обеим частям множество $1 - overline(1 - B) = Int(B)$, имеем
  $ overline(Int(A)) union Int(B) union overline(1 - (A union B)) = 1, $
  откуда
  $
    overline(Int(A)) union Int(B) supset 1 - overline(1 - (A union B))
    = Int(A union B).
  $

  Замыкая обе части и пользуясь аксиомами @eq-closure-union и
  @eq-closure-extensivity, получаем

  #subequation(
    base: <eq-closed-union-interior>,
    sub: 2,
    $
      overline(Int(A)) union overline(Int(B)) supset overline(Int(A union B)).
    $,
  ) <eq-closed-union-interior-backward>

  Выполнение включений @eq-closed-union-interior-forward и
  @eq-closed-union-interior-backward одновременно доказывает утверждение
  @eq-closed-union-interior.
]

=== Упражнения

#set enum(numbering: exercise-numbers.with((:)))

+ Доказать, что если множество $A$ открыто, то для произвольного $X$
  $ overline(A inter overline(X)) = overline(A inter X). $
+ #ix("Множества", sub: "граница")#ix(
    "граница",
    kind: "symbols",
    display: [$Fr(A)$ — граница множества $A$],
  )Определим $Fr(A) = overline(A) inter overline(1 - A)$ (_граница_ множества
  $A$). Доказать, что a) (А.~#ix("Стоун А.", kind: "names")Стоун)
  $Fr(A union B) union Fr(A inter B)
  union [Fr(A) inter Fr(B)] = Fr(A) union Fr(B)$, b)
  $Fr(A) = (A inter overline(1 - A)) union (overline(A) - A)$, c)
  $A union Fr(A) = overline(A)$, d) $Fr(Int(A)) subset Fr(A)$, e)
  $overline(Int(Fr(A))) = overline(A inter Int(Fr(A)))
  = overline(Int(Fr(A)) - A)$.
+ #ix("Множество", sub: "граничное")#ix(
    "Множество",
    sub: "нигде не плотное",
  )Множество $A$ назовем _граничным_, если $overline(1 - A) = 1$. Множество $A$
  называется _нигде не плотным_, если $overline(A)$~— граничное.

  Доказать, что a) сумма граничного множества и нигде не плотного является
  граничным множеством, b) сумма двух нигде не плотных множеств нигде не плотна,
  c) для того чтобы множество $Fr(A)$ было нигде не плотным, необходимо и
  достаточно, чтобы $A$ было суммой открытого и нигде не плотного множеств.
+ #metadata("exercise") <ex-singletons-closed>
  Пусть $1$~— пространство, в котором, кроме аксиом
  @eq-closure-union–@eq-closure-empty, выполняется еще равенство
  $ overline({p}) = {p} $
  (через ${p}$ обозначено множество, содержащее единственный элемент $p$).

  #ix("Точка", sub: "предельная")#ix(
    "производная",
    kind: "symbols",
    display: [$A'$ — производная множества $A$],
  )Говорят, что точка $p$~— _предельная точка_ множества $A$, если
  $p in overline(A - {p})$ (для плоскости это эквивалентно условию
  $p = lim_(n -> infinity) p_n$, где $p_n in A - {p}$, т.~е. условию,
  приведенному на стр.~@pg-plane-limit-point). Обозначим через $A'$ множество
  всех предельных точек множества $A$ и будем называть его _производной_.
  Доказать, что
  $
    (A union B)' = A' union B', quad A' - B' subset (A - B)', \
    A'' subset A', quad overline(A) = A union A',
    quad overline(A') = A'.
  $
+ #ix("Множество", sub: ("плотное", "в себе"))Пусть $1$~— такое же пространство,
  как в упражнении~@ex-singletons-closed. Множество $A$ называется _плотным в
  себе_, если $A subset A'$.

  Доказать, что a) если пространство $1$ плотно в себе, то и каждое его открытое
  множество плотно в себе, b) если множества $A$ и $1 - A$ граничны, то
  пространство $1$ плотно в себе, c) множества $Int(Fr(A))$ и
  $A inter Int(Fr(A))$ плотны в себе.
+ #metadata("exercise") <ex-iseki-closure>
  #ix("Исеки", kind: "names") (Исеки) Условия
  @eq-closure-union–@eq-closure-extensivity эквивалентны условию
  $ A union overline(A) union overline(overline(B)) = overline(A union B). $
