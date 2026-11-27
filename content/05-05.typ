#import "statements.typ": fresh-par
#import "statements.typ": example
#import "statements.typ": definition, proof, statement, theorem
#import "indexing.typ": ix
#import "02-defs.typ": all, some

#block(breakable: false)[
  == Неравенства между кардинальными числами. Теорема Кантора—Бернштейна и ее обобщения <sec-cardinal-inequalities>
  #ix("Кантор", kind: "names", target: <sec-cardinal-inequalities>)

  Введем отношение «меньше» для кардинальных чисел#footnote[

    Более глубокое изложение проблематики, затронутой в
    §~@sec-cardinal-inequalities, см. #ix("Тарский", kind: "names")Тарский
    @bib:Tarski1949, особенно гл.~1, 2 и 17.
  ].

  #ix("Неравенство между кардинальными числами")
  #ix("Отношение", sub: "«не больше» для кардинальных чисел")
  #definition(numbered: false)[
    Кардинальное число $frak(m)$ _не больше_ кардинального числа $frak(n)$,
    т.~е.
    $ frak(m) <= frak(n), $
    если каждое множество мощности $frak(m)$ равномощно некоторому подмножеству
    множества мощности $frak(n)$.
  ] <def-cardinal-comparison>
]

#fresh-par[
  Если $frak(m) <= frak(n)$ и $frak(m) != frak(n)$, то говорят, что $frak(m)$
  _меньше_ $frak(n)$ (или $frak(n)$ _больше_ $frak(m)$), и записывают это в виде
  $frak(m) < frak(n)$ (или $frak(n) > frak(m)$). Например,
]
#math.equation(
  block: true,
  numbering: "(1)",
  $n < frak(a),$,
) <eq-finite-below-countable>
#math.equation(
  block: true,
  numbering: "(1)",
  $frak(m) < 2^frak(m).$,
) <eq-cantor-cardinal-inequality>
Для доказательства @eq-cantor-cardinal-inequality заметим, что
$frak(m) <= 2^frak(m)$, потому что множество $A$ мощности $frak(m)$ равномощно
части множества $2^A$, составленной из всех одноэлементных множеств. Вместе с
тем $frak(m) != 2^frak(m)$ в силу теоремы~@thm-cantor-power-set
§~@sec-scale-of-cardinals.

#theorem(choice: true)[
  Если функция $f$ определена на множестве $X$ и $f^1 lr((X)) = Y$, то
  $overline(overline(Y)) <= overline(overline(X))$.
] <thm-image-cardinality-bound>
#proof[
  Множеством уровня функции мы назвали множество всех тех элементов из $X$, на
  которых $f$ принимает одинаковое значение (гл.~@chapter-axioms,
  §~@sec-images-preimages). Таким образом, каждое множество уровня имеет вид
  $ W_y = {x in X: f(x) = y}. $
  Так как все множества уровня попарно не пересекаются и непусты, то, согласно
  аксиоме выбора#footnote[
    На тот факт, что при доказательстве теоремы~@thm-image-cardinality-bound
    необходимо использовать какую-то новую аксиому, указал Б.~#ix(
      "Леви Б.",
      kind: "names",
    )Леви @bib:Levi1902 еще до того, как #ix("Цермело", kind: "names")Цермело
    сформулировал свою систему аксиом, содержащую аксиому выбора.
  ], существует множество $A$, содержащее точно по одному элементу из каждого
  множества уровня. Следовательно, $A$ равномощно множеству множеств уровня и,
  значит, множеству $f^1 lr((X))$. Поскольку $A$ — подмножество множества $X$,
  отсюда следует, что $overline(overline(Y)) <= overline(overline(X))$.
]

*Пример.* Проекция плоского множества $Q$ на произвольную прямую имеет мощность
$<= overline(overline(Q))$. Множества уровня здесь — произведения $Q inter L$,
где $L$ — прямая, параллельная направлению проектирования.

#metadata((kind: "passage")) <pg-surjective-cardinal-comparison>
*Замечание.* Мы пишем $frak(m) <=^* frak(n)$, если $frak(m)=0$ или если (каждое)
множество мощности $frak(m)$ является образом (каждого) множества мощности
$frak(n)$#footnote[
  #ix("Тарский", kind: "names") Тарский исследовал свойства отношения $<=^*$ без
  помощи аксиомы выбора. См. #ix("Тарский", kind: "names")Тарский и #ix(
    "Линденбаум",
    kind: "names",
  )Линденбаум @bib:Tarski1926.
]. Из теоремы~@thm-image-cardinality-bound легко следует, что
${frak(m) <= frak(n)} equiv {frak(m) <=^* frak(n)}$. При доказательстве этой
эквивалентности используется аксиома выбора, без которой не удается доказать
даже такого интуитивно очевидного утверждения, что условия
$frak(m) <=^* frak(n)$ и $frak(n) < frak(m)$ несовместны#footnote[
  #ix("Серпинский", kind: "names") #ix("Леви А.", kind: "names") См. Серпинский
  @bib:Sierpinski1947c и А.~Леви @bib:Levy1960a.
]. Отношение $<=$ обладает свойствами, известными нам из арифметики:
#math.equation(
  block: true,
  numbering: "(1)",
  $(frak(m) <= frak(n)) and (frak(n) <= frak(p)) arrow (frak(m) <= frak(p)),$,
) <eq-cardinal-order-transitive>
#math.equation(
  block: true,
  numbering: "(1)",
  $(frak(m) <= frak(n)) arrow (frak(m)+frak(p) <= frak(n)+frak(p)),$,
) <eq-cardinal-addition-monotone>
#math.equation(
  block: true,
  numbering: "(1)",
  $(frak(m) <= frak(n)) arrow (frak(m) dot frak(p) <= frak(n) dot frak(p)),$,
) <eq-cardinal-product-monotone>
#math.equation(
  block: true,
  numbering: "(1)",
  $(frak(m) <= frak(n)) arrow (frak(m)^frak(p) <= frak(n)^frak(p)),$,
) <eq-cardinal-power-base-monotone>
#math.equation(
  block: true,
  numbering: "(1)",
  $(frak(m) <= frak(n)) arrow (frak(p)^frak(m) <= frak(p)^frak(n)) quad (frak(p)>0).$,
) <eq-cardinal-power-exponent-monotone>
Свойство @eq-cardinal-order-transitive означает транзитивность, а
@eq-cardinal-addition-monotone–@eq-cardinal-power-exponent-monotone —
монотонность сложения, умножения и возведения в степень.

Докажем, например, утверждение @eq-cardinal-order-transitive. Пусть $A$, $B$ и
$C$ — множества мощностей $frak(m)$, $frak(n)$ и $frak(p)$ соответственно. По
условию $A$ равномощно части $B_1$ множества $B$, а $B$ равномощно части $C_1$
множества $C$. Пусть функции $f$ и $g$ устанавливают равномощности $A tilde B_1$
и $B tilde C_1$. Суперпозиция $g compose f$ взаимно однозначно отображает $A$ на
часть множества $C_1$ и потому $frak(m) <= frak(p)$.

Для отношения $<$ законы монотонности уже неверны. Например, $2 < frak(a)$, но
$2+frak(a)=frak(a)+frak(a)=frak(a) dot frak(a)=2frak(a)$. Аналогично $2<3$, но
$2^frak(a)=3^frak(a)$ (см. §~@sec-countable-continuum-properties).

#ix("Законы", sub: "сокращения") #ix("Правила сокращения") Законы, обратные
законам @eq-cardinal-addition-monotone–@eq-cardinal-power-exponent-monotone,
называются в арифметике натуральных чисел _правилами сокращения_ для отношения
$<=$ и соответственно операций сложения, умножения и возведения в степень. Как
известно, для арифметики они верны (если предположить, что $frak(p)>1$). В
арифметике произвольных кардинальных чисел все эти правила ложны: достаточно,
например, взять $frak(m)=2$, $frak(n)=3$ и $frak(p)=frak(a)$.

Зато правила сокращения для отношения $<$ и операций сложения, умножения и
возведения в степень верны. Доказательство их можно легко получить из следующего
закона трихотомии, который будет доказан (с помощью аксиомы выбора) в
гл.~@chapter-cardinal-arithmetic:

_Для произвольных кардинальных чисел $frak(m)$ и $frak(n)$ либо
$frak(m) <= frak(n)$, либо $frak(n) <= frak(m)$_#footnote[
  #ix("Тарский", kind: "names")
  Тарский @bib:Tarski1924 показал, что правила сокращения для отношения $<$ не
  только следуют из закона трихотомии, но просто эквивалентны ему в
  аксиоматической теории множеств без аксиомы выбора. Эквивалентны они также и
  этой аксиоме. См. гл.~@chapter-cardinal-arithmetic,
  §~@sec-cardinal-laws-choice.
].

В оставшейся части этого параграфа обсудим проблему асимметрии отношения $<$.
Эта проблема исследовалась еще Кантором (однако ему не удалось решить ее до
конца) и положила начало целому ряду интересных исследований. Асимметрия
отношения $<$ равносильна утверждению #math.equation(
  block: true,
  numbering: n => "(I)",
  $(frak(m) <= frak(n)) and (frak(n) <= frak(m)) arrow (frak(m)=frak(n)).$,
) <eq-cardinal-antisymmetry>
#counter(math.equation).update(n => n - 1)
В самом деле, если верно @eq-cardinal-antisymmetry, то ни для каких $frak(m)$ и
$frak(n)$ не может одновременно быть $frak(m)<frak(n)$ и $frak(n)<frak(m)$, так
как тогда было бы $frak(m)=frak(n)$. Обратно, если отношение $<$ асимметрично и
удовлетворяется посылка импликации @eq-cardinal-antisymmetry, то должно быть
$frak(m)=frak(n)$, так как в противном случае оба знака $<=$ в посылке
импликации можно было бы заменить на $<$ вопреки предполагаемой асимметрии
отношения $<$. Для доказательства утверждения @eq-cardinal-antisymmetry докажем
сначала более общую теорему#footnote[
  #ix("Банах", kind: "names") См. Банах @bib:Banach1924.
].

#theorem[
  Если $A$ и $B$ — множества, функции $f in B^A$ и $g in A^B$ взаимно
  однозначны, то $A$ и $B$ можно так представить в виде сумм непересекающихся
  множеств $A=A_1 union A_2$, $B=B_1 union B_2$, что
  $ f^1 lr((A_1)) = B_1 quad "и" quad g^1 lr((B_2)) = A_2. $
] <thm-banach-decomposition>
#proof[
  #ix("Элемент", sub: "продолжаемый")
  Назовем элемент $a in A$ _продолжаемым_, если $a in g^1 lr((B))$ и
  $g^c lr((a)) in f^1 lr((A))$. Для продолжаемого элемента $a$ положим
  $a^* = f^c lr((g^c lr((a))))$ и назовем $a^*$ _продолжением_ элемента $a$.
  #ix("Продолжение", sub: "элемента")

  Построим максимальную последовательность продолжений элемента $a$. Обозначим
  через $n(a)$ такое наибольшее натуральное число (если оно существует), что
  найдется последовательность длины $n(a)$, образованная из $a$ и всех его
  продолжений. Если же такого числа нет, т.~е. для каждого натурального $k$
  существует последовательность из $k$ членов, состоящая из продолжений элемента
  $a$, положим $n(a)=N$. Последовательность, заданная формулами
  $
    phi_0 lr((a))=a, quad phi_(j+1) lr((a))=phi_j lr((a))^*
    quad "для" quad j+1 in n(a),
  $
  и будет искомой максимальной последовательностью продолжений элемента $a$.
  Если элемент $a$ непродолжаем, положим $n(a)=1$ и $phi_0 lr((a))=a$. Если
  $n(a)$ — конечное число, обозначим
  $ s(a)=phi_(n(a)-1) lr((a)). $
  Обозначим теперь
  $
    A_2={a in A: n(a)=N or (s(a) in g^1 lr((B))) and
      (g^c lr((s(a))) in.not f^1 lr((A)))},
  $
  $ A_1=A-A_2, quad B_1=f^1 lr((A_1)), quad B_2=B-B_1. $
  Для доказательства теоремы достаточно показать, что $g^1 lr((B_2))=A_2$, т.~е.
  #math.equation(
    block: true,
    numbering: "(1)",
    $b in B_2 arrow g(b) in A_2,$,
  ) <eq-banach-forward>
  #math.equation(
    block: true,
    numbering: "(1)",
    $A_2 subset g^1 lr((B_2)).$,
  ) <eq-banach-reverse>
  Для доказательства импликации @eq-banach-forward возьмем $b in B_2$, тогда
  $b in.not f^1 lr((A_1))$. Пусть $a=g(b)$. Если $b in.not f^1 lr((A))$, то
  элемент $a$ непродолжаем, значит, $s(a)=a$ и по определению $a in A_2$. Если
  $b in f^1 lr((A))$, то $b in f^1 lr((A_2))$, и тогда $b=f(a')$, где
  $a' in A_2$. Очевидно, что $a'=f^c lr((g^c lr((a))))$, т.~е. $a'=a^*$, откуда
  $a^* in A_2$. Если $a^*$ имеет бесконечную последовательность продолжений, то
  и $a$ имеет такую последовательность и, значит, $a in A_2$. В противном случае
  $s(a^*)=s(a)$ и снова $a in A_2$.

  Докажем включение @eq-banach-reverse. Возьмем $a in A_2$. Если элемент $a$
  продолжаем, то $a=g(f(a^*))$. Если при этом $n(a)$ — конечное число, то
  $s(a)=s(a^*)$ и потому $a^* in A_2$. То же верно в случае $n(a)=N$, так как
  $a^*$ тогда имеет бесконечную последовательность продолжений. Поэтому в обоих
  случаях $a^* in.not A_1$, $f(a^*) in.not f^1 lr((A_1))$ и, следовательно,
  $f(a^*) in B_2$, откуда $a=g(f(a^*)) in g^1 lr((B_2))$. Если элемент $a$
  непродолжаем, то $s(a)=a$, а так как $a in A_2$, то $a in g^1 lr((B))$. Если
  бы элемент $a$ принадлежал $g^1 lr((B_1))$, то по определению множества $B_1$
  он имел бы вид $g(f(a'))$, т.~е. был бы продолжаемым вопреки предположению.
  Поэтому $a in g^1 lr((B_2))$, что и требовалось доказать.
]

#ix("Кантор", kind: "names") #ix("Бернштейн", kind: "names")
#ix("Теорема", sub: "Кантора—Бернштейна (Шрёдера—Бернштейна)")
В качестве следствия докажем _теорему Кантора—Бернштейна_#footnote[
  Теорема Кантора—Бернштейна называется еще _теоремой #ix(
    "Шрёдер",
    kind: "names",
  )Шрёдера—Бернштейна_. Первое корректное доказательство этой теоремы
  принадлежит #ix("Бернштейн", kind: "names")Бернштейну. Оно опубликовано в
  книге #ix("Борель", kind: "names")Бореля @bib:Borel1898. См. также #ix(
    "Кёниг Ю.",
    kind: "names",
  )Кёниг @bib:Konig1906.
]. #theorem[
  Если $frak(m) <= frak(n)$ и $frak(n) <= frak(m)$, то $frak(m)=frak(n)$.
] <thm-cantor-bernstein>
#proof[
  Пусть $overline(overline(A))=frak(m)$ и $overline(overline(B))=frak(n)$. Так
  как $frak(m) <= frak(n)$, то существует взаимно однозначная функция $f$,
  отображающая $A$ на часть множества $B$. Так как $frak(n) <= frak(m)$, то
  существует взаимно однозначная функция $g$, отображающая $B$ на часть
  множества $A$. По теореме~@thm-banach-decomposition множества $A$ и $B$ можно
  представить в виде $A=A_1 union A_2$ и $B=B_1 union B_2$, где $A_1$ и $A_2$, а
  также $B_1$ и $B_2$ не пересекаются и $f^1 lr((A_1))=B_1$,
  $g^1 lr((B_2))=A_2$. Значит, $A_1 tilde B_1$ и $A_2 tilde B_2$, откуда
  $A tilde B$.
]

Теорему #ix("Кантор", kind: "names")Кантора—Бернштейна можно обобщить. Пусть $R$
— отношение эквивалентности в семействе $2^A$, обладающее следующими свойствами:
#math.equation(
  block: true,
  numbering: "(1)",
  $X R Y arrow some_(f in Y^X) [ (f "— взаимно однозначная функция") and
    all_(Z subset X) (Z R f^1 lr((Z))) ],$,
) <eq-banach-equivalence-restriction>
#math.equation(
  block: true,
  numbering: "(1)",
  $(X_1 inter X_2=0=Y_1 inter Y_2) and (X_1 R Y_1) and (X_2 R Y_2)
  arrow (X_1 union X_2) R (Y_1 union Y_2).$,
) <eq-banach-equivalence-union>

#theorem(note: [
  Теорема~@thm-banach-generalized-bernstein и приведенные ниже примеры
  принадлежат #ix("Банах", kind: "names")Банаху @bib:Banach1924.
])[
  Если отношение эквивалентности $R$ с полем $2^A$ удовлетворяет условиям
  @eq-banach-equivalence-restriction и @eq-banach-equivalence-union для любых
  подмножеств множества $A$ и если $X$ находится в отношении $R$ к некоторому
  подмножеству множества $Y$, а $Y$ находится в отношении $R$ к некоторому
  подмножеству множества $X$, то $X R Y$.
] <thm-banach-generalized-bernstein>
#proof[
  Пусть $X R Y_1$, где $Y_1 subset Y$, и $Y R X_1$, где $X_1 subset X$. Согласно
  @eq-banach-equivalence-restriction, существуют такие взаимно однозначные
  функции $f$ и $g$, что $f$ отображает $X$ в $Y_1$ и $Z R f^1 lr((Z))$ для
  каждого $Z subset X$, а $g$ отображает $Y$ в $X_1$ и $T R g^1 lr((T))$ для
  каждого $T subset Y$. По теореме~@thm-banach-decomposition существуют такие
  разбиения $X=X' union X''$, $Y=Y' union Y''$ на непересекающиеся множества,
  что $Y'=f^1 lr((X'))$ и $X''=g^1 lr((Y''))$. Так как $X' subset X$, то
  $X' R f^1 lr((X'))$, т.~е. $X' R Y'$. Аналогично $X'' R Y''$. Тогда из
  @eq-banach-equivalence-union следует, что $X R Y$, и теорема доказана.
]

Приведем два примера отношений, удовлетворяющих условиям
@eq-banach-equivalence-restriction и @eq-banach-equivalence-union.

#example[
  _Отношение равномощности_ между подмножествами множества $A$.
  Теорема~@thm-banach-generalized-bernstein для этого отношения совпадает с
  теоремой Кантора—Бернштейна.
] <example-banach-equinumerosity>

#ix("Множества", sub: "эквивалентные для конечного разбиения")
#ix(
  "множества X и Y эквивалентны относительно конечного разбиения",
  kind: "symbols",
  display: [$X tilde_("fin") Y$ — множества $X$ и $Y$ эквивалентны относительно
    конечного разбиения],
)
#example(aside: true)[
  Пусть $A=cal(E)^n$. Два множества $X$ и $Y$, содержащиеся в $A$, называют
  _эквивалентными относительно конечного разбиения_ и записывают
  $X tilde_("fin") Y$, если существуют натуральное число $k$ и
  последовательности $X_0,dots,X_(k-1)$ и $Y_0,dots,Y_(k-1)$, для которых
  $ X=union.big_(j<k) X_j, quad Y=union.big_(j<k) Y_j, $
  $ X_i inter X_j=0=Y_i inter Y_j, quad 0<=i<j<k, $
  причем множества $X_i$ и $Y_i$ изометричны при $i<k$.
] <example-finite-equidecomposition>

#theorem[
  Отношение $tilde_("fin")$ обладает свойствами
  @eq-banach-equivalence-restriction и @eq-banach-equivalence-union и является
  отношением эквивалентности с полем $2^A$.
] <thm-finite-equidecomposition>
Доказательство мы опускаем. #text[♯]

Докажем еще одну теорему об отображениях, обобщающую (как и
теорема~@thm-banach-decomposition) теорему #ix(
  "Кантор",
  kind: "names",
)Кантора—#ix("Бернштейн", kind: "names")Бернштейна.
#ix("Теорема", sub: "о среднем значении")
#theorem(title: [о среднем значении], note: [
  #ix("Тарский", kind: "names") #ix("Линденбаум", kind: "names") См. Тарский и
  Линденбаум @bib:Tarski1926, стр.~303.
])[
  Пусть $A$, $B$, $C$, $A'$, $B'$ — такие множества, что $A supset C supset B$,
  $A' supset B'$, $A tilde A'$ и $B tilde B'$. Тогда существует такое множество
  $C'$, что $A' supset C' supset B'$ и $C tilde C'$.
] <thm-cardinal-intermediate-value>
#proof[
  Достаточно показать, что существует функция $h$, отображающая $A$ в $A'$ и
  такая, что #math.equation(
    block: true,
    numbering: "(1)",
    $"сужение" h|_C "взаимно однозначно",$,
  ) <eq-intermediate-injective>
  #math.equation(
    block: true,
    numbering: "(1)",
    $h^1 lr((C)) supset B'.$,
  ) <eq-intermediate-cover>
  Действительно, если $h$ обладает этими свойствами, то искомым множеством $C'$
  будет $h^1 lr((C))$. Положим
  $
    h(x)=cases(
      f(x) & "для" x in A-X,
      g^c lr((x)) & "для" x in X,
    ),
  $
  где $X$ — (пока) произвольное подмножество множества $B$, а $f$ и $g$ — такие
  взаимно однозначные функции, что $f^1 lr((A))=A'$ и $g^1 lr((B'))=B$. Так
  определенная функция $h$ обладает свойством @eq-intermediate-injective, если
  #math.equation(
    block: true,
    numbering: "(1)",
    $g^(-1) lr((X)) inter f^1 lr((C-X))=0.$,
  ) <eq-intermediate-disjoint>
  В самом деле, при выполнении этого условия $h(x') != h(x'')$ для всех
  $x' in X$ и $x'' in C-X$. Функция $h$ обладает свойством
  @eq-intermediate-cover, если, кроме @eq-intermediate-disjoint, еще
  #math.equation(
    block: true,
    numbering: "(1)",
    $g^(-1) lr((X)) union f^1 lr((C-X)) supset B',$,
  ) <eq-intermediate-images-cover>
  так как $h^1 lr((C))=h^1 lr((X)) union h^1 lr((C-X))
  =g^(-1) lr((X)) union f^1 lr((C-X))$. Оба условия @eq-intermediate-disjoint и
  @eq-intermediate-images-cover выполняются, если #math.equation(
    block: true,
    numbering: "(1)",
    $g^1 lr((B'-f^1 lr((C-X))))=X.$,
  ) <eq-intermediate-fixed-point>
  Для завершения доказательства достаточно показать, что существует множество
  $X subset B$, удовлетворяющее @eq-intermediate-fixed-point. Для этого
  обозначим $F(X)=g^1 lr((B'-f^1 lr((C-X))))$ и заметим, что
  $ X_1 subset X_2 subset B arrow F(X_1) subset F(X_2) subset B. $
  #ix("Функция", sub: "монотонная")
  Функция $F$, отображающая $2^B$ в $2^B$ и удовлетворяющая этому условию,
  называется _монотонной функцией_ подмножеств множества $B$. Итак, осталось
  доказать следующую лемму.
]

#statement([Лемма])[
  Для каждой монотонной функции подмножеств данного множества $B$ существует
  такое множество $X$, что $F(X)=X$.
] <lemma-monotone-power-set-fixed-point>
Построим это множество $X$. Пусть
$ K={X subset B: F(X) subset X}. $
Семейство $K$ непусто, поскольку $B in K$. Покажем, что множество
$X_0=inter.big_(X in K) X$ удовлетворяет условию $F(X_0)=X_0$. В самом деле,
$X in K arrow X_0 subset X$, а тогда в силу монотонности
$X in K arrow F(X_0) subset F(X) subset X$. Отсюда $F(X_0) subset X$ для каждого
$X in K$ и потому $F(X_0) subset inter.big_(X in K) X=X_0$. Таким образом,
$F(X_0) subset X_0$. Но из монотонности следует еще, что
$F(F(X_0)) subset F(X_0)$ и, значит, $F(X_0) in K$, откуда $X_0 subset F(X_0)$.
Поэтому $F(X_0)=X_0$, что и требовалось доказать.

Теорема #ix("Кантор", kind: "names")Кантора—#ix(
  "Бернштейн",
  kind: "names",
)Бернштейна вытекает из теоремы о среднем значении. В самом деле, если
$frak(m) <= frak(n)$, то существуют такие множества $X$, $Y$, что
$overline(overline(X))=frak(m)$, $overline(overline(Y))=frak(n)$ и $X subset Y$.
Если, кроме того, предположить, что $frak(n) <= frak(m)$, то $X$ содержит
подмножество $Z$ мощности $frak(n)$. Полагая в
теореме~@thm-cardinal-intermediate-value $A'=B'=B=Z$, $A=Y$ и $C=X$, получаем
такое множество $C'$, что $A' supset C' supset B'$ и $C tilde C'$. Поэтому
$C'=Z$ и $C' tilde X$, т.~е. $Z tilde X$. Так как
$overline(overline(Z))=frak(n)$, получаем $frak(m)=frak(n)$.

*Упражнения*

#enum[
  Кардинальное число $frak(n)$ _поглощает_ $frak(m)$, если
  $frak(m)+frak(n)=frak(n)$. Показать, что
  #enum(numbering: "a)")[
    $frak(n)$ поглощает $frak(m)$ тогда и только тогда, когда
    $frak(a) dot frak(m) <= frak(n)$;
  ][
    если $frak(n)$ поглощает $frak(m)$, то и каждое число, большее $frak(n)$,
    поглощает $frak(m)$;
  ][
    $frak(n)$ поглощает $frak(m)$ тогда и только тогда, когда оно поглощает
    $k dot frak(m)$ ($k in N$, $k>0$);
  ][
    (Тарский) $frak(n)$ поглощает $frak(m)$ тогда и только тогда, когда оно
    поглощает $frak(a) dot frak(m)$.
  ]
][
  Доказать без помощи аксиомы выбора, что
  $frak(m) <= frak(a) equiv frak(m) <=^* frak(a)$.
][
  (Тарский) Доказать без помощи аксиомы выбора, что
  $not (2^frak(m) <=^* frak(m))$.
][
  Показать, что $2^frak(m) >= frak(a) arrow 2^frak(m) >= 2^frak(a)$.
][
  Показать, что замкнутый круг $T$ эквивалентен относительно конечного разбиения
  сумме $T union F$, где $F$ — произвольный отрезок, не пересекающийся с $T$.
]
