#import "statements.typ": folio
#import "indexing.typ": ix
#import "statements.typ": corollary, proof, theorem
#import "02-defs.typ": all, some

== Простейшие следствия из аксиом <sec-elementary-axiom-consequences>

Начиная с этого параграфа мы будем постоянно пользоваться системой аксиом
$Sigma^circle.small$. Теоремы, доказательство которых основано на аксиоме выбора
VI, помечены кружочком °.

#ix("Теорема", sub: "существования пары", target: <th-unordered-pair-existence>)
#theorem(title: [о существовании пары])[
  Для произвольных $a$ и $b$ существует множество, единственными элементами
  которого являются $a$ и $b$. Это множество однозначно определяется элементами
  $a$ и $b$.
]
<th-unordered-pair-existence>

#proof[
  Однозначность следует из аксиомы I, а существование из аксиомы II′.
]

Это множество, существование и единственность которого мы доказали в теореме
@th-unordered-pair-existence, называется #ix(
  "Пара",
  sub: "неупорядоченная",
)_неупорядоченной парой_ элементов $a$ и $b$ и обозначается #ix(
  "{a,b}",
  kind: "symbols",
  display: [${a,b}$ — неупорядоченная пара элементов $a$ и $b$],
)${a, b}$. Если $a = b$, то пишут просто ${a}$.

#ix("Теорема", sub: "существования суммы", target: <th-binary-union-existence>)
#theorem(title: [о существовании суммы])[
  Для произвольных множеств $A$ и $B$ существует такое множество $C$, что
  $ (x in C) equiv [(x in A) or (x in B)]. $
]
<th-binary-union-existence>

Действительно,

$ C = union.big_(X in {A, B}) X. $

Теорема @th-binary-union-existence показывает, что аксиома A
(стр.~#folio[@ax-union]) выводится из системы аксиом $Sigma$.

#ix(
  "Теорема",
  sub: "существования неупорядоченной тройки, четверки и т. д.",
  target: <th-unordered-tuples-existence>,
)
#theorem(title: [о существовании неупорядоченных троек, четверок и т.~д.])[
  Для произвольных $a, b, c, dots, m$ существуют множества: ${a, b, c}$,
  единственными элементами которого являются $a, b, c$; ${a, b, c, d}$,
  единственные элементы которого $a, b, c, d$; …; ${a, b, dots, m}$ с
  единственными элементами $a, b, dots, m$.
]
<th-unordered-tuples-existence>

Действительно,

$
  {a, b, c} = {a, b} union {c}, quad
  {a, b, c, d} = {a, b, c} union {d} quad #text[и т.~д.]
$

Множество

#math.equation(
  block: true,
  numbering: "(1)",
  $
    ⟨ a, b ⟩ = {{a}, {a, b}}
  $,
) <eq-ordered-pair-definition>

называется #ix("Пара", sub: "упорядоченная")#ix(
  "⟨a,b⟩",
  kind: "symbols",
  display: [$⟨a,b⟩$ — упорядоченная пара элементов $a$ и $b$],
)_упорядоченной парой_ с _первым элементом_ $a$ и _вторым элементом_
$b$#footnote[Такое определение упорядоченной пары было предложено #ix(
    "Куратовский К.",
    kind: "names",
  )Куратовским @bib:Kuratowski1921. См. также #ix("Винер", kind: "names")Винер
  @bib:Wiener1914.].

#theorem[
  Для того чтобы выполнялось равенство $⟨ a, b ⟩ = ⟨ c, d ⟩$, необходимо и
  достаточно, чтобы $a = c$ и $b = d$.
]
<th-ordered-pair-uniqueness>

#proof[
  Достаточность очевидна, докажем необходимость. Допустим, что
  $⟨ a, b ⟩ = ⟨ c, d ⟩$. Тогда в силу
  @eq-ordered-pair-definition

  $
    {c} in ⟨ a, b ⟩ quad #text[и] quad
    {c, d} in ⟨ a, b ⟩,
  $

  откуда

  $
    #text[(I)] quad {c} = {a} quad #text[или] quad
    #text[(II)] quad {c} = {a, b}
  $

  и

  $
    #text[(III)] quad {c, d} = {a} quad #text[или] quad
    #text[(IV)] quad {c, d} = {a, b}.
  $

  Равенство (II) выполняется только тогда, когда $a = c = b$. В этом случае
  (III) и (IV) совпадают и дают $c = d = a$. Таким образом, $a = c = d = b$, и
  теорема справедлива. Аналогично убеждаемся в истинности теоремы в случае,
  когда выполняется (III). Остается проверить случай, когда выполняются (I) и
  (IV). Тогда $c = a$ и либо $c = b$, либо $d = b$. Если $c = b$, то задача
  сводится к случаю (II). Если же $d = b$, то $a = c$, $b = d$, и теорема
  доказана.
]

#corollary(numbered: false)[Если $⟨ a, b ⟩ = ⟨ b, a ⟩$, то $a = b$.]
<cor-ordered-pair-swap>

Из аксиомы $"VI′"_Phi$ и определения множества ${x in A: Phi(x)}$ следует

#theorem[
  #math.equation(
    block: true,
    numbering: "(1)",
    $
      t in {x in A: Phi(x)} equiv [Phi(t) and (t in A)].
    $,
  ) <eq-separated-set-membership>
]
<th-separated-set-membership>

В частности, если $Phi(x) arrow.r (x in A)$ (т.~е. область определения
высказывательной функции $Phi$ ограничена множеством $A$), то

#math.equation(
  block: true,
  numbering: "(1)",
  $
    t in {x: Phi(x)} equiv Phi(t).
  $,
) <eq-comprehension-membership>

Из формулы @eq-comprehension-membership можно легко получить следующие равенства
(полагая, что области определения функций $Phi$ и $Psi$ ограничены множеством
$A$):

#math.equation(
  block: true,
  numbering: "(1)",
  $
    {x: Phi(x) or Psi(x)} = {x: Phi(x)} union {x: Psi(x)},
  $,
) <eq-comprehension-union>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    {x: Phi(x) and Psi(x)} = {x: Phi(x)} inter {x: Psi(x)},
  $,
) <eq-comprehension-intersection>
#math.equation(
  block: true,
  numbering: "(1)",
  $
    {x: not Phi(x)} = A - {x: Phi(x)}.
  $,
) <eq-comprehension-complement>

Докажем, например, @eq-comprehension-union. Для этого, применив
@eq-comprehension-membership к высказывательной функции $Phi(x) or Psi(x)$,
получим

#math.equation(
  block: true,
  numbering: "(1)",
  $
    t in {x: Phi(x) or Psi(x)} equiv [Phi(t) or Psi(t)].
  $,
) <eq-comprehension-union-proof>

Согласно @eq-comprehension-membership, имеем

$
  Phi(t) equiv t in {x: Phi(x)} quad #text[и] quad
  Psi(t) equiv t in {x: Psi(x)},
$

поэтому из @eq-comprehension-union-proof следует

$
  t in {x: Phi(x) or Psi(x)} & equiv t in {x: Phi(x)} or t in {x: Psi(x)} equiv \
                             & equiv t in {x: Phi(x)} union {x: Psi(x)}
$

что и доказывает равенство @eq-comprehension-union.

#theorem[
  Для каждого непустого семейства множеств $bold(A)$ существует единственное
  множество, составленное из тех и только тех элементов, которые принадлежат
  всем множествам семейства $bold(A)$.
]
<th-family-intersection-existence>

Это множество называется _произведением_ множеств семейства $bold(A)$ и
обозначается #ix("P(А)", kind: "symbols", display: [$P(bold(A))$,
  $inter.big_(X in bold(A)) X$ — произведение множеств семейства
  $bold(A)$])$P(bold(A))$ или $inter.big_(X in bold(A)) X$:

$
  P(bold(A)) = {x in S(bold(A)):
    all_X [(X in bold(A)) arrow.r (x in X)]}.
$

Если семейство $bold(A)$ состоит из конечного числа множеств $X_1, dots, X_n$,
то $P(bold(A)) = X_1 inter dots inter X_n$. В случае $bold(A) = 0$ операция
$P(bold(A))$ не определена.

Закончим этот параграф замечанием о так называемых _антиномиях теории множеств_.
Наивная интуиция понятия множества могла бы склонить нас к принятию аксиомы
(более сильной, чем аксиома $"VI′"_Phi$), гласящей, что для каждой
высказывательной функции $Phi$ существует множество $B$, состоящее из тех и
только тех элементов, которые удовлетворяют этой функции. Создатель теории
множеств #ix("Кантор", kind: "names")Кантор, по крайней мере в первый период
своего творчества, полагал, что именно такая аксиома истинна#footnote[См. Кантор
  @bib:Cantor1882.].

Однако очень скоро стало ясно, что так сформулированная аксиома приводит к
противоречию (_антиномии_).

Например, высказывательная функция

$ Phi(x) equiv (x #text[есть множество]) and (x in.not x) $

дает #ix("Антиномия Рассела")_антиномию #ix(
  "Рассел",
  kind: "names",
)Рассела_#footnote[Впервые эта антиномия была приведена в приложении к книге
  #ix("Фреге", kind: "names")Фреге @bib:Frege1903.].

#theorem[
  Не существует такого множества $Z$, что
  $ all_x [(x in Z) equiv Phi(x)]. $
]
<th-russell-antinomy>

#proof[
  Если бы такое множество $Z$ существовало, то была бы справедлива
  эквивалентность

  $ (x in Z) equiv (x #text[— множество]) and (x in.not x). $

  Заменяя $x$ на $Z$ и учитывая, что $Z$ — множество, мы получили бы
  противоречие $Z in Z equiv Z in.not Z$.
]

*Зависимость между аксиомами.* Выше было показано, что аксиому A #ix(
  "Аксиома",
  sub: "объемности",
)можно вывести из системы аксиом $Sigma$. Аксиома B также следует из $Sigma$,
так как $A - B = {x in A: not (x in B)}$. Аксиома C непосредственно выводится из
аксиомы II (аксиомы пустого множества) или из аксиомы V (аксиомы бесконечности).

#metadata((kind: "passage")) <pg-pairing-from-replacement>
Аксиома II′ (аксиома пары) также следует из остальных аксиом системы $Sigma$.
Действительно, пусть $bold(A)$ — семейство множеств, которому принадлежит $0$ и
по крайней мере одно непустое множество $X$. По аксиоме бесконечности такое
семейство существует. Легко проверить, что парой ${a, b}$ является множество
${Phi}''bold(A)$, где $Phi$ — высказывательная функция

$ [(x = 0) and (y = a)] or [(x != 0) and (y = b)]. $

#metadata((kind: "passage")) <pg-separation-from-replacement>
Аксиома $"VI′"_Phi$ (аксиома выделения) также зависима от остальных аксиом
системы $Sigma$. Действительно, пусть $A$ — множество, $Phi(x)$ —
высказывательная функция. Если $all_x [(x in A) arrow.r not Phi(x)]$, то аксиоме
выделения удовлетворяет пустое множество. В противном случае в $A$ существует
элемент $a$, удовлетворяющий $Phi(x)$. Обозначим через $Psi(x, y)$
высказывательную функцию $[Phi(x) and (y = x)] or
[not Phi(x) and (y = a)]$. Для каждого $x$ существует точно один элемент $y$,
удовлетворяющий $Psi(x, y)$. Этим элементом является $x$ или $a$ в зависимости
от того, истинно $Phi(x)$ или ложно. Множество ${Psi}''A$, очевидно,
удовлетворяет аксиоме $"VI′"_Phi$.

*Упражнения*

Показать, что

+ Если $X in bold(A)$, то $P(bold(A)) subset X subset S(bold(A))$.
+ $S(bold(A)_1 union bold(A)_2) = S(bold(A)_1) union S(bold(A)_2)$.
+ Если $bold(A)_1 inter bold(A)_2 != 0$, то $P(bold(A)_1 inter bold(A)_2)
  supset P(bold(A)_1) inter P(bold(A)_2)$.
