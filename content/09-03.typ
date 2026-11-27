#import "statements.typ": fresh-par
#import "statements.typ": corollary, definition, ed-note, proof, theorem
#import "indexing.typ": ix

== Измеримость кардинальных чисел <sec-measurable-cardinals>

#ix("Абстрактная теория меры")_Абстрактная теория меры_ возникла в связи с
измерением площадей подмножеств евклидовой плоскости. Обсуждение этой
проблемы#footnote[Эта проблема была сформулирована #ix(
    "Банах",
    kind: "names",
  )Банахом. См. Банах и #ix("Куратовский К.", kind: "names")Куратовский
  @bib:Banach1929.] привело к новой гипотезе о существовании некоторых
кардинальных чисел, намного более сильной, чем гипотеза существования, связанная
с классификацией Мало.

#definition(numbered: false)[
  #ix("Кардинальное число", sub: "измеримое")Кардинальное число $frak(m)$
  называется _измеримым_, если для любого множества $A$ мощности $frak(m)$
  булева алгебра $2^A$ содержит $sigma$-аддитивный простой идеал $bold(I)$, для
  которого $union.big_(Y in bold(I)) Y = A$.
] <def-measurable-cardinal>

#fresh-par[
  Другую формулировку этого определения дает
]

#theorem[
  Для того чтобы кардинальное число $frak(m)$ было измеримым, необходимо и
  достаточно, чтобы существовали множество $A$ мощности $frak(m)$ и функция $f$,
  определенная на всех элементах семейства $2^A$ и принимающая значения $0$ или
  $1$ и такая, что

  #enum(
    numbering: "(I)",
    [
      $f(A) = 1$,
    ],
    [
      $f({a}) = 0$ для $a in A$,
    ],
    [
      если $X_n$ — последовательность попарно непересекающихся подмножеств из
      $A$, то
      $ f(lr(union.big_(n=0)^infinity X_n)) = sum_(n=0)^infinity f(X_n). $
    ],
  )


] <th-measurable-cardinal-zero-one-measure>

#proof[
  Пусть $bold(I)$ — такой $sigma$-аддитивный простой идеал алгебры $2^A$, что
  $union.big_(Y in bold(I)) Y = A$, и пусть $f(X) = 0$, если $X in bold(I)$, и
  $f(X) = 1$, если $X in.not bold(I)$. Условие (I) следует из того, что
  $A in.not bold(I)$, условие (II) — из того, что каждое одноэлементное
  множество содержится в некотором $Y in bold(I)$. Если $X_n$ —
  последовательность непересекающихся подмножеств из $A$ и $X_n in bold(I)$ для
  всех $n$, то условие (III) выполняется, ибо $union.big X_n in bold(I)$ в силу
  $sigma$-аддитивности идеала $bold(I)$ и $f(X_n) = 0$ для всех $n$. Если же
  $X_(n_0) in.not bold(I)$ для некоторого $n_0$, то $A - X_(n_0) in bold(I)$,
  поскольку $X_(n_0) inter (A - X_(n_0)) = 0 in bold(I)$. Так как
  $X_n inter X_(n_0) = 0$, то $X_n in bold(I)$ для $n != n_0$, а так как
  $union.big_(n=0)^infinity X_n in.not bold(I)$, то левая и правая части
  равенства в условии (III) равны $1$.

  Обратно, пусть $f$ — функция, удовлетворяющая условиям (I)–(III). Обозначим
  $bold(I) = {X subset A: f(X) = 0}$. Из условия (I) следует, что
  $A in.not bold(I)$, и значит, $bold(I) != 2^A$. Если $Y subset X in bold(I)$,
  то $f(Y) = 0$, поскольку $0 = f(X) = f(Y union (X - Y)) = f(Y) + f(X - Y)$.
  Если $X_1 in bold(I)$ и $X_2 in bold(I)$, то
  $
    f(X_1 union X_2) & = f((X_1 - X_2) union (X_2 - X_1) union (X_1 inter X_2)) = \
                     & = f(X_1 - X_2) + f(X_2 - X_1) + f(X_1 inter X_2) = 0,
  $
  так как каждое из множеств $X_1 - X_2$, $X_2 - X_1$, $X_1 inter X_2$
  принадлежит $bold(I)$. Следовательно, $bold(I)$ — идеал.

  Пусть $Z in.not bold(I)$. Чтобы доказать, что идеал $bold(I)$ прост,
  достаточно показать, что $A - Z in bold(I)$. Представив $A$ в виде
  $Z union (A - Z)$, получим, согласно условию (III), $f(A) = f(Z) + f(A - Z)$,
  откуда $f(A - Z) = 0$, т.~е. $A - Z in bold(I)$.

  Условие (II) дает
  $ union.big_(Y in bold(I)) Y supset union.big_(a in A) {a} = A, $
  и остается показать, что идеал $bold(I)$ $sigma$-аддитивен. Для этого
  предположим, что $X_n in bold(I)$ для $n in N$. Так как
  $
    union.big_(n=0)^infinity X_n
    = union.big_(n=0)^infinity (X_n - union.big_(k < n) X_k)
    = union.big_(n=0)^infinity X'_n
  $
  и каждое из множеств $X'_n$ принадлежит $bold(I)$ и $X'_n inter X'_m = 0$ для
  $n != m$, то, согласно условию (III),
  $ f(lr(union.big_(n=0)^infinity X'_n)) = sum_(n=0)^infinity f(X'_n) = 0, $
  следовательно,
  $
    union.big_(n=0)^infinity X'_n in bold(I), quad "или" quad union.big_(n=0)^infinity X_n in bold(I).
  $
]

#ix("Мера", sub: "σ-аддитивная нуль — единичная")Функция, удовлетворяющая
условиям (II) и (III), называется _$sigma$-аддитивной нуль — единичной мерой_,
определенной на $A$. Если она удовлетворяет еще условию (I), то ее называют #ix(
  "Мера",
  sub: ("σ-аддитивная нуль — единичная", "нетривиальная"),
)#ix("Функция", sub: "нетривиальная")_нетривиальной_. Вместо «$sigma$-аддитивная
нуль — единичная мера» мы будем в дальнейшем говорить просто «мера», так как
других мер мы рассматривать не будем. Если $bold(I)$ — идеал в $2^A$ и все
элементы некоторого множества $X$, где $A - X in bold(I)$, обладают некоторым
свойством $W$, то говорят, что _почти все_ элементы из $A$ обладают свойством
$W$. Аналогично, если функция определена на множестве $X$, где
$A - X in bold(I)$, то говорят, что она определена #ix(
  "Функция",
  sub: "определенная почти всюду",
)_почти всюду_.#ed-note[В издании в обоих местах стоит $X in.not bold(I)$. Для
  простого идеала это эквивалентно условию $A - X in bold(I)$. Для произвольного
  идеала требуется последнее условие: например, относительно идеала конечных
  подмножеств $N$ и множество четных чисел, и его дополнение не принадлежат
  идеалу.]

#theorem[
  Если $frak(n) <= frak(m)$ и $frak(m)$ неизмеримо, то и $frak(n)$ неизмеримо.
] <th-nonmeasurability-downward>

#proof[
  Пусть $A subset B$, $overline(overline(A)) = frak(n)$,
  $overline(overline(B)) = frak(m)$ и $f$ — мера на $A$. Продолжив $f$ на $2^B$,
  полагая $g(X) = f(A inter X)$, получим меру на $B$. По условию мера $g$
  тривиальна. Тогда $g(B) = 0$ и тем более $g(X) = 0$ для всех $X subset B$.
  Следовательно, $g(A) = f(A) = 0$.
]

Очевидно, что кардинальное число $aleph_0$ неизмеримо. По теореме
@th-nonmeasurability-downward неизмеримые числа образуют «отрезок» в классе всех
бесконечных кардинальных чисел. Следующие теоремы дают некоторую информацию о
величине этого отрезка.

#ix("Идеал", sub: "m-аддитивный", display: [$frak(m)$-аддитивный])Идеал
$bold(I)$ называется _$frak(m)$-аддитивным_, если
$union.big_(Y in bold(R)) Y in bold(I)$ для каждого семейства
$bold(R) subset bold(I)$ мощности $frak(m)$.

#theorem(choice: true)[
  Если $bold(I)$ есть #ix("Идеал", sub: "σ-аддитивный")$sigma$-аддитивный
  простой идеал в $2^A$ и $union.big_(Y in bold(I)) Y = A$, а $frak(m)$ —
  неизмеримое кардинальное число, то идеал $bold(I)$
  $frak(m)$-аддитивен#footnote[См. #ix(
      "Улам",
      kind: "names",
    )Улам @bib:Ulam1930.].
] <th-nonmeasurable-ideal-additivity>

#proof[
  Пусть $overline(overline(M)) = frak(m)$ и $F in bold(I)^M$. Мы должны
  показать, что $union.big_(m in M) F(m) in bold(I)$. Предположим сначала, что
  $F(m_1) inter F(m_2) = 0$ для $m_1 != m_2$. Зададим семейство
  $bold(J) subset 2^M$, полагая
  $ Z in bold(J) equiv union.big_(m in Z) F(m) in bold(I). $
  Семейство $bold(J)$ будет идеалом в $2^M$. Действительно, если
  $Z_1 in bold(J)$ и $Z_2 in bold(J)$, то
  $ union.big_(m in Z_1) F(m) union union.big_(m in Z_2) F(m) in bold(I). $
  Следовательно, $union.big_(m in Z_1 union Z_2) F(m) in bold(I)$, откуда
  $Z_1 union Z_2 in bold(J)$. Если $Z_1 subset Z_2 in bold(J)$, то
  $ union.big_(m in Z_1) F(m) subset union.big_(m in Z_2) F(m) in bold(I), $
  поэтому $union.big_(m in Z_1) F(m) in bold(I)$ и $Z_1 in bold(J)$.

  Покажем теперь, что
  $(Z_1 inter Z_2 = 0) arrow.r [(Z_1 in bold(J)) or (Z_2 in bold(J))]$. Пусть
  $Z_1 inter Z_2 = 0$. Так как $F(m_1) inter F(m_2) = 0$ для $m_1 != m_2$, то
  $
    [union.big_(m in Z_1) F(m)] inter [union.big_(m in Z_2) F(m)] = 0 in bold(I)
  $
  и потому одно из множеств $union.big_(m in Z_i) F(m)$, $i = 1,2$, принадлежит
  $bold(I)$ и, следовательно, одно из множеств $Z_i$, $i = 1,2$, принадлежит
  $bold(J)$.

  Далее, идеал $bold(J)$ $sigma$-аддитивен. Действительно, если $Z_n in bold(J)$
  для $n in N$, то $union.big_(m in Z_n) F(m) in bold(I)$ для $n in N$ и потому
  $union.big_(n in N) union.big_(m in Z_n) F(m) in bold(I)$, откуда
  $union.big_n Z_n in bold(J)$.

  Наконец, покажем, что $union.big_(Y in bold(J)) Y = M$. По предположению
  $F(m) in bold(I)$, поэтому $union.big_(n in {m}) F(n) in bold(I)$, откуда
  ${m} in bold(J)$. Так как
  $M = union.big_(m in M) {m} subset union.big_(Y in bold(J)) Y$, то отсюда
  следует, что $union.big_(Y in bold(J)) Y = M$.

  Если идеал $bold(J)$ отличается от $2^M$, то он $sigma$-аддитивен и прост и
  для него $union.big_(Y in bold(J)) Y = M$. Тогда число $overline(overline(M))$
  измеримо вопреки условию. Значит, $M in bold(J)$ и
  $union.big_(m in M) F(m) in bold(I)$.

  Общий случай (когда мы не предполагаем, что $F(m_1) inter F(m_2) = 0$ для
  $m_1 != m_2$) можно свести к рассмотренному.

  В самом деле, пусть $<=$ — отношение, вполне упорядочивающее $M$, и пусть
  $F'(m) = F(m) - union.big_(n < m) F(n)$. Тогда $F'(m_1) inter F'(m_2) = 0$ для
  $m_1 != m_2$. Таким образом, $union.big_(m in M) F'(m) in bold(I)$, и теорема
  доказана, так как $union.big_(m in M) F'(m) = union.big_(m in M) F(m)$.
]

#corollary(choice: true)[
  Если $overline(overline(M))$ неизмеримо и на $M$ определена функция $frak(f)$,
  значения которой $frak(f)_m$ для всех $m in M$ неизмеримы, то сумма
  $sum_(m in M) frak(f)_m$ неизмерима.
] <cor-sum-nonmeasurable-cardinals>

#proof[
  Если $overline(overline(A)) = sum_(m in M) frak(f)_m$, то
  $A = union.big_(m in M) A_m$, где $overline(overline(A_m)) = frak(f)_m$ и
  $A_(m_1) inter A_(m_2) = 0$ для $m_1 != m_2$. Сужение меры $f$ на подмножество
  $A_m$ будет мерой на $A_m$, которая должна быть тривиальной. Поэтому
  $f(A_m) = 0$ для $m in M$ и тогда по теореме
  @th-nonmeasurable-ideal-additivity $f(A) = 0$.
]

#theorem(choice: true)[
  Если кардинальное число $frak(m)$ неизмеримо, то и $2^frak(m)$ также
  неизмеримо#footnote[См. #ix("Улам", kind: "names")Улам @bib:Ulam1930[стр. 146,
      теорема 1].].
] <th-power-nonmeasurable-cardinal>

#proof[
  Если $frak(m)$ конечно, то $2^frak(m)$ конечно и неизмеримо. Предположим, что
  $2^frak(m)$ измеримо, и пусть $frak(m) = aleph_alpha$,
  $A = {0,1}^(W(omega_alpha))$, т.~е. $A$ — множество последовательностей типа
  $omega_alpha$, составленных из $0$ и $1$. Пусть $bold(I)$ будет
  $sigma$-аддитивным простым идеалом в $2^A$ и $union.big_(Y in bold(I)) Y = A$.

  Для каждого $xi < omega_alpha$ множество $A$ можно представить в виде
  $A_xi^((0)) union A_xi^((1))$, где $A_xi^((i)) = {phi in A: phi_xi = i}$.
  Ясно, что $A_xi^((0)) inter A_xi^((1)) = 0$, и поэтому либо $A_xi^((0))$, либо
  $A_xi^((1))$ принадлежит идеалу $bold(I)$. Пусть $i_xi$ — то из чисел $0$ или
  $1$, для которого $A_xi^((i_xi)) in bold(I)$.

  Из теоремы @th-nonmeasurable-ideal-additivity следует, что
  $union.big_(xi < omega_alpha) A_xi^((i_xi)) in bold(I)$. Тогда
  $inter.big_(xi < omega_alpha) A_xi^((1-i_xi)) in.not bold(I)$, что невозможно,
  так как это произведение содержит ровно один элемент — такую
  последовательность $phi$, что $phi_xi = 1 - i_xi$ для $xi < omega_alpha$, а
  каждое одноэлементное множество принадлежит $bold(I)$.
]

#corollary(choice: true)[
  Каждое кардинальное число, меньшее первого сильно недостижимого числа,
  неизмеримо#footnote[Этот результат принадлежит #ix("Улам", kind: "names")Уламу
    и #ix(
      "Тарский",
      kind: "names",
    )Тарскому (см. Улам @bib:Ulam1930[стр. 150]).].
] <cor-below-first-inaccessible-nonmeasurable>

#corollary(choice: true)[
  Первое измеримое число сильно недостижимо.
] <cor-first-measurable-strong-inaccessible>

Следствия @cor-below-first-inaccessible-nonmeasurable и
@cor-first-measurable-strong-inaccessible непосредственно получаются из
следствия @cor-sum-nonmeasurable-cardinals и теоремы
@th-power-nonmeasurable-cardinal.
