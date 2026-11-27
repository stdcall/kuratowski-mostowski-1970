#import "statements.typ": corollary, exercise-numbers, proof, theorem
#import "indexing.typ": ix

== Теорема о редукции и вторая теорема отделимости <sec-reduction-second-separation>

Пусть $bold(K)$ — произвольное семейство множеств. Говорят, что $bold(K)$
обладает #ix("Свойство редукции")_свойством редукции_, если сумму произвольных
множеств $M_1,M_2$ из $bold(K)$ можно представить в виде $Z_1 union Z_2$, где
$Z_1$ и $Z_2$ — непересекающиеся множества, принадлежащие $bold(K)$ и
содержащиеся соответственно в $M_1$ и $M_2$, т.~е.

#math.equation(
  block: true,
  numbering: "(1)",
  $
    Z_1 union Z_2 = M_1 union M_2, quad Z_1 inter Z_2 = 0, \
    Z_i subset M_i quad "для" i = 1,2.
  $,
) <eq-reduction-property>

#theorem(choice: true)[
  Семейство $bold(C)_1 = bold(C)_1 lr((N^N))$ дополнений аналитических множеств
  обладает свойством редукции#footnote[См. #ix(
      "Куратовский К.",
      kind: "names",
    )Куратовский @bib:Kuratowski1936a, #ix("Лузин Н. Н.", kind: "names")Лузин
    @bib:Luzin1927.].
] <th-coanalytic-reduction>

#proof[
  Пусть $X - M_i = R(L_i)$, $i = 1,2$, причем борелевские решета $L_1$ и $L_2$
  выбраны так, чтобы для каждого $x in X$ множество $I_(L_1) lr((x))$ имело
  последний элемент, а множество $I_(L_2) lr((x))$ не имело последнего элемента
  (см. §~@sec-sieves). Положим
  $
    Z_1 = {x: chevron.l x,x chevron.r in.not T(L_2,L_1)} inter M_1, \
    Z_2 = {x: chevron.l x,x chevron.r in.not T(L_1,L_2)} inter M_2.
  $

  Множества $Z_i$ принадлежат классу $bold(C)_1$ (см. лемму
  @lem-sieve-comparison-analytic §~@sec-sieve-constituents) и $Z_i subset M_i$
  для $i = 1,2$. Более того,
  $
    x in Z_1 equiv (x in M_1) and
    [I_(L_2) lr((x)) "не подобно никакой части" \
      "множества" I_(L_1) lr((x))], \
    x in Z_2 equiv (x in M_2) and
    [I_(L_1) lr((x)) "не подобно никакой части" \
      "множества" I_(L_2) lr((x))].
  $

  Множества $Z_1$ и $Z_2$ не пересекаются. Действительно, если бы нашлась точка
  $x in Z_1 inter Z_2$, то оба множества $I_(L_1) lr((x))$ и $I_(L_2) lr((x))$
  были бы вполне упорядоченными и ни одно из них не было бы подобно никакой
  части другого, что противоречит основным свойствам вполне упорядоченных
  множеств.

  Осталось показать, что $M_1 union M_2 subset Z_1 union Z_2$. Если
  $x in M_1 - Z_1$, то $I_(L_1) lr((x))$ вполне упорядочено, а $I_(L_2) lr((x))$
  подобно его части. Отсюда $x in M_2$ и $I_(L_1) lr((x))$ не подобно никакой
  части множества $I_(L_2) lr((x))$, так как по предположению типы множеств
  $I_(L_1) lr((x))$ и $I_(L_2) lr((x))$ различны.

  Следовательно, $x in Z_2$ и $M_1 - Z_1 subset Z_2$. Аналогично можно показать,
  что $M_2 - Z_2 subset Z_1$. Таким образом, $M_i subset Z_1 union Z_2$ для
  $i = 1,2$, и теорема доказана.
]

Свойство редукции тесно связано со вторым принципом отделимости. Говорят, что
для семейства $bold(K)$ выполняется #ix("Второй принцип отделимости")_второй
принцип отделимости_, если для двух произвольных множеств $H_1,H_2 in bold(K)$
существуют такие множества $D_1,D_2$, что
$
  H_1 - H_2 subset D_2, quad H_2 - H_1 subset D_1, \
  D_1 inter D_2 = 0, quad X - D_i in bold(K), quad i = 1,2.
$

#corollary(choice: true)[
  Для семейства $bold(P)_1$ выполняется второй принцип отделимости#footnote[
    См. #ix("Лузин Н. Н.", kind: "names")Лузин @bib:Luzin1953.].
] <cor-analytic-second-separation>

#proof[
  Применяя теорему о редукции к множествам $X - H_i$, получаем множества $D_i$,
  принадлежащие семейству $bold(C)_1$ и такие, что
  $
    (X - H_1) union (X - H_2) = D_1 union D_2,
    quad D_i subset X - H_i, quad i = 1,2.
  $
  Тогда $H_i inter D_i = 0$ для $i = 1,2$ и потому
  $
    H_2 - H_1 = H_2 inter [(X - H_1) union (X - H_2)] \
    = H_2 inter (D_1 union D_2) = H_2 inter D_1 subset D_1.
  $
  Аналогично $H_1 - H_2 subset D_2$.
]

#ix("Новиков П. С.", kind: "names")П.~С.~Новиков @bib:Novikov1935 показал, что
если $X = N^N$ (или, в более общем случае, если $X$ — полное сепарабельное
пространство), то свойство редукции выполняется для семейства $bold(P)_2$, а
второй принцип отделимости — для семейства $bold(C)_2$. Для других проективных
классов свойство редукции и второй принцип отделимости, по-видимому, не зависят
от аксиом теории множеств. В то же время свойство редукции для классов
$bold(P)_n$ $(n >= 2)$ и второй принцип отделимости для классов $bold(C)_n$
$(n >= 2)$ не противоречат аксиомам теории множеств#footnote[См. #ix(
    "Аддисон",
    kind: "names",
  )Аддисон @bib:Addison1959.].

=== Упражнения

#set enum(numbering: exercise-numbers.with((
  "4": <hint-coanalytic-separation-failure>,
)))

+ Показать, что если свойство редукции выполняется для семейства $bold(K)$, то
  второй принцип отделимости выполняется для семейства $C(bold(K))$ всех
  дополнений множеств из $bold(K)$.
+ #metadata("exercise") <ex-reduction-implies-first-separation>
  Говорят, что для семейства $bold(K)$ выполняется #ix(
    "Первый принцип отделимости",
  )_первый принцип отделимости_, если для произвольных непересекающихся множеств
  $M_1,M_2 in bold(K)$ существует такое множество
  $E in bold(K) inter C(bold(K))$, что $M_1 subset E$ и $E inter M_2 = 0$.
  Показать, что если свойство редукции выполняется для семейства $bold(K)$, то
  первый принцип отделимости выполняется для семейства $C(bold(K))$.
+ Вывести теорему @thm-first-analytic-separation §~@sec-analytic-sets из
  упражнения~@ex-reduction-implies-first-separation и теоремы
  @th-coanalytic-reduction.
+ #metadata(none) <ex-coanalytic-separation-failure>
  Показать, что для семейства $bold(C)_1$ в пространстве $N^N$ не выполняются ни
  первый, ни второй принципы отделимости.

  #metadata(none) <hint-coanalytic-separation-failure>
  #link(<ex-coanalytic-separation-failure>)[_Указание._] Пусть
  $chevron.l U,V chevron.r$ — универсальная пара для семейства $bold(C)_1$,
  причем $U$ и $V$ — дополнения аналитических множеств (см.
  упражнение~@ex-universal-projective-pair §~@sec-universal-functions). По
  свойству редукции найдутся такие множества $U_1 subset U$, $V_1 subset V$, что
  $U union V = U_1 union V_1$. Если бы их можно было отделить борелевским
  множеством $W$, то функция $F(phi) = {psi: chevron.l phi,psi chevron.r in W}$
  была бы универсальной для семейства борелевских подмножеств пространства $N^N$
  и множество ${chevron.l phi,psi chevron.r: psi in F(phi)}$ было бы
  борелевским, что невозможно (см. теорему
  @th-no-universal-borel-projective-family §~@sec-universal-functions). Заметим,
  что для семейства $bold(C)_1$ второй принцип отделимости влечет первый принцип
  отделимости.
