#import "statements.typ": folio
#import "statements.typ": definition, proof, statement, theorem
#import "indexing.typ": ix

#block(breakable: false)[
  == Семейство $A(bold(R))$ <sec-suslin-families>

  Пусть $bold(R)$ — произвольное семейство множеств. Через $A(bold(R))$
  обозначим семейство всех множеств вида $A(H)$, где $H$ — определяющая система
  и $H_e in bold(R)$ для каждой конечной последовательности $e$. Множества,
  принадлежащие $A(bold(R))$, называются _$A$-множествами относительно
  $bold(R)$_.
  #ix("A-множество")
  #ix(
    "семейство A-множеств относительно R",
    kind: "symbols",
    display: [$A(bold(R))$ — семейство $A$-множеств относительно $bold(R)$],
  )
]

Для семейства $A(bold(R))$ выполняются условия (гл.~@chapter-infinite-operations
§~@sec-operation-closed-families):
$ "(I)" quad bold(R) subset A(bold(R)), $
$ "(II)" quad bold(R)' subset bold(R)'' ==> A(bold(R)') subset A(bold(R)''). $
Действительно, если $X in bold(R)$ и определяющая система $H$ задается
уравнением $H_e=X$ для всех $e$, то $A(H)=X$ и, значит, $X in A(bold(R))$.
Условие (II) очевидно. Докажем теперь, что условие (III) также выполняется.

#theorem(
  choice: true,
)[$A(A(bold(R)))=A(bold(R))$.] <thm-suslin-family-idempotent>
#proof[
  Включение $A(bold(R)) subset A(A(bold(R)))$ следует из условий (I) и (II). Для
  доказательства обратного включения предположим, что $M in A(A(bold(R)))$, т.
  е. $M=A(H)$, где $H_e in A(bold(R))$ для каждой конечной последовательности
  $e$. Следовательно, для каждой последовательности $e$ найдется такая
  определяющая система $G$, что $G_f in bold(R)$ для каждой конечной
  последовательности $f$ и $H_e=A(G)$. Пользуясь аксиомой выбора, сопоставим
  каждой последовательности $e$ одну из таких определяющих систем $G^((e))$.
  Тогда
  $ M=A(H), quad H_e=A(G^((e))) " для всех " e, $
  $ G_f^((e)) in bold(R) " для всех " e " и " f. $
  По теореме~@thm-suslin-idempotence-systems §~@sec-suslin-operation существует
  такая определяющая система $S$, что $S_e in bold(R)$ для всех $e in N^n$ и
  $M=A(S)$. Следовательно, $M in A(bold(R))$, что и требовалось доказать.
]

Так как операции счетного сложения и умножения представляют собой частные случаи
операции $A$ (см. примеры~@example-suslin-union и @example-suslin-intersection
§~@sec-suslin-operation), то из теоремы~@thm-suslin-family-idempotent
непосредственно следует #theorem[Для любого семейства $bold(R)$ семейство
  $A(bold(R))$ $sigma$-аддитивно и
  $sigma$-мультипликативно.] <thm-suslin-sigma-closure>
#theorem[Семейство $A(bold(R))$ содержит семейство $B(bold(R))$ (см.
  гл.~@chapter-infinite-operations
  §~@sec-sigma-closed-families).] <thm-borel-in-suslin>
Действительно, $B(bold(R))$ есть наименьшее $sigma$-аддитивное и
$sigma$-мультипликативное семейство, содержащее $bold(R)$. #theorem[$A(bold(R))$
  — наименьшее семейство $bold(S)$, содержащее $bold(R)$ и замкнутое
  относительно операции $A$ (т. е. результат операции $A$ на определяющей
  системе $H$, для которой $H_e in bold(S)$ при всех $e$, принадлежит
  $bold(S)$).] <thm-least-suslin-family>
#proof[
  Семейство $A(bold(R))$ содержит $bold(R)$ и по
  теореме~@thm-suslin-family-idempotent замкнуто относительно операции $A$. С
  другой стороны, если семейство $bold(S)$ содержит $bold(R)$ и замкнуто
  относительно $A$, то $bold(R) subset bold(S)$ и потому
  $A(bold(R)) subset A(bold(S))=bold(S)$.
]

В §~@sec-analytic-sets мы рассмотрим случай, когда семейство $bold(R)$ состоит
из замкнутых множеств пространства $N^N$, и установим критерий того, что
множество из $A(bold(R))$ — борелевское. А пока докажем основную теорему, верную
для произвольных семейств $bold(R)$, из которой будет следовать этот критерий.

#definition(numbered: false)[
  Пусть $bold(R)$ — семейство подмножеств множества $X$, и пусть $A,B subset X$.
  Множества $A$ и $B$ называются _$bold(R)$-отделимыми_, если существуют такие
  множества $P,Q in bold(R)$, что
  $ A subset P, quad B subset Q quad "и" quad P inter Q=0. $
] <def-suslin-separation>
#ix("Множество", sub: "R-отделимое")
#statement([Лемма], numbered: false, choice: true)[
  Если $A=union.big_n A_n$, $B=union.big_n B_n$ и каждая пара $A_n,B_m$
  $bold(R)$-отделима, то множества $A$ и $B$ $bold(R)_(delta sigma)$-отделимы.
] <lemma-countable-separation>
#proof[
  Пусть $A_n subset P_(n,m)$, $B_m subset Q_(n,m)$, где $P_(n,m) in bold(R)$,
  $Q_(n,m) in bold(R)$ и $P_(n,m) inter Q_(n,m)=0$. Тогда
  $
    A subset union.big_n inter.big_m P_(n,m), quad
    B subset union.big_m inter.big_n Q_(n,m)
  $
  и
  $
    union.big_n inter.big_m P_(n,m) in bold(R)_(delta sigma), quad
    union.big_m inter.big_n Q_(n,m) in bold(R)_(delta sigma),
  $
  откуда
  $
    (union.big_n inter.big_m P_(n,m)) inter
    (union.big_m inter.big_n Q_(n,m)) \
    =union.big_(n,p) inter.big_(m,q) (P_(n,m) inter Q_(q,p))
    subset union.big_(n,p) (P_(n,p) inter Q_(n,p))=0,
  $
  и лемма доказана.
]
*Замечание.* В этом доказательстве аксиома выбора используется, когда мы
сопоставляем каждой паре $A_n,B_m$ отделяющие их множества $P_(n,m)$ и
$Q_(n,m)$.

#theorem(choice: true, note: [См. #ix("Серпинский", kind: "names")Серпинский
  @bib:Sierpinski1933.])[
  Если определяющие системы $H$ и $Q$ регулярны, $H_e in bold(R)$,
  $Q_e in bold(R)$ и для любых последовательностей $phi,psi in N^N$ найдется
  такое число $n>=1$, что $H_(phi|_n) inter Q_(psi|_n)=0$, то множества $A(H)$ и
  $A(Q)$ $B(bold(R))$-отделимы.
] <thm-suslin-separation>
#ix("Серпинский", kind: "names")
#proof[
  Предположим, что $A(H)$ и $A(Q)$ не $B(bold(R))$-отделимы. Так как
  $B(bold(R))_(delta sigma)=B(bold(R))$ и
  $
    A(H)=union.big_p union.big_phi inter.big_n H_(p;phi|_n), quad
    A(Q)=union.big_q union.big_psi inter.big_m Q_(q;psi|_m)
  $
  (см. формулу @eq-suslin-first-branch на стр.~#folio[@eq-suslin-first-branch]),
  то по лемме найдется такая пара чисел $p_0,q_0$, что множества
  $union.big_phi inter.big_n H_(p_0;phi|_n)$ и
  $union.big_psi inter.big_m Q_(q_0;psi|_m)$ не будут $B(bold(R))$-отделимыми.

  Определим по индукции две такие последовательности $rho$ и $sigma$, что для
  каждого $k$ множества #math.equation(
    block: true,
    numbering: n => "(8)",
    $
      union.big_phi inter.big_n H_(rho|_(k+1);phi|_n) quad "и" quad
      union.big_phi inter.big_n Q_(sigma|_(k+1);phi|_n)
    $,
  ) <eq-suslin-inseparable-branches>
  не будут $B(bold(R))$-отделимыми. Для этого положим для произвольных конечных
  последовательностей $f$ и $g$ натуральных чисел $zeta(f, g)$ равным
  наименьшему из чисел $p$, для которых множества
  $
    union.big_phi inter.big_n H_(f;K(p);phi|_n) quad "и" quad
    union.big_phi inter.big_n Q_(g;L(p);phi|_n)
  $
  не будут $B(bold(R))$-отделимыми, и равным $0$, если такого $p$ не существует.
  Тогда последовательности $rho$ и $sigma$, заданные равенствами
  $ rho_0=p_0, quad sigma_0=q_0, $
  $
    rho_(k+1)=K zeta(rho|_(k+1), sigma|_(k+1)), quad
    sigma_(k+1)=L zeta(rho|_(k+1), sigma|_(k+1)),
  $
  будут искомыми. Действительно, для $k=0$ множества
  @eq-suslin-inseparable-branches не будут $B(bold(R))$-отделимыми по
  определению чисел $p_0$ и $q_0$. Предположим, что они не будут
  $B(bold(R))$-отделимыми для некоторого $k$. Согласно
  @eq-suslin-prefixed-branch, их можно представить в виде
  $
    union.big_m union.big_phi inter.big_n H_(rho|_(k+1);m;phi|_n) quad "и" quad
    union.big_h union.big_phi inter.big_n Q_(sigma|_(k+1);h;phi|_n),
  $
  тогда по лемме найдутся такие пары чисел $m,h$, что множества
  $
    union.big_phi inter.big_n H_(rho|_(k+1);m;phi|_n) quad "и" quad
    union.big_phi inter.big_n Q_(sigma|_(k+1);h;phi|_n)
  $
  не будут $B(bold(R))_(delta sigma)$-отделимыми. Одна из таких пар — числа
  $rho_(k+1),sigma_(k+1)$. Так как $B(bold(R))_(delta sigma)=B(bold(R))$, отсюда
  следует, что если в @eq-suslin-inseparable-branches заменить $k$ на $k+1$, то
  новые множества не будут $B(bold(R))$-отделимыми.

  В силу регулярности определяющей системы
  $H_(rho|_(k+1);phi|_n) subset H_(rho|_(k+1))$ и, значит,
  $
    union.big_phi inter.big_n H_(rho|_(k+1);phi|_n)
    subset H_(rho|_(k+1)) in bold(R).
  $
  Аналогично
  $
    union.big_phi inter.big_n Q_(sigma|_(k+1);phi|_n)
    subset Q_(sigma|_(k+1)) in bold(R).
  $
  Так как множества в левых частях этих включений не $B(bold(R))$-отделимы, то
  $H_(rho|_(k+1)) inter Q_(sigma|_(k+1)) !=0$ для всех $k$. Это охватывает все
  положительные длины префиксов и противоречит условию теоремы.
]
