#import "indexing.typ": ix
#import "statements.typ": corollary, ed-note, proof, statement, theorem
#import "02-defs.typ": all, some
#let lemma = statement.with([Лемма])
#let sequences = $cal(S)$

== Конституенты <sec-sieve-constituents>

Применим решета к анализу множеств класса $bold(C)_1$, т. е. таких множеств,
дополнения которых — аналитические.

Для данного решета $L$ и данного порядкового числа $alpha<Omega$ положим

#ix("Cα(L)", kind: "symbols", display: [$C_alpha lr((L))$ — $alpha$-я
  конституента, определяемая решетом $L$])
$ C_alpha lr((L))={x:overline(I_L lr((x)))=alpha} $

и назовем это множество _$alpha$-й #ix("Конституента")#ix(
  "Конституента",
  sub: "определяемая решетом",
)конституентой_, определяемой решетом $L$.

#theorem[$X-R(L)=union.big_(alpha<Omega) C_alpha lr((L))$.]
<th-sieve-constituent-decomposition>

Действительно, $x in X-R(L)$ тогда и только тогда, когда существует порядковое
число $alpha$, являющееся типом множества $I_L lr((x))$. В этом случае
$alpha<Omega$ и потому $x in C_alpha lr((L))$.

Покажем, что в определенных условиях все конституенты будут борелевскими
множествами. Нам потребуется несколько вспомогательных теорем.

Обозначим для произвольных решет $L$ и $L prime$

$
  T=T(L,L prime)={⟨x,x prime⟩: "множество " I_L lr((x)) " подобно части" \
    "множества " I_(L prime) lr((x prime))}.
$

$
  T^*=T^*(L,L prime)={⟨x,x prime⟩: "существует в " I_(L prime) lr((x prime)) " такой элемент " e, \
    "что множество " I_L lr((x)) " подобно части" \
    "отрезка " O(e) " множества " I_(L prime) lr((x prime))}.
$

#lemma[
  Если решета $L$ и $L prime$ борелевские, то множества $T$ и $T^*$
  аналитические.
]
<lem-sieve-comparison-analytic>

#proof[
  Предварительно отделим пустые поля. Множество
  $E_L={x:I_L lr((x))=0}=inter.big_(e in sequences) (X-L_e)$ борелевское, как и
  $E_(L prime)$. Если $I_L lr((x))=0$, то $⟨x,x prime⟩ in T$ для любого
  $x prime$, а $⟨x,x prime⟩ in T^*$ тогда и только тогда, когда
  $I_(L prime) lr((x prime))!=0$. В частности, при обоих пустых полях пара
  принадлежит $T$, но не $T^*$. Далее считаем $I_L lr((x))!=0$.

  Утверждение

  #math.equation(block: true, numbering: "(1)", $⟨x,x prime⟩ in T$)
  <eq-sieve-comparison-membership>

  эквивалентно утверждению о том, что существует взаимно однозначная функция,
  отображающая множество $I_L lr((x))$ в $I_(L prime) lr((x prime))$ с
  сохранением порядка. Так как множества $I_L lr((x))$ и
  $I_(L prime) lr((x prime))$ счетны, то утверждение
  @eq-sieve-comparison-membership можно сформулировать следующим образом:
  существуют такие две бесконечные последовательности

  $ e^((0)),e^((1)),dots quad "и" quad f^((0)),f^((1)),dots $

  элементов из $sequences$, что $I_L lr((x))$ совпадает с множеством членов
  первой последовательности, а $I_(L prime) lr((x prime))$ содержит в себе
  множество членов второй последовательности, причем
  $e^((i)) prec.eq e^((j)) equiv f^((i)) prec.eq f^((j))$ для всех $i,j in N$.
  Пользуясь отображением $sigma$ (см. §~@sec-pairing-functions), можно это
  утверждение переформулировать иначе: существуют такие последовательности
  $phi,psi in N^N$, что

  #math.equation(
    block: true,
    numbering: "(1)",
    $all_n [(phi_n!=0) and (psi_n!=0)],$,
  )
  <eq-sieve-embedding-positive-codes>

  #math.equation(
    block: true,
    numbering: "(1)",
    $all_n (sigma^c lr((phi_n)) in I_L lr((x))) and \
    and all_(k>0) [(sigma^c lr((k)) in I_L lr((x))) arrow some_p (k=phi_p)],$,
  )
  <eq-sieve-embedding-domain-enumeration>

  #math.equation(
    block: true,
    numbering: "(1)",
    $all_n (sigma^c lr((psi_n)) in I_(L prime) lr((x prime))),$,
  )
  <eq-sieve-embedding-range>

  #math.equation(
    block: true,
    numbering: "(1)",
    $all_(i,j) [(sigma^c lr((phi_i)) prec.eq sigma^c lr((phi_j)))
      equiv (sigma^c lr((psi_i)) prec.eq sigma^c lr((psi_j)))].$,
  )
  <eq-sieve-embedding-order>

  Пусть $H_i$ — множество четверок $⟨phi,psi,x,x prime⟩ in
  N^N times N^N times X times X$, удовлетворяющих условию $(i)$, $i=2,3,4,5$.

  Очевидно, что $H_2$ — борелевское множество.

  Множество $H_5$ также борелевское, ибо

  $
    ⟨phi,psi,x,x prime⟩ in H_5 equiv all_(i,j) some_(p,q,r,s)
    {(phi_i=p) and (psi_i=q) and (phi_j=r) and (psi_j=s) and \
      and [(sigma^c lr((p)) prec.eq sigma^c lr((r)))
        equiv (sigma^c lr((q)) prec.eq sigma^c lr((s)))]},
  $

  откуда

  $
    H_5=inter.big_(i,j) union.big_(p,q,r,s) (A_(i p) inter A_(j r) inter B_(i q) inter B_(j s) inter Z_(p q r s)),
  $

  где

  $
    A_(m n)={⟨phi,psi,x,x prime⟩:phi_m=n}, \
    B_(m n)={⟨phi,psi,x,x prime⟩:psi_m=n}
  $

  и $Z_(p q r s)$ равно нулю, если утверждение

  $
    (sigma^c lr((p)) prec.eq sigma^c lr((r))) equiv (sigma^c lr((q)) prec.eq sigma^c lr((s)))
  $

  ложно, и $N^N times N^N times X times X$, если оно истинно. Так как множества
  $A_(m n)$, $B_(m n)$ и $Z_(p q r s)$ борелевские, то $H_5$ также борелевское.

  Множества $H_3$ и $H_4$ борелевские. Докажем это только для множества $H_3$,
  потому что доказательство для $H_4$ аналогично. По определению множества
  $I_L lr((x))$

  $
    ⟨phi,psi,x,x prime⟩ in H_3 equiv
    all_n some_(q>0) [(phi_n=q) and (x in L_(sigma^c lr((q))))] and \
    and all_(k>0) [(x in.not L_(sigma^c lr((k)))) or some_p (phi_p=k)],
  $

  откуда

  $
    H_3=[inter.big_n union.big_(q>0) (A_(n q) inter (N^N times N^N times L_(sigma^c lr((q))) times X))] inter \
    inter [inter.big_(k>0) ((N^N times N^N times (X-L_(sigma^c lr((k)))) times X) union union.big_p A_(p k))].
  $

  Следовательно, $H_3$ — борелевское множество, поскольку класс борелевских
  множеств замкнут относительно операций сложения, умножения, декартова
  умножения и взятия дополнения (см. §~@sec-projective-sets).

  При $I_L lr((x))!=0$ утверждение @eq-sieve-comparison-membership эквивалентно
  утверждению

  $ some_(phi,psi) [⟨phi,psi,x,x prime⟩ in H_2 inter H_3 inter H_4 inter H_5]. $

  Поэтому $T$ — объединение проекции борелевского множества и $E_L times X$, а
  потому $T$ — аналитическое множество.

  Аналитичность множества $T^*$ доказывается аналогично, только условие
  @eq-sieve-embedding-range заменяется условием

  $
    some_(k>0) all_n [(sigma^c lr((k)) in I_(L prime) lr((x prime))) and \
      and (sigma^c lr((psi_n)) prec sigma^c lr((k))) and (sigma^c lr((psi_n)) in I_(L prime) lr((x prime)))].
  $

  Множество $H_4^*$ четверок, удовлетворяющих этому условию, борелевское, а так
  как $T^*$ — объединение проекции множества
  $H_2 inter H_3 inter H_4^* inter H_5$ и $E_L times (X-E_(L prime))$, то $T^*$
  — аналитическое множество.
]

#theorem(choice: true)[
  Если $L$ — борелевское решето, то каждая конституента $C_alpha lr((L))$
  принадлежит классу $bold(P)_1 inter bold(C)_1$, т. е. представляет собой
  аналитическое множество с аналитическим дополнением.
]
<th-constituents-analytic-coanalytic>

#proof[
  Можно считать, что конституента $C_alpha lr((L))=C_alpha$ непуста. Пусть
  $x_0 in C_alpha$ и $T=T(L,L)$. Очевидно, что

  $ (x in C_alpha) arrow (⟨x,x_0⟩ in T) and (⟨x_0,x⟩ in T). $

  Обратно, пусть $⟨x,x_0⟩ in T$ и $⟨x_0,x⟩ in T$. Так как $⟨x,x_0⟩ in T$, то
  множество $I_L lr((x))$ подобно части множества $I_L lr((x_0))$. Последнее
  имеет тип $alpha$, а потому $I_L lr((x))$ вполне упорядочено по типу
  $<=alpha$. Аналогично из второго условия получаем, что тип множества
  $I_L lr((x))$ не меньше $alpha$. Следовательно, $I_L lr((x))$ имеет тип
  $alpha$, откуда

  $ C_alpha={x:(⟨x,x_0⟩ in T) and (⟨x_0,x⟩ in T)}, $

  т. е. конституента $C_alpha$ представляет собой аналитическое множество. Его
  дополнение состоит из тех $x$, для которых a) множество $I_L lr((x))$ не будет
  вполне упорядоченным, либо b) $I_L lr((x))$ вполне упорядочено по типу
  $<alpha$, либо c) $I_L lr((x))$ вполне упорядочено по типу $>alpha$.

  Множество элементов $x$, удовлетворяющих условию a), аналитическое, ибо это
  есть $R(L)$. Множество элементов $x$, удовлетворяющих условию b), равно
  ${x:⟨x,x_0⟩ in T^*}$, а условию c) равно $[X-R(L)] inter {x:⟨x_0,x⟩ in T^*}$.
  Тогда

  $ X-C_alpha=R(L) union {x:⟨x,x_0⟩ in T^*} union {x:⟨x_0,x⟩ in T^*}, $

  т. е. $X-C_alpha$ — аналитическое множество.
]

#corollary(choice: true)[Каждая конституента борелевского решета представляет
  собой борелевское множество.]
<cor-borel-sieve-constituents-borel>

Действительно, семейство $bold(P)_1 inter bold(C)_1$ совпадает с $bold(B)_0$
(см. §~@sec-analytic-sets).

#corollary(choice: true)[
  Каждое множество $M in bold(C)_1$ можно представить в виде суммы $aleph_1$
  борелевских множеств.
]
<cor-coanalytic-aleph-one-borel-union>

Действительно, каждое такое множество равно $X-R(L)$, где $L$ — борелевское
решето. Следовательно, $M$ есть сумма $aleph_1$ конституент, каждая из которых
представляет собой борелевское множество.

*Упражнения*

+ Вывести из следствия @cor-borel-sieve-constituents-borel, что каждое
  множество, принадлежащее $bold(P)_2$, можно представить в виде суммы $aleph_1$
  аналитических множеств, а следовательно, и в виде суммы $aleph_1$ борелевских
  множеств.
+ (#ix("Серпинский", kind: "names")Серпинский) Пусть $H$ — такая определяющая
  система, что множества $H_e$ — борелевские. Положим

  $ H_e^0=H_e, quad H_e^(alpha+1)=H_e^alpha inter union.big_k H_(e;k)^alpha $

  и

  $
    H_e^lambda=inter.big_(xi<lambda) H_e^xi quad "для ненулевых предельных порядковых чисел" lambda
  $

  ($e;k$ означает последовательность, полученную из $e$ приписыванием к ней $k$
  в качестве последнего члена). Доказать, что#ed-note[В исходном определении
    $E^alpha$ пропущено дополнение. При непустом $X$ и $H_e=X$ для всех $e$ все
    производные системы также равны $X$; без исправления упражнение утверждало
    бы $0=X$.]

  $
    X-union.big_phi inter.big_(n>=1) H_(phi bar.v_n)=union.big_(alpha<Omega) E^alpha,
    quad "где" quad E^alpha=X-union.big_(e in N^1) H_e^alpha
  $

  (суммирование производится по последовательностям, состоящим из одного
  члена)#footnote[Результат, сформулированный в этом упражнении, показывает, что
    аналитическое дополнение можно разложить на сумму $aleph_1$ борелевских
    множеств, не прибегая к понятию решета (см. #ix(
      "Серпинский",
      kind: "names",
    )Серпинский @bib:Sierpinski1926).].
