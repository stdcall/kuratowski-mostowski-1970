#import "statements.typ": fresh-par
#import "indexing.typ": ix
#import "statements.typ": (
  corollary, definition, ed-note, exercise-numbers, proof, statement, theorem,
)
#import "02-defs.typ": all, some
#import "diagrams/10-06-projective-ladder.typ": projective-ladder
#let lemma = statement.with([Лемма])
#let seq = math.op($bold(F)$, limits: true)

== Универсальные функции <sec-universal-functions>

Пусть $S$ — множество и $bold(K)_0$ — база, т. е. семейство подмножеств суммы
$union.big_(q>0) 2^(S^q)$, удовлетворяющее условиям (1)–(5),
с.~@pg-projective-base-conditions. Обозначим, как и там, $n$‑й проективный класс
относительно $bold(K)_0$ через $bold(K)_n$ и положим
$bold(K)_(n,q)=2^(S^q) inter bold(K)_n$.

#definition[
  Функция $f$ называется #ix("Функция", sub: "универсальная")_универсальной_ для
  произвольного семейства $bold(R)$ подмножеств суммы $union.big_(q in N) S^q$,
  если $S$ — ее область определения, $bold(R)$ — множество ее значений.
]
<def-universal-function>

#definition[
  Последовательность $F$ функций называется #ix(
    "Последовательность",
    sub: "нормальная универсальных функций",
  ) _нормальной последовательностью универсальных функций_ для $bold(R)$, если

  #math.equation(
    block: true,
    numbering: "(1)",
    $F_q " — универсальная функция для " bold(R) inter 2^(S^q) quad (q in N,q>0);$,
  )
  <eq-universal-sequence-surjectivity>

  #math.equation(
    block: true,
    numbering: "(1)",
    $Gamma_q={⟨x,s⟩:x in F_q lr((s))} " принадлежит " bold(R) inter 2^(S^(q+1)), quad q>0.$,
  )
  <eq-universal-sequence-incidence>
]
<def-normal-universal-sequence>

#theorem[
  Если $F$ — нормальная последовательность универсальных функций для $n$-го
  проективного класса $bold(K)_n$ ($n>=1$), то множество

  $ M_q={⟨x_0,dots,x_(q-2),s⟩:⟨x_0,dots,x_(q-2),s⟩ in.not F_q lr((s))} $

  принадлежит $bold(K)_(n+1,q)-bold(K)_(n,q)$, если $n$ нечетное, и
  $bold(K)_(n-1,q)-bold(K)_(n,q)$, если $n$ четное.
]
<th-universal-diagonal-separation>

#proof[
  Если $M_q in bold(K)_(n,q)$, то для некоторого $s_0 in S$

  $
    ⟨x_0,dots,x_(q-2),x_(q-1)⟩ in M_q equiv
    ⟨x_0,dots,x_(q-2),x_(q-1)⟩ in F_q lr((s_0))
  $

  для любых $x_0,dots,x_(q-1) in S$. По определению $M_q$

  $
    ⟨x_0,dots,x_(q-2),x_(q-1)⟩ in.not F_q lr((x_(q-1))) equiv \
    equiv ⟨x_0,dots,x_(q-2),x_(q-1)⟩ in F_q lr((s_0)).
  $

  Подставляя $x_(q-1)=s_0$, получаем противоречие. Значит,
  $M_q in.not bold(K)_(n,q)$.

  Множество $M_q$ получается из $Gamma_q$ с помощью операций идентификации $q$-й
  и $(q+1)$-й координат и взятия дополнения. Первая операция ведет от множества,
  принадлежащего $bold(K)_(n,q+1)$, к множеству, принадлежащему $bold(K)_(n,q)$
  (см. теорему @thm-projective-class-operations §~@sec-projective-sets). Вторая
  ведет от множества, принадлежащего $bold(K)_(n,q)$, к множеству,
  принадлежащему $bold(K)_(n+1,q)$ или $bold(K)_(n-1,q)$ в зависимости от
  четности числа $n$ (см. §~@sec-projective-sets). Теорема
  @th-universal-diagonal-separation доказана.
]

#corollary(breakable: false)[
  Если для каждого $n>=1$ существует нормальная последовательность универсальных
  функций для класса $bold(K)_n$, то все включения в диаграмме

  #projective-ladder()

  строгие. Более того,

  $
    bold(K)_(2n+1)-bold(K)_(2n+2)!=0!=bold(K)_(2n+2)-bold(K)_(2n+1) quad "для" n>=0.
  $
]
<cor-projective-hierarchy-strict>

#proof[
  По теореме @th-universal-diagonal-separation для каждого $n>=0$

  #math.equation(
    block: true,
    numbering: "(1)",
    $bold(K)_(2n+1)-bold(K)_(2n+2)!=0!=bold(K)_(2n+2)-bold(K)_(2n+1).$,
  )
  <eq-projective-adjacent-incomparability>

  Если $bold(K)_(2n-1)=bold(K)_(2n+1)$, то из диаграммы получаем

  $ bold(K)_(2n) subset bold(K)_(2n+1)=bold(K)_(2n-1), $

  что противоречит @eq-projective-adjacent-incomparability. Аналогично, если
  $bold(K)_(2n)=bold(K)_(2n+2)$, то

  $ bold(K)_(2n+1) subset bold(K)_(2n)=bold(K)_(2n+2), $

  что также противоречит @eq-projective-adjacent-incomparability. Равенство
  $bold(K)_(2n-1)=bold(K)_(2n+2)$ влечет $bold(K)_(2n+2) subset bold(K)_(2n+1)$,
  а равенство $bold(K)_(2n)=bold(K)_(2n+1)$ влечет
  $bold(K)_(2n+1) subset bold(K)_(2n+2)$. Аналогично доказывается, что
  $bold(K)_0!=bold(K)_1$ и $bold(K)_0!=bold(K)_2$.
]

Следствие @cor-projective-hierarchy-strict показывает, что если для каждого
$n>=1$ существует нормальная последовательность универсальных функций для
$bold(K)_n$, то для любого $n>=1$ существуют множества, принадлежащие точно
$n$-му проективному классу. Следовательно, данная классификация проективных
множеств не может быть сведена к меньшему числу классов.

Докажем теперь, что условие следствия @cor-projective-hierarchy-strict
выполняется, когда $S=N^N$, $n>0$, и база $bold(K)_0$ представляет собой
семейство $bold(B)=bold(B)(N^N)$ борелевских множеств.

Построим нормальную последовательность универсальных функций. Обозначим через
$bold(G)_q$ семейство открытых множеств пространства $(N^N)^q$ и положим
$bold(G)=union.big_(q>0) bold(G)_q$.

#lemma[
  Существует нормальная последовательность универсальных функций для семейства
  $bold(G)$.
]
<lem-open-universal-sequence>

#proof[
  Каждое открытое множество $X in bold(G)_q$ можно представить в виде суммы
  содержащихся в нем окрестностей, т. е. декартовых произведений

  $ N_(e_0) times N_(e_1) times dots times N_(e_(q-1))=product_(j<q) N_(e_j), $

  где $e_j$ — конечные последовательности натуральных чисел. С помощью взаимно
  однозначной функции $sigma^c$ (§~@sec-pairing-functions) отображающей $N$ на
  множество конечных последовательностей натуральных чисел, можно представить
  каждую окрестность в виде $product_(j<q) N_(sigma^c lr((a_j)))$, где
  $a_j in N$ для $j<q$. Пусть функция $xi_q=tau_(q-1)^c$ взаимно однозначно
  отображает $N$ на $N^q$. Тогда $xi_q lr((n))$ будет последовательностью из $q$
  членов $xi_q lr((n,0)),xi_q lr((n,1)),dots,xi_q lr((n,q-1))$. Произвольную
  окрестность в $(N^N)^q$ можно представить в виде $O(n+1)$, где

  $
    O(0)=0, quad O(n+1)=product_(j<q) N_(sigma^c lr((xi_q lr((n,j))))), quad n in N.
  $

  Положим

  $ H_q lr((phi))=union.big_(m in N) O(phi(m)). $

  Функция $H_q$ — универсальная для семейства $bold(G)_q$. Действительно, для
  каждого $phi$ множество $H_q lr((phi))$, будучи суммой открытых множеств,
  открыто. Если $X in bold(G)_q$ и $phi$ — последовательность натуральных чисел
  $m$, для которых $O(m) subset X$, содержащая каждый такой индекс, то
  $X=H_q lr((phi))$. Для $X=0$ берем $phi(m)=0$ при всех $m$. Следовательно,
  множеством значений функции $H_q$ служит $bold(G)_q$.

  Осталось показать, что множество $Gamma_q={⟨x,phi⟩:x in H_q lr((phi))}$
  открыто. Это множество представляет собой сумму
  $union.big_(m in N) Gamma_(q,m)$, где $Gamma_(q,m)={⟨x,phi⟩:x in O(phi(m))}$,
  поэтому достаточно показать, что открыто множество $Gamma_(q,m)$. Предположим,
  что $⟨x,phi⟩=⟨phi_0,dots,phi_(q-1),phi⟩ in Gamma_(q,m)$. Тогда $phi(m)>0$, и,
  положив $r=phi(m)-1$, получаем

  $
    ⟨phi_0,dots,phi_(q-1)⟩ in O(phi(m))=product_(j<q) N_(sigma^c lr((xi_q lr((r,j))))),
  $

  или

  $ phi_j in N_(sigma^c lr((xi_q lr((r,j))))) quad "для" j<q. $

  Пусть
  $O prime=(product_(j<q) N_(sigma^c lr((xi_q lr((r,j)))))) times N_(phi bar.v_(m+1))$,
  т. е. $O prime$ — окрестность точки $⟨phi_0,dots,phi_(q-1),phi⟩$ в
  пространстве $(N^N)^(q+1)$. Тогда $O prime subset Gamma_(q,m)$. Действительно,
  если $⟨phi'_0,dots,phi'_(q-1),phi prime⟩ in O prime$, то
  $phi prime bar.v_(m+1)=phi bar.v_(m+1)$ и

  $ phi'_j in N_(sigma^c lr((xi_q lr((r,j))))) quad "для" j<q. $

  Отсюда $phi prime(m)=phi(m)$ и, значит,

  $ phi'_j in N_(sigma^c lr((xi_q lr((phi prime(m)-1,j))))) quad "для" j<q. $

  Это показывает, что $⟨phi'_0,dots,phi'_(q-1)⟩ in O(phi prime(m))$, или
  $⟨phi'_0,dots,phi'_(q-1),phi prime⟩ in Gamma_(q,m)$, что и требовалось
  доказать.#ed-note[В оригинале все $O(n)$ — непустые окрестности, поэтому
    формула для $H_q$ не давала пустого открытого множества. Добавлен пустой код
    $O(0)$, прежние коды сдвинуты на единицу.]
]



#lemma[
  Существует нормальная последовательность универсальных функций для семейства
  $bold(P)_1 lr((N^N))$ аналитических множеств.
]
<lem-analytic-universal-sequence>

#proof[
  Пусть

  $
    F_(1 q) lr((phi))=(N^N)^q inter {x:some_psi ⟨x,psi⟩ in.not H_(q+1) lr((phi))}= \
    =(N^N)^q inter {x:some_psi (⟨x,psi,phi⟩ in.not Gamma_(q+1))}.
  $

  Так как множество $Gamma_(q+1)$ открыто, то $F_(1 q) lr((phi))$ —
  аналитическое как проекция замкнутого множества. Если $X$ — аналитическое
  подмножество пространства $(N^N)^q$, то оно будет проекцией (например, на
  первые $q$ осей) замкнутого подмножества $Y$ пространства $(N^N)^(q+1)$
  (§~@sec-analytic-sets). Поэтому $Y=(N^N)^(q+1)-H_(q+1) lr((phi))$ для
  некоторого $phi$, откуда $X=F_(1 q) lr((phi))$. Наконец, множество пар
  $⟨x,phi⟩$, для которых $x in F_(1 q) lr((phi))$, аналитическое, так как

  $
    x in F_(1 q) lr((phi)) equiv x in (N^N)^q and some_psi [⟨x,psi,phi⟩ in.not Gamma_(q+1)],
  $

  т. е. оно является проекцией замкнутого множества в $(N^N)^(q+2)$.
]

Лемма @lem-analytic-universal-sequence показывает, что для семейства проективных
множеств условия следствия @cor-projective-hierarchy-strict выполняются в случае
$n=1$. Чтобы обобщить этот результат на высшие проективные классы, воспользуемся
отображением, которое позволяет заменить конечное число проектирований одним.

Пусть $h$ — фиксированное положительное натуральное число. Для $j<h$ и
произвольного $phi in N^N$ положим (см. §~@sec-analytic-sets)
$phi^((j))=seq_(n in N) [phi(h n+j)]$. Легко проверить, что если $q>0$, то
функция

$
  f_(q h):⟨phi_0,dots,phi_(q-1),phi⟩ arrow
  ⟨phi_0,dots,phi_(q-1),phi^((0)),dots,phi^((h-1))⟩
$

взаимно однозначно отображает $(N^N)^(q+1)$ на $(N^N)^(q+h)$.

#lemma[
  Если $n>=1$, $B$ принадлежит одному из проективных классов
  $bold(P)_n lr((N^N))$ или $bold(C)_n lr((N^N))$ и $B subset (N^N)^(q+h)$, то
  множество $f_(q h)^(-1) lr((B))$ принадлежит тому же самому проективному
  классу и содержится в $(N^N)^(q+1)$.
]
<lem-finite-projection-packing>

#proof[
  Сохранение проективного класса вытекает из следствия @cor-projective-preimages
  §~@sec-projective-sets и из замкнутости множества
  $W={⟨x,y⟩:f_(q h) lr((x))=y}$. Чтобы доказать, что $W$ замкнуто, предположим,
  что $⟨x,y⟩ in.not W$ и

  $
    x=⟨phi_0,dots,phi_(q-1),phi⟩, quad
    y=⟨psi_0,dots,psi_(q-1),theta_0,dots,theta_(h-1)⟩.
  $

  Так как $y!=f_(q h) lr((x))$, то либо $phi_i!=psi_i$, либо
  $phi^((j))!=theta_j$ по крайней мере для одного $i<q$, $j<h$. Если, например,
  $phi_i lr((n))!=psi_i lr((n))$, то взяв в качестве окрестности $U$ точки
  $⟨x,y⟩$ множество точек

  $
    ⟨x prime,y prime⟩=⟨phi'_0,dots,phi'_(q-1),phi prime,psi'_0,dots,psi'_(q-1),theta'_0,dots,theta'_(h-1)⟩,
  $

  для которых $phi'_j lr((n))=phi_j lr((n))$ и $psi'_j lr((n))=psi_j lr((n))$
  ($j<q$), получаем, что множества $U$ и $W$ не пересекаются. Аналогично
  показывается, что если $phi^((j))!=theta_j$, то найдется окрестность точки
  $⟨x,y⟩$, не пересекающаяся с $W$. Следовательно, дополнение к $W$ открыто, а
  само $W$ замкнуто.
]

#theorem[
  Для каждого проективного класса $bold(P)_n lr((N^N))$ и $bold(C)_n lr((N^N))$,
  $n>=1$, существует нормальная последовательность $F^((n))$, $F'^((n))$
  универсальных функций.
]
<th-projective-universal-sequences>

#proof[
  Существование последовательности $F^((1))$ было доказано в лемме
  @lem-analytic-universal-sequence. Достаточно показать, что

  #enum(
    numbering: "(I)",
    [
      из существования $F^((n))$ следует существование $F'^((n))$,
    ],
    [
      из существования $F'^((n))$ следует существование $F^((n+1))$.
    ],
  )

  #fresh-par[
    Полагая
  ]

  $ F'^((n))_q lr((phi))=(N^N)^q-F^((n))_q lr((phi)), $

  получаем (как легко показать) нужную последовательность универсальных функций.
  Утверждение (I) доказано.

  Для доказательства утверждения (II) положим

  $
    F^((n+1))_q lr((phi))=(N^N)^q inter {x:some_psi ⟨x,psi⟩ in F'^((n))_(q+1) lr((phi))}.
  $

  Множество пар $⟨x,phi⟩$, для которых $x in F^((n+1))_q lr((phi))$, есть
  проекция множества из класса $bold(C)_n lr((N^N))$, ибо

  $
    x in F^((n+1))_q lr((phi)) equiv some_psi [⟨x,psi⟩ in F'^((n))_(q+1) lr((phi))].
  $

  Следовательно, это множество принадлежит классу $bold(P)_(n+1) lr((N^N))$.

  Так как множество $F^((n+1))_q lr((phi))$ есть проекция множества
  $F'^((n))_(q+1) lr((phi))$, то
  $F^((n+1))_q lr((phi)) in bold(P)_(n+1) lr((N^N))$ для каждого $phi$. Осталось
  показать, что каждое множество $X$ из класса $bold(P)_(n+1) lr((N^N))$ можно
  представить в виде $F^((n+1))_q lr((phi_0))$ для некоторого $phi_0$. Если
  $X subset (N^N)^q$, то $X$ получается из множества $B in bold(C)_n lr((N^N))$
  при помощи конечного числа проектирований. Если $h$ — число проектирований, то
  $B subset (N^N)^(q+h)$.

  Поскольку перестановка координат не изменяет проективного класса, можно
  считать, что

  $ x in X equiv some_(psi_0,dots,psi_(h-1)) [⟨x,psi_0,dots,psi_(h-1)⟩ in B]. $

  Это условие эквивалентно условию

  $ some_phi [⟨x,phi^((0)),dots,phi^((h-1))⟩ in B], $

  или

  $ some_phi [⟨x,phi⟩ in f_(q h)^(-1) lr((B))]. $

  Так как множество $f_(q h)^(-1) lr((B))$ принадлежит $bold(C)_n lr((N^N))$
  (лемма @lem-finite-projection-packing), то
  $f_(q h)^(-1) lr((B))=F'^((n))_(q+1) lr((phi_0))$ для некоторого $phi_0$,
  откуда

  $
    x in X equiv some_phi [⟨x,phi⟩ in F'^((n))_(q+1) lr((phi_0))]
    equiv x in F^((n+1))_q lr((phi_0)),
  $

  что и требовалось доказать.
]

Из теоремы @th-projective-universal-sequences следует, в частности, что в
пространстве $N^N$ для каждого $n$ найдутся множества, принадлежащие $n$-му
проективному классу и не принадлежащие никакому низшему проективному классу.

В заключение приведем примеры семейств, для которых не существует нормальной
последовательности универсальных функций.

#theorem[
  Не существует нормальной последовательности универсальных функций для
  семейства $bold(B)$ борелевских множеств и для семейства $bold(K)_infinity$
  проективных множеств пространства $N^N$.
]
<th-no-universal-borel-projective-family>

#proof[
  Предположим, что $Phi$ — универсальная функция для семейства
  $bold(B) inter 2^(N^N)$ (для $bold(K)_infinity inter 2^(N^N)$). Достаточно
  показать, что множество ${⟨psi,phi⟩:psi in Phi(phi)}$ не является борелевским
  (проективным). Если бы это множество было борелевским (проективным), то
  множество ${phi:phi in Phi(phi)}$, а значит и ${phi:phi in.not Phi(phi)}$,
  было бы борелевским (проективным), ибо операции идентификации координат и
  дополнения не выводят из классов $bold(B)$ и $bold(K)_infinity$. Из
  предположения, что существует нормальная последовательность универсальных
  функций, следует, что для некоторого $phi_0$

  $
    {phi:phi in.not Phi(phi)}=Phi(phi_0), quad "т. е." quad
    phi in.not Phi(phi) equiv phi in Phi(phi_0).
  $

  Подставляя $phi_0$ вместо $phi$, получаем противоречие.
]

В §~@sec-projective-uniformization мы воспользуемся следующей теоремой, которую
можно легко доказать развитыми выше методами.

#theorem(choice: true)[
  Для произвольного $n>=1$ и для $k>=1$ классы $bold(B)(N^N) inter 2^((N^N)^k)$,
  $bold(P)_n lr((N^N)) inter 2^((N^N)^k)$ и
  $bold(C)_n lr((N^N)) inter 2^((N^N)^k)$ $sigma$-аддитивны и
  $sigma$-мультипликативны.
]
<th-projective-sigma-closure>

#proof[
  Для нулевого проективного класса теорема верна, поскольку он совпадает с
  семейством борелевских множеств. Если теорема верна для класса $2n-1$ (т. е.
  для $bold(P)_n lr((N^N))$), то она верна и для класса $2n$ (т. е. для
  $bold(C)_n lr((N^N))$), потому что множества класса $2n$ представляют собой
  дополнения множеств класса $2n-1$. Таким образом, достаточно доказать теорему
  для множеств класса $bold(P)_(n+1) lr((N^N))$, предполагая, что она верна для
  множеств класса $bold(C)_n lr((N^N))$. (Если $n=0$, то вместо
  $bold(C)_n lr((N^N))$ берем класс борелевских множеств.)

  Пусть $X_i in bold(P)_(n+1) lr((N^N))$ и $X_i subset (N^N)^k$ для $i in N$.
  Тогда по лемме @lem-finite-projection-packing существует такое множество
  $Y_i subset (N^N)^(k+1)$, что $Y_i in bold(C)_n lr((N^N))$ и

  $ x in X_i equiv some_theta [⟨x,theta⟩ in Y_i] quad "для" i in N. $

  Следовательно,

  $ x in union.big_i X_i equiv some_theta [⟨x,theta⟩ in union.big_i Y_i], $

  откуда $union.big_i X_i in bold(P)_(n+1) lr((N^N))$, ибо по предположению
  индукции $union.big_i Y_i in bold(C)_n lr((N^N))$.

  Чтобы показать, что $inter.big_i X_i in bold(P)_(n+1) lr((N^N))$, применим
  формулу @eq-countable-distributivity-baire-indices
  гл.~@chapter-infinite-operations §~@sec-set-sequence-operations и получим

  $
    x in inter.big_i X_i equiv all_i some_theta (⟨x,theta⟩ in Y_i)
    equiv some_theta all_m (⟨x,theta^((m))⟩ in Y_m)
  $

  ($theta^((m))$ определяется, как в §~@sec-pairing-functions).

  Осталось показать, что множество ${⟨x,theta⟩:⟨x,theta^((m))⟩ in Y_m}$
  принадлежит классу $bold(C)_n lr((N^N))$. Но это множество совпадает с
  множеством $f^(-1) lr((Y_m))$, где $f$ — функция, заданная равенством
  $f(x,theta)=⟨x,theta^((m))⟩$. Так как график функции $f$ представляет собой
  борелевское множество, то в силу следствия @cor-projective-preimages
  §~@sec-projective-sets теорема доказана.
]

*Упражнения*

#set enum(numbering: exercise-numbers.with((:)))

+ Доказать, что классы $bold(P)_n lr((N^N))$, $n>=1$, замкнуты относительно
  операции $A$.
+ Доказать существование нормальной последовательности универсальных функций для
  семейств $bold(F)_sigma$, $bold(G)_delta$, $bold(F)_(sigma delta)$,
  $bold(G)_(delta sigma)$, $dots$ в пространствах $N^N$, $(N^N)^2$, $dots$ и
  вывести отсюда теорему об отношении включения между этими семействами.
+ #metadata("exercise") <ex-universal-projective-pair>
  (#ix("Лузин Н. Н.", kind: "names")Лузин) Пара $⟨U,V⟩$, где $U$ и $V$ —
  подмножества пространства $(N^N)^2$, называется #ix(
    "Пара",
    sub: "универсальная",
  ) _универсальной парой_ для семейства $K$ подмножеств пространства $N^N$, если
  для произвольных множеств $A,B in K$ существует такой элемент $phi in N^N$,
  что $A={psi:⟨phi,psi⟩ in U}$ и $B={psi:⟨phi,psi⟩ in V}$. Доказать, что если
  $F$ — нормальная последовательность универсальных функций для $n$-го
  проективного класса $bold(P)_n lr((N^N))$ или $bold(C)_n lr((N^N))$, то пара
  $⟨U,V⟩$, где $U={⟨phi,psi⟩:psi in F_1 lr((K^* lr((phi))))}$ и
  $V={⟨phi,psi⟩:psi in F_1 lr((L^* lr((phi))))}$, универсальна для семейства
  $bold(P)_n lr((N^N)) inter 2^(N^N)$ или $bold(C)_n lr((N^N)) inter 2^(N^N)$, и
  множества $U$ и $V$ оба принадлежат $bold(P)_n lr((N^N))$ или
  $bold(C)_n lr((N^N))$.
