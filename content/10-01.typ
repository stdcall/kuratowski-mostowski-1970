#import "statements.typ": folio
#import "statements.typ": example
#import "statements.typ": proof, statement, theorem
#import "indexing.typ": ix
#import "02-defs.typ": all, some
#let sequence = math.op($bold(F)$, limits: true)

В этой главе мы рассмотрим так называемую операцию $A$ и операцию
проектирования, а также различные семейства множеств, получающиеся при помощи
этих операций из множеств некоторого фиксированного семейства, в частности, из
семейства замкнутых множеств пространства $N^N$. Изложенную теорию можно считать
введением в _дескриптивную теорию множеств_.
#ix("Дескриптивная теория множеств")

== Операция $A$ <sec-suslin-operation>

#ix("Операция")#ix("Операция", sub: "A") #ix("Суслин М.", kind: "names")
Операция $A$, введенная Суслиным при исследовании борелевских множеств#footnote[
  М.~Суслин (1894–1919) построил первые примеры проективных множеств, не
  являющихся борелевскими. Для этого он ввел операцию на семействах множеств,
  получившую позже название _операции $A$_. Интересно, что на идею этой операции
  его натолкнула ошибка, которую он нашел в одной из работ #ix(
    "Лебег",
    kind: "names",
  )Лебега. Более подробно об этой теме см. #ix(
    "Серпинский",
    kind: "names",
  )Серпинский @bib:Sierpinski1918, стр.~28.
], определяется следующим образом. Пусть функция $H$ определена на множестве
конечных последовательностей натуральных чисел и принимает в качестве значений
некоторые множества. Такую функцию часто называют _определяющей системой_. Для
данной определяющей системы $H$ и произвольной последовательности $phi in N^N$
положим
#ix("Определяющая система")
$ P_phi=inter.big_(n>=1) H_(phi|_n). $
Значение системы на пустой последовательности при вычислении операции $A$ не
участвует. Здесь $phi|_n$ — последовательность $phi_0,phi_1,dots,phi_(n-1)$
(составленная из первых $n$ членов последовательности $phi$). Сумму всех $P_phi$
называют _результатом операции $A$_ на определяющей системе $H$:
#ix("Результат операции A")
$ A(H)=union.big_(phi in N^N) P_phi=union.big_phi inter.big_(n>=1) H_(phi|_n). $

#example[
  Пусть $F$ — бесконечная последовательность множеств. Зададим определяющую
  систему $H$, полагая
  $ H_e=F_(e_0) $
  для $e in N^(n+1)$ и $H_0=F_0$ для пустой последовательности $e=0$. Тогда
  $ A(H)=union.big_n F_n. $
] <example-suslin-union>

#example[
  Пусть $H'_e=F_n$ для $e in N^(n+1)$ и $H'_0=F_0$. Тогда
  $ A(H')=inter.big_n F_n. $
] <example-suslin-intersection>
Эти примеры показывают, что операция $A$ обобщает операции бесконечного сложения
и бесконечного умножения. Операция $A$ _монотонна_: если $H'_e subset H''_e$ для
каждой конечной последовательности $e$ натуральных чисел, то
$A(H') subset A(H'')$.
#ix("Определяющая система", sub: "регулярная")
Определяющая система $H$ называется _регулярной_, если для любой конечной
непустой последовательности $e$ и любого $n$ от $1$ до ее длины
$ H_e subset H_(e|_n). $
Другими словами, если $e'$ — непустой начальный отрезок последовательности $e$,
то $H_e subset H_(e')$.
_Для любой определяющей системы $H$ определяющая система $H'$, заданная
формулой_
$ H'_e=inter.big_(1<=j<=n) H_(e|_j) quad "для" e in N^n, n>=1, $
_регулярна и $A(H')=A(H)$._ На пустой последовательности положим $H'_0=H_0$.
Таким образом, во многих случаях можно ограничиться регулярными определяющими
системами. Через $m;e$ будем обозначать последовательность, первым членом
которой служит $m$, а дальше расположены члены последовательности $e$.
#ix(
  "последовательность с первым членом m и хвостом e",
  kind: "symbols",
  display: [$m;e$ — последовательность, первый член которой равен $m$, а
    остальные — члены последовательности $e$],
)
Вообще, если $e in N^n$ и $f in N^m$, то через $e;f$ будем обозначать
последовательность длины $n+m$, первые $n$ членов которой совпадают с членами
последовательности $e$, а остальные с членами последовательности $f$.
#ix("конкатенация последовательностей e и f", kind: "symbols", display: [$e;f$ —
  последовательность, полученная приписыванием всех членов $f$ после всех членов
  $e$])

#statement([Лемма], numbered: false)[
  Если определяющая система $H$ регулярна, то для непустого $e$ #math.equation(
    block: true,
    numbering: "(1)",
    $union.big_phi inter.big_(n>=1) H_(phi|_n)
    =union.big_m union.big_psi inter.big_n H_(m;(psi|_n)),$,
  ) <eq-suslin-first-branch>
  #math.equation(
    block: true,
    numbering: "(1)",
    $union.big_phi inter.big_n H_(e;(phi|_n))
    =union.big_k union.big_psi inter.big_n H_(e;(k;(psi|_n))).$,
  ) <eq-suslin-prefixed-branch>
] <lemma-suslin-branches>
#proof[
  Если $x in inter.big_(n>=1) H_(phi|_n)$, положим $psi_n=phi_(n')$. Тогда
  $phi|_(n')=phi_0;(psi|_n)$ и, следовательно,
  $
    x in inter.big_n H_(phi_0;(psi|_n))
    subset union.big_m union.big_psi inter.big_n H_(m;(psi|_n)).
  $
  Обратно, если $x in H_(m;(psi|_n))$ для фиксированного $m$ и произвольного
  $n$, положим $phi_0=m$, $phi_(n')=psi_n$. Тогда $x in H_(phi|_(n'))$ для всех
  $n$. Следовательно, $x in inter.big_(n>=1) H_(phi|_n)$. Равенство
  @eq-suslin-first-branch доказано. Равенство @eq-suslin-prefixed-branch следует
  из @eq-suslin-first-branch, если в нем вместо $H$ взять систему $H'$, для
  которой $H'_f=H_(e;f)$. Поскольку $e$ непусто, по регулярности все множества
  $H_(e;(phi|_n))$ при $n>=1$ содержатся в $H_e$. Поэтому присоединение члена
  при $n=0$ не изменяет их пересечения.
]

Для $p>=1$ положим $kappa(p)=K(p-1)+1$ и $lambda(p)=L(p-1)+1$. Пара
$chevron.l kappa(p),lambda(p) chevron.r$ пробегает все пары положительных
натуральных чисел.

Следующие простые теоремы устанавливают связь между операцией $A$ и операциями
декартова умножения и проектирования. #theorem[
  Если $H$ и $Q$ — определяющие системы и $H_e subset X$, $Q_e subset Y$ для
  каждой конечной последовательности $e in N^n$, то
  $ A(H) times A(Q)=A(U), $
  где для непустых последовательностей определяющая система $U$ задается
  формулой
  $
    U_e=H_(K' lr((e))|_(kappa(n))) times Q_(L' lr((e))|_(lambda(n)))
    quad "для" e in N^n, n>=1.
  $
  Для пустой последовательности можно положить $U_0=H_0 times Q_0$. (Определение
  функций $K$, $L$, $K'$, $L'$ см. в гл.~@chapter-natural-numbers
  §~@sec-pairing-functions.)
] <thm-suslin-cartesian-product>
#proof[
  Пользуясь дистрибутивностью декартова умножения относительно сложения и
  умножения множеств, получаем
  $
    A(H) times A(Q)=(union.big_phi inter.big_(n>=1) H_(phi|_n))
    times (union.big_psi inter.big_(m>=1) Q_(psi|_m)) \
    =union.big_(phi,psi) inter.big_(n,m>=1) (H_(phi|_n) times Q_(psi|_m)).
  $
  Заменим здесь двойную сумму $union.big_(phi,psi)$ на $union.big_theta$ и
  двойное произведение $inter.big_(n,m>=1)$ на $inter.big_(p>=1)$, в слагаемых
  заменим $phi$ на $K^* lr((theta))$, $psi$ на $L^* lr((theta))$, $n$ на
  $kappa(p)$ и $m$ на $lambda(p)$ (гл.~@chapter-infinite-operations
  §~@sec-set-sequence-operations). Тогда $A(H) times A(Q)=A(U)$, ибо
  $K^* lr((theta))|_(kappa(n))=K' lr((theta|_n))|_(kappa(n))$ и аналогично для
  функции $L$.
]

#theorem[
  Множество $A(H)$ представляет собой проекцию на ось $X$ множества
  $M=inter.big_(n>=1) M_n$ пространства $X times N^N$, где
  $ M_n={chevron.l x,phi chevron.r: x in H_(phi|_n)}. $
] <thm-suslin-projection-representation>
Действительно,
$
  x in A(H) equiv some_phi all_(n>=1) (x in H_(phi|_n))
  equiv some_phi (chevron.l x,phi chevron.r in inter.big_(n>=1) M_n)
  equiv some_phi [chevron.l x,phi chevron.r in M].
$

Рассмотрим теперь итерацию операции $A$. Предположим, что каждой конечной
последовательности $e$ сопоставлена определяющая система $G^((e))$, и положим
$ H_e=A(G^((e)))=union.big_phi inter.big_(n>=1) G_(phi|_n)^((e)), $
$
  M=A(H)=union.big_psi inter.big_(m>=1) H_(psi|_m)
  =union.big_psi inter.big_(m>=1) union.big_phi inter.big_(n>=1) G_(phi|_n)^((psi|_m)).
$

#theorem(choice: true)[
  Существует такая определяющая система $S$, что $M=A(S)$ и для каждого $e$
  множество $S_e$ совпадает с одним из множеств $G_(f'')^((f'))$.
] <thm-suslin-idempotence-systems>
#proof[
  В силу формулы @eq-fourfold-baire-operation-reduction
  §~@sec-set-sequence-operations гл.~@chapter-infinite-operations
  #math.equation(
    block: true,
    numbering: "(1)",
    $M=union.big_theta inter.big_(p>=1)
    G_(L^* lr((theta))^((kappa(p)-1))|_(lambda(p)))^((K^* lr((theta))|_(kappa(p)))).$,
  ) <eq-suslin-flattened-branches>
  Пусть для произвольной конечной последовательности $e in N^n$ и $m in N$
  $ e^((m))=sequence_(i<t) e_(J(m,i)), $
  где $t$ — число индексов $i$, для которых $J(m,i)<n$. Для бесконечной
  последовательности положим $e^((m))_i=e_(J(m,i))$. Обозначим через $d(e)$
  длину последовательности $e$ и для $d(e)>=1$ положим #math.equation(
    block: true,
    numbering: "(1)",
    $S_e
    =G_(L' lr((e))^((kappa(d(e))-1))|_(lambda(d(e))))^((K' lr((e))|_(kappa(d(e))))).$,
  ) <eq-suslin-flattened-system>
  Для пустого $e$ положим
  $S_0=G_(chevron.l 0 chevron.r)^((chevron.l 0 chevron.r))$. Тогда для каждого
  $theta in N^N$ и $p>=1$ #math.equation(
    block: true,
    numbering: "(1)",
    $S_(theta|_p)
    =G_(L^* lr((theta))^((kappa(p)-1))|_(lambda(p)))^((K^* lr((theta))|_(kappa(p)))).$,
  ) <eq-suslin-system-prefix>
  Действительно, подставляя в @eq-suslin-flattened-system $e=theta|_p$ и
  принимая во внимание равенство $d(theta|_p)=p$, мы видим, что достаточно
  доказать, что #math.equation(
    block: true,
    numbering: "(1)",
    $K' lr((theta|_p))|_(kappa(p))
    =K^* lr((theta))|_(kappa(p)),$,
  ) <eq-suslin-first-coordinate-prefix>
  #math.equation(
    block: true,
    numbering: "(1)",
    $L' lr((theta|_p))^((kappa(p)-1))|_(lambda(p))
    =L^* lr((theta))^((kappa(p)-1))|_(lambda(p)).$,
  ) <eq-suslin-row-prefix>
  Равенство @eq-suslin-first-coordinate-prefix верно, поскольку
  $K' lr((theta|_p))$ — конечная последовательность длины $p$, членами которой
  служат $K(theta_i)$, и потому левая и правая части этого равенства
  представляют собой последовательности длины $kappa(p)$, членами которых служат
  $K(theta_i)$. (Мы учитываем здесь, конечно, что $kappa(p)<=p$, см.
  стр.~#folio[@eq-pairing-projection-bounds].) Для доказательства равенства
  @eq-suslin-row-prefix заметим, что доступные члены строки имеют индексы
  $J(kappa(p)-1,i)<p$. Так как $J(kappa(p)-1,lambda(p)-1)=p-1$ и $J$ строго
  возрастает по второму аргументу, таких членов ровно $lambda(p)$. Они равны
  $L(theta_(J(kappa(p)-1,i)))$ при $i<lambda(p)$. Поэтому обе части
  @eq-suslin-row-prefix совпадают. Итак, @eq-suslin-system-prefix доказано.
  Сравнивая его с @eq-suslin-flattened-branches, получаем $M=A(S)$, что и
  требовалось доказать.
]
