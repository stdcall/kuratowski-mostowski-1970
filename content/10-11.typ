#import "statements.typ": fresh-par
#import "statements.typ": definition, ed-note, proof, statement, theorem
#import "indexing.typ": ix
#import "02-defs.typ": all, some
#let lemma = statement.with([Лемма])

== Проблема проективности множеств, определенных по трансфинитной индукции <sec-projective-uniformization>

Пусть $H$ — функция, ставящая в соответствие каждому множеству
$M subset (N^N)^k = X$ множество $H(M) subset X$. По теореме об определениях по
индукции для каждого $Z subset X$ существует такая последовательность типа
$Omega$, что $D_0 = Z$, $D_(xi+1) = H(D_xi)$,
$D_lambda = union.big_(xi < lambda) D_xi$, если $lambda$ — ненулевое предельное
порядковое число.

Пусть $E = union.big_(xi < Omega) D_xi$. В этом параграфе мы исследуем вопрос о
проективности множества $E$#footnote[Эта проблема в более общем виде была решена
  #ix("Куратовский К.", kind: "names")Куратовским @bib:Kuratowski1936b.].

Воспользуемся общей идеей геометризации порядковых чисел. Положим
$ D' = {chevron.l phi,x chevron.r: (phi in Q) and (x in D_(t(phi)))}. $
Очевидно, что $x in E equiv some_phi [chevron.l phi,x chevron.r in D']$. Поэтому
для вычисления проективного класса множества $E$ достаточно найти проективный
класс множества $D'$.

Обозначим через $A^((phi))$ множество ${y: chevron.l phi,y chevron.r in A}$, где
$A subset N^N times Y$, $Y$ — произвольное пространство. Проективные классы
$bold(P)_n lr((N^N)) inter 2^((N^N)^k)$ и
$bold(C)_n lr((N^N)) inter 2^((N^N)^k)$ будем обозначать $bold(P)_(n,k)$ и
$bold(C)_(n,k)$ или просто $bold(P)_n$ и $bold(C)_n$, если $k$ фиксировано.

#definition(numbered: false)[
  #ix("Функция", sub: "проективная")Функция $H in (2^X)^(2^X)$ называется
  _проективной класса $bold(P)_n$ ($bold(C)_n$)_, если для каждого множества
  $A in bold(P)_(n,k+2)$ ($A in bold(C)_(n,k+2)$) множество
  ${chevron.l phi,psi,x chevron.r: x in H(A^((phi)(psi)))}$ принадлежит классу
  $bold(P)_(n,k+2)$ ($bold(C)_(n,k+2)$).
] <def-projective-set-operation>

#fresh-par[
  В дальнейшем мы будем рассматривать только функции класса $bold(P)_n$, но все
  наши рассуждения без труда можно перенести на функции класса $bold(C)_n$.
]

#lemma[
  Если $H$ — функция класса $bold(P)_n$ $(n >= 1)$, то
  $ (M subset X) and (M in bold(P)_n) arrow.r H(M) in bold(P)_n. $
] <lem-projective-operation-preserves-class>

#proof[
  Если $M in bold(P)_n$, то $A = N^N times N^N times M$ принадлежит классу
  $bold(P)_(n,k+2)$, а потому и множество
  $
    B = {chevron.l phi,psi,x chevron.r: x in H(A^((phi)(psi)))}
    = {chevron.l phi,psi,x chevron.r: x in H(M)}
  $
  принадлежит классу $bold(P)_(n,k+2)$. Следовательно, $H(M)$ — проекция
  множества $B$:
  $ x in H(M) equiv some_(phi,psi) [chevron.l phi,psi,x chevron.r in B]. $
  Таким образом, $H(M) in bold(P)_n$, поскольку $n >= 1$.
]

#lemma[
  Если $Z in bold(P)_(n,k)$ и $H$ — проективная функция класса $bold(P)_n$
  $(n >= 1)$, то $D_xi in bold(P)_(n,k)$ для всех $xi < Omega$.
] <lem-projective-transfinite-stages>

#proof[
  Пусть $K = {xi < Omega: D_xi in bold(P)_n}$ и $W(alpha) subset K$. Согласно
  принципу индукции, достаточно доказать, что $alpha in K$. Для $alpha = 0$ это
  очевидно, ибо $D_0 = Z in bold(P)_n$. Если $alpha$ — ненулевое предельное
  порядковое число, то $D_alpha$ — сумма счетного числа множеств класса
  $bold(P)_n$, поэтому $D_alpha in bold(P)_n$ (см. §~@sec-universal-functions).
  Наконец, если $alpha = beta + 1$, то $D_beta in bold(P)_n$ по предположению
  индукции, тогда $D_alpha = H(D_beta) in bold(P)_n$ по лемме
  @lem-projective-operation-preserves-class.
]

#lemma[
  При тех же условиях, что в лемме @lem-projective-transfinite-stages, для
  каждого $alpha < Omega$ сумма
  $union.big_(xi < alpha) (C_xi lr((U)) times D_xi)$ принадлежит классу
  $bold(P)_(n,k+1)$.
] <lem-projective-countable-rank-union>

#proof[
  Действительно, конституента $C_xi lr((U))$ представляет собой борелевское
  множество, а класс $bold(P)_n$ замкнут относительно операций счетного
  суммирования и декартова умножения.
]

Положим
$ K_q = {phi: sigma^c lr((q)) "— последний элемент множества" I_U lr((phi))}. $
В теореме @th-universal-sieve-last-element-borel §~@sec-universal-sieve было
доказано, что $K_q$ — борелевское множество. Здесь и далее $q != 0$. Обозначим
через $T$ множество $T(U,U)$ (§~@sec-sieve-constituents). Для $phi,psi in Q$
условие $t(phi) <= t(psi)$ эквивалентно условию
$chevron.l phi,psi chevron.r in T$.

Для краткости положим также $J_psi = {q in N: q != 0 and some_m (psi_m = q)}$.
Ограничение $q in J_psi$ означает, что $sigma^c lr((q))$ действительно
принадлежит $I_U lr((psi))$.

#lemma[
  Если $Z in bold(P)_n$, $H$ — функция класса $bold(P)_n$ $(n >= 1)$ и
  $chevron.l phi,x chevron.r in D'$, то существует такое множество
  $A subset N^N times X$, что #math.equation(
    block: true,
    numbering: "(1)",
    $
      chevron.l phi,x chevron.r in A,
    $,
  ) <eq-projective-recursion-witness-point>
  #math.equation(
    block: true,
    numbering: "(1)",
    $
      psi in C_0 lr((U)) arrow.r A^((psi)) = Z,
    $,
  ) <eq-projective-recursion-witness-zero>
  #math.equation(
    block: true,
    numbering: "(1)",
    $
      (psi in Q) and (chevron.l psi,phi chevron.r in T) and (psi in K_q) and (q != 0) \
      arrow.r (A^((psi)) = H(A^((epsilon(psi, q)))),
    $,
  ) <eq-projective-recursion-witness-successor>
  #math.equation(
    block: true,
    numbering: "(1)",
    $
      (psi in Q - C_0 lr((U))) and (chevron.l psi,phi chevron.r in T)
      and all_(q != 0) (psi in.not K_q) \
      arrow.r (A^((psi)) = union.big_(q in J_psi) A^((epsilon(psi, q)))),
    $,
  ) <eq-projective-recursion-witness-limit>
  #math.equation(
    block: true,
    numbering: "(1)",
    $
      A in bold(P)_(n,k+1).
    $,
  ) <eq-projective-recursion-witness-class>

  Обратно, если существует множество $A$, обладающее свойствами
  @eq-projective-recursion-witness-point–@eq-projective-recursion-witness-class,
  и $phi in Q$, то $chevron.l phi,x chevron.r in D'$.
] <lem-projective-recursion-witness>

#proof[
  Прямое утверждение леммы следует из того, что множество
  $ A = union.big_(xi <= t(phi)) (C_xi lr((U)) times D_xi) $
  обладает свойствами
  @eq-projective-recursion-witness-point–@eq-projective-recursion-witness-class.

  Для доказательства обратного утверждения предположим, что $A$ обладает
  свойствами
  @eq-projective-recursion-witness-point–@eq-projective-recursion-witness-class
  и $phi in Q$. Пусть $alpha = t(phi)$. Покажем индукцией по $beta$, что если
  $beta <= alpha$, то #math.equation(
    block: true,
    numbering: "(1)",
    $
      t(psi) = beta arrow.r A^((psi)) = D_beta.
    $,
  ) <eq-projective-recursion-witness-stage>

  Обозначим через $Y$ множество, состоящее из всех счетных порядковых чисел
  $> alpha$ и тех порядковых чисел $<= alpha$, для которых верно
  @eq-projective-recursion-witness-stage. Предположим, что $W(beta) subset Y$.
  Достаточно доказать, что $beta in Y$. Очевидно, можно считать, что
  $beta <= alpha$. Если $beta = 0$, то $beta$ удовлетворяет условию
  @eq-projective-recursion-witness-stage, так как $t(psi) = 0$ означает, что
  $psi in C_0 lr((U))$, и тогда по @eq-projective-recursion-witness-zero
  $A^((psi)) = Z = D_0$.

  Если $beta = gamma + 1$ и $t(psi) = beta$, то
  $overline(I_U lr((psi))) = gamma + 1 <= alpha$. Поэтому
  $chevron.l psi,phi chevron.r in T$, $psi in Q$ и существует такое число
  $q != 0$, что $sigma^c lr((q))$ — последний элемент множества $I_U lr((psi))$,
  т.~е. $psi in K_q$. Тогда в силу @eq-projective-recursion-witness-successor
  $A^((psi)) = H(A^((epsilon(psi, q))))$, а так как (см. §~@sec-universal-sieve)
  $t(epsilon(psi, q)) = gamma in Y$, то $A^((epsilon(psi, q))) = D_gamma$ и
  $A^((psi)) = H(D_gamma) = D_(gamma+1) = D_beta$.

  Если $beta$ — ненулевое предельное порядковое число и $t(psi) = beta$, то
  $overline(I_U lr((psi))) <= alpha$, откуда $psi in Q$ и
  $chevron.l psi,phi chevron.r in T$. Кроме того, $psi in.not K_q$ для всех
  натуральных $q != 0$. В силу @eq-projective-recursion-witness-limit
  $A^((psi)) = union.big_(q in J_psi) A^((epsilon(psi, q)))$. С другой стороны,
  $t(epsilon(psi, q)) < t(psi) = beta$ для каждого $q in J_psi$, причем каждое
  порядковое число $gamma < beta$ можно представить в виде $t(epsilon(psi, q))$,
  где $q in J_psi$. Так как $t(epsilon(psi, q)) in Y$, то
  $
    A^((psi)) = union.big_(q in J_psi) D_(t(epsilon(psi, q)))
    = union.big_(gamma < beta) D_gamma = D_beta,
  $
  и формула @eq-projective-recursion-witness-stage доказана. Подставляя в нее
  $beta = t(phi)$ и $psi = phi$, получаем $A^((phi)) = D_(t(phi))$. В силу
  @eq-projective-recursion-witness-point
  $
    chevron.l phi,x chevron.r in C_(t(phi)) lr((U)) times D_(t(phi)) subset D',
  $
  и лемма доказана.#ed-note[В предельной ветви требуется ненулевой ранг и
    суммирование по $q in J_psi$. Иначе при пустом $I_U lr((psi))$ пустая сумма
    противоречила бы начальному значению $Z$, а код $q$ элемента вне
    $I_U lr((psi))$ может дать $t(epsilon(psi, q)) = t(psi)$ вместо меньшего
    ранга. Для кода члена вполне упорядоченного множества операция $epsilon$
    выделяет его собственный начальный отрезок, поэтому индукция в
    доказательстве корректна.]
]



Пусть теперь $F$ — такая универсальная функция для класса $bold(P)_(n,k+1)$, что
множество
$ W = {chevron.l theta,x chevron.r: x in F(theta)} $
принадлежит классу $bold(P)_(n,k+2)$. Существование такой функции было доказано
в §~@sec-universal-functions. Заметим, что по определению
$W^((theta)) = F(theta)$.

Каждое множество $A in bold(P)_(n,k+1)$ можно представить в виде $F(theta)$,
т.~е. в виде $W^((theta))$, причем $W^((theta)) in bold(P)_(n,k+1)$ для каждого
$theta$. Подставляя $A = W^((theta))$ в лемму @lem-projective-recursion-witness,
получаем ее новую формулировку:

#lemma[
  Если $Z in bold(P)_(n,k)$ и $H$ — функция класса $bold(P)_n$ $(n >= 1)$, то
  условие $chevron.l phi,x chevron.r in D'$ эквивалентно существованию такой
  точки $theta in N^N$, что для всех $psi$ #math.equation(
    block: true,
    numbering: "(1)",
    $
      (chevron.l theta,phi,x chevron.r in W) and (phi in Q),
    $,
  ) <eq-projective-universal-witness-point>
  #math.equation(
    block: true,
    numbering: "(1)",
    $
      psi in C_0 lr((U)) arrow.r (W^((theta)(psi)) = Z),
    $,
  ) <eq-projective-universal-witness-zero>
  #math.equation(
    block: true,
    numbering: "(1)",
    $
      all_(q != 0) {(psi in Q) and (chevron.l psi,phi chevron.r in T) and (psi in K_q) \
        arrow.r [W^((theta)(psi)) = H(W^((theta)(epsilon(psi, q))))]},
    $,
  ) <eq-projective-universal-witness-successor>
  #math.equation(
    block: true,
    numbering: "(1)",
    $
      (psi in Q - C_0 lr((U))) and (chevron.l psi,phi chevron.r in T)
      and all_(q != 0) (psi in.not K_q) \
      arrow.r (W^((theta)(psi)) = union.big_(q in J_psi) W^((theta)(epsilon(psi, q)))).
    $,
  ) <eq-projective-universal-witness-limit>
] <lem-projective-universal-recursion-witness>

Эта лемма позволяет решить проблему проективности множества $D'$. Действительно,
по лемме @lem-projective-universal-recursion-witness
$
  chevron.l phi,x chevron.r in D' equiv some_theta all_psi [Phi_1 and Phi_2 and Phi_3 and Phi_4],
$
где $Phi_1$–$Phi_4$ — высказывательные функции
@eq-projective-universal-witness-point–@eq-projective-universal-witness-limit.
Пусть $H_i = {chevron.l phi,x,theta,psi chevron.r: Phi_i}$ для $i = 1,2,3,4$.
Тогда #math.equation(
  block: true,
  numbering: "(1)",
  $
    chevron.l phi,x chevron.r in D' equiv
    some_theta all_psi [chevron.l phi,x,theta,psi chevron.r in H_1 inter H_2 inter H_3 inter H_4].
  $,
) <eq-projective-recursion-quantifier-form>

#lemma[
  Если $n >= 1$, то множества $H_i$ принадлежат классу $bold(C)_(n+1,k+3)$ для
  $i = 1,2,3,4$.
] <lem-projective-recursion-matrix-classes>

#proof[
  Множество $H_1$ получается из множества
  $[W inter (N^N times Q times X)] times N^N$ с помощью перестановки координат
  $(theta,phi,x,psi)$ в $(phi,x,theta,psi)$. Поэтому $H_1$ принадлежит классу
  $bold(C)_(n+1,k+3)$, ибо $W in bold(P)_(n,k+2) subset bold(C)_(n+1,k+2)$,
  $Q in bold(C)_(1,1) subset bold(C)_(n+1,1)$.

  Множество $H_2$ можно задать при помощи эквивалентностей
  $
    chevron.l phi,x,theta,psi chevron.r in H_2 \
    equiv {(psi in.not C_0 lr((U))) or
      all_y [(y in W^((theta)(psi))) equiv (y in Z)]} \
    equiv all_y {(psi in.not C_0 lr((U))) or
      [(chevron.l theta,psi,y chevron.r in W) and (y in Z)] or \
      or [(chevron.l theta,psi,y chevron.r in.not W) and (y in.not Z)]} \
    equiv not some_y {[psi in C_0 lr((U))] and \
      and [(chevron.l theta,psi,y chevron.r in.not W) or (y in.not Z)] and \
      and [(chevron.l theta,psi,y chevron.r in W) or (y in Z)]}.
  $

  Высказывательная функция $Theta$ в фигурных скобках определяет множество,
  представляющее собой произведение борелевского множества (первый сомножитель в
  квадратных скобках), множества класса $bold(C)_n$ (второй сомножитель в
  квадратных скобках) и множества класса $bold(P)_n$ (третий сомножитель в
  квадратных скобках). Следовательно, это множество принадлежит классу
  $bold(P)_(n+1)$. Записывая перед высказывательной функцией $Theta$ квантор
  существования $some_y$, мы не изменим проективного класса множества,
  определенного этой функцией, потому что класс $bold(P)_(n+1)$ замкнут
  относительно операции проектирования. Таким образом, высказывательная функция
  $not some_y Theta$ определяет множество класса $bold(C)_(n+1)$.

  Для множеств $H_3$ и $H_4$ рассуждения аналогичны. Множество $H_3$ можно
  определить при помощи эквивалентностей #math.equation(
    block: true,
    numbering: "(1)",
    $
      chevron.l phi,x,theta,psi chevron.r in H_3 \
      equiv all_(q != 0) {Theta_q lr((phi,psi)) or
        all_y [(y in W^((theta)(psi))) equiv (y in H(W^((theta)(epsilon(psi, q)))))]} \
      equiv all_y all_(q != 0) {Theta_q lr((phi,psi)) or \
        or [(chevron.l theta,psi,y chevron.r in W) and
          (y in H(W^((theta)(epsilon(psi, q)))))] or \
        or [(chevron.l theta,psi,y chevron.r in.not W) and
          (y in.not H(W^((theta)(epsilon(psi, q)))))]},
    $,
  ) <eq-projective-recursion-successor-matrix>
  где $Theta_q$ — высказывательная функция
  $ not [(psi in Q) and (chevron.l psi,phi chevron.r in T) and (psi in K_q)]. $

  Очевидно, что высказывательная функция $Theta_q$ определяет множество класса
  $bold(P)_2 inter bold(C)_2$ (так как $Q$ — множество класса $bold(C)_1$, $T$ —
  аналитическое множество и $K_q$ — борелевское множество).

  Высказывательная функция $chevron.l theta,psi,y chevron.r in W$ определяет
  множество класса $bold(P)_n$, так как $W in bold(P)_n$. С другой стороны,
  высказывательная функция $y in H(W^((theta)(epsilon(psi, q))))$ определяет
  множество класса $bold(P)_n$, так как $H$ — функция класса $bold(P)_n$.
  Следовательно, высказывательная функция
  $
    (chevron.l theta,psi,y chevron.r in W) and
    (y in H(W^((theta)(epsilon(psi, q)))))
  $
  определяет множество класса $bold(P)_n$. Можно показать, что высказывательная
  функция, стоящая в последних квадратных скобках в правой части в
  @eq-projective-recursion-successor-matrix, определяет класс $bold(C)_n$.
  Отсюда следует (подобно тому, как это было сделано для множества $H_2$), что
  $H_3 in bold(C)_(n+1,k+3)$.

  Аналогично из эквивалентности
  $
    chevron.l phi,x,theta,psi chevron.r in H_4 \
    equiv all_y {Theta^* or
      [(chevron.l theta,psi,y chevron.r in W) and
        some_(q in J_psi) (chevron.l theta,epsilon(psi, q),y chevron.r in W)] or \
      or [(chevron.l theta,psi,y chevron.r in.not W) and
        all_(q in J_psi) (chevron.l theta,epsilon(psi, q),y chevron.r in.not W)]},
  $
  где $Theta^*$ — высказывательная функция
  $
    not [(psi in Q - C_0 lr((U))) and (chevron.l psi,phi chevron.r in T)
      and all_(q != 0) (psi in.not K_q)],
  $
  получаем, что $H_4 in bold(C)_(n+1,k+3)$.
  #ed-note[В обеих последних проверках отрицание предпосылки принадлежит
    $bold(P)_2 inter bold(C)_2$, как конечная булева комбинация аналитических
    множеств. Оставшаяся матрица — конечная булева комбинация множеств классов
    $bold(P)_n$ и $bold(C)_n$, поэтому принадлежит обоим классам $bold(P)_(n+1)$
    и $bold(C)_(n+1)$. Кванторы по натуральному $q$ не повышают класс, а
    всеобщий квантор по $y in X$ сохраняет $bold(C)_(n+1)$. Это обосновывает
    также граничный случай $n = 1$. В формуле для $H_4$ отрицание должно
    относиться ко всей предпосылке предельной ветви.]
]

Из формулы @eq-projective-recursion-quantifier-form и леммы
@lem-projective-recursion-matrix-classes вытекает

#context counter(figure.where(kind: "theorem")).update(0)
#theorem[
  Если $Z in bold(P)_(n,k)$ и $H$ — проективная функция класса $bold(P)_n$
  $(n >= 1)$, то $D'$ и $E$ — проективные множества класса $bold(P)_(n+2)$.
] <th-projective-transfinite-recursion>

#proof[
  В силу @eq-projective-recursion-quantifier-form
  $
    chevron.l phi,x chevron.r in D' equiv
    some_theta not some_psi (chevron.l phi,x,theta,psi chevron.r in.not H_1 inter H_2 inter H_3 inter H_4).
  $

  Дополнение множества $H_1 inter H_2 inter H_3 inter H_4$ принадлежит классу
  $bold(P)_(n+1)$. Квантор $some_psi$ соответствует операции проектирования и,
  следовательно, дает множество того же самого класса $bold(P)_(n+1)$;
  применение операции отрицания дает высказывательную функцию, определяющую
  множество класса $bold(C)_(n+1)$, а повторное проектирование, соответствующее
  квантору $some_theta$, дает множество класса $bold(P)_(n+2)$.

  Из доказанного выше результата и эквивалентности
  $ x in E equiv some_phi (chevron.l phi,x chevron.r in D') $
  следует, что теорема верна и для множества $E$.
]

Аналогично можно показать, что если $Z in bold(C)_(n,k)$, а $H$ — проективная
функция класса $bold(C)_n$ $(n >= 1)$, то множества $D'$ и $E$ принадлежат
классу $bold(P)_(n+2)$.

Проверка проективности функции $H$ и вычисление ее класса, вообще говоря, не
представляет трудности, если
$ x in H(M) equiv Phi(x, M), $
где $Phi$ — высказывательная функция, в которой связанные переменные ограничены
множествами $N$ и $N^N$. Например, если все кванторы, фигурирующие в $Phi$,
связывают переменные, пробегающие множество натуральных чисел, то $H$ —
борелевская функция.
