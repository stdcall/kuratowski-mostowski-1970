#import "statements.typ": corollary, exercise-numbers, folio, proof, theorem
#import "indexing.typ": ix
#import "02-defs.typ": all, some

== Универсальное решето и функция $t$ <sec-universal-sieve>

Каждой точке $phi$ пространства $N^N$ сопоставим порядковый тип $t(phi)$
множества
$
  {sigma^c lr((phi_0)),sigma^c lr((phi_1)),dots,sigma^c lr((phi_n)),dots} - {0} subset cal(S),
$
упорядоченного отношением $prec.eq$.

По теореме @th-finite-sequence-dense-order §~@sec-sieves и в силу
универсальности типа $eta$ (стр.~#folio[@th-countable-order-eta-embedding]) для
каждого счетного порядкового типа $tau$ найдется такая точка $phi in N^N$, что
$t(phi) = tau$. Действительно, если $tau$ — порядковый тип непустого множества
$E subset cal(S)$ и $e_0,e_1,dots$ — бесконечная последовательность (возможно, с
повторениями) элементов из $E$, то достаточно в качестве $phi$ взять
последовательность $phi_n = sigma(e_n)$. Если $E = 0$, то в качестве $phi$
достаточно взять последовательность, все члены которой равны $0$.

Обозначим через $Q$ множество тех $phi$, для которых $t(phi)$ — порядковое
число.

#theorem[
  Множество $N^N - Q$ — аналитическое. Существует такое борелевское решето $U$
  (точнее, решето класса $bold(F)_sigma$), что $N^N - Q = R(U)$, и для каждого
  $alpha < Omega$ конституента $C_alpha lr((U))$ состоит из тех $phi$, для
  которых $t(phi) = alpha$.
] <th-universal-sieve-ordinal-rank>

#proof[
  Для $e in cal(S)$ положим
  $ U_e = {phi: some_n (sigma^c lr((phi_n)) = e)}. $

  Множество $U_e$ принадлежит классу $bold(F)_sigma$, поскольку
  $
    phi in U_e equiv some_(n,q) [(phi_n = q) and (q != 0) and (sigma^c lr((q)) = e)],
  $
  а множество ${phi: phi_n = q} = A_(n,q)$ замкнуто. Множество $I_U lr((phi))$
  состоит из всех непустых последовательностей $sigma^c lr((phi_n))$, поэтому
  $overline(I_U lr((phi))) = t(phi)$, и теорема доказана.
]

Решето $U$ называется #ix("Решето", sub: "универсальное")_универсальным_. Такое
название объясняется тем, что среди множеств $I_U lr((phi))$ встречаются
упорядоченные множества всех возможных счетных типов. В частности, конституенты
$C_alpha lr((U))$ непусты для всех $alpha < Omega$#footnote[
  Фактически (с точностью до несущественных деталей) множество $Q$ и решето $U$
  были определены еще #ix("Лебег", kind: "names")Лебегом @bib:Lebesgue1905.].

Используя множество $Q$ и конституенты $C_alpha lr((U))$, можно провести
_геометризацию_ теории порядковых чисел $< Omega$. Она заключается в том, что
каждое отношение $R(alpha,beta,gamma,dots)$ между порядковыми числами $< Omega$
можно заменить отношением $R'$ между элементами пространства $N^N$, имеющим
место для точек $phi,psi,theta,dots$ тогда и только тогда, когда
$R(t(phi),t(psi),t(theta),dots)$#footnote[Этот способ исследования порядковых
  чисел принадлежит #ix("Куратовский К.", kind: "names")Куратовскому. Подробное
  изложение можно найти в его монографии @bib:Kuratowski1966.].

Здесь мы не будем больше останавливаться на этом вопросе, введем лишь две
операции, которые нам понадобятся в §~@sec-projective-uniformization.

Для $phi in N^N$ и $q in N - {0}$ обозначим через $epsilon(phi, q)$
последовательность $psi$, заданную формулой
$
  psi_n = cases(
    phi_n & "если" sigma^c lr((phi_n)) prec sigma^c lr((q)) "или" phi_n = 0,
    0 & "если" sigma^c lr((phi_n)) succ.eq sigma^c lr((q))
  ),
$
и положим $epsilon(phi, 0) = phi$.

#theorem[
  Для каждого $phi in N^N$ и $q in N - {0}$ множество
  $I_U lr((epsilon(phi, q)))$ состоит из тех элементов множества
  $I_U lr((phi))$, которые $prec sigma^c lr((q))$. Более того, для каждого $q$
  множество ${chevron.l phi,psi chevron.r: psi = epsilon(phi, q)}$ борелевское.
] <th-universal-sieve-initial-restriction>

#proof[
  Первое утверждение теоремы следует из того, что $I_U lr((phi))$ состоит из
  всех конечных непустых последовательностей вида $sigma^c lr((phi_n))$, а
  $I_U lr((epsilon(phi, q)))$ — из тех последовательностей
  $sigma^c lr((phi_n))$, которые $prec sigma^c lr((q))$. При $q = 0$ график
  является замкнутой диагональю $psi = phi$. Для $q != 0$ второе утверждение
  следует из того, что
  $
    [psi = epsilon(phi, q)] equiv all_n
    {{(psi_n = phi_n) and [(phi_n = 0) or (sigma^c lr((phi_n)) prec sigma^c lr((q)))]} or \
      or [(psi_n = 0) and (sigma^c lr((q)) prec.eq sigma^c lr((phi_n)))]} equiv \
    all_n some_p ((phi_n = p) and
      {{(psi_n = p) and [(p = 0) or (sigma^c lr((p)) prec sigma^c lr((q)))]} or \
        or [(psi_n = 0) and (sigma^c lr((q)) prec.eq sigma^c lr((p)))]}).
  $
]

#theorem[
  Если $q != 0$, то множество
  $ {phi: sigma^c lr((q)) "— последний элемент в" I_U lr((phi))} $
  борелевское.
] <th-universal-sieve-last-element-borel>

Действительно, это множество равно
$
  {phi: some_n all_m {(phi_n = q) and
      [(phi_m = 0) or (sigma^c lr((phi_m)) prec.eq sigma^c lr((q)))]}}.
$

Докажем теперь две важные теоремы о множествах класса $bold(C)_1$. Первая из них
(теорема @th-coanalytic-universal-sieve-preimage) показывает, что $Q$ — в
некотором смысле универсальное множество, а вторая (теорема
@th-borel-sieve-boundedness) дает необходимое и достаточное условие того, чтобы
множество было борелевским.

#theorem[
  Для каждого множества $M subset X$ из класса $bold(C)_1$ существует функция
  $f in (N^N)^X$, график которой ${chevron.l x,phi chevron.r: phi = f(x)}$
  представляет собой борелевское множество и $M = f^(-1) lr((Q))$. Другими
  словами, _каждое множество класса $bold(C)_1$ является борелевским прообразом
  множества
  $Q$_.
] <th-coanalytic-universal-sieve-preimage>

#proof[
  Пусть $e_0,e_1,dots$ — последовательность всех элементов множества $cal(S)$.
  Пусть $X - M = R(L)$, где $L$ — замкнутое решето, и $f(x)$ —
  последовательность $phi$, заданная формулой
  $
    phi_n = cases(
      0 & "если" e_n in.not I_L lr((x)) "(т. е." x in.not L_(e_n) "),",
      sigma(e_n) & "если" e_n in I_L lr((x)) "(т. е." x in L_(e_n) ")."
    )
  $

  График функции $f$ будет борелевским, поскольку
  $
    (f(x) = phi) equiv all_n {[(x in.not L_(e_n)) and (phi_n = 0)] or
      [(x in L_(e_n)) and (phi_n = sigma(e_n))]},
  $
  а множества $L_(e_n)$ борелевские по предположению.

  Пусть $x in X$ и $phi = f(x)$. По определению $I_U lr((phi)) = I_L lr((x))$,
  откуда $t(phi) = overline(I_L lr((x)))$. Следовательно, $t(phi)$ будет
  порядковым числом тогда и только тогда, когда множество $I_L lr((x))$ будет
  вполне упорядоченным. Таким образом,
  $
    (x in M) equiv (x in X - R(L)) equiv {t(phi) "— порядковое число"} \
    equiv (phi in Q) equiv (f(x) in Q),
  $
  а потому $M = f^(-1) lr((Q))$.
]

#corollary(choice: true)[
  Множество $Q$ не борелевское#footnote[Этот результат принадлежит #ix(
      "Лузин Н. Н.",
      kind: "names",
    )Лузину и #ix("Серпинский", kind: "names")Серпинскому @bib:Luzin1923.].
] <cor-universal-ordinal-set-not-borel>

#proof[
  Пусть $M in bold(C)_1$ — не борелевское множество пространства $N^N$ (см.
  §~@sec-universal-functions). По теореме
  @th-coanalytic-universal-sieve-preimage $M = f^(-1) lr((Q))$; поэтому
  $
    (psi in M) equiv (f(psi) in Q) equiv some_phi [(f(psi) = phi) and (phi in Q)],
  $
  $
    (psi in M) equiv all_phi [(f(psi) = phi) arrow.r (phi in Q)]
    equiv not some_phi [(f(psi) = phi) and (phi in.not Q)].
  $

  Если бы множество $Q$ было борелевским, то из этих формул следовало бы, что
  $M$ также борелевское, ибо оно тогда принадлежало бы классу
  $bold(P)_1 inter bold(C)_1$, а в пространстве $N^N$ пересечение
  $bold(P)_1 inter bold(C)_1$ совпадает с классом борелевских множеств (см.
  §~@sec-analytic-sets).
]

#corollary(choice: true)[
  Понятие вполне упорядочения для подмножеств из $N$ нельзя определить с помощью
  операций алгебры высказываний и кванторов, рассматриваемых только на
  $N$#footnote[Результат принадлежит #ix("Тарский", kind: "names")Тарскому
    @bib:Tarski1936, а приведенное здесь доказательство — #ix(
      "Куратовский К.",
      kind: "names",
    )Куратовскому @bib:Kuratowski1937.].
] <cor-well-order-not-arithmetically-definable>

#proof[
  Пусть
  $
    {R "— отношение вполне упорядочения" \
      "для подмножества из" N} equiv Phi(R),
  $
  где $Phi$ — высказывательная функция, построенная из выражений вида $x R y$,
  $x = y$ с помощью операций алгебры высказываний и кванторов, рассматриваемых
  только на $N$.

  Для $phi in N^N$ положим
  $
    D_phi = {n in N: (phi_n != 0) and all_(k < n) (phi_k != phi_n)}, \
    R_phi = {chevron.l m,n chevron.r: (m in D_phi) and (n in D_phi)
      and (sigma^c lr((phi_m)) prec.eq sigma^c lr((phi_n)))}.
  $

  Очевидно, что ${phi: m R_phi n}$ — борелевское множество, тогда и
  ${phi: Phi(R_phi)}$, где $Phi$ — высказывательная функция описанного только
  что вида, — борелевское множество.

  Следовательно, борелевским будет множество
  $ {phi: R_phi "— отношение вполне упорядочения"}, $
  что невозможно, так как
  $
    {R_phi "— отношение вполне упорядочения"} \
    equiv {"множество" I_U lr((phi)) "вполне упорядочено"} \
    equiv phi in Q.
  $
  Здесь $n arrow.r sigma^c lr((phi_n))$ взаимно однозначно и с сохранением
  порядка отображает $D_phi$ на $I_U lr((phi))$. При отсутствии ненулевых
  значений $D_phi = emptyset$, $R_phi = emptyset$; пустое упорядочение вполне
  упорядочено и соответствует $t(phi) = 0$.
]

#theorem(choice: true)[
  Пусть $M$ — произвольное подмножество пространства $X$. Следующие три условия
  эквивалентны:

  #enum(
    numbering: "(I)",
    [
      $M in bold(P)_1$ и для каждого борелевского решета $L$ равенство
      $M = R(L)$ влечет существование такого $alpha_0 < Omega$, что все
      конституенты $C_alpha lr((L))$ для $alpha > alpha_0$ пусты,
    ],
    [
      существуют борелевское решето $L$ и число $alpha_0 < Omega$, для которых
      $M = R(L)$ и $C_alpha lr((L)) = 0$ при $alpha > alpha_0$,
    ],
    [
      $M in bold(P)_1 inter bold(C)_1$.
    ],
  )


] <th-borel-sieve-boundedness>

#proof[
  #enum(
    numbering: "(I)",
    [
      $arrow.r$ (II). Действительно, если $M in bold(P)_1$, то $M = R(L)$ для
      некоторого борелевского решета $L$. В силу условия (I) для каждого такого
      решета существует такое порядковое число $alpha_0 < Omega$, что все
      конституенты с индексами $> alpha_0$ пусты.
    ],
    [
      $arrow.r$ (III). По условию (II)
      $
        X - M = union.big_(alpha < Omega) C_alpha lr((L)) = union.big_(alpha <= alpha_0) C_alpha lr((L)).
      $
      Каждая конституента $C_alpha lr((L))$ представляет собой борелевское
      множество и потому сумма счетного числа конституент также борелевская.
      Следовательно, множества $X - M$ и $M$ принадлежат классу
      $bold(P)_1 inter bold(C)_1$.
    ],
    [
      $arrow.r$ (I). Пусть $M$ принадлежит классу $bold(P)_1 inter bold(C)_1$ и
      $L$ — такое борелевское решето, что $M = R(L)$. Предположим, что для
      произвольно больших $alpha$ существуют непустые конституенты
      $C_alpha lr((L))$.

      Пусть $T = T(U,L)$. Тогда #math.equation(
        block: true,
        numbering: "(1)",
        $
          (phi in Q) equiv some_(x in.not M) (chevron.l phi,x chevron.r in T).
        $,
      ) <eq-sieve-boundedness-universal-comparison>

      Действительно, если $x in.not M$ и $chevron.l phi,x chevron.r in T$, то
      множество $I_U lr((phi))$ подобно некоторому подмножеству множества
      $I_L lr((x))$, т.~е. подмножеству вполне упорядоченного множества, а
      потому само вполне упорядочено, т.~е. $phi in Q$.

      Обратно, если $phi in Q$ и $overline(I_U lr((phi))) = alpha$, то
      существует точка $x$, не принадлежащая $M$ и такая, что
      $overline(I_L lr((x))) > alpha$. Следовательно,
      $chevron.l phi,x chevron.r in T$ и формула
      @eq-sieve-boundedness-universal-comparison доказана. Так как дополнение
      множества $M$ аналитическое и $T$ — аналитическое множество (см. лемму
      @lem-sieve-comparison-analytic §~@sec-sieve-constituents), то в силу
      @eq-sieve-boundedness-universal-comparison множество $Q$ также
      аналитическое. Так как $Q in bold(C)_1$, то
      $Q in bold(P)_1 inter bold(C)_1$, откуда $Q$ — борелевское множество (как
      подмножество пространства $N^N$).

      Таким образом, предположение, что существуют непустые конституенты с
      произвольно большими индексами, ведет к противоречию.
    ],
  )


]

#corollary(choice: true)[
  Множество $M subset X$ является борелевским тогда и только тогда, когда
  выполняется одно из условий (I)–(III) теоремы @th-borel-sieve-boundedness
  #footnote[Это следствие было доказано #ix("Лузин Н. Н.", kind: "names")Лузиным
    @bib:Luzin1927[стр. 71].].
] <cor-borel-sieve-boundedness-characterization>

=== Упражнения

#set enum(numbering: exercise-numbers.with((
  "2": <hint-analytic-sieve-rank-bound>,
)))

+ Пусть $M ⊊ X$ — борелевское множество и $alpha$ — порядковое число $< Omega$.
  Построить решето $L$, для которого $R(L) = M$ и $C_alpha lr((L)) != 0$.
+ #metadata(none) <ex-analytic-sieve-rank-bound>
  (#ix("Лузин Н. Н.", kind: "names")Лузин) Показать, что если $L$ — борелевское
  решето в $N^N$ и $E$ — аналитическое множество, содержащееся в $X - R(L)$, то
  найдется такое порядковое число $alpha_0 < Omega$, что
  $E subset union.big_(alpha < alpha_0) C_alpha lr((L))$.

  #metadata(none) <hint-analytic-sieve-rank-bound>
  #link(<ex-analytic-sieve-rank-bound>)[_Указание._] Примените рассуждения,
  аналогичные использованным при доказательстве следствия
  @cor-borel-sieve-boundedness-characterization.
+ Доказать, что если $L$ — борелевское решето, то множества
  ${x: overline(I_L lr((x))) = eta}$ и ${x: overline(I_L lr((x))) = omega^*}$
  борелевские
  #footnote[См. #ix("Хартман", kind: "names")Хартман @bib:Hartman1937. #ix(
      "Скотт",
      kind: "names",
    )Скотт @bib:Scott1965 доказал, что для каждого порядкового типа $tau$
    множество ${x: overline(I_L lr((x))) = tau}$ — борелевское (см. также #ix(
      "Рыль-Нарджевский",
      kind: "names",
    )Рыль-Нарджевский @bib:RyllNardzewski1964).]
