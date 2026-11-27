#import "statements.typ": exercise-numbers
#import "statements.typ": corollary, ed-note, proof, statement, theorem
#import "indexing.typ": ix
#import "02-defs.typ": all

== Эквивалентность некоторых теорем о кардинальных числах аксиоме выбора <sec-cardinal-laws-choice>

Из теоремы Цермело (по существу из аксиомы выбора) вытекает, что каждое
бесконечное кардинальное число является алефом. Значит, законы арифметики
кардинальных чисел совпадают с законами арифметики алефов.

#theorem(choice: true)[
  #math.equation(
    block: true,
    numbering: "(1)",
    $all_(frak(m),frak(n) in.not N)
    [(frak(m)<=frak(n)) or (frak(n)<=frak(m))],$,
  ) <eq-cardinal-trichotomy-choice>
  #math.equation(
    block: true,
    numbering: "(1)",
    $all_(frak(m) in.not N) [frak(m)^2=frak(m)],$,
  ) <eq-cardinal-square-choice>
  #math.equation(
    block: true,
    numbering: "(1)",
    $all_(frak(m),frak(n) in.not N)
    [(frak(m) dot frak(n)=frak(m)+frak(n)=frak(m)) or
      (frak(m) dot frak(n)=frak(m)+frak(n)=frak(n))],$,
  ) <eq-cardinal-maximum-choice>
  #math.equation(
    block: true,
    numbering: "(1)",
    $all_(frak(m),frak(n) in.not N)
    [(frak(m)^2=frak(n)^2) arrow (frak(m)=frak(n))],$,
  ) <eq-cardinal-square-injective-choice>
  #math.equation(
    block: true,
    numbering: "(1)",
    $all_(frak(m),frak(n),frak(p),frak(q) in.not N)
    [(frak(m)<frak(n)) and (frak(p)<frak(q)) arrow (frak(m)+frak(p)<frak(n)+frak(q))],$,
  ) <eq-cardinal-addition-strict-choice>
  #math.equation(
    block: true,
    numbering: "(1)",
    $all_(frak(m),frak(n),frak(p),frak(q) in.not N)
    [(frak(m)<frak(n)) and (frak(p)<frak(q)) arrow (frak(m) dot frak(p)<frak(n) dot frak(q))],$,
  ) <eq-cardinal-product-strict-choice>
  #math.equation(
    block: true,
    numbering: "(1)",
    $all_(frak(m),frak(n),frak(p) in.not N)
    [(frak(m)+frak(p)<frak(n)+frak(p)) arrow (frak(m)<frak(n))],$,
  ) <eq-cardinal-addition-cancel-choice>
  #math.equation(
    block: true,
    numbering: "(1)",
    $all_(frak(m),frak(n),frak(p) in.not N)
    [(frak(m) dot frak(p)<frak(n) dot frak(p)) arrow (frak(m)<frak(n))].$,
  ) <eq-cardinal-product-cancel-choice>
] <thm-cardinal-laws-from-choice>

Каждый из законов
@eq-cardinal-trichotomy-choice–@eq-cardinal-product-cancel-choice следует из
аксиомы выбора. Мы покажем, что в то же время каждый из этих законов совместно с
системой $Sigma["TR"]$ и аксиомой VIII влечет аксиому выбора.

#theorem(note: [
  #ix("Хартогс", kind: "names") Эту теорему впервые доказал Хартогс
  @bib:Hartogs1915.
])[
  Если для произвольных бесконечных кардинальных чисел $frak(m)$ и $frak(n)$
  либо $frak(m)<=frak(n)$, либо $frak(n)<=frak(m)$, то для каждого семейства
  непустых множеств существует функция выбора.
] <thm-cardinal-trichotomy-implies-choice>
#proof[
  Пусть $X$ — произвольное бесконечное множество и
  $frak(m)=overline(overline(X))$. По условию либо $frak(m)<=aleph(frak(m))$,
  либо $aleph(frak(m))<=frak(m)$. Второй случай невозможен по
  теореме~@thm-hartogs-not-embeddable §~@sec-hartogs-function, а в первом
  $frak(m)$ — алеф, поэтому существует отношение, вполне упорядочивающее $X$.
  Таким образом, из условий теоремы следует теорема Цермело и, значит,
  существование функции выбора.
]

*Замечание.* Теорему~@thm-cardinal-trichotomy-implies-choice можно
сформулировать проще: _формула @eq-cardinal-trichotomy-choice для бесконечных
$frak(m)$ и $frak(n)$ влечет аксиому выбора_. Аналогично будем формулировать
дальнейшие теоремы; в них слово «влечет» будет означать, что существует
доказательство, не использующее аксиому выбора.

#statement([Лемма])[
  @eq-cardinal-maximum-choice $arrow$ @eq-cardinal-square-choice $arrow$
  @eq-cardinal-square-injective-choice.
] <lemma-cardinal-law-implications>
Действительно, если $frak(m) in.not N$, то из @eq-cardinal-maximum-choice
получаем $frak(m)^2=frak(m)$. Если $frak(m),frak(n) in.not N$, то по
@eq-cardinal-square-choice $frak(m)^2=frak(m)$ и $frak(n)^2=frak(n)$, откуда
$frak(m)^2=frak(n)^2 arrow frak(m)=frak(n)$.

#statement([Лемма], note: [

  Эта лемма, а также приведенные ниже
  утверждения~@lemma-cardinal-law-implications–@thm-cancellation-implies-choice
  принадлежат #ix("Тарский", kind: "names")Тарскому @bib:Tarski1924.
])[
  Если $frak(p) in.not N$ и $frak(p) dot aleph(frak(p))=frak(p)+aleph(frak(p))$,
  то $frak(p)$ — алеф.
] <lemma-hartogs-sum-product-choice>
#proof[
  Пусть $overline(overline(A))=frak(p)$, $overline(overline(B))=aleph(frak(p))$.
  Тогда по условию существует разбиение множества $A times B$ на такие два
  непересекающихся множества $P$ и $Q$, что $overline(overline(P))=frak(p)$ и
  $overline(overline(Q))=aleph(frak(p))$. Следовательно, $overline(overline(Q))$
  — алеф и существует отношение, вполне упорядочивающее $Q$. Априори возможны
  два случая:
  #enum(numbering: "I.")[
    Найдется такой элемент $a$ из $A$, что ${a} times B subset P$. Но так как
    $overline(overline({a} times B))=aleph(frak(p))$, то
    $aleph(frak(p))<=frak(p)$ вопреки теореме~@thm-hartogs-not-embeddable
    §~@sec-hartogs-function. Случай I отпадает.
  ][
    Для каждого $a in A$ пересечение $({a} times B) inter Q$ не пусто. Поскольку
    существует отношение, вполне упорядочивающее $Q$, то существует функция,
    ставящая в соответствие элементу $a in A$ первый элемент $q(a)$ множества
    $({a} times B) inter Q$. Более того, так как $q(a)$ имеет вид
    $chevron.l a,b chevron.r$, где $b in B$, то $q(a')!=q(a'')$ для $a'!=a''$.
    Следовательно, функция $q$ устанавливает взаимно однозначное отображение
    множества $A$ на подмножество множества $Q$, т.~е.
    $overline(overline(A))<=overline(overline(Q))$ и $overline(overline(A))$ —
    алеф.
  ]
]

#theorem[
  Формула @eq-cardinal-square-injective-choice влечет аксиому выбора.
] <thm-square-injective-implies-choice>
#proof[
  Пусть $frak(t)$ — произвольное бесконечное кардинальное число. Обозначим
  $frak(p)=frak(t)^(aleph_0)$, $frak(m)=frak(p)+aleph(frak(p))$ и
  $frak(n)=frak(p) dot aleph(frak(p))$. Очевидно, что
  $ frak(p)^2=(frak(t)^(aleph_0))^2=frak(t)^(aleph_0)=frak(p), $
  откуда $frak(p)<=frak(p)+1<=frak(p) dot frak(p)=frak(p)^2=frak(p)$ и, значит,
  $frak(p)+1=frak(p)$. Так как
  $2aleph(frak(p))=aleph(frak(p))=aleph(frak(p))+1=[aleph(frak(p))]^2$, то
  $
    frak(m)^2=[frak(p)+aleph(frak(p))]^2
    =frak(p)^2+2frak(p) dot aleph(frak(p))+[aleph(frak(p))]^2 \
    =frak(p)+frak(p)[aleph(frak(p)) dot 2]+aleph(frak(p))
    =frak(p)+frak(p) aleph(frak(p))+aleph(frak(p)) \
    =frak(p)[1+aleph(frak(p))]+aleph(frak(p))
    =frak(p) aleph(frak(p))+aleph(frak(p)) \
    =(frak(p)+1) aleph(frak(p))=frak(p) aleph(frak(p))
    =frak(p)^2[aleph(frak(p))]^2=frak(n)^2.
  $
  В силу @eq-cardinal-square-injective-choice $frak(m)=frak(n)$, т.~е.
  $frak(p)+aleph(frak(p))=frak(p) aleph(frak(p))$, и по
  лемме~@lemma-hartogs-sum-product-choice $frak(p)$ — алеф. Так как
  $frak(t)<=frak(p)$, то $frak(t)$ — также алеф, что и требовалось доказать.
]

#corollary[
  Каждая из формул @eq-cardinal-square-choice и @eq-cardinal-maximum-choice
  влечет аксиому выбора.
] <cor-square-maximum-imply-choice>

#theorem[
  Каждая из формул @eq-cardinal-addition-strict-choice и
  @eq-cardinal-product-strict-choice влечет аксиому выбора.
] <thm-strict-monotonicity-implies-choice>
#proof[
  Пусть $frak(t)$ — бесконечное кардинальное число. Очевидно, что
  $
    frak(t)<=frak(t)+aleph(frak(t)) quad "и" quad
    aleph(frak(t))<=frak(t)+aleph(frak(t)).
  $
  Если бы эти неравенства были одновременно строгими, то из
  @eq-cardinal-addition-strict-choice мы получили бы
  $frak(t)+aleph(frak(t))<frak(t)+aleph(frak(t))$, поэтому либо
  $frak(t)=frak(t)+aleph(frak(t))$, либо
  $aleph(frak(t))=frak(t)+aleph(frak(t))$. Из первого равенства следует
  $frak(t)>=aleph(frak(t))$, что противоречит
  теореме~@thm-hartogs-not-embeddable §~@sec-hartogs-function. Значит, верно
  второе равенство, а из него следует $frak(t)<=aleph(frak(t))$, т.~е. $frak(t)$
  — алеф, что доказывает, что @eq-cardinal-addition-strict-choice влечет аксиому
  выбора. Для доказательства утверждения о формуле
  @eq-cardinal-product-strict-choice надо вместо суммы $frak(t)+aleph(frak(t))$
  рассмотреть произведение $frak(t) dot aleph(frak(t))$.
]

#theorem[
  Каждая из формул @eq-cardinal-addition-cancel-choice и
  @eq-cardinal-product-cancel-choice влечет аксиому выбора.
] <thm-cancellation-implies-choice>
#proof[
  Пусть $frak(t)$ — произвольное бесконечное кардинальное число. Если
  $frak(m)=aleph_0 dot frak(t)$, то $frak(m)+frak(m)=frak(m)$. Если
  $frak(n)=aleph(frak(m))$ и $frak(p)=frak(m)$, то $frak(m)+frak(p)=frak(m)$ и
  $frak(n)+frak(p)=frak(m)+aleph(frak(m))$, откуда
  $frak(m)+frak(p)<=frak(n)+frak(p)$. Равенство
  $frak(m)+frak(p)=frak(n)+frak(p)$ дает $frak(m)>=aleph(frak(m))$ вопреки
  теореме~@thm-hartogs-not-embeddable §~@sec-hartogs-function. Значит,
  $frak(m)+frak(p)<frak(n)+frak(p)$. Тогда в силу
  @eq-cardinal-addition-cancel-choice $frak(m)<frak(n)$, т.~е.
  $frak(m)<aleph(frak(m))$ и тем более $frak(t)<aleph(frak(m))$, а потому
  $frak(t)$ — алеф, что доказывает, что @eq-cardinal-addition-cancel-choice
  влечет аксиому выбора. Для доказательства утверждения о формуле
  @eq-cardinal-product-cancel-choice надо в качестве $frak(m)$ взять
  $frak(t)^(aleph_0)$ и вместо сумм $frak(m)+frak(p)$, $frak(n)+frak(p)$
  рассмотреть произведения $frak(m) dot frak(p)$ и
  $frak(n) dot frak(p)$#footnote[
    #ix("Рубин Дж.", kind: "names") Теоремы о кардинальных числах, эквивалентные
    аксиоме выбора, подробно изучаются в книге #ix(
      "Рубин Г.",
      kind: "names",
    )Рубин Г. и #ix("Рубин Дж.", kind: "names")Рубин Дж. @bib:Rubin1963,
    стр.~47–63. Большинство из них принадлежит #ix(
      "Тарский",
      kind: "names",
    )Тарскому.
  ].
]

Что касается формулы
$ all_(frak(m) in.not N) [frak(m)+frak(m)=frak(m)], $
неизвестно, эквивалентна ли она в системе $Sigma["TR"]$ плюс аксиома VIII
аксиоме выбора. Из теоремы~@thm-cardinal-laws-from-choice (доказанной при помощи
аксиомы выбора) следует, что $frak(m)^n<2^frak(m)$ для каждого бесконечного
кардинального числа $frak(m)$ и $n in N$.
#ix("Шпеккер", kind: "names")
Шпеккер показал, что более слабое утверждение $not (frak(m)^n>=2^frak(m))$ можно
доказать без помощи аксиомы выбора. Мы воспользуемся этим в
гл.~@chapter-inaccessible-numbers.

#theorem(note: [См. Шпеккер @bib:Specker1954.])[
  Если $frak(m)$ — бесконечное кардинальное число и $n in N$, то
  $not (frak(m)^n>=2^frak(m))$.
] <thm-specker-finite-power>
#proof[
  При $n=0$ утверждение очевидно: $frak(m)^0=1$. Пусть далее $n>0$. Пусть
  $overline(overline(A))=frak(m)$. Предположим, что существует функция $F$,
  взаимно однозначно отображающая $2^A$ в $A^n$. Покажем, что тогда существует
  функция $f$, ставящая в соответствие каждой трансфинитной последовательности
  $phi$ различных элементов из $A$ элемент из $A$, не являющийся членом этой
  последовательности. Если такая функция $f$ будет построена, то, обозначив
  через $alpha$ наименьшее порядковое число мощности $aleph(frak(m))$, получим
  из теоремы об определениях по индукции, что существует такая
  $alpha$-последовательность $psi$, что $psi_xi=f(psi|_xi)$ для $xi<alpha$.
  Тогда $psi_xi$ не будет членом последовательности $psi|_xi$, $psi_xi!=psi_eta$
  для $xi!=eta$, значит,
  $overline(overline(A))>=overline(alpha)=aleph(frak(m))$, что противоречит
  теореме~@thm-hartogs-not-embeddable §~@sec-hartogs-function.

  Для построения функции $f$ возьмем число $k_0>1$, для которого $2^k>k^n$ при
  всех $k>=k_0$. Выберем из $A$ $k_0$ различных элементов $a_0,dots,a_(k_0-1)$ и
  пусть $phi=chevron.l phi_0,dots,phi_(k-1) chevron.r$. Обозначим через $S(phi)$
  множество ${phi_0,dots,phi_(k-1)}$. Если $k<k_0$, то положим $f(phi)=a_j$, где
  $j=min_i (a_i!=phi_s "для" s<k)$. Если же $k>=k_0$ и все $phi_i$
  ($i=0,dots,k-1$) различны, то представим $2^k$ подмножеств множества $S(phi)$
  в виде ${phi_i: i in Z}=S(phi,Z)$, где $Z$ — подмножество множества
  ${0,1,dots,k-1}$. По определению функции $F$ каждое множество $F(S(phi,Z))$
  будет $n$-членной последовательностью. Так как существует только $k^n$
  последовательностей в $A^n$, члены которых — элементы из $S(phi)$, и так как
  $2^k>k^n$, то найдется по крайней мере одно такое множество $Z$, что не все
  члены последовательности $F(S(phi,Z))$ принадлежат $S(phi)$. Упорядочим
  множество этих множеств $Z$ так, чтобы оно было подобно лексикографически
  упорядоченному множеству их характеристических функций, и пусть $Z_0$ — первый
  элемент этого множества. Определим $f(phi)$ как первый член последовательности
  $F(S(phi,Z_0))$, не принадлежащий $S(phi)$.

  Предположим, наконец, что тип $alpha$ последовательности $phi$ бесконечен. Так
  как $overline(alpha)$ — алеф, то существует взаимно однозначное отображение
  множества $W(alpha)$ на $W(alpha)^n$. #ed-note[
    Для определения одной функции $f$ нужны биекции, выбираемые единообразно для
    всех бесконечных порядковых типов $alpha$. Биекция квадрата начального числа
    сама по себе этого не обеспечивает. Единообразное построение возможно без
    аксиомы выбора. Трансфинитной рекурсией построим инъекции
    $p_alpha: alpha^2 arrow alpha$. Для $alpha=omega$ используем функцию $J$.
    При $alpha=beta+1$, $beta>=omega$, биекция $b: alpha arrow beta$, заданная
    равенствами $b(beta)=0$, $b(k)=k+1$ при $k<omega$ и $b(xi)=xi$ при
    $omega<=xi<beta$, переносит уже построенную инъекцию $p_beta$ на $alpha^2$.

    Для предельного $alpha>omega$ упорядочим все пары порядковых чисел сначала
    по максимуму координат, затем лексикографически. Пусть $r$ сопоставляет паре
    ее порядковый номер в этом порядке. Если ранги всех пар из $alpha^2$ меньше
    $alpha$, положим $p_alpha=r|_(alpha^2)$. Иначе возьмем наименьшее
    $beta<alpha$, для которого среди рангов пар из $(beta+1)^2$ есть ранг
    $>=alpha$, и положим $gamma=beta+1$. Квадрат $gamma^2$ является начальным
    сегментом порядка пар, поэтому его ранги содержат все числа $<alpha$. При
    этом $gamma<alpha$ и $gamma$ бесконечно. Функция
    $h=p_gamma compose (r^c|_alpha)$ инъективно отображает $alpha$ в $gamma$.
    Теперь $p_(alpha)(xi, eta)=p_(gamma)(h(xi), h(eta))<gamma<alpha$ — требуемая
    инъекция. Обратная инъекция диагональна. Явная конструкция
    Кантора—Бернштейна дает биекцию $alpha^2$ с $alpha$; ее конечные итерации
    дают единообразные биекции $alpha^n$ с $alpha$ при $n>0$.
  ] Пусть порядковому числу $xi<alpha$ соответствует при этом отображении
  последовательность $chevron.l xi^((0)),dots,xi^((n-1)) chevron.r$. Положим
  $H_xi=0$, если $chevron.l phi_(xi^((0))),dots,phi_(xi^((n-1))) chevron.r$ не
  принадлежит множеству значений функции $F$, и
  $H_xi=F^c lr((chevron.l phi_(xi^((0))),dots,phi_(xi^((n-1))) chevron.r))$
  в противном случае, и пусть $X_0={phi_xi: phi_xi in.not H_xi}$,
  $chevron.l a_0,dots,a_(n-1) chevron.r=F(X_0)$. Если все элементы $a_j$ — члены
  последовательности $phi$, то
  $chevron.l a_0,dots,a_(n-1) chevron.r
  =chevron.l phi_(xi_0^((0))),dots,phi_(xi_0^((n-1))) chevron.r$
  для некоторого $xi_0<alpha$ и эта последовательность принадлежит множеству
  значений функции $F$. Отсюда $H_(xi_0)=X_0$ и тогда
  $phi_(xi_0) in X_0 equiv phi_(xi_0) in H_(xi_0)$. Но по определению множества
  $X_0$ имеем $phi_xi in X_0 equiv phi_xi in.not H_xi$ для каждого $xi$.
  Следовательно, хотя бы для одного $j$ элемент $a_j$ не будет членом
  последовательности $phi$. Достаточно положить $f(phi)=a_j$, где $j$ —
  наименьший из этих индексов.
]

#corollary[
  Если $frak(m)$ — бесконечное кардинальное число, то $frak(m)+1<2^frak(m)$.
] <cor-cantor-successor-strict>
#proof[
  Так как $2^frak(m)>frak(m)$, то $2^frak(m)>=frak(m)+1$. Допустим, что
  $frak(m)+1=2^frak(m)$. Так как $frak(m)^2>=frak(m) dot 2>=frak(m)+1$, то тогда
  $frak(m)^2>=2^frak(m)$ вопреки теореме~@thm-specker-finite-power.
]

*Упражнения*
#enum(numbering: exercise-numbers.with((
  "3": <hint-lindenbaum-choice>,
  "4": <hint-tarski-power-choice>,
)))[
  (#ix("Шпеккер", kind: "names")Шпеккер) Вывести из
  теоремы~@thm-specker-finite-power неравенство Кантора $frak(m)<2^frak(m)$ и
  его усиление $frak(f) dot frak(m)<2^frak(m)$ (для конечных $frak(f)$ и
  бесконечных $frak(m)$).
][
  #ix("Лесьневский", kind: "names")
  (Лесьневский) Доказать, что каждая из формул
  #math.equation(
    block: true,
    numbering: n => "(a)",
    $all_(frak(m),frak(n) in.not N)
    [(frak(m)+frak(n)=frak(m)) or (frak(m)+frak(n)=frak(n))],$,
  )
  #counter(math.equation).update(n => n - 1)
  #math.equation(
    block: true,
    numbering: n => "(b)",
    $all_(frak(m),frak(n) in.not N)
    [(frak(m) dot frak(n)=frak(m)) or (frak(m) dot frak(n)=frak(n))]$,
  )
  #counter(math.equation).update(n => n - 1)
  эквивалентна аксиоме выбора.
][
  #metadata("exercise") <ex-lindenbaum-choice>
  #ix("Линденбаум", kind: "names")
  (Линденбаум) Доказать, что формула
  $
    all_(frak(m),frak(n) in.not N) [(frak(m)<=^* frak(n)) or (frak(n)<=^* frak(m))]
  $
  эквивалентна аксиоме выбора (отношение $<=^*$ определено на
  стр.~@pg-surjective-cardinal-comparison).

  #metadata(none) <hint-lindenbaum-choice>
  @ex-lindenbaum-choice[_Указание._] Повторите доказательство теоремы Хартогса,
  заменив $aleph(frak(m))$ на $aleph^* lr((frak(m)))$ (см.
  упражнение~@ex-lindenbaum-hartogs §~@sec-hartogs-function).
][
  #metadata("exercise") <ex-tarski-power-choice>
  #ix("Тарский", kind: "names")
  (Тарский) Доказать, что формула
  $
    all_(frak(m),frak(p),frak(q) in.not N)
    [(frak(m)^frak(p)<frak(m)^frak(q)) arrow (frak(p)<frak(q))]
  $
  эквивалентна аксиоме выбора.

  #metadata(none) <hint-tarski-power-choice>
  @ex-tarski-power-choice[_Указание._] Положите $frak(m)=2^(frak(p)^(aleph_0))$,
  $frak(q)=aleph(frak(m))$ и покажите, что
  $frak(m)^frak(p)=frak(m)<=frak(m)^frak(q)$, а равенство
  $frak(m)^frak(p)=frak(m)^frak(q)$ дает $frak(m)>=aleph(frak(m))$.
]
