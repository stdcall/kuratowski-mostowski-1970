#import "statements.typ": fresh-par
#import "statements.typ": folio
#import "statements.typ": example
#import "statements.typ": corollary, definition, proof, theorem
#import "indexing.typ": ix

== Обобщенные произведения кардинальных чисел <sec-generalized-cardinal-products>

Здесь, как и в предыдущем параграфе, мы будем пользоваться аксиомой выбора и
будем считать, что функция $frak(f)$ принимает в качестве значений кардинальные
числа и удовлетворяет условию @eq-cardinal-family-representatives,
стр.~#folio[@eq-cardinal-family-representatives].

#theorem(choice: true)[
  Если $F^((1))$ и $F^((2))$ — две такие функции, что
  $overline(overline(F_x^((1))))=frak(f)_x=overline(overline(F_x^((2))))$
  для каждого $x in T$, то
  $
    overline(overline(product_(x in T) F_x^((1))))
    =overline(overline(product_(x in T) F_x^((2)))).
  $
] <thm-cardinal-product-well-defined>
#proof[
  Как и при доказательстве теоремы~@thm-cardinal-sum-well-defined
  §~@sec-generalized-cardinal-sums, покажем (пользуясь аксиомой выбора), что для
  каждого $x$ можно выбрать взаимно однозначную функцию $phi_x$, отображающую
  $F_x^((1))$ на $F_x^((2))$. Сопоставим функции
  $f_1 in product_(x in T) F_x^((1))$ функцию $f_2$, заданную равенством
  #math.equation(
    block: true,
    numbering: "(1)",
    $f_(2)(t)=phi_(t)(f_(1)(t)) quad "для" t in T.$,
  ) <eq-product-coordinate-bijection>
  Так как $f_(1)(t) in F_t^((1))$ для каждого $t in T$, то
  $ phi_(t)(f_(1)(t)) in phi_t^1 lr((F_t^((1))))=F_t^((2)), $
  а потому $f_(2)(t) in F_t^((2))$, или $f_2 in product_(x in T) F_x^((2))$.
  Если $f'_1!=f''_1$, то $f'_1 lr((t))!=f''_1 lr((t))$ для некоторого $t$,
  откуда в силу взаимной однозначности функции $phi_t$
  $ phi_(t)(f'_1 lr((t)))!=phi_(t)(f''_1 lr((t))), $
  или $f'_2 lr((t))!=f''_2 lr((t))$. Таким образом, отображение, сопоставляющее
  функции $f_1$ функцию $f_2$, взаимно однозначно. Заметим наконец, что если
  $f_2 in product F_x^((2))$, то функция $f_1$, заданная равенством
  $ f_(1)(t)=phi_t^c lr((f_(2)(t))), $
  принадлежит $product F_x^((1))$ и удовлетворяет условию
  @eq-product-coordinate-bijection. Значит, каждая функция, принадлежащая
  $product F_x^((2))$, сопоставляется некоторой функции из $product F_x^((1))$.
  Теорема доказана.
]

#ix("Произведение", sub: "кардинальных чисел")
#definition(numbered: false, choice: true)[
  _Произведением_ $frak(f)_x$ кардинальных чисел называется мощность декартова
  произведения $product_x F_x$, где $F$ — любая функция, для которой
  $overline(overline(F_x))=frak(f)_x$, т.~е.
  $
    product_(x in T) frak(f)_x=overline(overline(product_(x in T) F_x)),
    quad "где" overline(overline(F_x))=frak(f)_x.
  $
] <def-generalized-cardinal-product>
#fresh-par[
  Так же, как и для обобщенной суммы, само введение понятия обобщенного
  произведения требует аксиомы выбора, без которой нельзя доказать
  теорему~@thm-cardinal-product-well-defined, являющуюся основой для определения
  произведения.
]

Если $T={1,2}$, то $product_(t in T) frak(f)_t=frak(f)_1 dot frak(f)_2$. Поэтому
при $T=N$ мы пользуемся обозначением
$frak(f)_0 dot frak(f)_1 dot frak(f)_2 dots$, или
$product_(n=0)^infinity frak(f)_n$.

#ix("Закон", sub: ("коммутативности", "произведения кардинальных чисел"))
#ix("Закон", sub: ("дистрибутивности", "для кардинальных чисел"))
Из теорем~@thm-product-commutativity, @thm-product-associativity и
@thm-product-exponentiation, доказанных в §~@sec-equinumerosity-cardinals,
непосредственно получаем законы _коммутативности_, _ассоциативности_ и
_дистрибутивности_:
$ product_x frak(f)_x=product_x frak(f)_(phi(x)) $
(где $phi$ — перестановка множества $T$),
$ product_(y in U) (product_(x in T_y) frak(f)_x)=product_(x in T) frak(f)_x $
(где $T=union.big_(y in U) T_y$ и $T_(y_1) inter T_(y_2)=0$ для $y_1!=y_2$),
$ (product_x frak(f)_x)^frak(g)=product_x frak(f)_x^frak(g). $
Если все значения функции $frak(f)$ одинаковы, то произведение совпадает со
степенью, т.~е. #math.equation(
  block: true,
  numbering: "(1)",
  $
    "если" frak(f)_x=frak(f)_0 "для" x in T "и" frak(t)=overline(overline(T)),
    "то" product_x frak(f)_x=frak(f)_0^frak(t).
  $,
) <eq-constant-cardinal-product>
В силу теоремы~@thm-product-associativity §~@sec-equinumerosity-cardinals
(формула @eq-product-power-associativity) и определения суммы кардинальных чисел
получаем #math.equation(
  block: true,
  numbering: "(1)",
  $frak(f)^(sum_y frak(t)_y)=product_y (frak(f)^frak(t)_y).$,
) <eq-power-cardinal-sum>
Приведем, наконец, без доказательства теорему, аналогичную
теореме~@thm-cardinal-sum-monotone §~@sec-generalized-cardinal-sums:
#math.equation(
  block: true,
  numbering: "(1)",
  $"если" frak(g)_x<=frak(f)_x,
  "то" product_x frak(g)_x<=product_x frak(f)_x.$,
) <eq-generalized-cardinal-product-monotone>

#example[
  Положим в @eq-constant-cardinal-product $frak(f)_0=frak(a)$ и $T=N$. Так как
  $frak(a)^frak(a)=frak(c)$ (см. @eq-countable-exponents-continuum
  §~@sec-countable-continuum-properties), то
  $ frak(a) dot frak(a) dot frak(a) dots=frak(c). $
] <example-countable-product-naturals>

#example[
  Положим в @eq-constant-cardinal-product $frak(f)_0=2$ и $T=N$. Так как
  $2^frak(a)=frak(c)$, то
  $ 2 dot 2 dot 2 dots=frak(c). $
] <example-countable-product-two>

#example[
  Из @eq-generalized-cardinal-product-monotone следуют неравенства
  $
    2 dot 2 dot 2 dots<=2 dot 3 dot 4 dots quad "и" quad
    2 dot 3 dot 4 dots<=frak(a) dot frak(a) dot frak(a) dots.
  $
  В силу теоремы~@thm-cantor-bernstein §~@sec-cardinal-inequalities отсюда
  получаем
  $ 1 dot 2 dot 3 dot 4 dot 5 dots=frak(c). $
  Так же можно доказать, что $k_1 dot k_2 dot k_3 dots=frak(c)$, если $k_n>1$
  для всех $n$.
] <example-countable-product-finite>

#ix("Кёниг Ю.", kind: "names") #ix("Теорема", sub: "Кёнига Ю.") #theorem(
  choice: true,
  title: [Ю. Кёниг],
  note: [См. Ю.~#ix("Кёниг Ю.", kind: "names")Кёниг @bib:Konig1904.],
)[
  Если $frak(g)_x<frak(f)_x$ для каждого $x in T$, то
  $ sum_x frak(g)_x<product_x frak(f)_x. $
] <thm-konig-cardinal-inequality>
#proof[
  Согласно условию @eq-cardinal-family-representatives, существует такая функция
  $F$, что $overline(overline(F_x))=frak(f)_x$. Можно считать, что
  $F_x inter F_y=0$ для $x!=y$ (см. теорему~@thm-cardinal-sum-well-defined
  §~@sec-generalized-cardinal-sums). Рассуждая так же, как при доказательстве
  теоремы~@thm-cardinal-sum-monotone §~@sec-generalized-cardinal-sums, получаем,
  что существует такая функция $G$, что $G_x subset F_x$ и
  $overline(overline(G_x))=frak(g)_x$. Поэтому $G_x inter G_y=0$ для $x!=y$ и
  $F_x-G_x!=0$. Покажем сначала, что #math.equation(
    block: true,
    numbering: "(1)",
    $sum_x frak(g)_x<=product_x frak(f)_x.$,
  ) <eq-konig-nonstrict>
  Пусть $f$ — произвольная функция из $product_x (F_x-G_x)$. Такая функция
  существует в силу теоремы~@th-arbitrary-cartesian-product-nonempty
  гл.~@chapter-infinite-operations §~@sec-general-cartesian-products. Для
  каждого $a in union.big_x G_x$ положим
  $ f_(a)(x)=cases(f(x) &"для" a in.not G_x, a &"для" a in G_x.). $
  Ясно, что $f_a in product F_x$. Если $a!=b$, то $f_a!=f_b$, так как $a$ и $b$
  принадлежат либо различным множествам $G_x$, $G_y$ и тогда
  $f_(a)(x)=a in G_x$, $f_(b)(x)=f(x) in F_x-G_x$ и, значит,
  $f_(a)(x)!=f_(b)(x)$, либо одному и тому же множеству $G_x$ и тогда
  $f_(a)(x)=a!=b=f_(b)(x)$. Таким образом, функции $f_a$ образуют подмножество
  декартова произведения $product_x F_x$, равномощное сумме $union.big_x G_x$,
  откуда следует неравенство @eq-konig-nonstrict. Теперь покажем, что
  #math.equation(
    block: true,
    numbering: "(1)",
    $sum_x frak(g)_x!=product_x frak(f)_x.$,
  ) <eq-konig-not-equal>
  Для этого заметим, что каждое множество $S$, равномощное сумме
  $union.big_x G_x$, можно представить в виде суммы попарно непересекающихся
  множеств
  $ S=union.big_x H_x, quad "где" overline(overline(H_x))=frak(g)_x. $
  Пусть $S subset product_x F_x$ и $h in H_x$. Значит, $h(t) in F_t$ для каждого
  $t$ и, в частности, $h(x) in F_x$. Следовательно, когда $h$ пробегает
  множество $H_x$, элементы $h(x)$ образуют множество $K_x$, содержащееся в
  $F_x$, причем (теорема~@thm-image-cardinality-bound
  §~@sec-cardinal-inequalities)
  $
    overline(overline(K_x))<=overline(overline(H_x))=frak(g)_x
    <overline(overline(F_x)).
  $
  Отсюда $F_x-K_x!=0$ для каждого $x$ и, значит, $product_x (F_x-K_x)!=0$. Пусть
  $phi in product_x (F_x-K_x)$. Тогда $phi(x) in.not K_x$, а потому
  $phi in.not H_x$, так как $h(x) in K_x$ для всех $h$, принадлежащих $H_x$.
  Итак, функция $phi$ не принадлежит никакому слагаемому $H_x$ суммы $S$, т.~е.
  $phi in.not S$ и, значит, $S!=product_x F_x$, откуда следует
  @eq-konig-not-equal, и теорема доказана.
]

Полагая в теореме Кёнига $frak(g)_x=1$, $frak(f)_x=2$ и
$frak(m)=overline(overline(T))$, получаем неравенство Кантора
$frak(m)<2^frak(m)$ (см. @eq-cantor-cardinal-inequality
§~@sec-cardinal-inequalities). Таким образом, теорема Кёнига является обобщением
этого неравенства.

#corollary[
  Если $frak(m)_n<frak(m)_(n+1)$ для $n=0,1,2,dots$ и $frak(m)_0>0$, то
  $ sum_(n=0)^infinity frak(m)_n<product_(n=0)^infinity frak(m)_n. $
] <cor-increasing-cardinal-sum-product>
#proof[
  В силу теоремы Кёнига
  $
    frak(m)_0+frak(m)_1+frak(m)_2+dots<frak(m)_1 dot frak(m)_2 dot frak(m)_3 dots
  $
  и тем более
  $
    frak(m)_0+frak(m)_1+frak(m)_2+dots<frak(m)_0 dot frak(m)_1 dot frak(m)_2 dots.
  $
]

#corollary[
  Ни для какого кардинального числа $frak(n)$ нельзя представить степень
  $frak(n)^frak(a)$ в виде суммы членов бесконечно возрастающей
  последовательности кардинальных чисел.
] <cor-countable-power-not-increasing-sum>
#proof[
  Допустим, что
  $ frak(n)^frak(a)=frak(m)_0+frak(m)_1+frak(m)_2+dots. $
  Если последовательность строго возрастает и $frak(m)_0=0$, отбросим начальный
  нулевой член и перенумеруем остальные; сумма не изменится, а новый первый член
  будет положителен. Тогда $frak(m)_p<=frak(n)^frak(a)$ и в силу
  @eq-generalized-cardinal-product-monotone
  $
    product_(p=0)^infinity frak(m)_p<=(frak(n)^frak(a))^frak(a)
    =frak(n)^frak(a)=sum_(p=0)^infinity frak(m)_p.
  $
  По следствию~@cor-increasing-cardinal-sum-product последовательность
  $frak(m)_0,frak(m)_1,frak(m)_2,dots$ не может быть возрастающей.
]

В частности, $frak(c)$ и $2^frak(c)$ нельзя представить в виде сумм бесконечно
возрастающих рядов. С другой стороны, число
$ frak(a)+2^frak(a)+2^(2^frak(a))+dots, $
и вообще
$ frak(n)+2^frak(n)+2^(2^frak(n))+dots, $
не будет степенью с показателем $frak(a)$.
