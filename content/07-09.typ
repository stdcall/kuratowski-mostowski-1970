#import "indexing.typ": ix
#import "02-defs.typ": all, some
#import "statements.typ": fresh-par, statement-enum
#let property(body) = figure(
  kind: "vn-property",
  supplement: [Свойство],
  numbering: "1",
  caption: none,
  statement-enum("vn-property", "1.", emph(body), bold: true),
)

== Элиминация порядковых чисел методом фон Неймана <sec-von-neumann-ordinals>

В этом параграфе мы пользуемся только системой аксиом $Sigma$. Покажем, что
можно определить множества, обладающие теми же свойствами, что и порядковые
числа. Мы установим взаимно однозначное соответствие между этими множествами и
типами вполне упорядоченных множеств.

*Определение*#footnote[См. #ix("Нейман фон", kind: "names")фон Нейман
  @bib:Neumann1923.]. Множество $A$ называется #ix(
  "Порядковое число",
  sub: "в смысле фон Неймана",
) _порядковым числом в смысле фон #ix("Нейман фон", kind: "names")Неймана_
(сокращенно #ix(
  "п.ч.Н.",
  kind: "symbols",
  display: [п. ч. Н. — порядковое число в смысле фон Неймана],
)п. ч. Н.), если оно обладает следующими свойствами:

#property[Каждый его элемент является множеством.]
<prop-vn-elements-sets>

#property[Если $X in A$, то $X subset A$.]
<prop-vn-transitive>

#property[Если $X,Y in A$, то либо $X=Y$, либо $X in Y$, либо $Y in X$.]
<prop-vn-membership-connected>

#property[Если $0!=B subset A$, то существует такое множество $X$, что $X in B$
  и $X inter B=0$.]
<prop-vn-well-founded>

#fresh-par[Примеры п. ч. Н.: пустое множество $N_0=0$, множества $N_1={0}$,
  $N_2={0,{0}}={N_0,N_1}$, $N_3={N_0,N_1,N_2}$, $N_omega={N_0,N_1,N_2,dots}$,
  $N_(omega+1)=N_omega union {N_omega}$.]

Выведем еще несколько свойств п. ч. Н.

#property[
  Если $A$ — п. ч. Н., то нет такой конечной последовательности множеств
  $X_1,dots,X_k$, что

  $ X_k in X_1 in dots in X_(k-1) in X_k in A. $
]
<prop-vn-no-membership-cycle>

#fresh-par[В самом деле, предположим, что такие множества существуют. Обозначим
  $B={X_1,dots,X_k}$. Так как $X_k in A$, то $X_k subset A$ в силу свойства
  #ref(
    <prop-vn-transitive>,
    supplement: none,
  ). Тогда $X_(k-1) in A$, откуда $X_(k-2) in A$ и т. д. Следовательно, все
  множества $X_1,dots,X_k$ принадлежат $A$, поэтому $B subset A$. Но ни одно из
  множеств $X_i$ не удовлетворяет условию #ref(
    <prop-vn-well-founded>,
    supplement: none,
  ). Действительно, $X_(i-1) in X_i inter B$ для $i>1$ и $X_k in X_1 inter B$
  для $i=1$.]

#property[Если $A$ — п. ч. Н. и $M in A$, то $M$ — также п. ч. Н.]
<prop-vn-elements-ordinals>

#fresh-par[В самом деле, покажем, что $M$ удовлетворяет условиям #ref(
    <prop-vn-elements-sets>,
    supplement: none,
  )–#ref(<prop-vn-well-founded>, supplement: none).]

#enum(
  numbering: "(1)",
  [
    Если $X in M$, то $X in A$, так как $M subset A$ (поскольку $A$ обладает
    свойством #ref(<prop-vn-transitive>, supplement: none)), следовательно, $X$
    — множество.
  ],
  [
    Возьмем $X in M$ и $Y in X$. Тогда

    $ Y in X in M in A $

    и потому $Y in X in A$ (так как $M subset A$). Отсюда $Y in A$ (в силу
    свойства #ref(<prop-vn-transitive>, supplement: none)). Согласно свойству
    #ref(
      <prop-vn-membership-connected>,
      supplement: none,
    ), либо $Y=M$, либо $M in Y$, либо $Y in M$. В первом случае

    $ M in X in M in A, $

    во втором

    $ M in Y in X in M in A, $

    что противоречит свойству #ref(
      <prop-vn-no-membership-cycle>,
      supplement: none,
    ). Следовательно, $Y in M$, а так как $Y$ произвольно, то $X subset M$.
  ],
  [
    Если $X,Y in M$, то $X,Y in A$, поскольку $M subset A$. Так как $A$ обладает
    свойством #ref(<prop-vn-membership-connected>, supplement: none), то либо
    $X=Y$, либо $X in Y$, либо $Y in X$.
  ],
  [
    Предположим, что $0!=B subset M$. Тогда $B$ — непустое подмножество в $A$ и
    в силу свойства #ref(<prop-vn-well-founded>, supplement: none) оно содержит
    такой элемент $X$, что $X inter B=0$.
  ],
)

#property[Если $A$ и $B$ — п. ч. Н., то
  $ (A in B) equiv (A subset B) and (A!=B). $]
<prop-vn-membership-proper-inclusion>

#fresh-par[В самом деле, если $A in B$, то $A subset B$ (в силу свойства #ref(
    <prop-vn-transitive>,
    supplement: none,
  )), причем $A!=B$, так как иначе $B in B$, вопреки свойству #ref(
    <prop-vn-no-membership-cycle>,
    supplement: none,
  ).]

Обратно, пусть $A!=B$ и $A subset B$. Тогда $B-A$ будет непустым подмножеством в
$B$ и, согласно свойству #ref(<prop-vn-well-founded>, supplement: none),
существует такое множество $X in B-A$, что $X inter (B-A)=0$. Теперь достаточно
доказать, что $X=A$. Поскольку $X in B$, отсюда будет следовать, что $A in B$.

$X in B$ влечет $X subset B$, а так как $X inter (B-A)=0$, то $X-A=0$, т. е.
$X subset A$. Предположим, что $A-X!=0$. Тогда существует такое множество $Y$,
что $Y in A-X$ и $Y inter (A-X)=0$. Так как $A-X subset B$, то $Y in B$ и,
согласно свойству #ref(<prop-vn-membership-connected>, supplement: none), либо
$Y in X$, либо $X in Y$, либо $X=Y$. Первая из этих возможностей исключается,
так как $Y in A-X$. Вторая также исключается: из $X in Y in A$ в силу свойства
#ref(<prop-vn-transitive>, supplement: none) следует $X in A$, вопреки
$X in B-A$. Наконец, третья также исключается, поскольку $Y in A$ и $X in B-A$.

Таким образом, мы доказали, что $A-X=0$, т. е. $A subset X$ и, следовательно,
$A=X$.

#property[Каждое п. ч. Н. вполне упорядочено отношением включения.]
<prop-vn-inclusion-well-order>

#fresh-par[В самом деле, достаточно показать, что если $A$ — п. ч. Н., то
  отношение включения связно в $A$ и каждое непустое подмножество в $A$ имеет
  первый элемент. Первое утверждение следует из свойств #ref(
    <prop-vn-membership-connected>,
    supplement: none,
  ), #ref(<prop-vn-elements-ordinals>, supplement: none) и #ref(
    <prop-vn-membership-proper-inclusion>,
    supplement: none,
  ), а второе — из свойств #ref(<prop-vn-well-founded>, supplement: none) и
  #ref(
    <prop-vn-membership-proper-inclusion>,
    supplement: none,
  ).]

#property[Если $A$ и $B$ — п. ч. Н., то $A inter B$ — также п. ч. Н.]
<prop-vn-intersection>

#fresh-par[Покажем, что $A inter B$ удовлетворяет условиям #ref(
    <prop-vn-elements-sets>,
    supplement: none,
  )–#ref(<prop-vn-well-founded>, supplement: none).]

#enum(
  numbering: "(1)",
  [
    $X in A inter B$ влечет $X in A$, т. е. $X$ — множество.
  ],
  [
    $X in A inter B$ влечет $X in A$ и $X in B$. Следовательно, $X subset A$ и
    $X subset B$, а потому $X subset A inter B$.
  ],
  [
    $X,Y in A inter B$ влечет $X,Y in A$, поэтому либо $X=Y$, либо $X in Y$,
    либо $Y in X$.
  ],
  [
    $0!=M subset A inter B$ влечет $0!=M subset A$ и, значит, существует такое
    $X$, что $X in M$ и $X inter M=0$.
  ],
)

#property[Если $A$ и $B$ — п. ч. Н., то либо $A subset B$, либо $B subset A$.]
<prop-vn-comparison>

#fresh-par[Действительно, предположим, что $A!=A inter B!=B$. Из свойств #ref(
    <prop-vn-membership-proper-inclusion>,
    supplement: none,
  ) и #ref(<prop-vn-intersection>, supplement: none) следует, что
  $A inter B in A$ и $A inter B in B$, откуда $A inter B in A inter B$, что
  противоречит свойству #ref(<prop-vn-no-membership-cycle>, supplement: none),
  так как $A inter B$ — п. ч. Н. (в силу свойства #ref(
    <prop-vn-intersection>,
    supplement: none,
  )). Значит, либо $A=A inter B$, либо $B=A inter B$.]

#property[
  Если $A$ и $B$ — различные п. ч. Н., то либо $A$ — отрезок в $B$, либо $B$ —
  отрезок в $A$. Следовательно, эти множества не подобны (относительно отношения
  включения).
]
<prop-vn-isomorphism-unique>

#fresh-par[В самом деле, пусть $A!=B$. Тогда в силу свойства #ref(
    <prop-vn-comparison>,
    supplement: none,
  ) либо $A subset B$, либо $B subset A$. Допустим для определенности, что верно
  первое включение. Тогда $A in B$ (по свойству #ref(
    <prop-vn-membership-proper-inclusion>,
    supplement: none,
  )) и, значит, элементы множества $A$ предшествуют в множестве $B$ элементу
  $A$. Следовательно, $A$ — отрезок множества $B$ и не может быть ему подобным
  (см. следствие @th-well-order-not-proper-initial-segment
  §~@sec-transfinite-induction).]

#property[
  Для каждого отношения $R$, вполне упорядочивающего свое поле, существует точно
  одно п. ч. Н., упорядоченное отношением включения подобно $R$.
]
<prop-vn-ordinal-representation>

#fresh-par[В самом деле, пусть $Z$ — поле отношения $R$, а $H$ — множество тех
  $z in Z$, для которых существует точно одно п. ч. Н. $N_z$, упорядоченное
  отношением включения подобно отрезку $O(z)$ множества $Z$ (символически:
  $N_z tilde O(z)$).]

Пусть $O(x) subset H$. Докажем, что $x in H$. Согласно свойству #ref(
  <prop-vn-isomorphism-unique>,
  supplement: none,
), существует не более одного п. ч. Н., подобного $O(x)$. Поэтому достаточно
показать, что по крайней мере одно такое п. ч. Н. найдется.

Обозначим

$ N_x={X:some_z (z prec x) and (X=N_z)}. $

Докажем, что $N_x$ — п. ч. Н. Условие #ref(
  <prop-vn-elements-sets>,
  supplement: none,
) выполняется очевидно. Если $N_z in N_x$ и $Y in N_z$, то $Y$ — п. ч. Н. Более
того, так как $Y in N_z tilde O(z)$, то в силу свойства #ref(
  <prop-vn-isomorphism-unique>,
  supplement: none,
) $Y$ подобно некоторому отрезку множества $N_z$ и, значит, некоторому отрезку
$O(t)$ множества $O(z)$. Так как $t prec z prec x$, то $t in O(x)$, а потому
$t in H$ и $Y tilde N_t$. Согласно свойству #ref(
  <prop-vn-isomorphism-unique>,
  supplement: none,
), $Y=N_t$ и тогда $Y in N_x$, ибо $N_t in N_x$. Поэтому $N_z subset N_x$, т. е.
$N_x$ удовлетворяет условию #ref(<prop-vn-transitive>, supplement: none).
Условие #ref(<prop-vn-membership-connected>, supplement: none) непосредственно
следует из свойств #ref(<prop-vn-membership-proper-inclusion>, supplement: none)
и #ref(<prop-vn-comparison>, supplement: none).

Пусть $B$ — непустое множество, содержащееся в $N_x$, и $z_0$ — первый элемент в
$Z$, для которого $N_(z_0) in B$. Если бы существовало такое $Y in N_(z_0)$, что
$Y in B$, то было бы $Y=N_z$, где $z prec z_0$, что противоречит выбору $z_0$.

Следовательно, $N_x$ — п. ч. Н. Если $z_1 prec z_2 prec x$, то
$N_(z_1) tilde O(z_1)$ и $N_(z_2) tilde O(z_2)$, поэтому $N_(z_1)$ подобно
отрезку в $N_(z_2)$. В силу свойств #ref(<prop-vn-comparison>, supplement: none)
и #ref(<prop-vn-isomorphism-unique>, supplement: none) отсюда
$N_(z_1) subset N_(z_2)$ и $N_(z_1)!=N_(z_2)$. Таким образом, $N_x tilde O(x)$,
т. е. $x in H$.

Согласно принципу трансфинитной индукции, $H=Z$. Множество

$ N^*={X:some_x (x in Z) and (X=N_x)} $

будет п. ч. Н., упорядоченным подобно $Z$. Это доказывается так же, как для
множества $N_x$.

Из свойств #ref(<prop-vn-ordinal-representation>, supplement: none), #ref(
  <prop-vn-isomorphism-unique>,
  supplement: none,
) и #ref(<prop-vn-inclusion-well-order>, supplement: none) следует, что п. ч. Н.
удовлетворяют всем требованиям, предъявляемым к порядковым числам.

В связи с проведенными здесь рассуждениями стоит заметить, что при
доказательстве свойства #ref(<prop-vn-ordinal-representation>, supplement: none)
мы существенным образом использовали аксиому замены, без которой нельзя доказать
существования множеств $N_x$ и $N^*$.
