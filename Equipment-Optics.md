I've been chasing a definition of optics that would let identity and composition fall out for free, and would work uniformly whether the underlying world is $\mathbf{Set}$, a category of internal categories, or something enriched in a quantale. This post is that definition, its consequences, and its shadow as an actual Haskell library.

## The starting point

Optics — lenses, prisms, traversals, and their menagerie of cousins — are usually presented as either concrete pairs of maps (`get`/`put`) or as existential profunctor encodings. Both presentations work, but neither one screams "this is the *right* definition" the way, say, a universal property does.

Here's the universal-property version I want to argue for. Fix a **proarrow equipment**: a setting with two kinds of arrow, *tight* ones (functors, if you're in $\mathbb{P}\mathrm{rof}$) and *loose* ones (profunctors), plus a **companion** $f_*$ and **conjoint** $f^*$ attached to every tight arrow $f$, satisfying the expected unit/counit laws. Concretely, for $f\colon X \to C$:

$$
f_* \colon X \nrightarrow C, \qquad f_*(x,c) = C(fx, c)
$$

$$
f^* \colon C \nrightarrow X, \qquad f^*(c,x) = C(c, fx)
$$

Now take two spans of tight arrows, sharing the same pair of "boundary" categories $C$ and $D$:

$$
C \xleftarrow{\;s\;} X \xrightarrow{\;t\;} D \qquad\qquad C \xleftarrow{\;a\;} Y \xrightarrow{\;b\;} D
$$

Present each span as a loose arrow $C \nrightarrow D$ by gluing a conjoint to a companion:

$$
\langle s,t\rangle := s^* \mathbin{\odot} t_* \qquad\qquad \langle a,b\rangle := a^* \mathbin{\odot} b_*
$$

**Definition.** An *equipment optic* $(s,t) \to (a,b)$ is a globular 2-cell $\langle s,t\rangle \Rightarrow \langle a,b\rangle$.

That's it. No profunctor, no Tambara module, no strength law. Just: two spans present two loose arrows, and an optic is a map between the loose arrows.

## Bending the wires

In $\mathbb{P}\mathrm{rof}$, unwinding the definitions gives you the familiar-looking existential type. $\langle s,t\rangle(U,V)$ computes, by the coend formula for composing conjoint-then-companion, to

$$
\langle s,t\rangle(U,V) \;\cong\; \int^{x \in X} C(U, sx) \times D(tx, V)
$$

so a globular cell $\langle s,t\rangle \Rightarrow \langle a,b\rangle$ is a family of maps

$$
\forall U, V.\quad \left(\int^{x} C(U,sx)\times D(tx,V)\right) \;\longrightarrow\; \left(\int^{y} C(U,ay)\times D(by,V)\right)
$$

natural in $U, V$. Bending the companion and conjoint wires (the standard Yoneda-reduction trick of the equipment) collapses this all the way down to

$$
\int_{x \in X} \int^{y \in Y} C(sx, ay) \times D(by, tx)
$$

which is exactly the shape everyone recognizes as "an optic": a family, indexed by the domain's residual $x$, of an *existential* choice of a codomain residual $y$ together with a forward map $sx \to ay$ and a backward map $by \to tx$.

## Why the domain apex is not decoration

Most presentations of optics — including the classical "free cornering" picture — only bend one side: the codomain gets an existential residual, but the domain is just a fixed pair $(S,T)$, no span, no apex. I deliberately kept an apex $X$ on *both* sides. It looks like an unnecessary generalization until you try to prove that optics form a category.

With a domain apex, the category of equipment optics on $(C,D)$ is, by definition, the **full subcategory of the loose hom-category** $\mathbb{K}(C,D)$ of the ambient equipment $\mathbb{K}$, spanned by the objects $\langle s,t\rangle$ arising from spans. That is, for any equipment $\mathbb{K}$ whatsoever:

$$
\mathrm{Optic}\big((s,t),(a,b)\big) \;:=\; \mathbb{K}(C,D)\big(\langle s,t\rangle,\ \langle a,b\rangle\big)
$$

Full subcategories are categories for free, because the ambient hom-category already *is* one. Identity is the identity 2-cell $\mathrm{id}_{\langle s,t\rangle}$. Composition of two equipment optics

$$
(s,t) \xRightarrow{\;\phi\;} (a,b) \xRightarrow{\;\psi\;} (u,v)
$$

is just the ordinary vertical composite $\psi \circ \phi$ of the two 2-cells $\langle s,t\rangle \Rightarrow \langle a,b\rangle \Rightarrow \langle u,v\rangle$ in the equipment — the same composition every profunctor natural transformation already has. There is nothing to construct and nothing to prove: associativity and the unit laws hold because they hold for 2-cells in general, not because of any argument specific to spans.

Compare this with the classical proofs that optics form a category — Riley's thesis, or Vertechi's *Dependent Optics* — which spend a page pushing coherence isomorphisms through coend relations to verify exactly these two laws by hand, working fixed in $\mathbb{P}\mathrm{rof}$. Here that page is replaced by "hom-categories are categories," and it costs nothing extra to state for an arbitrary $\mathbb{K}$ — the argument never looks inside the loose arrows. This was originally just an ergonomics choice — I wanted the domain to look like the codomain. It turns out to be structurally load-bearing for everything that follows.

Concretely, after bending the wires *in* $\mathbb{P}\mathrm{rof}$ specifically, this vertical composition is the obvious pointwise gluing of witnesses: given $\phi$ producing, for each $x$, a residual $y$ with maps $sx\to ay$ and $by \to tx$, and $\psi$ producing for each $y$ a residual $z$ with maps $ay \to uz$ and $vz \to by$, their composite sends $x$ to $z$ with the two maps composed in the evident way. As a Haskell type, if you want a computational avatar of that one instance:

```haskell
type GOptic s t a b =
  forall x r. (forall y. (s x -> a y) -> (b y -> t x) -> r) -> r

idG :: GOptic s t s t
idG k = k id id

cmpG :: GOptic a b u v -> GOptic s t a b -> GOptic s t u v
cmpG o2 o1 k = o1 (\l1 r1 -> o2 (\l2 r2 -> k (l2 . l1) (r1 . r2)))
```

but the type is downstream of the categorical fact, not the source of it — `cmpG` is what vertical 2-cell composition looks like once you Church-encode the existential in $\mathbb{P}\mathrm{rof}$; in a different equipment the same statement ("optics are a full subcategory of the loose hom-category, closed under identity and composition for free") holds unchanged, but the concrete witnesses look like whatever composition looks like there — a pullback of spans, a tensor of bimodules, a triangle-inequality bound, and so on, as the later sections work out.

## Recovering mixed optics

The classical *mixed optics* of Riley, and the profunctor update of Clarke–Elkins–Gibbons–Loregian–Milewski–Pillmore–Román, fix a monoidal category $\mathcal{M}$ acting on $C$ and $D$, and define

$$
\mathrm{Optic}_{\mathcal M}\big((S,T),(A,B)\big) \;=\; \int^{M \in \mathcal{M}} C(S, M\bullet A) \times D(M\bullet B, T)
$$

To land here from equipment optics: take the domain apex to be the monoidal unit (a degenerate one-point span), and the codomain apex to be $\mathcal{M}$ itself, with legs $a = (-\bullet A)$ and $b = (-\bullet B)$. The end over the trivial apex vanishes, and what's left is exactly the mixed-optics coend, on the nose.

## Dependent optics fit too — one level up

Vertechi's *dependent optics* generalize mixed optics to a bicategory $\mathscr{B}$ with two $\mathscr{B}$-indexed categories $\mathscr{L}, \mathscr{R}\colon \mathscr{B}^{op} \to \mathbf{Cat}$, with hom-sets

$$
\mathrm{Optic}\big((X,X')^A,(Y,Y')^B\big) \;=\; \int^{f \in \mathscr{B}(A,B)} \mathscr{L}^A(X, f^*Y) \times \mathscr{R}^A(f^{*\prime}Y', X')
$$

Naively trying to fit this into $\mathbb{P}\mathrm{rof}$ fails — the two legs are reindexed by pseudofunctors on *different* ambient categories, and one coend can't couple base data spread across two independently-globalized categories. But equipment optics were never meant to be evaluated only in $\mathbb{P}\mathrm{rof}$. Build the equipment $\mathbb{I}\mathrm{nd}(\mathscr{B})$ whose tight objects are $\mathscr{B}$-indexed categories and whose loose arrows are Vertechi's own "lax indexed profunctors," and take the codomain apex to be a **representable** object $y_A = \mathscr{B}(-,A)$. The bicategorical Yoneda lemma turns tight maps $y_A \to \mathscr{L}$ into objects of $\mathscr{L}^A$, and running the same bend-the-wires computation reproduces Vertechi's hom-set exactly, coherators and all.

The upshot: **equipment optics are a construction functorial in the choice of equipment.** Mixed optics is $\mathbb{P}\mathrm{rof}$ with a monoidal apex. Dependent optics is $\mathbb{I}\mathrm{nd}(\mathscr{B})$ with representable apexes. They were never competing generalizations — one is a change of ambient world, not a change of formula.

## Polynomial functors, for free

Here's a cleaner surprise. Instantiate $\mathbb{P}\mathrm{rof}$ with $C = \mathbf{Set}^{op}$, $D = \mathbf{1}$, and take *discrete* apexes on both sides. A polynomial $p = \sum_{i \in I} y^{E_i}$ is exactly the span

$$
s\colon I \to \mathbf{Set}^{op},\quad i \mapsto E_i \qquad\qquad t \colon I \to \mathbf{1}
$$

and $\langle s,t\rangle(U) = \sum_i U^{E_i}$ — the polynomial functor itself, no translation needed. Running the hom-set formula with $D$ killed turns the end into a plain product and the coend into an unquotiented coproduct:

$$
\mathrm{Optic}\big((s,t),(a,b)\big) \;=\; \prod_{i \in I}\sum_{j \in J} \mathbf{Set}(E'_j, E_i)
$$

which, after distributing, is precisely $\mathbf{Poly}(p,q)$: a position map plus a family of backward direction maps — a **dependent lens**, with the representative fully remembered because a discrete apex imposes no identifications. $\mathbf{Poly}$ is not a variant of the theory; it's $\mathbf{Fam}(\mathbf{Set}^{op})$, the special case where the equipment happens to be $\mathbb{P}\mathrm{rof}$ and the apex happens to be discrete.

## Other equipments, other optics

Because the definition only mentions tight arrows, companions, conjoints, and cells, it transports to any equipment. A few worth trying:

- **$\mathbb{S}\mathrm{pan}(\mathbf{Set})$.** Companions and conjoints of spans are just the span's own legs, so $\langle s,t\rangle$ *is* the span, no quotient. Optics here are apex maps commuting with the legs — representatives remembered on the nose. This is the "bicategory of dependent optics that remembers the representative" that dependent-optics papers ask for as future work; it isn't future work, it's a different equipment.

- **$\mathbb{B}\mathrm{imod}$** (rings, bimodules). $\langle s,t\rangle = R \otimes_X S$; an optic is an intertwining vector $w \in R\otimes_Y S$ with $s(x)\cdot w = w \cdot t(x)$ for all $x$ — the coend is literally a tensor-over-the-middle-algebra, and the end is literally balancedness.

- **$\mathbb{R}\mathrm{el}$**, or $\mathbf{2}$-enriched $\mathbb{P}\mathrm{rof}$. Optics degenerate to a *simulation relation*: every transition one system makes is matched by the other.

- **$[0,\infty]$-enriched $\mathbb{P}\mathrm{rof}$** (Lawvere metric spaces). The hom becomes a number,
  $$
  d\big((s,t),(a,b)\big) = \sup_x \inf_y \big[\,d(sx,ay) + d(by,tx)\,\big],
  $$
  a directed Hausdorff-style distance between parametrized interfaces, with composition given by the triangle inequality.

- **$\mathbb{C}\mathrm{ospan}(\mathbf{Set})$**, dual to $\mathbb{S}\mathrm{pan}$. $\langle s,t\rangle$ becomes a pushout — hidden internal wiring glued between the two interfaces.

So the equipment isn't incidental scaffolding; it's a knob that decides *what a residual is allowed to remember* — everything ($\mathbb{S}\mathrm{pan}$), up to coherent equivalence ($\infty$-equipments), up to zigzag ($\mathbb{P}\mathrm{rof}$), only its existence ($\mathbb{R}\mathrm{el}$), or its cost (metric $\mathbb{P}\mathrm{rof}$).

## What are equipment optics, really

If I had to compress the idea to one sentence: **an equipment optic is a morphism between tight presentations of loose arrows, taken in the loose world.** Objects are structural (spans of tight arrows — things you can build); morphisms are behavioral (cells between the loose arrows those spans present — things you can only observe). That single asymmetry generates the rest: the residual is existential because behavior can't see which hidden configuration produced it; the coend quotient is the formal statement that the channel between forward and backward pass is private; composition is trivial because the objects were engineered to be a full image; the whole apparatus transports across equipments because nothing in the definition is equipment-specific.

## From theory to a Haskell library

The equipment-shaped type transcribes directly:

```haskell
type GOptic s t a b =
  forall x r. (forall y. (s x -> a y) -> (b y -> t x) -> r) -> r
```

But a *usable* library needs concrete flavors — lens, prism, traversal, and so on — and it's worth being precise about what a "flavor" is, because the Tambara-module tradition bundles three logically separate requirements into one constraint on a profunctor. Untangled:

- **Which optics exist at all** needs *nothing*: `idG`/`cmpG` above are unconditional.
- **What a flavor *is*** turns out to be: a class of endofunctors $w$ containing $\mathrm{Identity}$, closed under $\mathrm{Compose}$ — that is, a monoidal subcategory of $[\mathbf{Hask},\mathbf{Hask}]$. Specialize the codomain apex to the full subcategory cut out by $w$:

  ```haskell
  data FOptic w s t a b where
    FOptic :: (w f, Functor f) => (s -> f a) -> (f b -> t) -> FOptic w s t a b
  ```

  and the classical flavors are classes you already know: `Functor` gives setters, `Traversable` gives traversals (unmodified — base's own class), and lens/prism/affine/grate need one small bespoke class each, characterizing residuals shaped like $(m,x)$, $\mathrm{Either}\; e\; x$, $\mathrm{Either}\; e\; (m,x)$, and $m \to x$ respectively.

- **When a concrete `get`/`put`-style form exists** is a separate, further condition — one of four collapse lemmas, each an adjunction or splitting fact about a leg's companion or conjoint. E.g. the lens collapse holds precisely because the conjoint of the $a$-leg splits off an identity, $f x \cong (\mathrm{Res}\ f,\ x)$; running that through Yoneda reduction gives the familiar two-map lens form, and the round-trip proof is a single application of the coend relation, sliding along a natural transformation the class hands you for free. (Traversals, tellingly, have *no* two-map concrete form — because neither splitting holds for lists. The taxonomy predicts the folklore.)

- **How optics are consumed** is where Tambara modules legitimately return — not as a definitional requirement, but as an *interface*: a residual-indexed family $\forall f.\ w\,f \Rightarrow p\,(f\,a)\,(f\,b)$, whose dinaturality is a free theorem rather than a law to discharge.

Composition across flavors doesn't need a hand-built lattice of instances. The tempting shortcut — defining $\mathrm{AffineRes}\,f = (\mathrm{LensRes}\,f,\ \mathrm{PrismRes}\,f)$ by conjunction — actually computes the *meet*, not the join: a residual that is naturally both a pair and a sum is forced down to $\mathrm{Identity}$ (since $(m,x) \cong \mathrm{Either}\,e\,x$ naturally forces $e \cong \varnothing$, $m \cong 1$), so it's wrong in exactly the direction you'd guess. The fix is to state composition by the **universal property** of the join instead of trying to construct it:

```haskell
class Sub c d where subD :: c f => Dict (d f)
instance (forall f. c f => d f) => Sub c d where subD = Dict

class MonC w where monD :: (w f, Functor f, w g, Functor g) => Dict (w (Compose f g))
instance (forall f g. (w f, w g, Functor f, Functor g) => w (Compose f g)) => MonC w where
  monD = Dict

oc :: (Sub w1 w3, Sub w2 w3, MonC w3)
   => FOptic w2 a b u v -> FOptic w1 s t a b -> FOptic w3 s t u v
```

`Sub` and `MonC` each have exactly one generic instance; GHC's solver discharges their quantified contexts at concrete flavors. No 49-cell instance grid, no per-pair proof obligations to maintain — composing a lens with a prism at target flavor `AffineRes` is just GHC checking two superclass implications and one `Compose` instance.

Finally, the two pictures connect on the nose. `FOptic w` really is `GOptic` at a specific pair of spans — domain apex the terminal category with constant legs, codomain apex the subcategory cut out by $w$ with evaluation legs — and the one place where `FOptic`'s flavor requirement (closure under `Compose`) gets *spent* is in a **strength**: whiskering an optic by an arbitrary ambient residual so two differently-presented cells can be pasted at all. That strength is the monoidal-action structure the whole flavor design was built around, made syntactically unavoidable.

## What's left

Two open threads. First, **lawfulness**: the classes above characterize the *sets* of optics at each flavor, not their lawful subsets — I suspect the missing piece is "coalgebra for the comonad induced by the round-trip witness," in the spirit of Riley's lawfulness-via-comonads, but I haven't nailed the existential-encoding version down. Second, the equipment ladder ($\mathbb{S}\mathrm{pan} \to \infty\text{-}\mathbb{P}\mathrm{rof} \to \mathbb{P}\mathrm{rof} \to \mathbb{R}\mathrm{el} \to$ metric-$\mathbb{P}\mathrm{rof}$) suggests a genuinely useful axis for *approximate* optics — bidirectional accessors compared not up to equality but up to a distance — which I don't think anyone has built yet, and which the metric equipment gives essentially for free.

If you want to poke at the code, the prototype (flavors, collapse lemmas, the `Sub`/`MonC` composition machinery, and the `GOptic`↔`FOptic` bridge, all compiling and tested against `base`) is a good place to start before porting it properly into `proarrow`.