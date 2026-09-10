_Draft. How the `proarrow` Haskell library encodes optics, written for people who already know the mixed-optics story (Riley; Clarke–Elkins–Gibbons–Loregian–Milewski–Pillmore–Román; Boisseau–Gibbons). If you know what a Tambara module is and why Pastro–Street matters, you're the intended reader._

## The formula everyone starts from

Mixed optics fix a monoidal category $\mathcal M$ acting on two categories $C$ and $D$ and define

$$
\mathrm{Optic}_{\mathcal M}\big((S,T),(A,B)\big) = \int^{M \in \mathcal M} C(S,\ M\bullet A) \times D(M\bullet B,\ T)
$$

with the profunctor encoding, by Pastro–Street, as natural transformations between Tambara modules:

$$
\mathrm{Optic}_{\mathcal M}\big((S,T),(A,B)\big) \;\cong\; \int_{P \in \mathbf{Tamb}_{\mathcal M}} \mathbf{Set}\big(P(A,B),\ P(S,T)\big)
$$

Every optic kind is then a choice of action: the cartesian product gives lenses, the coproduct gives prisms, the exponential gives grates, `Traversable` functors give traversals, and so on. Subtyping between kinds comes from inclusions between the corresponding classes of Tambara modules.

`proarrow` keeps the shape of this story but changes two things.

1. **A Tambara module is strong for a pair of profunctors, not for an action.** Where a Tambara module absorbs $C(S, M\bullet A)$ on the left and $D(M\bullet B, T)$ on the right, a `Prostrong` profunctor absorbs $p(s,a)$ and $q(b,t)$ for a pair $(p,q)$ drawn from a class the library calls a *flavor*. The classical case is $`p = C(-, M\bullet -)`$ and $`q = D(M\bullet -, -)`$, the two hom-profunctors of the action functor $M \bullet -$; but a flavor may contain hom-profunctors of functors between *different* categories, composed back into an endo-profunctor, which is what makes traversals and one-sided optics expressible. The existential encoding then follows, as the free `Prostrong` profunctor.

2. **Flavors are defined by what you can do with a witness pair**, as type classes with methods, and subtyping between optic kinds is literally the superclass relation.

The rest of this page unpacks those two moves and then walks the lattice.

### Notation

`proarrow` writes `j +-> k` for the kind of profunctors from `j` to `k`; it is `k -> j -> Type`, contravariant argument first, following the maths rather than Haskell's `profunctors` package. `a ~> b` is the hom of whatever category the kind of `a` and `b` carries. `p :.: q` is profunctor composition, `(p :.: q) s t = ∃x. p s x × q x t`, and `p :~> q` is a natural transformation. `Rep f s a = s ~> f a` and `Corep f b t = f b ~> t` are the two hom-profunctors of a functor `f`, which may go between different categories. `p :**: q` is the external product of two profunctors, a profunctor on the product category `(k, k)`. Signatures below are lightly abridged (kind annotations and `Ob` constraints dropped).

## Move one: Tambara modules become `Prostrong`

A Tambara module for the action of $\mathcal M$ is a profunctor $P$ with maps $P(a,b) \to P(M\bullet a, M\bullet b)$, natural in everything. Precomposing with $C(s, M\bullet a)$ and postcomposing with $D(M\bullet b, t)$, the same data is a map

$$
C(s, M\bullet a) \times P(a,b) \times D(M\bullet b, t) \longrightarrow P(s,t)
$$

i.e. a natural transformation $C(-, M\bullet -) \odot P \odot D(M\bullet -, -) \Rightarrow P$. `proarrow` takes that form as the definition and lets the two outer profunctors be anything a flavor admits:

```haskell
type FLAVOR j k = (k +-> k) -> (j +-> j) -> Constraint

class (Profunctor p) => Prostrong (w :: FLAVOR j k) (p :: j +-> k) where
  proact :: (w f g, Profunctor f, Profunctor g) => f :.: p :.: g :~> p
```

A flavor `w` is a constraint on pairs of profunctors, the *witness pairs*; `f` lives on the source category `k` and `g` on the target category `j`. At a representable pair `(Rep m, Corep m)`, `proact` says `(s ~> m a) -> p a b -> (m b ~> t) -> p s t`, which is the Tambara map followed by `dimap`. The name is by analogy with `Strong`, the library's class for a profunctor absorbing a monoidal action.

The rank-2 profunctor encoding is then what you expect:

```haskell
-- morally:  forall p. c p => p a b -> p s t
type Optic (c :: j +-> k -> Constraint) s t a b

type Lens  s t a b = Optic (Prostrong LensRes)  s t a b
type Prism s t a b = Optic (Prostrong PrismRes) s t a b
-- ...
```

Two remarks for the mixed-optics reader.

* **Mixedness is native.** `FLAVOR j k` puts the left witness on `k` and the right witness on `j`. Nothing forces `j = k`, and several flavors below use that.
* **Witnesses need not be representable.** Once you allow arbitrary profunctor pairs, you can put a *terminal* profunctor on one side (that is how getters work here — see below), or a composite like `Beside p1 p2 = Rep MultRep :.: (p1 :**: p2) :.: Rep Diag`, which juxtaposes two witnesses across a tensor by passing through the product category `(k, k)` — hom-profunctors of functors, but not of one endofunctor of `k`. This is where the encoding stops being a re-spelling of the coend and starts doing something the coend can't say as directly.

### The existential encoding follows

Pastro–Street says the optic is the free Tambara module on the identity, evaluated at $(s,t)$. Here the free `Prostrong w` profunctor on the legs `Yo a (OP b)` — the pair `s ~> a`, `b ~> t` at the fixed objects `a`, `b` — is a single witness pair with the legs absorbed into it:

```haskell
data ExOptic (w :: FLAVOR j k) a b s t where
  ExOptic :: (w p q, Profunctor p, Profunctor q) => p s a -> q b t -> ExOptic w a b s t

instance (SubFlavor v w, Flavor w) => Prostrong v (ExOptic w a b) where
  proact (f :.: ExOptic p q :.: g) = ExOptic (f :.: p) (q :.: g)     -- absorb by composing witnesses
```

That is

$$
\exists (p,q) \in w.\quad p(s,a) \times q(b,t)
$$

which is the mixed-optics integrand with $C(S, M\bullet A)$ replaced by $p(s,a)$ and $D(M\bullet B, T)$ by $q(b,t)$. The module `Proarrow.Profunctor.Instance.PastroTambara` spells out `Pastro w` and `Tambara w` as the free and cofree `Prostrong w` profunctors on an arbitrary `r`; `ExOptic w a b` is `Pastro w (Yo a (OP b))` in all but name. Pastro–Street becomes a pair of functions:

```haskell
ex2prof :: ExOptic w a b s t -> Optic (Prostrong w) s t a b
ex2prof (ExOptic p q) = Optic (\pab -> proact @w (p :.: pab :.: q))

prof2ex :: (w Id Id, c (ExOptic w a b)) => Optic c s t a b -> ExOptic w a b s t
prof2ex (Optic l) = l (ExOptic (Id id) (Id id))
```

`ex2prof` wraps the witness pair around the carrier with one `proact`; `prof2ex` is the Pastro–Street move, instantiating the polymorphic optic at the free `Prostrong` profunctor on the identity legs. Note that `prof2ex` accepts an optic at *any* constraint `c`, not only `Prostrong w`; that is what makes it, and everything built on it, encoding-agnostic. The library also has both functions in unpackaged form: `legs2prof p q = ex2prof (ExOptic p q)`, which is how every constructor is written, and `withLegs o k = case prof2ex o of ExOptic p q -> k p q`, which is how every eliminator is written. One honest caveat: `ExOptic` is a plain Haskell data type, so it does *not* impose the coend's identifications between representatives. Those identifications live in the rank-2 type via parametricity, which is why the existential form is the "remembers its representative" side and `Optic` is the quotiented side.

**Why the flavor must be closed.** Absorbing a witness pair into an `ExOptic` composes it onto the legs, so the flavor has to contain the composite pair and the identity pair:

```haskell
class (forall f f' g g'. (w f f', w g g') => w (f :.: g) (g' :.: f'), w Id Id) => Flavor w
```

This is the analogue of the monoidal structure of $\mathcal M$, with `(Id, Id)` as unit and `(f :.: g, g' :.: f')` as tensor (note the reversal on the right), and it is not a restriction: a flavor that is not closed does not have a category of optics, since composing two of its optics lands in the closure. Every flavor below has these two instances, and the composition instance is where the real content lives — how the legs of a composite look, with associators for the tensor-residual flavors and distributivity for affine traversals. Composing witnesses does pick a representative of the composite, so this encoding takes the coend's identifications for granted: it is correct exactly when those composition instances are the canonical ones, which is the Tambara module law that Pastro–Street assumes anyway. One could avoid the laws by keeping the existential form as a nested word of witness layers, the free term algebra with no equations imposed, but that buys nothing: `Optic` itself is already that free object, Church-encoded.

**The coend as one flavor.** The mixed-optics formula is recovered on the nose as a particular flavor. Given any `MonoidalAction act` (the library's name for an action of a monoidal category on `k`), `ActRes act` is the flavor whose witnesses are the hom-profunctors of the action at some object `x`:

```haskell
instance (MonoidalAction act, Ob x) => ActRes act (Rep (ActionAt act x)) (Corep (ActionAt act x))
```

so an `ActRes act` optic is $\exists x.\ (s \leadsto x\bullet a) \times (x \bullet b \leadsto t)$. `MonoidalOptic = ActRes Tensor` is the self-action case, and Riley's algebraic lenses come out as `ActRes` for the tensor restricted to the Eilenberg–Moore algebras of a monad (`Proarrow.Optic.Action`).

**Both encodings of the class-based kind coexist.** The constraint `c` in `Optic c` doesn't have to be a `Prostrong`. `Optic Profunctor` is an adapter (the library calls it `PIso`), and `Optic StrongDistributiveProfunctor` is a profunctor-class traversal (`PTraversal`, the analogue of `forall p. Traversing p => p a b -> p s t`). Converting *from* a class-based optic *to* a witness-based one is the same Pastro–Street instantiation, now at the free `Prostrong w` profunctor:

```haskell
convert :: (w Id Id, c (ExOptic w a b)) => Optic c s t a b -> Optic (Prostrong w) s t a b
convert = ex2prof . prof2ex
```

so it works exactly when the free `w`-strong profunctor is an instance of `c`. That is how `fromPTraversal` proves, constructively, that a traversal in profunctor-class form has a `Traversable`-functor representative: `ExOptic MonTravRes a b` is shown to be a `StrongDistributiveProfunctor`, and then you instantiate.

## Move two: flavors are defined by what they can do

The literature defines an optic kind by an action and derives what it can do. `proarrow` turns this around: a flavor is a class on witness pairs whose methods are exactly what the eliminators need, and the standard witness pairs are instances.

```haskell
class (Profunctor p, Profunctor q) => FoldRes p q where
  foldMapP :: Monoid m => p s a -> (a ~> m) -> (s ~> m)

class (AffineFoldRes p q) => GetterRes p q where
  getP :: p s a -> s ~> a

class (Profunctor p, Profunctor q) => SetterRes p q where
  overP :: p s a -> q b t -> (a ~> b) -> (s ~> t)

class (SetterRes p q, FoldRes p q) => TravRes p q where
  travP :: (StrongDistributiveProfunctor r, Strong ProdAction r) => p s a -> q b t -> r a b -> r s t

class (AffineTravRes p q, GetterRes p q) => LensRes p q where
  putP :: HasBinaryProducts k => p s a -> q b t -> (s && b) ~> t

class (AffineTravRes p q, GetterRes q p, MonTravRes p q) => PrismRes p q where
  matchingP :: HasBinaryCoproducts k => p s a -> q b t -> s ~> (t || a)

class (SetterRes p q) => GrateRes p q where
  zipWithP :: (Closed k, SymMonoidal k) => p s a -> q b t -> (forall x. ((x ~~> a) ~> b) -> (x ~~> s) ~> t)

class (MonTravRes p q, GrateRes p q) => KaleidoRes p q where
  kaleidoP :: MonoidalProfunctor r => p s a -> q b t -> r a b -> r s t

class (SetterRes p q, SetterRes q p) => TracerRes p q where
  withTracerP :: Monoidal k => p s a -> q b t -> (forall m. Ob m => (m ** s ~> a) -> (b ~> m ** t) -> r) -> r
```

Notice `GetterRes q p` (arguments swapped) in the superclasses of `PrismRes`: a prism's build leg is a getter read backwards, which is what makes `re prism` a getter. Notice too that `FoldRes` and `GetterRes` never mention `q` in their methods — those are the one-sided optics, and the type of `t`, `b` is genuinely unconstrained (and may live in a different category).

The witness pairs in each flavor are the ones you would guess from the coend representatives, plus `(Id, Id)` and closure under composition:

| flavor | generating witness pairs | coend representative it corresponds to |
|---|---|---|
| `LensRes` | `(Rep (Product s), Corep (Product s))` | $M = S$ in $\int^M C(S, M\times A)\times D(M\times B, T)$ |
| `PrismRes` | `(Rep (Coproduct t), Corep (Coproduct t))` | $M = T$ in $\int^M C(S, M+A)\times D(M+B,T)$ |
| `GrateRes` | `(Rep (Exp m), Corep (Exp m))` | $\int^M C(S, M \multimap A) \times D(M\multimap B, T)$ |
| `TravRes`, `MonTravRes` | `(t, RepCostar t)` for representable `Traversable t`; `(CorepStar t, t)` for corepresentable `Cotraversable t`; plus the juxtaposition composites `Beside`/`BesideSum` (tensor or coproduct, then `p1 :**: p2`, then the diagonal `Rep Diag`), `UnitW`, `ZeroW`, and `Rep (ActionAt Tensor m)` for a comonoid `m` | `Traversable` functors |
| `KaleidoRes` | `(Two, CoTwo)`, `(Pow n, CoPow n)` | $\int^{n} C(S, A^{\otimes n})\times D(B^{\otimes n}, T)$ |
| `TracerRes` | `(Corep (ActionAt Tensor m), Rep (ActionAt Tensor m))` in a traced monoidal category | $\int^M C(M\otimes S, A)\times D(B, M\otimes T)$ |
| `MonLensRes` | `(Rep (ActionAt Tensor m), Corep (ActionAt Tensor m))` for a comonoid `m` | $\int^{M \text{ comonoid}} C(S, M\otimes A)\times D(M\otimes B,T)$ |
| `GetterRes` | `(Id, TerminalProfunctor)` | one-sided |
| `Flip GetterRes` (review) | `(TerminalProfunctor, Id)` | one-sided |
| `ActRes act` | `(Rep (ActionAt act x), Corep (ActionAt act x))` | $\int^{x} C(S, x\bullet A)\times D(x\bullet B, T)$, literally |

`IsoRes` is simply the conjunction of the five maximal flavors (`LensRes`, `PrismRes`, `KaleidoRes`, `MonLensRes`, `TracerRes`). `AffineTravRes` (methods `affineMatch`, `affineSet`) and `AffineFoldRes` (`previewP`) are ordinary flavors, but their only generating witnesses are the lens and prism ones — an affine traversal witness only ever arises by composing those two, which is why `affineTraversal` is literally `convert (l % p)`.

The table also shows the payoff of making flavors classes rather than data: one and the same profunctor pair belongs to several flavors under different side conditions. The tensor-action pair `(Rep (ActionAt Tensor m), Corep (ActionAt Tensor m))` — legs `s ~> m ** a` and `m ** b ~> t` — is a setter witness in any monoidal category, a fold, traversal, getter and monoidal-lens witness when `m` is a comonoid (the counit discards the residual), the generator of tensor strength for the free traversal profunctor, and, read the other way round, a tracer witness in a traced monoidal category. `mkMonoidal @m` and `monLens @m` build the very same `ExOptic` value; they differ only in which flavor it is tagged with.

### Subtyping is the superclass relation

Because `LensRes p q` has `GetterRes p q` as a superclass, every lens witness is a getter witness, so a lens *is* a getter. The library exposes this as a class

```haskell
class SubFlavor w1 w2 where
  subFlavor :: (w1 p q) => ((w2 p q) => r) -> r

instance SubFlavor LensRes GetterRes where subFlavor r = r
```

which plays the role of `optics`' `Is k l`. (You would like this to be the quantified constraint `forall p q. w1 p q => w2 p q`, but GHC never expands the given of a quantified constraint to its superclasses — GHC issue 16502 — so each edge is a one-line instance discharged by ordinary superclass expansion. Every optic consumer then asks for `SubFlavor w Need`.) The lattice, weakest at the top:

```
        Fold                           Setter
       /    \                         /      \ `------.
      /      \                       /       Grate  Tracer
AffineFold    \                     /         |       |
  |    \       `---- Traversal ----'          |       |
  |     \           /         \               |       |
  |      \         /           \              |       |
Getter  AffineTraversal     MonoidalTraversal |       |
  |  \ /              \     /  /          |   |       |
  |   X             .--\---'  /   Review  |   |       |
  |  / \           /    \    /    /       |   |       |
 Lens   MonoidalLens    Prism----'    Kaleidoscope    |
   \         \           /               /            /
    \         \         /               /            /
     `---------`---+---'---------------'------------'
                  Iso
```

Composition of optics of different flavors needs no join computation. `l % p` has constraint `c1 :&&: c2`, a conjunction that every consumer discharges one conjunct at a time, so the composite is automatically usable at the meet of the two flavors. `convert` is only needed to *store* it at a named type.

`re` is a flavor operation too: `Flip w` swaps the two components of every witness pair, and `SubFlavor` is preserved by `Flip`, so `re lens :: Review`, `re prism :: Getter`, and `re . re` gets you back. A prism is also literally a lens in the opposite category — `toOpLens`/`fromOpLens` witness the equivalence by eliminating to legs and rebuilding over `OPPOSITE k`.

### One carrier for every flavor

The neatest consequence of defining flavors by their methods is that no flavor needs an eliminating carrier of its own. Eliminating an optic is running it at its own existential form, i.e. `prof2ex`, and it is the bridge instance of `ExOptic` — "absorb a witness pair by composing it on" — that makes this work for every flavor at once. Constructors go the other way with `legs2prof` (`lens sa sbt = legs2prof @LensRes (Rep (id &&& sa)) (Corep sbt)`), and every eliminator is `withLegs`, the continuation-passing `prof2ex`, followed by the flavor's method, in any encoding:

```haskell
view     o   = withLegs @GetterRes o \p _ -> getP p
over     o f = withLegs @SetterRes o \p q -> overP p q f
withLens o k = withLegs @LensRes   o \p q -> k (getP p) (putP p q)
traverseOf o r = withLegs @TravRes o \p q -> travP p q r
```

The carriers of the lens literature — `Exchange`, `Shop`, `Market`, `Forget`, `Tagged`, `(->)` — are all Yoneda-reduced normal forms of `ExOptic` at the corresponding flavor, and `Exchange` (the library's `Yo a (OP b)`) is the one that survives, for `withIso`, because `re`-versed isos need an overlapping instance the lattice cannot express. A profunctor-class-flavored optic is eliminated through the same function: `ExOptic w a b` is a strong distributive profunctor, costrong, and so on, by one generic instance per strength that holds whenever `w` contains that strength's generating witness pair, so `over` on an `Optic StrongDistributiveProfunctor` needs nothing flavor-specific either.

## What the encoding buys

A few things fall out of witness pairs and method-defined flavors that the action-indexed coend has to work for, stated without their implementations.

* **Mixed optics with nothing special going on.** A getter's witness pair is `(Id, TerminalProfunctor)`: the leg that isn't used is the terminal profunctor, so `Getter s t a b` and `Fold s t a b` are valid for `t`, `b` in any category `j` unrelated to the `k` of `s`, `a`. The literature reaches the same optics by setting one category to the terminal category; here both categories stay and only the witness forgets.
* **Honest constraints.** A lens needs binary products and a prism binary coproducts, never `tensor = product`; a monoidal lens asks `Comonoid` of its residual only, not `CopyDiscard` of the category. So lenses, monoidal lenses and traversals run in a linear category, where the categorical product is `With` and the tensor is `(,)`, for exactly the objects that can be duplicated.
* **Traversals over any strong distributive profunctor.** The role of "an applicative functor" is played by a profunctor that is monoidal for the tensor and the coproduct and strong for both actions; `traverseOf` distributes any such carrier, not merely `Star f`. The free traversal profunctor is built from finitely many witness generators — the tensor-action pair, the coproduct prism, `Beside`, `UnitW` and their coproduct twins — rather than from a coend over shapes, and `Beside` is Day convolution with its two foci pinched together by the diagonal into the product category. That construction is what turns a profunctor-class traversal into a `Traversable`-functor one (`fromPTraversal`).
* **Two refinements the papers usually merge.** `MonoidalTraversal` needs only tensor strength of the carrier and `Traversal` also product strength, and the only witness that ever uses the latter is the lens-as-traversal; kaleidoscopes, with witnesses $s \leadsto a^{\otimes n}$, distribute any monoidal profunctor and so sit *below* traversals as the fixed-arity case, and below grates too.
* **A flavor the action picture does not suggest.** A tracer is a setter's witness pair read the other way round, legs $M\otimes S \to A$ and $B \to M\otimes T$, so the residual acts on source and target rather than on the foci: $\int^M C(M\otimes S, A)\times D(B, M\otimes T)$. Run backwards it is a setter for free; run forwards it distributes any costrong profunctor and is a setter exactly in a traced monoidal category, where `over` closes a feedback loop through the residual. Its profunctor-class form is `Optic (Costrong Tensor)`.
* **Combining optics.** `%` composes optics of any two flavors and encodings into an optic usable at their meet; `dayOptic` tensors two optics into one on `s1 ** s2` (the monoidal structure on the category of optics); `prodOptic` and the `SumRes` injections combine optics over the product and coproduct of two *different* categories, which is where the heterogeneous `FLAVOR j k` earns its keep.

## On lawfulness

The types certify what a witness pair can *do* — its flavor methods — and never that a particular pair of legs is coherent. But there is one piece of extra structure on a witness pair that makes lawfulness *statable*, uniformly for every flavor: an adjunction between the two witnesses,

```haskell
class Proadjunction p q where
  unit   :: (q :.: p) a a          -- the identity optic on a, as a witness pair
  counit :: p :.: q :~> (~>)       -- run a pair of legs end to end
```

i.e. $p \dashv q$ in $\mathbb{P}\mathrm{rof}$. For the representable pair $(F^*, F_*)$ the unit is $(\mathrm{id}, \mathrm{id})$ at $F a$ and the counit is composition; more generally, a left adjoint in $\mathbb{P}\mathrm{rof}$ is the hom-profunctor of a functor into the idempotent completion of the target, so `Proadjunction p q` says the residual is a functor $F$ up to splitting idempotents. Every witness pair in the library except the one-sided ones is such an adjunction (composites inherit it from their pieces), and the tracer's pair is one the other way round, $q \dashv p$.

Given the adjunction, an optic with legs $l \in p(s, a)$ and $r \in q(a, s)$ can be asked to satisfy two equations:

1. **Round trip on the whole.** $\varepsilon(l \odot r) = \mathrm{id}_s$: running the two legs end to end does nothing.
2. **Round trip on the focus.** $r \odot l = \eta_a$ in $(q \odot p)(a, a)$: reading back through the legs is the identity optic on the focus, up to the coend's identifications.

In the representable case these read $r \circ l = \mathrm{id}_s$ and $l \circ r = \mathrm{id}_{F a}$ modulo a change of representative, which is (essentially) Riley's definition of a lawful optic. They specialise to the familiar laws:

* for a lens, with $F = M \times -$: (1) is `put (s, get s) = s`; (2) is `get (put (s, b)) = b` together with `put (put (s, b), c) = put (s, c)`, the latter appearing as "the residual is untouched by `put`" for a constant-complement representative;
* for a prism, with $F = M + -$: (1) is "match, then rebuild whichever side you got, is the identity"; (2) is `match (review b) = Right b`;
* for a traversal: the `Traversable` laws for the shape functor, since both equations are stated against $F$.

**Reversed optics get reversed laws.** `re` swaps the two legs, so the reversed optic has legs $r \in q(a, s)$ on the left and $l \in p(s, a)$ on the right, and the adjunction it can use is the *other* one, $q \dashv p$, with counit $\varepsilon' : q \odot p \Rightarrow \hom$ and unit $\eta'_s \in (p \odot q)(s, s)$. The same two equations then read $\varepsilon'(r \odot l) = \mathrm{id}_a$ and $l \odot r = \eta'_s$: whole and focus have exchanged roles. For a prism reversed into a review this is exactly what one expects — `match (review b) = Right b` is now the round trip on the whole, and "rebuild what you matched" the round trip on the focus. The tracer is the case where only this second adjunction exists, so its laws are the reversed setter's, stated from the other end.

Two things follow for the design. First, the equations use only `unit`, `counit` and profunctor composition, so a single law-checking property parametrised by `Proadjunction p q` (or `Proadjunction q p`, for the reversed reading) would cover every flavor at once; the library does not do this yet. Second, `Proadjunction` is deliberately *not* a superclass of any flavor: the methods never need it, the one-sided flavors have no counit at all (a fold is one-way, which is exactly why it has no laws), and which of the two adjunctions a pair has decides which way round its laws read.

## What is not here

* The `Op`-side of the lattice is deliberately thin. `re` gives you `Flip w` for every flavor, and prisms are lenses in the opposite category, but op-optics are not lattice citizens in their own right.
* There is no separate cotraversal: for representable witnesses a cotraversal is a traversal, and the corepresentable `Cotraversable` witness lives in `TravRes`.
* `UnitW`/`ZeroW`, the nullary juxtapositions, are bespoke data types even though `Beside` is a composite. The nullary composite would pass through the unit category `()` (`Rep UnitRep :.: TerminalProfunctor`), and `()` can coincide with the ambient kind `k`, which makes its instances overlap the generic composition instances; `(k, k)` never equals `k`, which is why the binary case gets away with it.

<!-- TODO before publishing:
  - decide whether to open with a concrete example (e.g. _1 % _Just used as an AffineTraversal in Hask, then the same code in FinRel/LINEAR)
  - link module names to the published Haddock once regenerated
-->
