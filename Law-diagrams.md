The laws proarrow states as code, drawn as string diagrams. Each law is an equation between two ways of building an arrow, and each picture draws both sides exactly as the law builds them, without simplifying either one. So where a law says two different constructions agree, you see two different pictures next to each other.

The object variables of a law are single wires, labelled *a* to *e*, and the arbitrary arrows a law asks for are boxes with the names the law gives them. Copying and merging are drawn as points, a dual wire is drawn hollow and labelled with ⁻¹, the unit is a dotted wire labelled **I**, and a trace is a loop round the side.

The pictures are made by `Proarrow.Tools.Diagrams.Svg`, which lays each diagram out from how it is built: a tensor puts its sides next to each other, a composite stacks them with a band of wires in between, and a trace draws its loops. Some sections are drawn with options that show more of the structure; the code under each heading says which.

[Category](#category) · [Monoidal](#monoidal) · [Symmetric monoidal](#symmetric-monoidal) · [Traced](#traced) · [*-autonomous](#-autonomous) · [Closed](#closed) · [Compact closed](#compact-closed) · [Monoids](#monoids) · [Comonoids](#comonoids) · [Frobenius](#frobenius)

## Category

Identities are units for composition, which is associative. Drawn with explicit identities, so each id is a dashed frame; associativity draws the same on both sides, as a string diagram does not record how a composite was bracketed.

`lawSvgsWith @'[CategoryOf] defaultOptions{explicitIdentities = True}`

**left identity**

![left identity](images/law-diagrams/category-1.svg)

**right identity**

![right identity](images/law-diagrams/category-2.svg)

**associativity**

![associativity](images/law-diagrams/category-3.svg)

## Monoidal

Unitors and associator are invertible and natural, the tensor is a bifunctor, and the triangle and pentagon commute. Drawn with explicit coherence. The unit is a wire of its own, drawn dotted and labelled 𝐈, so a unitor is a unit wire running into another wire or out of it. The associator is drawn with brackets: at the top the pair grouped in its input, at the bottom the pair grouped in its output. Without explicit coherence, both sides of these laws draw the same. Tensor interchange draws the same either way: that string diagrams do not tell the two apart is what the law says.

`lawSvgsWith @'[Monoidal] defaultOptions{explicitCoherence = True}`

**leftUnitor left inverse**

![leftUnitor left inverse](images/law-diagrams/monoidal-1.svg)

**leftUnitor right inverse**

![leftUnitor right inverse](images/law-diagrams/monoidal-2.svg)

**rightUnitor left inverse**

![rightUnitor left inverse](images/law-diagrams/monoidal-3.svg)

**rightUnitor right inverse**

![rightUnitor right inverse](images/law-diagrams/monoidal-4.svg)

**associator left inverse**

![associator left inverse](images/law-diagrams/monoidal-5.svg)

**associator right inverse**

![associator right inverse](images/law-diagrams/monoidal-6.svg)

**tensor identity**

![tensor identity](images/law-diagrams/monoidal-7.svg)

**tensor interchange**

![tensor interchange](images/law-diagrams/monoidal-8.svg)

**leftUnitor naturality**

![leftUnitor naturality](images/law-diagrams/monoidal-9.svg)

**leftUnitorInv naturality**

![leftUnitorInv naturality](images/law-diagrams/monoidal-10.svg)

**rightUnitor naturality**

![rightUnitor naturality](images/law-diagrams/monoidal-11.svg)

**rightUnitorInv naturality**

![rightUnitorInv naturality](images/law-diagrams/monoidal-12.svg)

**associator naturality**

![associator naturality](images/law-diagrams/monoidal-13.svg)

**associatorInv naturality**

![associatorInv naturality](images/law-diagrams/monoidal-14.svg)

**triangle identity**

![triangle identity](images/law-diagrams/monoidal-15.svg)

**pentagon identity**

![pentagon identity](images/law-diagrams/monoidal-16.svg)

## Symmetric monoidal

The swap undoes itself, is natural, and satisfies the hexagon. Drawn with explicit swaps, so each swap is a crossing of its own; without them, a swap only moves wires and most of these draw the same.

`lawSvgsWith @SymMonoidalStructures defaultOptions{explicitSwaps = True}`

**swap self-inverse**

![swap self-inverse](images/law-diagrams/symmetric-1.svg)

**swap naturality**

![swap naturality](images/law-diagrams/symmetric-2.svg)

**hexagon identity**

![hexagon identity](images/law-diagrams/symmetric-3.svg)

## Traced

The trace of f over u feeds its u output back to its u input, drawn as a loop round the side. It is natural in the other wires, slides along the loop, is trivial over the unit and nests over a tensor, lets a wire run past, and turns a swap into a plain wire. Drawn with explicit coherence, so the trace over the unit is a dotted loop and the regroupings the nested traces need show as brackets.

`lawSvgsWith @TracedStructures defaultOptions{explicitCoherence = True}`

**naturality**

![naturality](images/law-diagrams/traced-1.svg)

**sliding**

![sliding](images/law-diagrams/traced-2.svg)

**vanishing (unit)**

![vanishing (unit)](images/law-diagrams/traced-3.svg)

**vanishing (tensor)**

![vanishing (tensor)](images/law-diagrams/traced-4.svg)

**superposing**

![superposing](images/law-diagrams/traced-5.svg)

**yanking**

![yanking](images/law-diagrams/traced-6.svg)

## *-autonomous

Duals and linear distribution. The dual of a wire is a wire of its own, labelled with ⁻¹ and drawn hollow. A wire is bent with a cup or a cap, drawn as one bend: the half that runs backwards is the dual wire, and the style switches at the apex. Double negation is only a relabelling here, so its inverse laws are straight wires; the definition law compares it with the one derived from linDist and the duality unit. Drawn with free spider legs.

`lawSvgsWith @StarAutonomousStructures defaultOptions{fixedSpiders = False}`

**dual identity**

![dual identity](images/law-diagrams/starautonomous-1.svg)

**dual composition**

![dual composition](images/law-diagrams/starautonomous-2.svg)

**linDist naturality**

![linDist naturality](images/law-diagrams/starautonomous-3.svg)

**dual left inverse**

![dual left inverse](images/law-diagrams/starautonomous-4.svg)

**dual right inverse**

![dual right inverse](images/law-diagrams/starautonomous-5.svg)

**linDist left inverse**

![linDist left inverse](images/law-diagrams/starautonomous-6.svg)

**linDist right inverse**

![linDist right inverse](images/law-diagrams/starautonomous-7.svg)

**doubleNegInv definition**

![doubleNegInv definition](images/law-diagrams/starautonomous-8.svg)

**doubleNeg left inverse**

![doubleNeg left inverse](images/law-diagrams/starautonomous-9.svg)

**doubleNeg right inverse**

![doubleNeg right inverse](images/law-diagrams/starautonomous-10.svg)

## Closed

Currying and apply. The exponential is the *-autonomous one, the dual of a ⊗ b⁻¹, so curry bends a wire round, and the part running backwards is a dual wire. Drawn with free spider legs, so the legs of a point trade places to avoid crossings.

`lawSvgsWith @ClosedStructures defaultOptions{fixedSpiders = False}`

**curry left inverse**

![curry left inverse](images/law-diagrams/closed-1.svg)

**curry right inverse**

![curry right inverse](images/law-diagrams/closed-2.svg)

**curry naturality**

![curry naturality](images/law-diagrams/closed-3.svg)

**^^^ from curry**

![^^^ from curry](images/law-diagrams/closed-4.svg)

## Compact closed

The zigzag identities, with the duality unit and counit drawn as one bend each, so a zigzag is a wire bent up and down again, dual on its middle stretch. The definition laws compare them with the ones derived from the *-autonomous structure.

`lawSvgsWith @CompactClosedStructures defaultOptions{fixedSpiders = False}`

**distribDual left inverse**

![distribDual left inverse](images/law-diagrams/compactclosed-1.svg)

**distribDual right inverse**

![distribDual right inverse](images/law-diagrams/compactclosed-2.svg)

**dualUnit left inverse**

![dualUnit left inverse](images/law-diagrams/compactclosed-3.svg)

**dualUnit right inverse**

![dualUnit right inverse](images/law-diagrams/compactclosed-4.svg)

**dualityUnit definition**

![dualityUnit definition](images/law-diagrams/compactclosed-5.svg)

**dualityCounit definition**

![dualityCounit definition](images/law-diagrams/compactclosed-6.svg)

**zigzag (a)**

![zigzag (a)](images/law-diagrams/compactclosed-7.svg)

**zigzag (Dual a)**

![zigzag (Dual a)](images/law-diagrams/compactclosed-8.svg)

## Monoids

Every object is a monoid: the unit point is a unit for the merge point, which is associative, and commutative when the monoids are commutative ones. The unit laws are drawn with explicit coherence, so they show the unitor they equal.

`lawSvgsWith @'[Monoidal, Supplies Monoid] defaultOptions{explicitCoherence = True}`  
`lawSvgs @'[Monoidal, SymMonoidal, Supplies CommutativeMonoid]`

**left unit**

![left unit](images/law-diagrams/monoids-1.svg)

**right unit**

![right unit](images/law-diagrams/monoids-2.svg)

**associativity**

![associativity](images/law-diagrams/monoids-3.svg)

**commutativity**

![commutativity](images/law-diagrams/monoids-4.svg)

## Comonoids

Every object is a comonoid: the discard point is a counit for the copy point, which is coassociative, and cocommutative when the comonoids are cocommutative ones. The counit laws are drawn with explicit coherence.

`lawSvgsWith @'[Monoidal, Supplies Comonoid] defaultOptions{explicitCoherence = True}`  
`lawSvgs @'[Monoidal, SymMonoidal, Supplies CocommutativeComonoid]`

**left counit**

![left counit](images/law-diagrams/comonoids-1.svg)

**right counit**

![right counit](images/law-diagrams/comonoids-2.svg)

**coassociativity**

![coassociativity](images/law-diagrams/comonoids-3.svg)

**cocommutativity**

![cocommutativity](images/law-diagrams/comonoids-4.svg)

## Frobenius

The monoids and comonoids together are special Frobenius algebras: a copy then a merge is the identity, and the Frobenius law holds. These are the spiders that make every other bend on this page work.

`lawSvgs @FrobeniusStructures`

**speciality**

![speciality](images/law-diagrams/frobenius-1.svg)

**Frobenius (left)**

![Frobenius (left)](images/law-diagrams/frobenius-2.svg)

**Frobenius (right)**

![Frobenius (right)](images/law-diagrams/frobenius-3.svg)
