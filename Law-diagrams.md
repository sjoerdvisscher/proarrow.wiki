The laws proarrow states as code, drawn as string diagrams. Each law is an equation between two ways of building an arrow, and each picture draws both sides exactly as the law builds them, without simplifying either one. So where a law says two different constructions agree, you see two different pictures next to each other.

The object variables of a law are single wires, labelled *a* to *e*, and the arbitrary arrows a law asks for are boxes with the names the law gives them. In the profunctor sections at the end, the elements a law is about are shaded boxes named *p*, *p′* and *p″* and the wires go up to *f*. Copying and merging are drawn as points, a dual wire is drawn hollow and labelled with ⁻¹, the unit is a dotted wire labelled **I**, and a trace is a loop round the side.

The pictures are made by `Proarrow.Tools.Diagrams.Svg`, which lays each diagram out from how it is built: a tensor puts its sides next to each other, a composite stacks them with a band of wires in between, and a trace draws its loops. Some sections are drawn with options that show more of the structure; the code under each heading says which.

[Category](#category) · [Monoidal](#monoidal) · [Symmetric monoidal](#symmetric-monoidal) · [Traced](#traced) · [Dialogue](#dialogue) · [*-autonomous](#-autonomous) · [Closed](#closed) · [Isomix](#isomix) · [Compact closed](#compact-closed) · [Monoids](#monoids) · [Comonoids](#comonoids) · [Copy and discard](#copy-and-discard) · [Frobenius](#frobenius) · [Monoidal profunctor](#monoidal-profunctor) · [Strong](#strong) · [Costrong](#costrong)

## Category

Identities are units for composition, which is associative. Drawn with explicit identities, so each id is a dashed frame; associativity draws the same on both sides, as a string diagram does not record how a composite was bracketed.

`lawSvgsWith @'[CategoryOf] defaultOptions{explicitIdentities = True}`

<table>
<tr><td align="center" valign="top"><b>left identity</b><br><img src="images/law-diagrams/category-1.svg" alt="left identity" width="128"></td><td align="center" valign="top"><b>right identity</b><br><img src="images/law-diagrams/category-2.svg" alt="right identity" width="128"></td><td align="center" valign="top"><b>associativity</b><br><img src="images/law-diagrams/category-3.svg" alt="associativity" width="128"></td></tr>
</table>

## Monoidal

Unitors and associator are invertible and natural, the tensor is a bifunctor, and the triangle and pentagon commute. Drawn with explicit coherence. The unit is a wire of its own, drawn dotted and labelled 𝐈, so a unitor is a unit wire running into another wire or out of it. The associator is drawn with brackets: at the top the pair grouped in its input, at the bottom the pair grouped in its output. Without explicit coherence, both sides of these laws draw the same. Tensor interchange draws the same either way: that string diagrams do not tell the two apart is what the law says.

`lawSvgsWith @'[Monoidal] defaultOptions{explicitCoherence = True}`

<table>
<tr><td align="center" valign="top"><b>leftUnitor left inverse</b><br><img src="images/law-diagrams/monoidal-1.svg" alt="leftUnitor left inverse" width="192"></td><td align="center" valign="top"><b>leftUnitor right inverse</b><br><img src="images/law-diagrams/monoidal-2.svg" alt="leftUnitor right inverse" width="160"></td><td align="center" valign="top"><b>rightUnitor left inverse</b><br><img src="images/law-diagrams/monoidal-3.svg" alt="rightUnitor left inverse" width="192"></td></tr>
<tr><td align="center" valign="top"><b>rightUnitor right inverse</b><br><img src="images/law-diagrams/monoidal-4.svg" alt="rightUnitor right inverse" width="160"></td><td align="center" valign="top"><b>associator left inverse</b><br><img src="images/law-diagrams/monoidal-5.svg" alt="associator left inverse" width="256"></td><td align="center" valign="top"><b>associator right inverse</b><br><img src="images/law-diagrams/monoidal-6.svg" alt="associator right inverse" width="256"></td></tr>
<tr><td align="center" valign="top"><b>tensor identity</b><br><img src="images/law-diagrams/monoidal-7.svg" alt="tensor identity" width="192"></td><td align="center" valign="top"><b>tensor interchange</b><br><img src="images/law-diagrams/monoidal-8.svg" alt="tensor interchange" width="192"></td><td align="center" valign="top"><b>leftUnitor naturality</b><br><img src="images/law-diagrams/monoidal-9.svg" alt="leftUnitor naturality" width="192"></td></tr>
<tr><td align="center" valign="top"><b>leftUnitorInv naturality</b><br><img src="images/law-diagrams/monoidal-10.svg" alt="leftUnitorInv naturality" width="192"></td><td align="center" valign="top"><b>rightUnitor naturality</b><br><img src="images/law-diagrams/monoidal-11.svg" alt="rightUnitor naturality" width="192"></td><td align="center" valign="top"><b>rightUnitorInv naturality</b><br><img src="images/law-diagrams/monoidal-12.svg" alt="rightUnitorInv naturality" width="192"></td></tr>
<tr><td align="center" valign="top"><b>associator naturality</b><br><img src="images/law-diagrams/monoidal-13.svg" alt="associator naturality" width="256"></td><td align="center" valign="top"><b>associatorInv naturality</b><br><img src="images/law-diagrams/monoidal-14.svg" alt="associatorInv naturality" width="256"></td><td align="center" valign="top"><b>triangle identity</b><br><img src="images/law-diagrams/monoidal-15.svg" alt="triangle identity" width="256"></td></tr>
<tr><td align="center" valign="top"><b>pentagon identity</b><br><img src="images/law-diagrams/monoidal-16.svg" alt="pentagon identity" width="300"></td></tr>
</table>

## Symmetric monoidal

The swap undoes itself, is natural, and satisfies the hexagon. Drawn with explicit swaps, so each swap is a crossing of its own; without them, a swap only moves wires and most of these draw the same.

`lawSvgsWith @SymMonoidalStructures defaultOptions{explicitSwaps = True}`

<table>
<tr><td align="center" valign="top"><b>swap self-inverse</b><br><img src="images/law-diagrams/symmetric-1.svg" alt="swap self-inverse" width="192"></td><td align="center" valign="top"><b>swap naturality</b><br><img src="images/law-diagrams/symmetric-2.svg" alt="swap naturality" width="192"></td><td align="center" valign="top"><b>hexagon identity</b><br><img src="images/law-diagrams/symmetric-3.svg" alt="hexagon identity" width="256"></td></tr>
</table>

## Traced

The trace of f over u feeds its u output back to its u input, drawn as a loop round the side. It is natural in the other wires, slides along the loop, is trivial over the unit and nests over a tensor, lets a wire run past, and turns a swap into a plain wire. Drawn with explicit coherence, so the trace over the unit is a dotted loop and the regroupings the nested traces need show as brackets.

`lawSvgsWith @TracedStructures defaultOptions{explicitCoherence = True}`

<table>
<tr><td align="center" valign="top"><b>naturality</b><br><img src="images/law-diagrams/traced-1.svg" alt="naturality" width="220"></td><td align="center" valign="top"><b>sliding</b><br><img src="images/law-diagrams/traced-2.svg" alt="sliding" width="220"></td><td align="center" valign="top"><b>vanishing (unit)</b><br><img src="images/law-diagrams/traced-3.svg" alt="vanishing (unit)" width="206"></td></tr>
<tr><td align="center" valign="top"><b>vanishing (tensor)</b><br><img src="images/law-diagrams/traced-4.svg" alt="vanishing (tensor)" width="300"></td><td align="center" valign="top"><b>superposing</b><br><img src="images/law-diagrams/traced-5.svg" alt="superposing" width="284"></td><td align="center" valign="top"><b>yanking</b><br><img src="images/law-diagrams/traced-6.svg" alt="yanking" width="174"></td></tr>
</table>

## Dialogue

Duals and linear distribution. The dual of a wire is a wire of its own, labelled with ⁻¹ and drawn hollow. A wire is bent with a cup or a cap, drawn as one bend: the half that runs backwards is the dual wire, and the style switches at the apex. Double negation is only a relabelling here, so its inverse laws are straight wires; the definition law compares it with the one derived from linDist and the duality unit.

`lawSvgs @DialogueStructures`

<table>
<tr><td align="center" valign="top"><b>dual identity</b><br><img src="images/law-diagrams/dialogue-1.svg" alt="dual identity" width="192"></td><td align="center" valign="top"><b>dual composition</b><br><img src="images/law-diagrams/dialogue-2.svg" alt="dual composition" width="300"></td><td align="center" valign="top"><b>linDist naturality</b><br><img src="images/law-diagrams/dialogue-3.svg" alt="linDist naturality" width="300"></td></tr>
<tr><td align="center" valign="top"><b>linDist left inverse</b><br><img src="images/law-diagrams/dialogue-4.svg" alt="linDist left inverse" width="288"></td><td align="center" valign="top"><b>linDist right inverse</b><br><img src="images/law-diagrams/dialogue-5.svg" alt="linDist right inverse" width="256"></td><td align="center" valign="top"><b>doubleNegInv definition</b><br><img src="images/law-diagrams/dialogue-6.svg" alt="doubleNegInv definition" width="300"></td></tr>
</table>

## *-autonomous

The dual is an involution: dualInv undoes dual on hom-sets, and doubleNeg undoes doubleNegInv. Double negation is only a relabelling here, so the inverse laws are straight wires.

`lawSvgs @StarAutonomousStructures`

<table>
<tr><td align="center" valign="top"><b>dual left inverse</b><br><img src="images/law-diagrams/starautonomous-1.svg" alt="dual left inverse" width="256"></td><td align="center" valign="top"><b>dual right inverse</b><br><img src="images/law-diagrams/starautonomous-2.svg" alt="dual right inverse" width="256"></td><td align="center" valign="top"><b>doubleNeg left inverse</b><br><img src="images/law-diagrams/starautonomous-3.svg" alt="doubleNeg left inverse" width="128"></td></tr>
<tr><td align="center" valign="top"><b>doubleNeg right inverse</b><br><img src="images/law-diagrams/starautonomous-4.svg" alt="doubleNeg right inverse" width="128"></td></tr>
</table>

## Closed

Currying and apply. The exponential is the *-autonomous one, the dual of a ⊗ b⁻¹, so curry bends a wire round, and the part running backwards is a dual wire.

`lawSvgs @ClosedStructures`

<table>
<tr><td align="center" valign="top"><b>curry left inverse</b><br><img src="images/law-diagrams/closed-1.svg" alt="curry left inverse" width="288"></td><td align="center" valign="top"><b>curry right inverse</b><br><img src="images/law-diagrams/closed-2.svg" alt="curry right inverse" width="256"></td><td align="center" valign="top"><b>curry naturality</b><br><img src="images/law-diagrams/closed-3.svg" alt="curry naturality" width="300"></td></tr>
<tr><td align="center" valign="top"><b>internal hom on arrows</b><br><img src="images/law-diagrams/closed-4.svg" alt="internal hom on arrows" width="300"></td></tr>
</table>

## Isomix

The unit of par is isomorphic to the unit: dualUnit and its inverse are drawn as a relabelling of the unit wire, so both inverse laws are empty diagrams. The duality counit joins a dual and its wire into the unit, drawn as one bend; its definition law compares it with the one derived from the dialogue structure, which goes into the unit of par first.

`lawSvgs @IsoMixStructures`

<table>
<tr><td align="center" valign="top"><b>dualUnit left inverse</b><br><img src="images/law-diagrams/isomix-1.svg" alt="dualUnit left inverse" width="64"></td><td align="center" valign="top"><b>dualUnit right inverse</b><br><img src="images/law-diagrams/isomix-2.svg" alt="dualUnit right inverse" width="64"></td><td align="center" valign="top"><b>dualityCounit definition</b><br><img src="images/law-diagrams/isomix-3.svg" alt="dualityCounit definition" width="256"></td></tr>
</table>

## Compact closed

The dual distributes over the tensor, and the zigzag identities hold, with the duality unit and counit drawn as one bend each, so a zigzag is a wire bent up and down again, dual on its middle stretch. The definition law compares the unit with the one derived from the *-autonomous structure; the counit comes from the isomix structure.

`lawSvgs @CompactClosedStructures`

<table>
<tr><td align="center" valign="top"><b>distribDual left inverse</b><br><img src="images/law-diagrams/compactclosed-1.svg" alt="distribDual left inverse" width="256"></td><td align="center" valign="top"><b>distribDual right inverse</b><br><img src="images/law-diagrams/compactclosed-2.svg" alt="distribDual right inverse" width="256"></td><td align="center" valign="top"><b>dualityUnit definition</b><br><img src="images/law-diagrams/compactclosed-3.svg" alt="dualityUnit definition" width="288"></td></tr>
<tr><td align="center" valign="top"><b>zigzag (a)</b><br><img src="images/law-diagrams/compactclosed-4.svg" alt="zigzag (a)" width="192"></td><td align="center" valign="top"><b>zigzag (Dual a)</b><br><img src="images/law-diagrams/compactclosed-5.svg" alt="zigzag (Dual a)" width="192"></td></tr>
</table>

## Monoids

Every object is a monoid: the unit point is a unit for the merge point, which is associative, and commutative when the monoids are commutative ones. The unit laws are drawn with explicit coherence, so they show the unitor they equal.

`lawSvgsWith @'[Monoidal, Supplies Monoid] defaultOptions{explicitCoherence = True}`  
`lawSvgs @'[Monoidal, SymMonoidal, Supplies CommutativeMonoid]`

<table>
<tr><td align="center" valign="top"><b>left unit</b><br><img src="images/law-diagrams/monoids-1.svg" alt="left unit" width="192"></td><td align="center" valign="top"><b>right unit</b><br><img src="images/law-diagrams/monoids-2.svg" alt="right unit" width="192"></td><td align="center" valign="top"><b>associativity</b><br><img src="images/law-diagrams/monoids-3.svg" alt="associativity" width="256"></td></tr>
<tr><td align="center" valign="top"><b>commutativity</b><br><img src="images/law-diagrams/monoids-4.svg" alt="commutativity" width="192"></td></tr>
</table>

## Comonoids

Every object is a comonoid: the discard point is a counit for the copy point, which is coassociative, and cocommutative when the comonoids are cocommutative ones. The counit laws are drawn with explicit coherence.

`lawSvgsWith @'[Monoidal, Supplies Comonoid] defaultOptions{explicitCoherence = True}`  
`lawSvgs @'[Monoidal, SymMonoidal, Supplies CocommutativeComonoid]`

<table>
<tr><td align="center" valign="top"><b>left counit</b><br><img src="images/law-diagrams/comonoids-1.svg" alt="left counit" width="192"></td><td align="center" valign="top"><b>right counit</b><br><img src="images/law-diagrams/comonoids-2.svg" alt="right counit" width="192"></td><td align="center" valign="top"><b>coassociativity</b><br><img src="images/law-diagrams/comonoids-3.svg" alt="coassociativity" width="256"></td></tr>
<tr><td align="center" valign="top"><b>cocommutativity</b><br><img src="images/law-diagrams/comonoids-4.svg" alt="cocommutativity" width="192"></td></tr>
</table>

## Copy and discard

A copy-discard category copies and discards with its supplied comonoids, and these respect the tensor: copying or discarding a pair is copying or discarding both parts, and on the unit they do nothing. Drawn with explicit coherence, so the unit wire and the regrouping show.

`lawSvgsWith @CopyDiscardStructures defaultOptions{explicitCoherence = True}`

<table>
<tr><td align="center" valign="top"><b>copy is comult</b><br><img src="images/law-diagrams/copydiscard-1.svg" alt="copy is comult" width="192"></td><td align="center" valign="top"><b>discard is counit</b><br><img src="images/law-diagrams/copydiscard-2.svg" alt="discard is counit" width="128"></td><td align="center" valign="top"><b>copy of a tensor</b><br><img src="images/law-diagrams/copydiscard-3.svg" alt="copy of a tensor" width="300"></td></tr>
<tr><td align="center" valign="top"><b>discard of a tensor</b><br><img src="images/law-diagrams/copydiscard-4.svg" alt="discard of a tensor" width="192"></td><td align="center" valign="top"><b>copy of the unit</b><br><img src="images/law-diagrams/copydiscard-5.svg" alt="copy of the unit" width="192"></td><td align="center" valign="top"><b>discard of the unit</b><br><img src="images/law-diagrams/copydiscard-6.svg" alt="discard of the unit" width="128"></td></tr>
</table>

## Frobenius

The monoids and comonoids together are special Frobenius algebras: a copy then a merge is the identity, and the Frobenius law holds. These are the spiders that make every other bend here work.

`lawSvgs @FrobeniusStructures`

<table>
<tr><td align="center" valign="top"><b>speciality</b><br><img src="images/law-diagrams/frobenius-1.svg" alt="speciality" width="160"></td><td align="center" valign="top"><b>Frobenius (left)</b><br><img src="images/law-diagrams/frobenius-2.svg" alt="Frobenius (left)" width="224"></td><td align="center" valign="top"><b>Frobenius (right)</b><br><img src="images/law-diagrams/frobenius-3.svg" alt="Frobenius (right)" width="224"></td></tr>
</table>

## Monoidal profunctor

A monoidal profunctor puts elements side by side with **, with one as its unit. The unit laws and associativity hold up to the unitors and the associator, and ** is natural. The profunctor is drawn as the identity profunctor on diagrams, so an element is a shaded box. Drawn with explicit coherence.

`proLawSvgsWith @MonoidalProfunctor defaultOptions{explicitCoherence = True}`

<table>
<tr><td align="center" valign="top"><b>left unit</b><br><img src="images/law-diagrams/monoidalprofunctor-1.svg" alt="left unit" width="160"></td><td align="center" valign="top"><b>right unit</b><br><img src="images/law-diagrams/monoidalprofunctor-2.svg" alt="right unit" width="160"></td><td align="center" valign="top"><b>associativity</b><br><img src="images/law-diagrams/monoidalprofunctor-3.svg" alt="associativity" width="291"></td></tr>
<tr><td align="center" valign="top"><b>** naturality</b><br><img src="images/law-diagrams/monoidalprofunctor-4.svg" alt="** naturality" width="202"></td></tr>
</table>

## Strong

Strength for the tensor: act puts a wire next to an element. Acting with the unit or with a tensor is the unitor or the associator, act is natural in the element, and an arrow on the extra wire can go above the element or below it. Drawn with explicit coherence.

`proLawSvgsWith @(Strong Tensor) defaultOptions{explicitCoherence = True}`

<table>
<tr><td align="center" valign="top"><b>act unit</b><br><img src="images/law-diagrams/strong-1.svg" alt="act unit" width="160"></td><td align="center" valign="top"><b>act tensor</b><br><img src="images/law-diagrams/strong-2.svg" alt="act tensor" width="256"></td><td align="center" valign="top"><b>act naturality</b><br><img src="images/law-diagrams/strong-3.svg" alt="act naturality" width="192"></td></tr>
<tr><td align="center" valign="top"><b>act dinaturality</b><br><img src="images/law-diagrams/strong-4.svg" alt="act dinaturality" width="192"></td></tr>
</table>

## Costrong

Costrength for the tensor: coact feeds wires of an element back as a loop, as a trace does. An element with tensored ends is made from p with arbitrary arrows g and h around it. Coacting is natural, an arrow slides along the loop, and coacting with the unit or with a tensor is trivial or nests. Drawn with explicit coherence.

`proLawSvgsWith @(Costrong Tensor) defaultOptions{explicitCoherence = True}`

<table>
<tr><td align="center" valign="top"><b>coact unit</b><br><img src="images/law-diagrams/costrong-1.svg" alt="coact unit" width="174"></td><td align="center" valign="top"><b>coact tensor</b><br><img src="images/law-diagrams/costrong-2.svg" alt="coact tensor" width="300"></td><td align="center" valign="top"><b>coact naturality</b><br><img src="images/law-diagrams/costrong-3.svg" alt="coact naturality" width="230"></td></tr>
<tr><td align="center" valign="top"><b>coact sliding</b><br><img src="images/law-diagrams/costrong-4.svg" alt="coact sliding" width="220"></td></tr>
</table>
