# How much of a residue does divisibility reveal?

## Abstract

Divisibility detects the zero coordinate in each Chinese remainder factor. Counting the other choices gives exact ordered collision counts.

Two distinct residues escape together if every selected observation agrees on them. Counting both orders lets us square each fiber size and then remove one diagonal pair per residue.

**Definition 1.1 (One period).**

$$\forall (n: \mathbb{N}), \forall [NeZero\left(n\right)], arena\left(n\right)=ofFintype\left(ZMod\left(n\right)\right)$$

*Formalization.* `D5/S3/Arith/ResidueRings/DivisibilityEscape.arena` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The arena contains every residue class once. Its canonical representative lies between zero and the modulus minus one.

**Definition 1.2 (One cut per factor).**

$$\forall (S: Finset\left(\mathbb{N}\right)), \forall [NeZero\left(\prod_{p \in S} p\right)], \forall p \in S, \forall (x: ZMod\left(\prod_{p \in S} p\right)), \forall (y: ZMod\left(\prod_{p \in S} p\right)), (agrees\left(primitives\left(theoremAt\left(window\left(S\right), p\right)\right), x, y\right)) \iff ((p \mid val\left(x\right)) \iff (p \mid val\left(y\right)))$$

*Formalization.* `D5/S3/Arith/ResidueRings/DivisibilityEscape.window` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The indices are exactly the members of S. Each observation tests divisibility of the representative by its index. This is equivalent to vanishing of its image modulo that factor.

**Theorem 1.3 (The nonzero support and its fibers).**

$$\forall (S: Finset\left(\mathbb{N}\right)), \forall [NeZero\left(\prod_{p \in S} p\right)], (Pairwise\left(S, Coprime\right)) \Rightarrow ((escapeNumerator\left(window\left(S\right), fullIndexSet\left(window\left(S\right)\right)\right)=\prod_{p \in S} ((p-1)^{2}+1)-\prod_{p \in S} p) \land (((escapeNumerator\left(window\left(S\right), fullIndexSet\left(window\left(S\right)\right)\right)=0) \iff (\forall p \in S, p \le 2)) \land (\forall (D: Finset\left(\mathbb{N}\right)), (D \subseteq S) \Rightarrow (card\left(\{x: ZMod\left(\prod_{p \in S} p\right) \mid \{p \in S \mid \neg (p \mid val\left(x\right))\}=D\}\right)=\prod_{p \in D} (p-1)))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ResidueRings/DivisibilityEscape.window_escape` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The factors in S are pairwise coprime. By the Chinese remainder theorem a support D fixes zero outside D and permits all nonzero residues inside D. Summing the squared sizes over all subsets expands the product. Each factor contributes at least its own size, with strict increase exactly above two. Thus a squarefree prime window closes precisely when every prime is two. The empty product gives one state and no escaping pair.

**Definition 1.4 (A residue and a divisibility test).**

$$\forall (p: \mathbb{N}), \forall (q: \mathbb{N}), \forall [NeZero\left(p\right)], \forall [NeZero\left(q\right)], (\forall (x: ZMod\left(p\cdot q\right)), \forall (y: ZMod\left(p\cdot q\right)), (agrees\left(primitives\left(theoremAt\left(mixed\left(p, q\right), false\right)\right), x, y\right)) \iff (residue\left(q, val\left(x\right)\right)=residue\left(q, val\left(y\right)\right))) \land (\forall (x: ZMod\left(p\cdot q\right)), \forall (y: ZMod\left(p\cdot q\right)), (agrees\left(primitives\left(theoremAt\left(mixed\left(p, q\right), true\right)\right), x, y\right)) \iff ((p \mid val\left(x\right)) \iff (p \mid val\left(y\right))))$$

*Formalization.* `D5/S3/Arith/ResidueRings/DivisibilityEscape.mixed` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The two indices are false and true. The first gives the full residue modulo q and the second tests divisibility by p. Their kernels make sense even before assuming coprimality.

**Theorem 1.5 (Exact gains and the last unresolved pairs).**

$$\forall (p: \mathbb{N}), \forall (q: \mathbb{N}), \forall [NeZero\left(p\right)], \forall [NeZero\left(q\right)], (Coprime\left(p, q\right)) \Rightarrow ((escapeNumerator\left(mixed\left(p, q\right), without\left(mixed\left(p, q\right), true\right)\right)=q\cdot p\cdot (p-1)) \land ((escapeNumerator\left(mixed\left(p, q\right), fullIndexSet\left(mixed\left(p, q\right)\right)\right)=q\cdot (p-1)\cdot (p-2)) \land ((escapeRate\left(mixed\left(p, q\right), fullIndexSet\left(mixed\left(p, q\right)\right)\right)=\frac{q\cdot (p-1)\cdot (p-2)}{p\cdot q\cdot (p\cdot q-1)}) \land (((escapeNumerator\left(mixed\left(p, q\right), fullIndexSet\left(mixed\left(p, q\right)\right)\right)=0) \iff (p \le 2)) \land ((uniqueCaptureCount\left(mixed\left(p, q\right), true\right)=2\cdot q\cdot (p-1)) \land ((uniqueCaptureCount\left(mixed\left(p, q\right), false\right)=q\cdot (q-1)\cdot ((p-1)^{2}+1)) \land (((CatalogIrredundant\left(mixed\left(p, q\right)\right)) \iff ((1<p) \land (1<q))) \land (\forall (B: PrimitiveBundle\left(ZMod\left(p\cdot q\right)\right)), (card\left(\{z \in escapePairs\left(mixed\left(p, q\right), fullIndexSet\left(mixed\left(p, q\right)\right)\right) \mid agrees\left(B, fst\left(z\right), snd\left(z\right)\right)\}\right)=0) \iff (\forall (r: ZMod\left(q\right)), \forall (a: ZMod\left(p\right)), \forall (b: ZMod\left(p\right)), (a \neq 0) \Rightarrow ((b \neq 0) \Rightarrow ((agrees\left(B, CRTinv\left(p, q, a, r\right), CRTinv\left(p, q, b, r\right)\right)) \Rightarrow (a=b))))))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ResidueRings/DivisibilityEscape.residue_refinement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For coprime moduli, CRTinv takes a residue modulo p and a residue modulo q to the unique joint class. For each fixed second coordinate the cut splits p choices into one zero and p minus one nonzero choices. The two orders of a cross pair explain the factor of two. Omitting the residue allows different second coordinates within either part. The rate uses rational division, with zero at the one-state boundary. Subtractions of natural numbers stop at zero. For prime p the cut closes the window exactly at two. The additional bundle may have a finite index type in any universe. In the remaining fibers it must separate precisely the distinct nonzero choices, which for prime p are the units.

## References

- Truth anchor: `D5/S3/Arith/ResidueRings/DivisibilityEscape.arena`
- Truth anchor: `D5/S3/Arith/ResidueRings/DivisibilityEscape.mixed`
- Truth anchor: `D5/S3/Arith/ResidueRings/DivisibilityEscape.residue_refinement`
- Truth anchor: `D5/S3/Arith/ResidueRings/DivisibilityEscape.window`
- Truth anchor: `D5/S3/Arith/ResidueRings/DivisibilityEscape.window_escape`
- Dependency: [D5/S3/ConceptDynamics/InformationEscape/Laws](../../ConceptDynamics/InformationEscape/Laws.md)
