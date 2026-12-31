# What do low digits add to divisibility depth?

## Abstract

The low digits settle every divisibility test except on the zero residue. That fiber contains a shorter copy of the original tower.

Choose any positive integer base b and a depth k. Each state has a canonical representative from zero through the modulus minus one. Escape counts ordered pairs of distinct states with identical observations. All subtractions on natural numbers stop at zero.

**Definition 1.1 (One test at each power).**

$$\forall (b: \mathbb{N}), \forall (k: \mathbb{N}), \forall [NeZero\left(b\right)], \forall (j: Fin\left(k\right)), \forall (x: ZMod\left(b^{k}\right)), \forall (y: ZMod\left(b^{k}\right)), (agrees\left(primitives\left(theoremAt\left(valuationTower\left(b, k\right), j\right)\right), x, y\right)) \iff ((b^{(val\left(j\right)+1)} \mid val\left(x\right)) \iff (b^{(val\left(j\right)+1)} \mid val\left(y\right)))$$

*Formalization.* `D5/S3/Arith/ResidueRings/BasePowerValuationEscape.valuationTower` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Index j ranges over the k positions starting at zero. Its Boolean value records divisibility by the power with exponent j plus one. The true answers form an initial segment. Only zero passes all tests, including when the arena has a single state.

**Definition 1.2 (Two ways to read the same digits).**

$$\forall (b: \mathbb{N}), \forall (k: \mathbb{N}), \forall [NeZero\left(b\right)], \forall (r: \mathbb{N}), (\forall (x: ZMod\left(b^{k}\right)), \forall (y: ZMod\left(b^{k}\right)), (agrees\left(primitives\left(theoremAt\left(carryMixed\left(b, k, r\right), false\right)\right), x, y\right)) \iff (residue\left(b^{r}, val\left(x\right)\right)=residue\left(b^{r}, val\left(y\right)\right))) \land (\forall (x: ZMod\left(b^{k}\right)), \forall (y: ZMod\left(b^{k}\right)), (agrees\left(primitives\left(theoremAt\left(carryMixed\left(b, k, r\right), true\right)\right), x, y\right)) \iff (\forall (j: Fin\left(k\right)), (b^{(val\left(j\right)+1)} \mid val\left(x\right)) \iff (b^{(val\left(j\right)+1)} \mid val\left(y\right))))$$

*Formalization.* `D5/S3/Arith/ResidueRings/BasePowerValuationEscape.carryMixed` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The false index returns the representative reduced modulo the rth power. The true index returns the vector of all k answers. The two kernels are defined even when the requested truncation exceeds the depth.

**Theorem 1.3 (The first test that separates a pair).**

$$\forall (b: \mathbb{N}), \forall (k: \mathbb{N}), \forall [NeZero\left(b\right)], (escapeNumerator\left(valuationTower\left(b, k\right), fullIndexSet\left(valuationTower\left(b, k\right)\right)\right)=\frac{(b^{k}-1)\cdot ((b-1)\cdot b^{k}-2)}{(b+1)}) \land (((b+1)\cdot escapeNumerator\left(valuationTower\left(b, k\right), fullIndexSet\left(valuationTower\left(b, k\right)\right)\right)=(b^{k}-1)\cdot ((b-1)\cdot b^{k}-2)) \land (((b+1) \mid (b^{k}-1)\cdot ((b-1)\cdot b^{k}-2)) \land (((escapeNumerator\left(valuationTower\left(b, k\right), fullIndexSet\left(valuationTower\left(b, k\right)\right)\right)=0) \iff ((b=1) \lor ((k=0) \lor ((k=1) \land (b=2))))) \land ((\forall (j: \mathbb{N}), (j<k) \Rightarrow (card\left(\{x: ZMod\left(b^{k}\right) \mid (b^{j} \mid val\left(x\right)) \land (\neg (b^{(j+1)} \mid val\left(x\right)))\}\right)=(b-1)\cdot b^{k-1-j})) \land (card\left(\{x: ZMod\left(b^{k}\right) \mid x=0\}\right)=1)))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ResidueRings/BasePowerValuationEscape.valuation_tower_escape` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At depth j below k, subtract the number of multiples of the next power from the number of multiples of the current one. The difference counts states of exact depth j. Pair each of these with any multiple of the next power in either order. Those pairs first separate at test j. Summing the geometric progression removes every separated pair exactly once. The numerator is divisible by b plus one. No primality assumption enters.

**Theorem 1.4 (The zero residue and the upper quotient).**

$$\forall (b: \mathbb{N}), \forall (k: \mathbb{N}), \forall [NeZero\left(b\right)], \forall (r: \mathbb{N}), (r \le k) \Rightarrow ((escapeNumerator\left(carryMixed\left(b, k, r\right), fullIndexSet\left(carryMixed\left(b, k, r\right)\right)\right)=(b^{r}-1)\cdot b^{(k-r)}\cdot (b^{(k-r)}-1)+\frac{(b^{(k-r)}-1)\cdot ((b-1)\cdot b^{(k-r)}-2)}{(b+1)}) \land ((escapeNumerator\left(carryMixed\left(b, k, r\right), without\left(carryMixed\left(b, k, r\right), true\right)\right)=b^{k}\cdot (b^{(k-r)}-1)) \land ((escapeNumerator\left(carryMixed\left(b, k, r\right), fullIndexSet\left(carryMixed\left(b, k, r\right)\right)\right)=(b^{r}-1)\cdot b^{(k-r)}\cdot (b^{(k-r)}-1)+escapeNumerator\left(valuationTower\left(b, (k-r)\right), fullIndexSet\left(valuationTower\left(b, (k-r)\right)\right)\right)) \land (((b+1)\cdot uniqueCaptureCount\left(carryMixed\left(b, k, r\right), true\right)=2\cdot (b^{2\cdot (k-r)}-1)) \land ((uniqueCaptureCount\left(carryMixed\left(b, k, r\right), false\right)=b^{2\cdot (k-r)}\cdot escapeNumerator\left(valuationTower\left(b, r\right), fullIndexSet\left(valuationTower\left(b, r\right)\right)\right)) \land (((escapeNumerator\left(carryMixed\left(b, k, r\right), fullIndexSet\left(carryMixed\left(b, k, r\right)\right)\right)=0) \iff ((b=1) \lor ((r=k) \lor ((k=(r+1)) \land ((r=0) \land (b=2)))))) \land (((CatalogIrredundant\left(carryMixed\left(b, k, r\right)\right)) \iff ((1<b) \land ((0<r) \land ((r<k) \land ((1<r) \lor (2<b)))))) \land (\forall (B: PrimitiveBundle\left(ZMod\left(b^{k}\right)\right)), (card\left(\{z \in escapePairs\left(carryMixed\left(b, k, r\right), fullIndexSet\left(carryMixed\left(b, k, r\right)\right)\right) \mid agrees\left(B, fst\left(z\right), snd\left(z\right)\right)\}\right)=0) \iff ((\forall (x: ZMod\left(b^{k}\right)), \forall (y: ZMod\left(b^{k}\right)), (residue\left(b^{r}, val\left(x\right)\right)=residue\left(b^{r}, val\left(y\right)\right)) \Rightarrow ((\neg (b^{r} \mid val\left(x\right))) \Rightarrow ((agrees\left(B, x, y\right)) \Rightarrow (x=y)))) \land (\forall (x: ZMod\left(b^{k}\right)), \forall (y: ZMod\left(b^{k}\right)), (b^{r} \mid val\left(x\right)) \Rightarrow ((b^{r} \mid val\left(y\right)) \Rightarrow ((\forall (i: \mathbb{N}), (r<i) \Rightarrow ((i \le k) \Rightarrow ((b^{i} \mid val\left(x\right)) \iff (b^{i} \mid val\left(y\right))))) \Rightarrow ((agrees\left(B, x, y\right)) \Rightarrow (x=y))))))))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ResidueRings/BasePowerValuationEscape.carry_valuation_tradeoff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All low residues admit equally many upper quotients. Off zero, the residue already determines depth. At zero, dividing out the retained power leaves a tower of depth k minus r. This gives the two expressions for joint escape. Deleting the low digits restores the collisions of the short depth r tower with two independent upper quotients. One binary digit is already determined by the first divisibility test. At r equal to zero the low observation is constant in every base. A further bundle with finite index in any universe must separate each nonzero residue fiber and each equal-depth part of the zero fiber. Reading the upper quotient suffices by the quotient and remainder identity.

## References

- Truth anchor: `D5/S3/Arith/ResidueRings/BasePowerValuationEscape.carryMixed`
- Truth anchor: `D5/S3/Arith/ResidueRings/BasePowerValuationEscape.carry_valuation_tradeoff`
- Truth anchor: `D5/S3/Arith/ResidueRings/BasePowerValuationEscape.valuationTower`
- Truth anchor: `D5/S3/Arith/ResidueRings/BasePowerValuationEscape.valuation_tower_escape`
- Dependency: [D5/S3/Arith/ResidueRings/DivisibilityEscape](DivisibilityEscape.md)
