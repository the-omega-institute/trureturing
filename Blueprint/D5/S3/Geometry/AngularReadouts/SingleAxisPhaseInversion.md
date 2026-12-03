# Inverting five readings from one scalar detector

## Abstract

A fixed scalar detector has an unknown offset and an unknown planar axis. Which five readings can come from a rotation, and when do they determine it?

**Theorem 1.1 (Realizability and uniqueness with an unknown affine detector).**

$$\begin{aligned}&c=\frac{r_{+}+r_{-}}{2},\quad a=\frac{r_{+}-r_{-}}{2},\quad b=r_{J}-c,\\&u=y-c,\quad v=z-c,\quad G=a^2+b^2,\quad H=u^2+v^2,\\&q=(C,S),\quad C^2+S^2=1,\\&\exists q \operatorname{Fits}(q) \Leftrightarrow H=G,\\&\exists! q \operatorname{Fits}(q) \Leftrightarrow G\neq0 \land H=G,\\&\forall q \operatorname{Fits}(q) \Leftrightarrow G=H=0,\\&G\neq0 \Rightarrow (\operatorname{Fits}(q) \Leftrightarrow q=(\frac{au+bv}{G},\frac{bu-av}{G}))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AngularReadouts/SingleAxisPhaseInversion.five_exposure_inverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The five readings are arbitrary real numbers (r₊,r₋,rⱼ,y,z). Expose a detector d(x₁,x₂)=c+a x₁+b x₂ to three reference directions w,−w,Jw, and then expose the same detector to the transported w,Jw. A candidate oriented rotation q=(C,S), where C²+S²=1, fits if some detector produces all five readings. The reference readings uniquely force c=(r₊+r₋)/2, a=(r₊−r₋)/2 and b=rⱼ−c. Let u=y−c and v=z−c in the displayed classification.

The two centered terminal readings must satisfy u=aC+bS and v=bC−aS. Squaring and adding gives H=G. When G≠0 the coefficient matrix squares to G times the identity, so the displayed inverse is necessary and sufficient for any candidate q. Its squared length is H/G. Consequently consistent data give a unique oriented rotation, including the half turn (−1,0).

When G=0 both detector coefficients vanish. Consistency then requires u=v=0, and every orientation fits. Conversely if every orientation fits, compare the identity and the half turn. Their opposite centered predictions force both coefficients to vanish. Inconsistent radii admit no rotation.

The linked book experiment supplies the five-exposure design, a separate four-exposure lower-bound argument, an error estimate, and rational examples. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7335365391

## References

- Truth anchor: `D5/S3/Geometry/AngularReadouts/SingleAxisPhaseInversion.five_exposure_inverse`
