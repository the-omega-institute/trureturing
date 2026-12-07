# When a family of angular readings first meets its reference

## Abstract

The least upper bound of signed slopes determines the greatest lower bound of the actual half-turn collision angles.

**Theorem 1.1 (The collision threshold and when an index attains it).**

$$\operatorname{inf}\left(C\right)=\frac{\pi}{2}-\operatorname{arctan}\left(S\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AngularReadouts/AngularCollisionThreshold.collision_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let I be any index type. For each i choose a positive real loss Aᵢ and any signed real coefficient Bᵢ. At angle E read Dᵢ(E)=(1−Aᵢ) cos E+Bᵢ sin E and compare it with cos E at the same angle. Suppose the ratios rᵢ=Bᵢ/Aᵢ have a finite real least upper bound S. The existence of S ensures that the slope set is nonempty. The collision set C consists of the angles in [0,π] where at least one actual reading equals cos E.

Write θ(r)=π/2−arctan r. On [0,π], Dᵢ(E)<cos E exactly when E<θ(rᵢ), and Dᵢ(E)=cos E exactly when E=θ(rᵢ). Thus every index has a unique collision strictly between 0 and π. The greatest lower bound of C is α=θ(S), and index i collides there exactly when rᵢ=S. If no index attains S, every reading is still strictly below its reference at α, and for each ε>0 some actual collision belongs to (α,α+ε). For S>0 the threshold may also be written arctan(1/S).

For a single index multiply Dᵢ(E)−cos E by cos(arctan rᵢ)>0. The result is Aᵢ sin(E−θ(rᵢ)). Since θ(rᵢ) lies strictly inside the half turn, the sine has the sign of E−θ(rᵢ) throughout [0,π]. The collision set is therefore the image of the slope set under θ. Continuity and strict decrease send its least upper bound to a greatest lower bound, and injectivity identifies the indices that attain it.

## References

- Truth anchor: `D5/S3/Geometry/AngularReadouts/AngularCollisionThreshold.collision_threshold`
