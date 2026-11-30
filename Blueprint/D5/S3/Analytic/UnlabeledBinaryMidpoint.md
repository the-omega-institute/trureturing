# Midpoint tests for a single global outcome label

The real theorems below concern an affine two-outcome observation made without labels. The strict finite-rational module and per-declaration axiom measurements are included for independent replay. [Public kernel certificate](https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7264047490)

## A midpoint determines a common label for two binary observations

For a probability $p$ write $F(p)=\min(p,1-p)$. Suppose a binary detector discards the outcome label, and a physical equal mixture of two probes gives the arithmetic mean of their labeled probabilities *before* the label is discarded. Then the three observations
$$F(p),\quad F(q),\quad F((p+q)/2)$$
determine $(p,q)$ up to the single exchange $(p,q)\mapsto(1-p,1-q)$. No linear independence of the two probes is required for this statement about their two probabilities. The construction applies to §38.12 after specifying this binary observation map. [Research scope](https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7264009923)

**Exact cost of a mixed label.** Keeping $p$ and flipping $q$ moves the folded midpoint by exactly
$$
\left|F\!\left(\frac{p+q}{2}\right)-F\!\left(\frac{p+1-q}{2}\right)\right|
=\min\!\left(\left|p-\frac12\right|,\left|q-\frac12\right|\right).
$$
Indeed, $F(p)=\tfrac12-|p-\tfrac12|$. With $s=p-\tfrac12$ and $t=q-\tfrac12$ the left side becomes $\tfrac12\big||s+t|-|s-t|\big|=\min(|s|,|t|)$. Thus a mixed assignment is invisible only when one endpoint is central, in which case its two possible labels already agree. For $(p,q)=(1/5,3/10)$, the two endpoint readings also fit $(1/5,7/10)$, while the two folded midpoint readings are $1/4$ and $9/20$. If each of two candidate midpoint readings is allowed an absolute error $\varepsilon$, their closed uncertainty intervals separate precisely when the displayed gap exceeds $2\varepsilon$.

**A family with one noncentral anchor.** Measure the folded value of every probe and, for each other probe, the folded midpoint with a fixed anchor $p_i\ne1/2$. The anchor selects one of its two labels. Applying the two-probe result to each such pair forces that label choice throughout the family. The midpoint of the anchor with itself is $(p_i+p_i)/2=p_i$, so its folded value is already among the endpoint readings. The theorem `anchor_distinct_midpoints_iff` requires midpoint data only for $j\ne i$. For $n$ probes this uses $n-1$ additional midpoint readings. In centered coordinates these are signed scalar recovery from the magnitudes of $s,t,s+t$. The general relation between real phase retrieval and the complement property was studied by Balan, Casazza and Edidin. [*On signal reconstruction without phase*](https://doi.org/10.1016/j.acha.2005.07.001)

**Finite rational proof.** With a common positive denominator $D$, the smaller-outcome numerator is $\min(x,D-x)$ and the equal-mixture numerator is $x+y$ on denominator $2D$. The strict Lean proof includes the actual cross-product equivalence for Omega's finite fractions. The integer identities hold for all integers, and the probability interpretation uses $0\le x,y\le D$. The module passed Lean 4.35.0 and independent kernel replay against OmegaMath v0.2.1, commit `7c27e57f7671c6739b42c5c0b6639f9dd3108f50`. The three-reading criterion and family theorem use the three standard axioms. The sharp integer gap uses `[propext, Quot.sound]`. The concrete endpoints-only counterexample has an empty report. [Finite fractions in the pinned release](https://github.com/the-omega-institute/omegamath/blob/7c27e57f7671c6739b42c5c0b6639f9dd3108f50/src/OmegaMath/Algebra/QuadraticExt/Ring.lean)

<details><summary>Complete strict source, replay and per-declaration axiom measurements</summary>

Source SHA-256 `aed45e88b4889e22438dd8997da31cb59e44aa8a16bbec513952b95706e7e049`. With the release libraries on the strict import path, the following commands rebuild and independently replay the module.

```sh
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH=".:$STRICT_LIB"
lean -o UnlabeledMidpoint.olean UnlabeledMidpoint.lean
leanchecker UnlabeledMidpoint
cat > Audit.lean <<'LEAN'
module
prelude
import all UnlabeledMidpoint
#print axioms Omega.UnlabeledMidpoint.fold_eq_iff
#print axioms Omega.UnlabeledMidpoint.endpoints_midpoint_iff
#print axioms Omega.UnlabeledMidpoint.mixed_midpoint_gap
#print axioms Omega.UnlabeledMidpoint.anchor_family_iff
#print axioms Omega.UnlabeledMidpoint.common_den_iff
#print axioms Omega.UnlabeledMidpoint.mid_den_value
#print axioms Omega.UnlabeledMidpoint.rational_midpoint_iff
#print axioms Omega.UnlabeledMidpoint.endpoint_ambiguity
LEAN
lean Audit.lean
```

```text
'Omega.UnlabeledMidpoint.fold_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Omega.UnlabeledMidpoint.endpoints_midpoint_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Omega.UnlabeledMidpoint.mixed_midpoint_gap' depends on axioms: [propext, Quot.sound]
'Omega.UnlabeledMidpoint.anchor_family_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Omega.UnlabeledMidpoint.common_den_iff' depends on axioms: [propext]
'Omega.UnlabeledMidpoint.mid_den_value' depends on axioms: [propext, Quot.sound]
'Omega.UnlabeledMidpoint.rational_midpoint_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Omega.UnlabeledMidpoint.endpoint_ambiguity' does not depend on any axioms
```

```lean
module
prelude
public import OmegaMath.Algebra.QuadraticExt.Ring

/-! A finite rational binary readout stored by its smaller numerator. -/
@[expose] public section
namespace Omega.UnlabeledMidpoint

/-- Numerator of the smaller probability when the common positive denominator is `d`. -/
def fold (d x : Int) : Int := min x (d - x)

/-- Two endpoint probabilities are compared up to a common exchange of their two outcomes. -/
def aligned (d x y u v : Int) : Prop :=
  (x = u ∧ y = v) ∨ (x + u = d ∧ y + v = d)

/-- Each single folded reading determines its numerator up to complementation. -/
theorem fold_eq_iff (d x u : Int) : fold d x = fold d u ↔ x = u ∨ x + u = d := by
  unfold fold
  omega

/-- The equal mixture is represented on denominator `2*d`, with numerator `x+y`. -/
theorem endpoints_midpoint_iff (d x y u v : Int) :
    (fold d x = fold d u ∧ fold d y = fold d v ∧
      fold (d+d) (x+y) = fold (d+d) (u+v)) ↔ aligned d x y u v := by
  simp only [fold_eq_iff, aligned]
  omega

/-- The integers measure absolute differences before division by the common denominator. -/
def gap (s t : Int) : Int := max (s-t) (t-s)

/-- Flipping exactly one endpoint changes the folded midpoint numerator by the smaller bias. -/
theorem mixed_midpoint_gap (d x y : Int) :
    gap (fold (d+d) (x+y)) (fold (d+d) (x+(d-y))) = min (gap x (d-x)) (gap y (d-y)) := by
  unfold fold gap
  omega

/-- Agreement on a noncentral anchor and its midpoint with each observation fixes a single label. -/
theorem anchor_family_iff {I : Type} (d : Int) (x u : I → Int) (i : I)
    (hi : x i + x i ≠ d) :
    ((∀ j, fold d (x j) = fold d (u j)) ∧
      (∀ j, fold (d+d) (x i + x j) = fold (d+d) (u i + u j))) ↔
      ((∀ j, x j = u j) ∨ (∀ j, x j + u j = d)) := by
  constructor
  · intro h
    have pairs := fun j => (endpoints_midpoint_iff d (x i) (x j) (u i) (u j)).mp
      ⟨h.1 i, h.1 j, h.2 j⟩
    rcases (fold_eq_iff d (x i) (u i)).mp (h.1 i) with same | swapped
    · left
      intro j
      rcases pairs j with pair | pair
      · exact pair.2
      · have bad := pair.1
        omega
    · right
      intro j
      rcases pairs j with pair | pair
      · have bad := pair.1
        omega
      · exact pair.2
  · intro h
    have pairs : ∀ j, aligned d (x i) (x j) (u i) (u j) := fun j =>
      h.elim (fun same => Or.inl ⟨same i, same j⟩)
        (fun swapped => Or.inr ⟨swapped i, swapped j⟩)
    have obs := fun j => (endpoints_midpoint_iff d (x i) (x j) (u i) (u j)).mpr (pairs j)
    exact ⟨fun j => (obs j).2.1, fun j => (obs j).2.2⟩

/-- Values on a common strict finite-ratio denominator are equivalent exactly when numerators agree. -/
theorem common_den_iff (k : Nat) (x u : Int) :
    (FiniteRatio.mk x k).Equivalent (FiniteRatio.mk u k) ↔ x = u := by
  change x * IntRatio.denominator k = u * IntRatio.denominator k ↔ x = u
  constructor
  · intro h
    exact Int.eq_of_mul_eq_mul_right (Int.ofNat_succ_ne_zero k) h
  · intro h
    exact congrArg (fun n : Int => n * IntRatio.denominator k) h

/-- A doubled common denominator for the equal mixture, stored as its predecessor. -/
def midDen (k : Nat) := k + k + 1

theorem mid_den_value (k : Nat) :
    IntRatio.denominator (midDen k) = IntRatio.denominator k + IntRatio.denominator k := by
  change Int.ofNat (k+k+1).succ = Int.ofNat k.succ + Int.ofNat k.succ
  exact congrArg Int.ofNat (show (k+k+1).succ = k.succ+k.succ by omega)

def folded (k : Nat) (x : Int) : FiniteRatio := ⟨fold (IntRatio.denominator k) x, k⟩

/-- Three cross-product comparisons on the strict finite-ratio representation fix a global label. -/
theorem rational_midpoint_iff (k : Nat) (x y u v : Int) :
    ((folded k x).Equivalent (folded k u) ∧ (folded k y).Equivalent (folded k v) ∧
      (folded (midDen k) (x+y)).Equivalent (folded (midDen k) (u+v))) ↔
      aligned (IntRatio.denominator k) x y u v := by
  unfold folded
  simp only [common_den_iff, mid_den_value]
  exact endpoints_midpoint_iff _ x y u v

/-- Endpoints alone permit incompatible choices at denominator ten. -/
theorem endpoint_ambiguity :
    fold 10 2 = fold 10 2 ∧ fold 10 3 = fold 10 7 ∧
      fold 20 (2+3) ≠ fold 20 (2+7) := by decide

end Omega.UnlabeledMidpoint
```

</details>
