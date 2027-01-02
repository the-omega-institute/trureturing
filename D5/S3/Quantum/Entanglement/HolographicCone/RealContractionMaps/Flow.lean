/- GID: D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow
   mirror-E: none(waiver:finite-mathematical-argument)
   anchors: []
   utility: none
   digest: Capacity-bounded conserved currents from row multipliers. -/

module

public import D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps.Rows


/-! Capacity-bounded conserved currents from row multipliers. -/

set_option autoImplicit false

open Finset
attribute [local instance 10] Classical.propDecidable
noncomputable section
namespace D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {P L R : ℕ} {V : Type} [Fintype V]

public abbrev Mult (P L R : ℕ) (K : Type) := Edge P L × Cube R → K
variable (s : Spec K P L R) (m : Mult P L R K)

@[expose] public def capacity (m : Mult P L R K) (e : Edge P L) := ∑ u, m (e, u)
@[expose] public def current (j : Fin R) (e : Edge P L) :=
  ∑ u : Cube R, m (e, u) * (signK (u j) * s.β j)
@[expose] public def flux (F : V × V → K) (p : V → K) := ∑ e, F e * grad p e
@[expose] public def total (f : Vars L R K) := ∑ j, flux (current s m j) (fun v => pot s f v j)
@[expose] public def budget := ∑ e, capacity m e * lengthE s e

omit [IsStrictOrderedRing K] in
public theorem dual_identity (f : Vars L R K) :
    (∑ r, m r * row s r f) = total s m f - budget s m := by
  unfold total flux budget
  rw [sum_comm, ← sum_sub_distrib, Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => ?_
  simp only [row, mul_sub, mul_sum, sum_sub_distrib, capacity, sum_mul, current]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun j _ => sum_congr rfl fun u _ => (mul_assoc _ _ _).symm

public theorem capacity_bound (hm : ∀ r, 0 ≤ m r) (j : Fin R) (e : Edge P L) :
    |current s m j e| ≤ s.β j * capacity m e := by
  unfold capacity current
  rw [mul_sum]
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine sum_le_sum fun u _ => ?_
  simp only [abs_mul, abs_of_nonneg (hm _), abs_of_nonneg (s.hb _), signK]
  split <;> simp [mul_comm]

omit [IsStrictOrderedRing K] in
public theorem constant_total (hp : ∀ f, 0 < ∑ r, m r * row s r f) (f : Vars L R K) :
    total s m f = total s m 0 := by
  let A := fun g => ∑ r, m r * row s r g
  have e (t : K) : A (fun x => 0 + t * f x) = A 0 + t * (A f - A 0) := by
    unfold A
    rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    erw [row_affine s r 0 f t]
    ring
  have h : A f - A 0 = 0 := by
    by_contra hn
    have q : 0 < A (fun x => 0 + (-A 0 / (A f - A 0)) * f x) := hp _
    rw [e, div_mul_cancel₀ _ hn, add_neg_cancel] at q
    exact lt_irrefl _ q
  unfold A at h
  rw [dual_identity, dual_identity, sub_sub_sub_cancel_right] at h
  exact sub_eq_zero.mp h

/-- Weak Kirchhoff law tested against every potential vanishing on the boundary. -/
@[expose] public def Conserved (F : Edge P L → K) :=
  ∀ p : Node P L → K, (∀ a, p (.inr a) = 0) → flux F p = 0

omit [IsStrictOrderedRing K] in
public theorem kirchhoff (hp : ∀ f, 0 < ∑ r, m r * row s r f) (j : Fin R) :
    Conserved (current s m j) := by
  intro p hb
  let f : Vars L R K := fun z => if z.2 = j then p (.inl z.1) else 0
  have h := sub_eq_zero.mpr (constant_total s m hp f)
  unfold total at h
  rw [← sum_sub_distrib, sum_eq_single j] at h
  · rw [← h]
    unfold flux
    rw [← sum_sub_distrib]
    have e (v) : pot s f v j = pot s 0 v j + p v := by
      cases v <;> simp [pot, f, hb]
    refine sum_congr rfl fun x _ => ?_
    simp only [grad, e]
    ring
  · intro k _ hk
    have e (v) : pot s f v k = pot s 0 v k := by
      cases v <;> simp [pot, f, hk]
    simp only [e, sub_self]
  · simp

end D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps
