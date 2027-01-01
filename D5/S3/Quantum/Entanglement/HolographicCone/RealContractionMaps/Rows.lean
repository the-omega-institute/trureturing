/- GID: D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rows
   mirror-E: none(waiver:finite-mathematical-argument)
   anchors: []
   utility: none
   digest: Signed affine rows and boundary consistency. -/

module

public import D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps.Basic


/-! Signed affine rows and boundary consistency. -/

set_option autoImplicit false

open Finset
attribute [local instance 10] Classical.propDecidable
noncomputable section
namespace D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {P L R : ℕ} {V : Type} [Fintype V]

public abbrev Node (P L : ℕ) := Cube L ⊕ Fin P
public abbrev Edge (P L : ℕ) := Node P L × Node P L
public abbrev Vars (L R : ℕ) (K : Type) := Cube L × Fin R → K
variable (s : Spec K P L R)
@[expose] public def label : Node P L → Cube L := Sum.elim id (occ s.I)
@[expose] public def pot (f : Vars L R K) : Node P L → Fin R → K :=
  Sum.elim (fun x j => f (x, j)) (fun a => bits (occ s.J a))
@[expose] public def lengthE (e : Edge P L) :=
  dist s.α (bits (label s e.1)) (bits (label s e.2))
@[expose] public def signK (b : Bool) : K := if b then 1 else -1
@[expose] public def grad (p : V → K) (e : V × V) := p e.1 - p e.2
@[expose] public def row (r : Edge P L × Cube R) (f : Vars L R K) :=
  (∑ j, signK (r.2 j) * s.β j * grad (fun v => pot s f v j) r.1) - lengthE s r.1

omit [IsStrictOrderedRing K] in
public theorem row_affine (r : Edge P L × Cube R) (f g : Vars L R K) (t : K) :
    row s r (fun x => f x + t * g x) = row s r f + t * (row s r g - row s r 0) := by
  have h (v : Node P L) (j : Fin R) :
      pot s (fun x => f x + t * g x) v j =
        pot s f v j + t * (pot s g v j - pot s 0 v j) := by
    cases v <;> simp [pot]
  unfold row
  rw [sub_sub_sub_cancel_right, sub_add_eq_add_sub, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  simp only [grad, h]
  ring

@[expose] public def ZeroConsistent := ∀ a b, occ s.I a = occ s.I b →
  ∀ j, s.β j = 0 → occ s.J a j = occ s.J b j

public theorem rows_contract (f : Vars L R K) (hf : ∀ r, row s r f ≤ 0) (e : Edge P L) :
    dist s.β (pot s f e.1) (pot s f e.2) ≤ lengthE s e := by
  let u := fun j => decide (pot s f e.2 j ≤ pot s f e.1 j)
  apply le_trans _ (sub_nonpos.mp (hf (e, u)))
  refine sum_le_sum fun j _ => ?_
  simp only [grad, u, signK, decide_eq_true_eq]
  split
  next h => rw [abs_of_nonneg (sub_nonneg.mpr h), one_mul]
  next h => rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]; exact le_of_eq (by ring)

public theorem rows_to_rcm (hz : ZeroConsistent s) (f : Vars L R K) (hf : ∀ r, row s r f ≤ 0) :
    ∃ F, IsBoxRealContractionMap s F := by
  let rep := fun x : Cube L =>
    if h : ∃ a, occ s.I a = x then (Sum.inr h.choose : Node P L) else Sum.inl x
  have lab (x) : label s (rep x) = x := by
    unfold rep
    split
    next h => exact h.choose_spec
    next => rfl
  let F := fun x => pot s f (rep x)
  refine ⟨_, clamp01_preserves_rcm s (f := F) ⟨?_, ?_⟩⟩
  · intro a
    have aux (b) (he : occ s.I b = occ s.I a) :
        (bits (occ s.J b) : Fin R → K) = bits (occ s.J a) := by
      funext j
      by_cases h : s.β j = 0
      · simp only [bits, hz b a he j h]
      have d := rows_contract s f hf (.inr b, .inr a)
      change dist s.β (bits (occ s.J b)) (bits (occ s.J a)) ≤
        dist s.α (bits (occ s.I b)) (bits (occ s.I a)) at d
      rw [he] at d
      simp only [dist, sub_self, abs_zero, mul_zero, sum_const_zero] at d
      have k := (single_le_sum (f := fun i => s.β i *
        |(bits (occ s.J b) i : K) - bits (occ s.J a) i|)
        (fun i _ => mul_nonneg (s.hb i) (abs_nonneg _)) (mem_univ j)).trans d
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
        (nonpos_of_mul_nonpos_right k (lt_of_le_of_ne (s.hb j) (Ne.symm h))) (abs_nonneg _)))
    unfold F rep
    split
    next h => exact aux _ h.choose_spec
    next h => exact (h ⟨a, rfl⟩).elim
  · intro u v
    have h := rows_contract s f hf (rep u, rep v)
    simp only [lengthE, lab] at h
    exact h

end D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps
