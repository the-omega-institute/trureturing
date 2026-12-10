/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisNineTriangleClause
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisNineTriangleClause
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Nine ordinary three-axis triangles per positive exact-one clause implement its weighted Boolean predicate by summing four private helper colours. Repeated literal positions are distinguished. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisIncidenceSum
import D5.S3.Geometry.AngularReadouts.ExactOnePermanentProjection

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisNineTriangleClause
open Equiv Finset KleinOctantSATSharedAxisFaces ExactOneRookBlocks
set_option autoImplicit false
variable {v m : ℕ} {R : Type} [CommRing R]
abbrev Test := Option Axis
abbrev Inc := {p : Test × Axis // p.1 ≠ some p.2}
abbrev Site (v m : ℕ) := Fin v ⊕ (Fin m × Test)
abbrev Wire (m : ℕ) := Fin m × Inc

def ends (f : Formula v m) (w : Wire m) : Site v m × Site v m :=
  (.inl (f w.1 w.2.val.2), .inr (w.1,w.2.val.1))



def helper : Test → Axis → ℤ
  | none => ![0,-1,1]
  | some _ => ![-1,0,1]

def allowed (x : Axis → Axis) (h : Test) (t : Axis) := ∀ i, h ≠ some i → x i ≠ t

private instance (x : Axis → Axis) (h : Test) (t : Axis) : Decidable (allowed x h t) := by
  unfold allowed
  infer_instance

def mass (x : Axis → Axis) (h : Test) (t : Axis) : ℤ :=
  if allowed x h t then helper h t else 0

private instance (b : Axis → Bool) : Decidable (∃! i, b i=true) := by
  unfold ExistsUnique
  infer_instance

theorem table : ∀ b : Axis → Bool, (∏ h : Test, ∑ t : Axis, mass (KleinOctantSATAxisIncidenceSum.bit ∘ b) h t) =
    if ∃! i, b i=true then (1:ℤ) else 0 := by
  unfold ExistsUnique
  decide +kernel

def weight (w : Fin v → R) : Site v m → Axis → R :=
  Sum.elim (fun i a => KleinOctantSATAxisIncidenceSum.vertex (w i) a) (fun h t => (helper h.2 t : ℤ))

open scoped Classical in
noncomputable def triangleSum {I J : Type} [Fintype I] [Fintype J] (d : J → I × I) (w : I → Axis → R) : R :=
  ∑ a : {a // ∀ e, Legal (triangle d e) a}, ∏ s : I, w s (a.val (.inl s))

open scoped Classical in
private theorem colors {I J : Type} [Fintype I] [Fintype J] (d : J → I × I) (w : I → Axis → R) :
    triangleSum d w = ∑ a : I → Axis, if Proper d a then ∏ s, w s (a s) else 0 := by
  unfold triangleSum
  apply (KleinOctantSATSharedAxisFaces.weighted d w).trans
  rw [←sum_filter,sum_subtype (p:=Proper d) (F:=inferInstance) _ (fun _ => by simp)]

noncomputable def value (f : Formula v m) (w : Fin v → R) := triangleSum (ends f) (weight w)

private theorem incidence (f : Formula v m) (a : Fin v → Axis) (z : (Fin m × Test) → Axis) :
    Proper (ends f) (Sum.elim a z) ↔ ∀ h, allowed (a ∘ f h.1) h.2 (z h) := by
  constructor
  · intro ok h i ne
    exact ok (h.1,⟨(h.2,i),ne⟩)
  · intro ok s
    exact ok (s.1,s.2.val.1) s.2.val.2 s.2.property

private theorem contract (f : Formula v m) (w : Fin v → R) : value f w =
    ∑ a : Fin v → Axis, (∏ i, KleinOctantSATAxisIncidenceSum.vertex (w i) (a i)) *
      ∏ c : Fin m, ((∏ h : Test, ∑ t : Axis, mass (a ∘ f c) h t : ℤ) : R) := by
  classical
  let : DecidableEq (Site v m) := Classical.decEq _
  let allMass (a : Site v m → Axis) := if Proper (ends f) a then ∏ s, weight w s (a s) else 0
  have split := colors (ends f) (weight w)
  change value f w = ∑ a, allMass a at split
  rw [split,←(Equiv.sumArrowEquivProdArrow (Fin v) (Fin m × Test) Axis).symm.sum_comp allMass,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  let contrib (h : Fin m × Test) (t : Axis) : R := (mass (a ∘ f h.1) h.2 t : ℤ)
  have flat : (∏ c : Fin m, ((∏ h : Test, ∑ t : Axis, mass (a ∘ f c) h t : ℤ) : R)) =
      ∏ h : Fin m × Test, ∑ t : Axis, contrib h t := by
    rw [Fintype.prod_prod_type]
    simp only [Int.cast_prod,Int.cast_sum,contrib]
  rw [flat,Fintype.prod_sum,mul_sum]
  apply sum_congr rfl
  intro z _
  change (if Proper (ends f) (Sum.elim a z) then ∏ s, weight w s (Sum.elim a z s) else 0)=_
  rw [incidence,Fintype.prod_sum_type]
  simp only [weight,Sum.elim_inl,Sum.elim_inr,contrib,mass,apply_ite Int.cast,Int.cast_zero,Fintype.prod_ite_zero,mul_ite_zero]
  by_cases h : ∀ y : Fin m × Test, allowed (a ∘ f y.1) y.2 (z y) <;> simp [h]

open scoped Classical in
theorem exact_one (f : Formula v m) (w : Fin v → R) : value f w = ExactOneDisjointWeights.coordinateSum f w := by
  classical
  let factor (a : Fin v → Axis) := ∏ c : Fin m, ((∏ h : Test, ∑ t : Axis, mass (a ∘ f c) h t : ℤ) : R)
  rw [contract,ExactOneDisjointWeights.weighted]
  change (∑ a : Fin v → Axis, (∏ i,KleinOctantSATAxisIncidenceSum.vertex (w i) (a i))*factor a)=_
  rw [KleinOctantSATAxisIncidenceSum.binary_sum]
  have row (b : Fin v → Bool) : factor (KleinOctantSATAxisIncidenceSum.bit ∘ b) =
      if Satisfies f b then (1:R) else 0 := by
    have cell (c : Fin m) : (∏ h : Test, ∑ t : Axis,
        mass ((KleinOctantSATAxisIncidenceSum.bit ∘ b) ∘ f c) h t) =
        if ∃! i, b (f c i)=true then (1:ℤ) else 0 := table (b ∘ f c)
    dsimp only [factor]
    by_cases ok : Satisfies f b
    · rw [ite_eq_left ok]
      apply prod_eq_one
      intro c _
      rw [cell,ite_eq_left (ok c),Int.cast_one]
    · simp only [ite_eq_right ok]
      obtain ⟨c,hc⟩ : ∃ c, ¬∃! i, b (f c i)=true := by simpa [Satisfies] using ok
      apply prod_eq_zero (mem_univ c)
      simp [cell,hc]
  simp_rw [row,mul_ite,mul_one,mul_zero]
  rw [←sum_filter,sum_subtype (p:=Satisfies f) (F:=inferInstance) _ (fun _ => by simp)]

  apply sum_congr _ (fun _ _ => rfl)
  ext
  simp

open ExactOnePermutationFormula ExactOnePermanentProjection

theorem permanent {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    value (formula n) (entry A ∘ (varIndex n).symm) = A.permanent := by
  rw [exact_one,ExactOnePermanentProjection.permanent]

theorem threeColors (f : Formula v m) : ∃ a, ∀ j, Legal (triangle (ends f) j) a := by
  apply (feasible (ends f)).mpr
  exact ⟨Sum.elim (fun _ => 0) (fun _ => 1),fun _ => (by decide : (0:Axis) ≠ 1)⟩

theorem triangle_count (n : ℕ) : Fintype.card (Wire (clauses n)) = 36*n^2+54*n+9 := by
  have incidences : Fintype.card Inc = 9 := by decide +kernel
  rw [Fintype.card_prod,Fintype.card_fin,incidences,(resources n).2.1]
  ring


end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisNineTriangleClause
