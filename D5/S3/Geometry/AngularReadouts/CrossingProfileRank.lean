/- GID: D5/S3/Geometry/AngularReadouts/CrossingProfileRank
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/CrossingProfileRank
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On the full alphabet of nonempty residue profiles, every bilinear overlap table needs at least as many separated products as the inclusion-exclusion expansion. -/
import D5.S3.Geometry.AngularReadouts.CrossingProfilePolynomial
import Mathlib.LinearAlgebra.Matrix.Rank

namespace D5.S3.Geometry.AngularReadouts.CrossingProfileRank
open CrossingProfilePolynomial CrossingSlotProfiles
set_option autoImplicit false

abbrev Index (α : Type) [DecidableEq α] [Fintype α] := ↥(channels α)

private theorem inhabited_set {α : Type} [DecidableEq α] [Fintype α] (s : Index α) : s.val.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp s.property).1

def overlap (α : Type) [DecidableEq α] [Fintype α] : Matrix (Index α) (Index α) ℚ :=
  fun u v => if (u.val ∩ v.val).Nonempty then 1 else 0

private theorem kernel {α : Type} [DecidableEq α] [Fintype α] (f : Index α → ℚ)
    (zero : (overlap α).mulVecLin f=0) : f=0 := by
  let hits (s : Finset α) := ∑ j : Index α, if (s ∩ j.val).Nonempty then f j else 0
  have hz (s : Finset α) : hits s=0 := by
    by_cases h : s=∅
    · simp [hits,h]
    · let i : Index α := ⟨s,by simp [channels,h]⟩
      simpa [hits,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,overlap,i,ite_mul] using congrFun zero i
  have total : ∑ j, f j=0 := by
    simpa [hits,inhabited_set] using hz Finset.univ
  have subset_sum (s : Finset α) : (∑ j : Index α, if j.val ⊆ s then f j else 0)=0 := by
    have test (j : Index α) : (sᶜ ∩ j.val).Nonempty ↔ ¬j.val ⊆ s := by
      simp only [Finset.Nonempty,Finset.mem_inter,Finset.mem_compl,Finset.subset_iff]
      push Not
      exact exists_congr (fun _ => and_comm)
    calc
      _ = (∑ j, f j) - hits sᶜ := by
        simp only [hits,← Finset.sum_sub_distrib,test]
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j.val ⊆ s <;> simp [h]
      _ = 0 := by rw [total,hz,sub_zero]
  have unique (s : Finset α) : ∀ i : Index α, i.val=s → f i=0 := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      rintro i rfl
      have eq := Finset.sum_eq_single (s:=Finset.univ) (f:=fun j : Index α => if j.val ⊆ i.val then f j else 0) i
        (fun j _ ne => by
          by_cases sub : j.val ⊆ i.val
          · exact (ite_eq_left sub).trans (ih _ (Finset.ssubset_iff_subset_ne.mpr
              ⟨sub,fun e => ne (Subtype.ext e)⟩) j rfl)
          · exact ite_eq_right sub) (by simp)
      simpa using eq.symm.trans (subset_sum i.val)
  funext i
  exact unique i.val i rfl

theorem rank (α : Type) [DecidableEq α] [Fintype α] : (overlap α).rank=(channels α).card := by
  have inj := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (kernel (α:=α)))
  rw [Matrix.rank,LinearMap.finrank_range_of_inj inj]
  simp [Index]

/-- This bound concerns a factorization valid on every nonempty profile; concrete windows can realize fewer. -/
theorem lower_bound {k r : ℕ} (l : Index (Vector k) → Fin r → ℚ) (h : Fin r → Index (Vector k) → ℚ)
    (fac : ∀ x y, overlap (Vector k) x y = ∑ i, l x i * h i y) : 2^(9^k)-1 ≤ r := by
  let a : Matrix (Index (Vector k)) (Fin r) ℚ := l
  let b : Matrix (Fin r) (Index (Vector k)) ℚ := h
  have eq : overlap (Vector k)=a*b := Matrix.ext (fun x y => fac x y)
  have le := (Matrix.rank_mul_le_left a b).trans a.rank_le_card_width
  rw [← eq,rank,channel_count,Fintype.card_fin] at le
  exact le

end D5.S3.Geometry.AngularReadouts.CrossingProfileRank
