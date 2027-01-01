/- GID: D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Box
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Box
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Boolean output laws are equivalent to box contraction maps. -/


import D5.S3.Quantum.Entanglement.HolographicCone.RealMulticontractionMaps.Model
import D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps.Coarea



/-! Binary output laws are equivalent to point-valued box contraction maps. -/

set_option autoImplicit false

open Finset
attribute [local instance 10] Classical.propDecidable
noncomputable section
namespace D5.S3.Quantum.Entanglement.HolographicCone.RealMulticontractionMaps
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {A I J V E : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype E]
variable {X : I → Type} {Y : J → Type}
variable [∀ i, Fintype (X i)] [∀ j, Fintype (Y j)]
variable [∀ i, Nonempty (X i)] [∀ j, Nonempty (Y j)]
open RealContractionMaps (bit)
private theorem discrete (x y : Bool) : |(bit x : K) - bit y| = δ x y := by
  cases x <;> cases y <;> simp [bit, δ]

variable (s : Spec K A X (fun _ : J => Bool))

public def IsBoxRealContractionMap (f : Cube X → J → K) :=
  (∀ a j, f (s.x a) j = bit (s.y a j)) ∧
  (∀ u j, f u j ∈ Set.Icc (0 : K) 1) ∧
  ∀ u v, ∑ j, s.β j * |f u j - f v j| ≤ dist s u v

omit [∀ i, Nonempty (X i)] [Fintype J] [Fintype A] in
public theorem threshold_law (j : J) (p : Cube X → K)
    (box : ∀ v, p v ∈ Set.Icc (0 : K) 1)
    (bd : ∀ a, p (s.x a) = bit (s.y a j)) :
    ∃ m : Part s j → K, (∀ q, 0 ≤ m q) ∧ (∑ q, m q = 1) ∧
      ∀ u v, ∑ q : Part s j, m q * δ (q.val u) (q.val v) = |p u - p v| := by
  have aux (t : Finset K) (a : K) (ha : a ∈ Set.Icc (0 : K) 1)
      (cover : ∀ v, p v < a → p v ∈ t) :
      ∃ m : Part s j → K, (∀ q, 0 ≤ m q) ∧ (∑ q, m q = a) ∧
        ∀ u v, ∑ q : Part s j, m q * δ (q.val u) (q.val v) = |min (p u) a - min (p v) a| := by
    induction t using Finset.strongInductionOn generalizing a with
    | _ t ih =>
      rcases ha.1.eq_or_lt with h|h
      · subst a
        exact ⟨fun _ => 0, by simp [min_eq_right (box _).1]⟩
      obtain ⟨b, hb0, hba, hb, gap, below⟩ := RealContractionMaps.threshold_gap p t a h cover
      have prev : ∃ m : Part s j → K, (∀ q, 0 ≤ m q) ∧ (∑ q, m q = b) ∧
          ∀ u v, ∑ q : Part s j, m q * δ (q.val u) (q.val v) =
            |min (p u) b - min (p v) b| := by
        rcases hb0.eq_or_lt with e|e
        · subst b
          exact ⟨fun _ => 0, by simp [min_eq_right (box _).1]⟩
        exact ih (t.erase b) (erase_ssubset (hb e)) b ⟨hb0, hba.le.trans ha.2⟩ below
      obtain ⟨m, mn, ms, me⟩ := prev
      let c : Part s j := ⟨fun v => decide (a ≤ p v), fun i => by
        simp only [bd]; cases s.y i j <;> simp [bit, ha.2, not_le.mpr h]⟩
      refine ⟨fun q => m q + atom c q * (a-b), fun q => add_nonneg (mn _)
        (mul_nonneg (atom_nonneg _ _) (sub_nonneg.mpr hba.le)), ?_, fun u v => ?_⟩
      · rw [sum_add_distrib, ms, atom_sum c (fun _ => a-b)]; ring
      · simp only [add_mul, sum_add_distrib, me, mul_assoc, atom_sum,
          RealContractionMaps.layer _ _ a b hba.le (gap u) (gap v),
          discrete]
        rfl
  simpa only [min_eq_left (box _).2] using
    aux (univ.image p) 1 ⟨zero_le_one, le_rfl⟩ (fun v _ => mem_image_of_mem _ (mem_univ _))

omit [∀ i, Nonempty (X i)] [Fintype A] in
public theorem bipartite_distributional_iff_rcm :
    (∃ m, IsDistributionalMulticontractionMap s m) ↔ ∃ f, IsBoxRealContractionMap s f := by
  constructor
  · rintro ⟨m, h, n, d⟩
    refine ⟨fun u j => ∑ q : Part s j, m j q * bit (q.val u), fun a j => ?_,
      fun u j => ?_, fun u v => le_trans (sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left ?_ (s.hb j)) (d u v)⟩
    · have e (q : Part s j) : q.val (s.x a) = s.y a j := q.property a
      simp only [e, ← sum_mul, n, one_mul]
    · constructor
      · exact sum_nonneg fun q _ => mul_nonneg (h j q) (by unfold bit; split <;> simp)
      · exact (sum_le_sum fun q _ => mul_le_of_le_one_right (h j q)
          (show bit (q.val u) ≤ (1 : K) by unfold bit; split <;> simp)).trans_eq (n j)
    · rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (h j q), discrete]
  · rintro ⟨f, bd, box, d⟩
    choose m mn ms me using fun j => threshold_law s j (fun v => f v j)
      (fun v => box v j) (fun a => bd a j)
    refine ⟨m, mn, ms, fun u v => ?_⟩
    simp only [sep, me]
    exact d u v

end D5.S3.Quantum.Entanglement.HolographicCone.RealMulticontractionMaps
