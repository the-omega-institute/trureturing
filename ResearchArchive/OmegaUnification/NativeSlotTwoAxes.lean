import NativeSlotNoCancel
import NativeSlotDirectional
namespace NativeSlotTwoAxes
open NativeSlotCycle NativeSlotHeightLaw NativeSlotProjectedCorner
open NativeSlotNoCancel NativeSlotDirectional NativeSlotIsolatedHit
noncomputable section

theorem axes (rh : RiemannHypothesis) (y h : ℝ) (p : 0 < y) (q : 0 < h) :
    (DifferentiableAt ℝ (fun t => full t h) y ∧
     DifferentiableAt ℝ (fun t => full y (h+t)) 0) ↔ ∀ i, ¬ Hit y h i := by
  classical
  have mem (i) : i ∈ hits y h ↔ Hit y h i := by simp [hits]
  have d : Jump (fun t => full y (h+t)) 0 (scan y h 0) := by
    simpa using measure rh y h 0 p q
  obtain ⟨l,a,b⟩ := d
  have c : DifferentiableAt ℝ (fun t => full y (h+t)) 0 ↔ scan y h 0 = 0 := by
    constructor
    · intro g
      have e := (a.derivWithin (uniqueDiffWithinAt_Iic _)).symm.trans
        (g.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic _))
      have f := (b.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
        (g.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _))
      linarith
    intro z
    rw [z,add_zero] at b
    have r := a.union b
    rw [Set.Iic_union_Ici,hasDerivWithinAt_univ] at r
    exact r.differentiableAt
  rw [criterion rh y h p q.le,c]
  constructor
  · rintro ⟨e,f⟩
    by_cases few : (hits y h).card ≤ 1
    · exact (noLoss rh y h p q.le (fun i j u v =>
        Finset.card_le_one.mp few i ((mem i).mpr u) j ((mem j).mpr v))).mp
        ((criterion rh y h p q.le).mpr e)
    have small : (hits y h).card < 3 := lt_of_not_ge (fun z => many y h q z e)
    obtain ⟨i,j,ne,eq⟩ := Finset.card_eq_two.mp (show (hits y h).card = 2 by omega)
    have cut (w : Fin 18 → ℝ) :
        (∑ k : Fin 18, atom (y+k.val*h)*w k) =
        atom (y+i.val*h)*w i + atom (y+j.val*h)*w j := by
      trans ∑ k ∈ hits y h, atom (y+k.val*h)*w k
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ nk
      rw [not_ne_iff.mp (mt (support y h k).mp (mt (mem k).mpr nk)),zero_mul]
      rw [eq,Finset.sum_pair ne]
    unfold projected at e
    unfold scan at f
    simp only [sub_zero,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),mul_assoc,cut,
      div_eq_zero_iff, or_false,show (18:ℝ) ≠ 0 by norm_num] at e f
    have nz := (support y h i).mpr ((mem i).mp (by rw [eq]; simp))
    have diff : (i.val:ℝ) - j.val ≠ 0 := sub_ne_zero.mpr (by
      exact_mod_cast (show i.val ≠ j.val from fun r => ne (Fin.ext r)))
    exfalso
    apply mul_ne_zero (mul_ne_zero nz (pow_ne_zero i.val (by norm_num : (-1:ℝ) ≠ 0))) diff
    unfold alt at e f
    linear_combination f - (j.val:ℝ)*e
  intro no
  have z (i : Fin 18) := not_ne_iff.mp (mt (support y h i).mp (no i))
  simp [projected,scan,z]

#print axioms axes
end
end NativeSlotTwoAxes
