/- GID: D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/HahnResidue
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Matroids/PhylogeneticGreedoid/HahnResidue
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Hahn series embedding and residue over the original field. -/

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.HahnSeries.Valuation
import Mathlib.RingTheory.Valuation.ValuationSubring

section

set_option autoImplicit false

open Finset
open scoped HahnSeries

namespace D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Hahn

variable {F Γ : Type*} [Field F] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

private noncomputable def monomial : Multiplicative Γ →* F⟦Γ⟧ where
  toFun a := HahnSeries.single a.toAdd 1
  map_one' := rfl
  map_mul' a b := by change _ = HahnSeries.single a.toAdd 1 * HahnSeries.single b.toAdd 1
                     rw [HahnSeries.single_mul_single, mul_one]
                     rfl

noncomputable def toHahn : AddMonoidAlgebra F Γ →+* F⟦Γ⟧ :=
  AddMonoidAlgebra.liftNCRingHom HahnSeries.C monomial (fun _ _ => Commute.all _ _)

theorem coeff_toHahn (p : AddMonoidAlgebra F Γ) (a : Γ) :
    (toHahn p).coeff a = p.coeff a := by
  classical
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp [map_add, hp, hq, AddMonoidAlgebra.coeff_add]
  | single b c =>
    rw [toHahn, AddMonoidAlgebra.liftNCRingHom_single]
    simp [HahnSeries.C_apply, monomial, HahnSeries.coeff_single, Finsupp.single_apply, eq_comm]

theorem orderTop_toHahn (p : AddMonoidAlgebra F Γ) (e : Γ)
    (hlo : ∀ a < e, p.coeff a = 0) (hne : p.coeff e ≠ 0) :
    (toHahn p).orderTop = (e : WithTop Γ) := by
  apply le_antisymm
  · exact HahnSeries.orderTop_le_of_coeff_ne_zero (by simpa only [coeff_toHahn] using hne)
  · exact HahnSeries.le_orderTop_iff_forall.mpr fun a ha => by
      rw [coeff_toHahn]
      exact hlo a (WithTop.coe_lt_coe.mp ha)

noncomputable def v : Valuation F⟦Γ⟧ (Multiplicative (WithTop Γ)ᵒᵈ) :=
  AddValuation.toValuation (HahnSeries.addVal Γ F)

theorem v_le_iff (x y : F⟦Γ⟧) : v x ≤ v y ↔ y.orderTop ≤ x.orderTop := Iff.rfl

private theorem order_nonneg (x : (v (F := F) (Γ := Γ)).valuationSubring) :
    (0 : WithTop Γ) ≤ (x : F⟦Γ⟧).orderTop := by
  exact x.property

noncomputable def residue : (v (F := F) (Γ := Γ)).valuationSubring →+* F where
  toFun x := (x : F⟦Γ⟧).coeff 0
  map_zero' := HahnSeries.coeff_zero
  map_one' := by simp
  map_add' _ _ := rfl
  map_mul' x y := by
    classical
    change ((x : F⟦Γ⟧) * (y : F⟦Γ⟧)).coeff 0 = (x : F⟦Γ⟧).coeff 0 * (y : F⟦Γ⟧).coeff 0
    rw [HahnSeries.coeff_mul]
    apply Finset.sum_eq_single (0, 0)
    · rintro ⟨a, b⟩ hab hne
      obtain ⟨ha, hb, he⟩ := Finset.mem_antidiagonal.mp hab
      have h₁ : 0 ≤ a := WithTop.coe_le_coe.mp
        ((order_nonneg x).trans (HahnSeries.orderTop_le_of_coeff_ne_zero ha))
      have h₂ : 0 ≤ b := WithTop.coe_le_coe.mp
        ((order_nonneg y).trans (HahnSeries.orderTop_le_of_coeff_ne_zero hb))
      change a + b = 0 at he
      obtain ⟨rfl, rfl⟩ := (add_eq_zero_iff_of_nonneg h₁ h₂).mp he
      exact (hne rfl).elim
    · intro h
      by_contra hab
      exact h (Finset.mem_antidiagonal.mpr
        ⟨(mul_ne_zero_iff.mp hab).1, (mul_ne_zero_iff.mp hab).2, add_zero _⟩)

theorem residue_eq_zero_iff (x : (v (F := F) (Γ := Γ)).valuationSubring) :
    residue x = 0 ↔ v (x : F⟦Γ⟧) < 1 := by
  change (x : F⟦Γ⟧).coeff 0 = 0 ↔ (0 : WithTop Γ) < (x : F⟦Γ⟧).orderTop
  refine ⟨fun h => lt_of_le_of_ne (order_nonneg x) ?_, HahnSeries.coeff_eq_zero_of_lt_orderTop⟩
  exact fun he => HahnSeries.coeff_orderTop_ne (g := (0 : Γ)) he.symm h

end D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Hahn

end
