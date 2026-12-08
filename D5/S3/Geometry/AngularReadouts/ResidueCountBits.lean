/- GID: D5/S3/Geometry/AngularReadouts/ResidueCountBits
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ResidueCountBits
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every fixed higher count bit of rooted normalized witnesses can encode parity of three-literal satisfiability. Subsets of witnesses certify each bit by Lucas's theorem. -/
import D5.S3.Geometry.AngularReadouts.BicliqueRootedSAT
import Mathlib.Data.Nat.Choose.Lucas

namespace D5.S3.Geometry.AngularReadouts.ResidueCountBits
open ThreeLiteralWireContraction BicliqueRootedSAT StarQuotientWeights
set_option autoImplicit false
variable {n m : ℕ}

/-- Add explicitly listed variables without adding literal occurrences. -/
def pad (F : Formula n m) (k : ℕ) : Formula (n+k) m := fun o =>
  (finSumFinEquiv (.inl (F o).1), (F o).2)

abbrev Models (F : Formula n m) := {a : Assignment n // (toCNF F).eval a = true}

private theorem eval_pad (F : Formula n m) (k : ℕ) (a : Assignment (n+k)) :
    (toCNF (pad F k)).eval a = true ↔
    (toCNF F).eval (fun i => a (finSumFinEquiv (.inl i))) = true := by
  rw [eval_iff, eval_iff]
  rfl

def assignments (F : Formula n m) (k : ℕ) : Models (pad F k) ≃ Models F × Assignment k where
  toFun a := (⟨fun i => a.val (finSumFinEquiv (.inl i)), (eval_pad ..).mp a.property⟩,
    fun j => a.val (finSumFinEquiv (.inr j)))
  invFun z := ⟨fun i => Sum.elim z.1.val z.2 (finSumFinEquiv.symm i), (eval_pad ..).mpr (by simpa using z.1.property)⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    obtain ⟨s,rfl⟩ := finSumFinEquiv.surjective i
    cases s <;> simp
  right_inv z := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      simp
    · funext i
      simp

open scoped Classical in
theorem shifted_count (F : Formula n m) (k : ℕ) :
    Fintype.card (Original (rowsFor (pad F k))) = 2^(k+1) * Fintype.card (Models F) := by
  rw [count]
  change 2 * Fintype.card (Models (pad F k)) = _
  rw [Fintype.card_congr (assignments F k)]
  simp [Fintype.card_prod, pow_succ]
  ring

open scoped Classical in
theorem higher_bit (F : Formula n m) (k : ℕ) :
    (Fintype.card (Original (rowsFor (pad F k))) / 2^(k+1)) % 2 =
      Fintype.card (Models F) % 2 := by
  rw [shifted_count, Nat.mul_div_cancel_left _ (by positivity)]

theorem binomial_digit (N t : ℕ) : N.choose (2^t) % 2 = (N / 2^t) % 2 := by
  induction t generalizing N with
  | zero => simp
  | succ t ih =>
    have step := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=2) (n:=N) (k:=2 * 2^t)
    change _ % 2 = _ % 2 at step
    simpa [pow_succ', Nat.div_div_eq_div_mul] using (step.trans (by simpa [Nat.div_div_eq_div_mul] using ih (N/2)))

theorem subset_digit {α : Type} (s : Finset α) (t : ℕ) :
    (s.powersetCard (2^t)).card % 2 = (s.card / 2^t) % 2 := by
  rw [Finset.card_powersetCard, binomial_digit]

end D5.S3.Geometry.AngularReadouts.ResidueCountBits
