/- GID: D5/S3/Combinatorics/Probability/ParityBlockObservation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/ParityBlockObservation
   mirror-E: none(waiver:finite-signed-observation-construction)
   anchors: []
   utility: none
   digest: Disjoint normalized parity laws have identical actual separate block-factor observations when each readout misses a factor. -/
import D5.S3.Combinatorics.Probability.ControlledMeetObservation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.ParityBlockObservation
open D5.S3.Combinatorics.Probability.ControlledMeetObservation

noncomputable section
set_option autoImplicit false

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Cube (I : Type*) := I → ZMod 2

private theorem bit_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  have hv : z.val < 2 := ZMod.val_lt z
  have hz : z.val = 0 ∨ z.val = 1 := by omega
  rcases hz with hz | hz
  · left
    rw [← ZMod.natCast_zmod_val z,hz]
    simp
  · right
    rw [← ZMod.natCast_zmod_val z,hz]
    simp

/-- The parity of a complete binary factor assignment. -/
def parity (x : Cube I) : ZMod 2 := ∑ i, x i

/-- Flip exactly the indicated factor, leaving all other factors unchanged. -/
def flip (i : I) (x : Cube I) : Cube I :=
  fun j => x j + if j = i then 1 else 0

omit [Fintype I] in
private theorem flip_flip (i : I) (x : Cube I) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i <;>
    simp [flip,h,add_assoc,show (1 : ZMod 2)+1=0 by decide]

private def flipEquiv (i : I) : Equiv.Perm (Cube I) where
  toFun := flip i
  invFun := flip i
  left_inv := flip_flip i
  right_inv := flip_flip i

private theorem parity_flip (i : I) (x : Cube I) :
    parity (flip i x) = parity x + 1 := by
  unfold parity flip
  rw [Finset.sum_add_distrib]
  simp

private def scale (I : Type*) [Fintype I] [DecidableEq I] : ℝ :=
  2 / (Fintype.card (Cube I) : ℝ)

private theorem scale_pos (I : Type*) [Fintype I] [DecidableEq I] : 0 < scale I := by
  unfold scale
  positivity

/-- Uniform mass on the even parity half of the binary cube. -/
def evenLaw (x : Cube I) : ℝ :=
  if parity x = 0 then scale I else 0

/-- Uniform mass on the odd parity half of the binary cube. -/
def oddLaw (x : Cube I) : ℝ :=
  if parity x = 0 then 0 else scale I

private theorem even_nonneg (x : Cube I) : 0 ≤ evenLaw x := by
  unfold evenLaw
  split <;> first | exact (scale_pos I).le | exact le_rfl

private theorem odd_nonneg (x : Cube I) : 0 ≤ oddLaw x := by
  unfold oddLaw
  split <;> first | exact (scale_pos I).le | exact le_rfl

private theorem even_flip (i : I) (x : Cube I) :
    evenLaw (flip i x) = oddLaw x := by
  unfold evenLaw oddLaw
  rw [parity_flip]
  rcases bit_cases (parity x) with h | h <;>
    simp [h,show (1 : ZMod 2)+1=0 by decide]

private theorem parity_sum_same (i : I) :
    (∑ x : Cube I, evenLaw x) = ∑ x : Cube I, oddLaw x := by
  calc
    (∑ x : Cube I, evenLaw x) =
        ∑ x : Cube I, evenLaw (flipEquiv i x) :=
      (Equiv.sum_comp (flipEquiv i) evenLaw).symm
    _ = ∑ x : Cube I, oddLaw x := by
      apply Finset.sum_congr rfl
      intro x _
      exact even_flip i x

/-- These two explicit cube laws are nonnegative, normalized, pointwise disjoint,
and distinct whenever there is at least one binary factor. -/
theorem parity_laws_disjoint (i : I) :
    (∀ x : Cube I, 0 ≤ evenLaw x) ∧
    (∀ x : Cube I, 0 ≤ oddLaw x) ∧
    (∑ x : Cube I, evenLaw x) = 1 ∧
    (∑ x : Cube I, oddLaw x) = 1 ∧
    (∀ x : Cube I, evenLaw x * oddLaw x = 0) ∧
    (@evenLaw I _ _ : Cube I → ℝ) ≠ oddLaw := by
  have hs : (∑ x : Cube I, evenLaw x) + (∑ x : Cube I, oddLaw x) = 2 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : Cube I, scale I := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : parity x = 0 <;> simp [evenLaw,oddLaw,hx]
      _ = 2 := by
        have hc : (Fintype.card (Cube I) : ℝ) ≠ 0 :=
          by positivity
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,scale]
        field_simp [hc]
  have he := parity_sum_same i
  refine ⟨even_nonneg,odd_nonneg,by linarith,by linarith,?_,?_⟩
  · intro x
    by_cases hx : parity x = 0 <;> simp [evenLaw,oddLaw,hx]
  · intro h
    have h0 := congrFun h (fun _ : I => (0 : ZMod 2))
    have hz : parity (fun _ : I => (0 : ZMod 2)) = 0 := by simp [parity]
    simp only [evenLaw,oddLaw,hz,ite_true] at h0
    exact (ne_of_gt (scale_pos I)) h0

/-- Exact cancellation on every fibre of any readout insensitive to one factor. -/
theorem insensitive_push_eq {P : Type*} [Fintype P] [DecidableEq P]
    (f : Cube I → P) (i : I) (hf : ∀ x, f (flip i x) = f x) :
    push f evenLaw = push f oddLaw := by
  funext t
  unfold push
  calc
    (∑ x : Cube I, if f x = t then evenLaw x else 0) =
        ∑ x : Cube I, if f (flipEquiv i x) = t then evenLaw (flipEquiv i x) else 0 :=
      (Equiv.sum_comp (flipEquiv i) (fun x => if f x = t then evenLaw x else 0)).symm
    _ = ∑ x : Cube I, if f x = t then oddLaw x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      change (if f (flip i x) = t then evenLaw (flip i x) else 0) = _
      rw [hf x,even_flip i x]

/-- A family of separate readouts can inspect arbitrary functions of the selected
block factors. If every readout misses a factor, the two distinct normalized
parity laws have exactly the same actual positive-horizon observations.
The omitted factor may vary by readout. -/
theorem actual_block_menu_ambiguity
    {J K : Type*} [DecidableEq K]
    (Q : J → Type*) [∀ j,Fintype (Q j)] [∀ j,SemilatticeInf (Q j)]
    [∀ j,DecidableEq (Q j)] [∀ j,DecidableLE (Q j)]
    (block : K → I) (face : J → Finset K) (φ : ∀ j,Cube I → Q j)
    (hfactor : ∀ j x y, (∀ t ∈ face j, x (block t) = y (block t)) → φ j x = φ j y)
    (hmiss : ∀ j, ∃ i : I, ∀ t ∈ face j, block t ≠ i)
    (k : ℕ) (hk : 0 < k) :
    ∀ j, observation (φ j) evenLaw k = observation (φ j) oddLaw k := by
  intro j
  obtain ⟨i,hi⟩ := hmiss j
  have hf : ∀ x, φ j (flip i x) = φ j x := by
    intro x
    apply hfactor
    intro t ht
    simp [flip,hi t ht]
  exact (actual_observation_eq_iff_push (φ j) evenLaw oddLaw
    even_nonneg odd_nonneg k hk).2 (insensitive_push_eq (φ j) i hf)

end
end D5.S3.Combinatorics.Probability.ParityBlockObservation
