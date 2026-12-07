/- GID: D5/S3/Geometry/AngularReadouts/MarkedPermanentComparison
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/MarkedPermanentComparison
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A permutation balances the edges crossing any block; selecting a suffix chain at a marked row extracts a signed sum up to a positive common factor. -/
import D5.S3.Geometry.AngularReadouts.AlternatingCycleTransfer

namespace D5.S3.Geometry.AngularReadouts.MarkedPermanentComparison
open Finset
set_option autoImplicit false

/-- At any square block, a full matching uses equally many outgoing and incoming bridges. -/
theorem cut_balance {α : Type*} [Fintype α] [DecidableEq α] (p : Equiv.Perm α) (S : Finset α) :
    (∑ i : α, if i ∈ S ∧ p i ∉ S then (1 : ℕ) else 0) =
      ∑ i : α, if i ∉ S ∧ p i ∈ S then (1 : ℕ) else 0 := by
  let f (i : α) := if i ∈ S then (1 : ℕ) else 0
  have same := Equiv.sum_comp p f
  have left (i : α) : f i =
      (if i ∈ S ∧ p i ∉ S then 1 else 0) + (if i ∈ S ∧ p i ∈ S then 1 else 0) := by
    by_cases h : i ∈ S <;> by_cases k : p i ∈ S <;> simp [f,h,k]
  have right (i : α) : f (p i) =
      (if i ∉ S ∧ p i ∈ S then 1 else 0) + (if i ∈ S ∧ p i ∈ S then 1 else 0) := by
    by_cases h : i ∈ S <;> by_cases k : p i ∈ S <;> simp [f,h,k]
  have eq : (∑ i : α, ((if i ∈ S ∧ p i ∉ S then 1 else 0) + (if i ∈ S ∧ p i ∈ S then 1 else 0))) =
      ∑ i : α, ((if i ∉ S ∧ p i ∈ S then 1 else 0) + (if i ∈ S ∧ p i ∈ S then 1 else 0)) := by
    simpa only [← left,← right] using same.symm
  simpa only [Finset.sum_add_distrib,Nat.add_right_cancel_iff] using eq

section
variable {α : Type*} [Fintype α] [DecidableEq α]
open AlternatingCycleTransfer

def single (c : α) (j : α) : ℚ := if j = c then 1 else 0

/-- Forcing the row to use just the unit edge at c leaves both endpoints
unavailable for the remaining matching. -/
def exposedMass (A : Matrix α α ℚ) (r c : α) := (A.updateRow r (single c)).permanent

def wrap (A : Matrix α α ℚ) (r c : α) := port A r 1 0 (single c)

theorem wrap_closed (A : Matrix α α ℚ) (r c : α) :
    (wrap A r c).permanent = exposedMass A r c := by simp [wrap,port_linear,exposedMass]

theorem wrap_exposed (A : Matrix α α ℚ) (r c : α) :
    exposedMass (wrap A r c) none none = A.permanent := by
  have mat : (wrap A r c).updateRow none (single none) = port A r 1 1 0 := by
    ext i j
    cases i <;> cases j <;> simp [wrap,port,single,Matrix.updateRow,Function.update]
  have hz : (A.updateRow r 0).permanent = 0 := by
    simpa using Matrix.permanent_updateRow_smul A r (0 : ℚ) (0 : α → ℚ)
  rw [exposedMass,mat,port_linear,hz]
  ring

/-- Expanding a concrete rational permanent along its marked row. -/
theorem root_expansion (A : Matrix α α ℚ) (r : α) :
    A.permanent = ∑ c, A r c * exposedMass A r c := by
  classical
  have lin (B : Matrix α α ℚ) (s : Finset α) :
      (B.updateRow r (∑ c ∈ s, A r c • single c)).permanent = ∑ c ∈ s, A r c * exposedMass B r c := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [sum_empty]
      simpa using Matrix.permanent_updateRow_smul B r (0 : ℚ) (0 : α → ℚ)
    | insert c s h ih =>
      rw [sum_insert h,sum_insert h,row_add,Matrix.permanent_updateRow_smul,ih]
      rfl
  have decomp : (∑ c, A r c • single c) = A r := by
    funext j
    simp [Finset.sum_apply,single,Finset.sum_ite_eq]
  simpa [decomp,Matrix.updateRow_eq_self] using lin A univ

end

/-- Products of closed or terminal-deleted block masses, along a nonempty chain.
The last block's deleted minor is empty, of mass one. -/
theorem suffix_products (p : ℚ) (tail : List ℚ) :
    (p :: tail).prod = p * (tail ++ [1]).prod := by simp

/-- Weight of a root choice. All other components use their closed masses. -/
def selected {α : Type*} [Fintype α] [DecidableEq α] (coeff closed exposed : α → ℚ) : ℚ :=
  ∑ i, coeff i * exposed i * ∏ j ∈ univ.erase i, closed j

theorem selected_common_factor {α : Type*} [Fintype α] [DecidableEq α]
    (coeff value closed exposed : α → ℚ) (chain : ∀ i, exposed i = value i * closed i) :
    selected coeff closed exposed = (∏ i, closed i) * ∑ i, coeff i * value i := by
  unfold selected
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [chain,← Finset.mul_prod_erase univ closed (mem_univ i)]
  ring

/-- Cancellation with positive suffix masses tests the original linear combination. -/
theorem selected_zero_iff {α : Type*} [Fintype α] [DecidableEq α]
    (coeff top : α → ℚ) (tails : α → List ℚ) (pos : ∀ i x, x ∈ tails i → 0 < x) :
    selected coeff (fun i => ((tails i) ++ [1]).prod) (fun i => (top i :: tails i).prod) = 0 ↔
      (∑ i, coeff i * top i) = 0 := by
  rw [selected_common_factor _ top _ _ (fun i => suffix_products _ _)]
  have hp : ∀ i, 0 < (tails i ++ [1]).prod := by
    intro i
    simp only [List.prod_append,List.prod_cons,List.prod_nil,mul_one]
    exact List.prod_pos (fun x h => pos i x h)
  exact mul_eq_zero.trans (or_iff_right (Finset.prod_pos (fun i _ => hp i)).ne')

end D5.S3.Geometry.AngularReadouts.MarkedPermanentComparison
