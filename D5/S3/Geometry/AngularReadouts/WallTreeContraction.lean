/- GID: D5/S3/Geometry/AngularReadouts/WallTreeContraction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/WallTreeContraction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two-entry tables on a rooted wall tree compute the exact sum over edge labels, including with externally fixed feedback bits. -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

namespace D5.S3.Geometry.AngularReadouts.WallTreeContraction
set_option autoImplicit false
open scoped BigOperators

/-- Each block reads its parent wall and one bit on each of its child walls.
    Summed internal wall or cap labels can be incorporated in the local table. -/
inductive Tree (R : Type) where
  | node (arity : ℕ) (weight : Bool → (Fin arity → Bool) → R) (child : Fin arity → Tree R)

variable {R : Type}

/-- Every tree edge occurs once, indexed by its parent and its child slot. -/
def Labels : Tree R → Type
  | .node d _ child => (Fin d → Bool) × ((i : Fin d) → Labels (child i))

@[instance_reducible] noncomputable def labelsFinite : (t : Tree R) → Fintype (Labels t)
  | .node d _ child => by
    letI : ∀ i, Fintype (Labels (child i)) := fun i => labelsFinite (child i)
    exact inferInstanceAs (Fintype ((Fin d → Bool) × ((i : Fin d) → Labels (child i))))

variable [CommSemiring R]

def assignedWeight : (t : Tree R) → Bool → Labels t → R
  | .node _ weight child, parent, x =>
    weight parent x.1 * ∏ i, assignedWeight (child i) (x.1 i) (x.2 i)

/-- The pair stores the values for parent bits false and true. -/
def read (p : R × R) (b : Bool) : R := if b then p.2 else p.1

def combine {d : ℕ} (weight : Bool → (Fin d → Bool) → R) (children : Fin d → R × R)
    (parent : Bool) : R :=
  ∑ x : Fin d → Bool, weight parent x * ∏ i, read (children i) (x i)

def message : Tree R → R × R
  | .node _ weight child =>
    let children := Vector.ofFn (fun i => message (child i))
    (combine weight (fun i => children[i]) false, combine weight (fun i => children[i]) true)

noncomputable def total (t : Tree R) (b : Bool) : R := by
  letI := labelsFinite t
  exact ∑ x : Labels t, assignedWeight t b x

theorem message_correct (t : Tree R) (b : Bool) : read (message t) b = total t b := by
  induction t generalizing b with
  | node d weight child ih =>
    classical
    let _ : ∀ i, Fintype (Labels (child i)) := fun i => labelsFinite (child i)
    have head : read (message (.node d weight child)) b =
        combine weight (fun i => message (child i)) b := by cases b <;> simp [message,read]
    rw [head]
    unfold total
    change _ = ∑ x : (Fin d → Bool) × ((i : Fin d) → Labels (child i)),
      weight b x.1 * ∏ i, assignedWeight (child i) (x.1 i) (x.2 i)
    rw [Fintype.sum_prod_type]
    unfold combine
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [Prod.fst, Prod.snd]
    rw [← Finset.mul_sum]
    apply congrArg (weight b x * ·)
    simp_rw [ih]
    exact Fintype.prod_sum (fun i y => assignedWeight (child i) (x i) y)

/-- A complete choice of q feedback bits fixes one tree contraction. The
    right hand side enumerates every feedback and remaining tree label once. -/
theorem feedback_correct {q : ℕ} (network : (Fin q → Bool) → Tree R)
    (b : Bool) (externalWeight : (Fin q → Bool) → R) :
    (∑ x, externalWeight x * read (message (network x)) b) =
      ∑ x, externalWeight x * total (network x) b := by
  simp_rw [message_correct]

/-- For nonnegative integer table entries, feasibility is positivity of the
    computed message. Boolean indicators are the zero-or-one special case. -/
theorem positive_iff (t : Tree ℕ) (b : Bool) :
    0 < read (message t) b ↔ ∃ x : Labels t, 0 < assignedWeight t b x := by
  classical
  rw [message_correct]
  let _ := labelsFinite t
  change 0 < ∑ x : Labels t, assignedWeight t b x ↔ _
  simp [Finset.sum_pos_iff_of_nonneg]

def blockCount : Tree R → ℕ
  | .node _ _ child => 1 + ∑ i, blockCount (child i)

def boundedArity (k : ℕ) : Tree R → Prop
  | .node d _ child => d ≤ k ∧ ∀ i, boundedArity k (child i)

/-- Charge each accumulated term d child multiplications, one multiplication
    by its table entry and one addition. Both parent states share the same
    vector of child messages. Reading a supplied table entry costs no gates. -/
def gateBudget : Tree R → ℕ
  | .node d _ child => 2 * 2^d * (d+2) + ∑ i, gateBudget (child i)

omit [CommSemiring R] in
theorem linear_budget (t : Tree R) (h : boundedArity 4 t) :
    gateBudget t ≤ 192 * blockCount t := by
  induction t with
  | node d w child ih =>
    obtain ⟨hd,hc⟩ := h
    have localBound : 2 * 2^d * (d+2) ≤ 192 := by interval_cases d <;> decide
    have children := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ih i (hc i))
    change 2 * 2^d * (d+2) + _ ≤ 192 * (1 + ∑ i, blockCount (child i))
    rw [Nat.mul_add 192 1, Nat.mul_one, Finset.mul_sum]
    exact Nat.add_le_add localBound children

end D5.S3.Geometry.AngularReadouts.WallTreeContraction
