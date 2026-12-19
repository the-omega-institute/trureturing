/- GID: D5/S3/Combinatorics/PluckingPolynomial/IbarraOpenProblem42
   generality: I
   mirror-B: D5/B/S3/Combinatorics/PluckingPolynomial/IbarraOpenProblem42
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Algebra.Polynomial.Degree.Lemmas]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/PluckingPolynomial/IbarraOpenProblem42.claim; result=D5/S3/Combinatorics/PluckingPolynomial/IbarraOpenProblem42.result; claim=D5/S3/Combinatorics/PluckingPolynomial/IbarraOpenProblem42.claim
   digest: An eight-edge plane rooted tree with anti-unimodal delays refutes Ibarra et al.'s Open Problem 4.2. -/

import Mathlib.Algebra.Polynomial.Degree.Lemmas


/-!
# Refutation of the anti-unimodal delay question

[Ibarra, Landry, Montoya-Vega and Przytycki, Open Problem 4.2](https://arxiv.org/pdf/2311.18059v1#page=12)
asks whether anti-unimodal positive leaf delays always give a unimodal
plucking polynomial. We use the displayed recurrence in Definition 1.7,
with the mixed-delay behavior illustrated in Example 1.8.

Each forest node represents its incoming edge. Following the path to a
leaf, the sizes of the right sibling forests give the right-edge count.
After a pluck, surviving leaves tick down to a minimum delay of one.
A parent that becomes a leaf receives delay one. Complete plucking
orders contribute one monomial each.
-/

namespace D5.S3.Combinatorics.PluckingPolynomial.IbarraOpenProblem42

/-- A finite ordered forest in first-child, next-sibling form. -/
private inductive Forest (α : Type) where
  | nil
  | cons (label : α) (children siblings : Forest α)

namespace Forest

private def size : Forest α → ℕ
  | .nil => 0
  | .cons _ children siblings => children.size + siblings.size + 1

private def isEmpty : Forest α → Bool
  | .nil => true
  | .cons _ _ _ => false

private def leafCount : Forest α → ℕ
  | .nil => 0
  | .cons _ children siblings =>
      children.leafCount + (if children.isEmpty then 1 else 0) + siblings.leafCount

/-- Attach leaf labels in left-to-right order. Internal labels are unused. -/
private def attach : (f : Forest Unit) → (Fin f.leafCount → ℕ) → Forest ℕ
  | .nil, _ => .nil
  | .cons _ children siblings, delay =>
      let headCount := children.leafCount + (if children.isEmpty then 1 else 0)
      let storedDelay := if h : children.isEmpty then
        delay ⟨0, by change 0 < headCount + siblings.leafCount; simp [headCount, h]⟩
        else 0
      .cons storedDelay
        (children.attach fun i => delay (Fin.castLE (by
          change children.leafCount ≤ headCount + siblings.leafCount
          dsimp [headCount]
          omega) i))
        (siblings.attach fun i => delay (Fin.natAdd headCount i))
termination_by structural f => f

/-- A label d stores delay d + 1. Predecessor implements max(1, delay - 1). -/
private def tick : Forest ℕ → Forest ℕ
  | .nil => .nil
  | .cons delay children siblings => .cons delay.pred children.tick siblings.tick

/-- Enumerate one move per eligible leaf, retaining multiplicity.
The exponent counts all vertices in right siblings' subtrees along the root path,
each of which contributes its edge to its parent. -/
private def plucks : Forest ℕ → List (ℕ × Forest ℕ)
  | .nil => []
  | .cons delay children siblings =>
      (match children with
        | .nil => if delay = 0 then [(siblings.size, siblings.tick)] else []
        | .cons _ _ _ =>
            children.plucks.map fun (power, remaining) =>
              (power + siblings.size, .cons 0 remaining siblings.tick)) ++
        (siblings.plucks.map fun (power, remaining) =>
          (power, .cons delay.pred children.tick remaining))
termination_by structural f => f

/-- One exponent per completed plucking order. The fuel is the remaining edge count. -/
private def weightsAux : ℕ → Forest ℕ → List ℕ
  | _, .nil => [0]
  | 0, .cons _ _ _ => []
  | n + 1, f@(.cons _ _ _) =>
      f.plucks.flatMap fun (power, remaining) =>
        (weightsAux n remaining).map (power + ·)

private def weights (f : Forest ℕ) : List ℕ := weightsAux f.size f

end Forest

open Polynomial

/-- Interpret the exponent list as the sum of its monomials with coefficient one. -/
private noncomputable def weightPolynomial : List ℕ → ℕ[X]
  | [] => 0
  | power :: rest => monomial power 1 + weightPolynomial rest

private theorem coeff_weightPolynomial (weights : List ℕ) (k : ℕ) :
    (weightPolynomial weights).coeff k = weights.count k := by
  induction weights with
  | nil => simp [weightPolynomial]
  | cons power rest ih =>
      by_cases h : power = k
      · subst power
        simp [weightPolynomial, ih, Nat.add_comm]
      · simp [weightPolynomial, ih, coeff_monomial, h]

private noncomputable def statePolynomial (f : Forest ℕ) : ℕ[X] := weightPolynomial f.weights

/-- The root is implicit and is never plucked. -/
private structure PlaneTree where
  branches : Forest Unit

private abbrev Positive := { d : ℕ // 0 < d }

private abbrev Delay (t : PlaneTree) := Fin t.branches.leafCount → Positive

private noncomputable def plucking (t : PlaneTree) (delay : Delay t) : ℕ[X] :=
  statePolynomial (t.branches.attach fun i => (delay i).val - 1)

/-- The valley may be at either endpoint. The empty leaf sequence is allowed. -/
private def AntiUnimodal {n : ℕ} (delay : Fin n → Positive) : Prop :=
  n = 0 ∨ ∃ valley : Fin n,
    (∀ i j : Fin n, i ≤ j → j ≤ valley → (delay j).val ≤ (delay i).val) ∧
    (∀ i j : Fin n, valley ≤ i → i ≤ j → (delay i).val ≤ (delay j).val)

/-- Use the coefficient sequence from degree zero to the degree of the polynomial. -/
private def UnimodalPolynomial (p : ℕ[X]) : Prop :=
  ∃ peak ≤ p.natDegree,
    (∀ i j, i ≤ j → j ≤ peak → p.coeff i ≤ p.coeff j) ∧
    (∀ i j, peak ≤ i → i ≤ j → j ≤ p.natDegree → p.coeff j ≤ p.coeff i)

/-- Ibarra et al., Open Problem 4.2: every anti-unimodal positive leaf-delay
assignment on a plane rooted tree yields a unimodal plucking polynomial. -/
def claim : Prop :=
  ∀ (t : PlaneTree) (delay : Delay t), AntiUnimodal delay → UnimodalPolynomial (plucking t delay)

private def branch (children : Forest Unit) (siblings : Forest Unit := .nil) : Forest Unit :=
  .cons () children siblings

private def leaf (siblings : Forest Unit := .nil) : Forest Unit := branch .nil siblings

/-- The root branches are r-x-a and r-y-z. The two branches below z are z-u-b and z-v-c. -/
private def witness : PlaneTree := ⟨branch (leaf) (branch (branch (branch (leaf) (branch (leaf)))))⟩

private def witnessDelay : Delay witness := fun i =>
  ⟨if i.val = 2 then 3 else 1, by split <;> decide⟩

private theorem witness_antiUnimodal : AntiUnimodal witnessDelay := by
  right
  refine ⟨⟨0, by decide⟩, ?_⟩
  decide

private theorem witness_coefficients :
    (plucking witness witnessDelay).coeff 10 = 8 ∧
    (plucking witness witnessDelay).coeff 11 = 7 ∧
    (plucking witness witnessDelay).coeff 12 = 8 := by
  simp only [plucking, statePolynomial, coeff_weightPolynomial]
  decide

/-- The eight-edge witness gives a strict dip at degrees 10, 11 and 12. -/
theorem result : ¬ claim := by
  intro claim
  obtain ⟨peak, _, increasing, decreasing⟩ := claim witness witnessDelay witness_antiUnimodal
  obtain ⟨h10, h11, h12⟩ := witness_coefficients
  have bound : 12 ≤ (plucking witness witnessDelay).natDegree :=
    le_natDegree_of_ne_zero (by rw [h12]; decide)
  by_cases h : 11 ≤ peak
  · have contra := increasing 10 11 (by decide) h
    rw [h10, h11] at contra
    omega
  · have contra := decreasing 11 12 (by omega) (by decide) bound
    rw [h11, h12] at contra
    omega

end D5.S3.Combinatorics.PluckingPolynomial.IbarraOpenProblem42
