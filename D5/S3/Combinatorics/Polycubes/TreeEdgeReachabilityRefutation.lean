/- GID: D5/S3/Combinatorics/Polycubes/TreeEdgeReachabilityRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/TreeEdgeReachabilityRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Polycubes/TreeEdgeReachabilityRefutation.claim; result=D5/S3/Combinatorics/Polycubes/TreeEdgeReachabilityRefutation.result; claim=D5/S3/Combinatorics/Polycubes/TreeEdgeReachabilityRefutation.claim
   digest: A minimal feasible rectangle cover has an integer edge-state hole for every positive capacity and tree. -/

import D5.S3.Combinatorics.Polycubes.TreeGroupedFillTick
import Mathlib.Data.Rat.Defs

open scoped BigOperators
open D5.S3.Combinatorics.Polycubes
open CooperativeFillTime ConvexFillRate MembershipParityFill OrderedFillProbe ThresholdCoverSearch

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.TreeEdgeReachabilityRefutation

private def L : Fin 5 → Nat := fun _ => 1
private def R : Fin 5 → Nat := ![2, 2, 3, 3, 4]
private theorem bilateral : ∀ i, i ∈ bilateralAxes L R := by decide +kernel
private def number : Fin 5 ≃ Axis L R where
  toFun i := ⟨i, bilateral i⟩
  invFun i := i.val
  left_inv _ := rfl
  right_inv _ := rfl

private def row (j : Fin 5) : Finset (Fin 5) :=
  ![{0, 2, 3}, {1, 2, 3}, {0, 1, 4}, {2, 4}, {3, 4}] j
private def cover : Finset (Finset (Fin 5)) := Finset.univ.image row
private def feasible : Finset (Finset (Fin 5)) :=
  (thresholdSigns (marginGap L R ∘ number) (2 * (10 : Int) - baseCapacity L R)).image posSet


open TreeGroupedFillTick.TreeCoordinates

private def rowScore (a : Fin 5 → ℚ) (j : Fin 5) : ℚ := ∑ i ∈ row j, a i

private def orientCounts {A : Type} [Sub A] (capacity : A) (root : Fin 5) (a : Fin 5 → A) :
    Fin 5 → A :=
  fun i => if i ∈ row root then a i else capacity - a i

private theorem orient_involutive {A : Type} [AddCommGroup A] (capacity : A) (root : Fin 5)
    (a : Fin 5 → A) : orientCounts capacity root (orientCounts capacity root a) = a := by
  funext i
  by_cases member : i ∈ row root <;> simp [orientCounts, member]

private theorem oriented_in_box {A : Type} [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A]
    (capacity : A) (root : Fin 5) (a : Fin 5 → A)
    (bounds : ∀ i, 0 ≤ a i ∧ a i ≤ capacity) (i : Fin 5) :
    0 ≤ orientCounts capacity root a i ∧ orientCounts capacity root a i ≤ capacity := by
  by_cases member : i ∈ row root
  · simpa [orientCounts, member] using bounds i
  · simp only [orientCounts, member, ite_false, sub_nonneg, sub_le_self_iff]
    exact ⟨(bounds i).2, (bounds i).1⟩

private theorem orient_cast (q : ℕ) (root : Fin 5) (a : Fin 5 → ℤ) :
    orientCounts (q : ℚ) root (fun i => (a i : ℚ)) =
      fun i => (orientCounts (A := ℤ) (q : ℤ) root a i : ℚ) := by
  funext i
  by_cases member : i ∈ row root <;> simp [orientCounts, member]

private def difference {A : Type} [Sub A] (tree : Tree 4) (order : Fin 5 ≃ Fin 5)
    (values : Fin 5 → A) (j : Fin 4) : A :=
  values (order (tree.parent j)) - values (order j.succ)

private def orientedEdges (q : ℕ) (tree : Tree 4) (order : Fin 5 ≃ Fin 5)
    (a : Fin 5 → ℚ) : Fin 4 → ℚ :=
  difference tree order (rowScore (orientCounts (q : ℚ) (order 0) a))

private def pattern (q : ℕ) : Fin 5 → ℤ := ![0, 0, 2 * (q : ℤ) - 1, 0, 0]

private def witness (q : ℕ) : Fin 5 → ℚ :=
  ![(q : ℚ) - 1 / 2, (q : ℚ) - 1 / 2, 0, 0, (q : ℚ) - 1 / 2]

/-- The five row sums of an arbitrary count vector. -/
private theorem scores (a : Fin 5 → ℚ) :
    rowScore a = ![a 0 + a 2 + a 3, a 1 + a 2 + a 3, a 0 + a 1 + a 4, a 2 + a 4, a 3 + a 4] := by
  funext j
  fin_cases j <;> simp [rowScore, row, Finset.sum_insert, add_assoc]

private theorem witness_pattern (q : ℕ) (j : Fin 5) :
    rowScore (witness q) j = (q : ℚ) - 1 / 2 + (pattern q j : ℚ) := by
  rw [scores]
  fin_cases j <;> simp [witness, pattern]
  all_goals ring

/-- Equal differences along a tree determine all row values up to translation. -/
private theorem edge_equal_const (tree : Tree 4) (order : Fin 5 ≃ Fin 5) (f g : Fin 5 → ℚ)
    (same : difference tree order f = difference tree order g) :
    ∀ j, f (order j) - g (order j) = f (order 0) - g (order 0) := by
  intro j
  let P (n : ℕ) : Prop := ∀ i : Fin 5, i.val = n →
    f (order i) - g (order i) = f (order 0) - g (order 0)
  have all : ∀ n, P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i value
      refine Fin.cases (fun _ => rfl) (fun child value => ?_) i value
      have parentEarly : (tree.parent child).val < n := by rw [← value]; exact tree.earlier child
      have parentEq := ih _ parentEarly _ rfl
      have childEq := congrFun same child
      change f (order (tree.parent child)) - f (order child.succ) =
        g (order (tree.parent child)) - g (order child.succ) at childEq
      linarith
  exact all j.val j rfl

/-- An integer preimage would require its last coordinate to exceed the capacity. -/
private theorem equal_scores_impossible (q : ℕ) (a : Fin 5 → ℤ)
    (bound : ∀ i, 0 ≤ a i ∧ a i ≤ (q : ℤ))
    (offset : ℚ)
    (eqs : ∀ j, rowScore (fun i => (a i : ℚ)) j - (pattern q j : ℚ) = offset) : False := by
  simp only [scores] at eqs
  have e0 := eqs 0
  have e1 := eqs 1
  have e2 := eqs 2
  have e3 := eqs 3
  have e4 := eqs 4
  simp [pattern] at e0 e1 e2 e3 e4
  have first : a 0 = a 1 := by exact_mod_cast (show (a 0 : ℚ) = (a 1 : ℚ) by linarith)
  have second : a 2 = a 3 := by exact_mod_cast (show (a 2 : ℚ) = (a 3 : ℚ) by linarith)
  have sum : a 4 = a 0 + a 2 := by
    have hs : (a 2 : ℚ) = (a 3 : ℚ) := by exact_mod_cast second
    exact_mod_cast (show (a 4 : ℚ) = (a 0 : ℚ) + (a 2 : ℚ) by linarith)
  have remaining : a 2 - 2 * a 0 = 1 - 2 * (q : ℤ) := by
    have hf : (a 0 : ℚ) = (a 1 : ℚ) := by exact_mod_cast first
    have hs : (a 2 : ℚ) = (a 3 : ℚ) := by exact_mod_cast second
    exact_mod_cast (show (a 2 : ℚ) - 2 * (a 0 : ℚ) = 1 - 2 * (q : ℚ) by linarith)
  have zeroBound := bound 0
  have twoBound := bound 2
  have fourBound := bound 4
  omega

private def actualCover : Prop :=
  cover ⊆ feasible ∧ (∀ S ∈ feasible, ∃ U ∈ cover, U ⊆ S) ∧
    (∀ S ∈ cover, ∀ T ∈ feasible, T ⊆ S → T = S) ∧
    ∀ i j : Fin 5, mask cover i = mask cover j → i = j

/-- If the five rows give a minimal feasible cover and separate all axis membership
patterns, some tree and positive common capacity saturate the integer edge vectors
in the rational image. -/
def claim : Prop :=
  actualCover →
  ∃ (tree : Tree 4) (order : Fin 5 ≃ Fin 5) (q : ℕ), 0 < q ∧
    ∀ b : Fin 4 → ℤ,
      (∃ a : Fin 5 → ℚ, (∀ i, 0 ≤ a i ∧ a i ≤ (q : ℚ)) ∧
        orientedEdges q tree order a = fun j => (b j : ℚ)) →
      ∃ a : Fin 5 → ℤ, (∀ i, 0 ≤ a i ∧ a i ≤ (q : ℤ)) ∧
        orientedEdges q tree order (fun i => (a i : ℚ)) = fun j => (b j : ℚ)

/-- For this minimal feasible cover, every tree and positive common capacity
has an integer edge vector attained over the rationals and missed over the integers. -/
theorem result : ¬ claim := by
  intro saturated
  have coverCondition : actualCover := by unfold actualCover; decide +kernel
  obtain ⟨tree, order, q, positive, repair⟩ := saturated coverCondition
  let b := difference tree order (pattern q)
  have witnessBound : ∀ i, 0 ≤ witness q i ∧ witness q i ≤ (q : ℚ) := by
    have qpos : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast positive
    intro i
    fin_cases i <;> simp [witness] <;> linarith
  have bCast : (fun j => (b j : ℚ)) =
      difference tree order (fun j => (pattern q j : ℚ)) := by
    funext j
    simp [b, difference]
  have witnessEdge : difference tree order (rowScore (witness q)) = fun j => (b j : ℚ) := by
    rw [bCast]
    funext j
    simp [difference, witness_pattern]
  let root := order 0
  let preimage := orientCounts (q : ℚ) root (witness q)
  have preimageEdge : orientedEdges q tree order preimage = fun j => (b j : ℚ) := by
    unfold orientedEdges preimage root
    rwa [orient_involutive]
  obtain ⟨a, bounds, restored⟩ :=
    repair b ⟨preimage, oriented_in_box (q : ℚ) root (witness q) witnessBound, preimageEdge⟩
  let counts := orientCounts (q : ℤ) root a
  have countsBound := oriented_in_box (q : ℤ) root a bounds
  have rawEdges : difference tree order (rowScore fun i => (counts i : ℚ)) =
      difference tree order (fun j => (pattern q j : ℚ)) := by
    rw [← bCast]
    simpa only [orientedEdges, orient_cast, counts, root] using restored
  refine equal_scores_impossible q counts countsBound
    (rowScore (fun i => (counts i : ℚ)) root - (pattern q root : ℚ)) (fun j => ?_)
  simpa only [Equiv.apply_symm_apply] using
    edge_equal_const tree order (rowScore fun i => (counts i : ℚ))
      (fun i => (pattern q i : ℚ)) rawEdges (order.symm j)

end D5.S3.Combinatorics.Polycubes.TreeEdgeReachabilityRefutation

