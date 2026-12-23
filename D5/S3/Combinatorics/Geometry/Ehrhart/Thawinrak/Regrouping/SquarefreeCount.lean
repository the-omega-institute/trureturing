/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Regrouping/SquarefreeCount
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Squarefree Count for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.WeightedLatticeCount
import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Lattice.CloneFibers

set_option autoImplicit false

open Finset MatrixEhrhartZeta ThawinrakLatticeCount ThawinrakCycles
open scoped BigOperators

namespace ThawinrakRegroup

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq R]

def fillerWeights (y : L → ℕ) : R ⊕ L → ℕ := Sum.elim (fun _ => 1) y

abbrev FillerTotalHall (N : L → Finset R) :=
  TotalHall (fun i j => j ∈ withFillers N i) (Fintype.card R)

abbrev BoundedFillerHall (N : L → Finset R) :=
  {a : FillerTotalHall N // ∀ j : R, a.val.val (.inl j) ≤ 1}

/-- Reindex the actual total-Hall vectors with bounded singleton fillers by
the polynomial module's separated filler bits and finite demand grid. -/
noncomputable def squareEquivBoundedFillerHall (N : L → Finset R) :
    Square N ≃ BoundedFillerHall N where
  toFun p := ⟨⟨⟨Sum.elim (fun j => (p.val.1 j : ℕ)) (values p.val.2),
    (demandHall_iff (withFillers N) _).mp p.prop.1⟩, by
      rw [Fintype.sum_sum_type]
      exact p.prop.2⟩, fun j => Nat.le_of_lt_succ (p.val.1 j).isLt⟩
  invFun a := by
    let d (j : R) : Fin 2 := ⟨a.val.val.val (.inl j), Nat.lt_succ_of_le (a.prop j)⟩
    let q (i : L) := a.val.val.val (.inr i)
    have h : DemandHall (withFillers N) (Sum.elim (fun j => (d j : ℕ)) q) := by
      have he : Sum.elim (fun j => (d j : ℕ)) q = a.val.val.val := by
        funext l
        cases l <;> rfl
      rw [he]
      exact (demandHall_iff (withFillers N) _).mpr a.val.val.prop
    have htotal := a.val.prop
    rw [Fintype.sum_sum_type] at htotal
    exact ⟨(d, fun i => ⟨q i, Nat.lt_succ_of_le (demand_bound (withFillers N) h (.inr i))⟩),
      h, htotal⟩
  left_inv p := by
    apply Subtype.ext
    exact Prod.ext (funext fun _ => Fin.ext rfl) (funext fun _ => Fin.ext rfl)
  right_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext x
    cases x <;> rfl

/-- The finite source index for the squarefree clones before aggregation. -/
def SquarefreeClonedHall (N : L → Finset R) (y : L → ℕ) :=
  {b : HallDemands (fun j c => cloneRel (fun i j => j ∈ withFillers N i) (fillerWeights y) c j) //
    (∑ c, b.val c = Fintype.card R) ∧ ∀ c, b.val c ≤ 1}

set_option maxHeartbeats 750000 in
open Classical in
theorem card_squarefreeClonedHall [DecidableEq L] (N : L → Finset R) (y : L → ℕ) :
    Nat.card (SquarefreeClonedHall N y) = squareSum N y := by
  let := fintypeTotalHall (fun i j => j ∈ withFillers N i) (Fintype.card R)
  let g (a : FillerTotalHall N) : ℕ := ∏ i, (fillerWeights y i).choose (a.val.val i)
  calc
    _ = ∑ a : FillerTotalHall N, g a := by
      unfold SquarefreeClonedHall
      exact squarefreeHall_card (fun i j => j ∈ withFillers N i) (fillerWeights y)
        (Fintype.card R)
    _ = ∑ a : FillerTotalHall N, if (∀ j : R, a.val.val (.inl j) ≤ 1) then g a else 0 := by
      apply sum_congr rfl
      intro a _
      split_ifs with h
      · rfl
      · push Not at h
        obtain ⟨j, hj⟩ := h
        apply prod_eq_zero (mem_univ (.inl j))
        exact (show (1 : ℕ).choose (a.val.val (.inl j)) = 0 from Nat.choose_eq_zero_of_lt hj)
    _ = ∑ a : BoundedFillerHall N, g a.val := by
      rw [← Finset.sum_subtype
        (univ.filter (fun a : FillerTotalHall N => ∀ j : R, a.val.val (.inl j) ≤ 1))
        (by simp) g, sum_filter]
    _ = _ := by
      rw [squareSum]
      refine Fintype.sum_equiv (squareEquivBoundedFillerHall N).symm _ _ ?_
      intro a
      let p := (squareEquivBoundedFillerHall N).symm a
      have ha : g a.val = g ((squareEquivBoundedFillerHall N) p).val :=
        congrArg (fun a : BoundedFillerHall N => g a.val)
          ((squareEquivBoundedFillerHall N).apply_symm_apply a).symm
      change g a.val = ∏ l, (y l).choose (p.val.2 l)
      rw [ha]
      unfold g
      rw [Fintype.prod_sum_type]
      have h (j : R) : (1 : ℕ).choose (p.val.1 j) = 1 := by
        have hv := (p.val.1 j).isLt
        rcases Nat.lt_succ_iff.mp hv |>.eq_or_lt with hh | hh
        · simp [hh]
        · have hz : (p.val.1 j : ℕ) = 0 := by omega
          simp [hz]
      simp only [fillerWeights, squareEquivBoundedFillerHall, Equiv.coe_fn_mk, Sum.elim_inl,
        Sum.elim_inr, values, h, prod_const_one, one_mul]

/-- The count produced by the rooted-squarefree argument before binomial aggregation. -/
def SquarefreeActualCount : Prop :=
  ∀ {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (N : U → Finset V) (y : U → ℕ),
    Nat.card {x : V → ℕ // Capacity N y x} = Nat.card (SquarefreeClonedHall N y)

end ThawinrakRegroup

set_option autoImplicit false

namespace ThawinrakRegroup

/-- Complete the polynomial input from the rooted count and finite binomial aggregation. -/
theorem postnikov14_of_squarefreeClonedHall (h : SquarefreeActualCount) : Postnikov14 := by
  unfold SquarefreeActualCount at h
  unfold Postnikov14
  intro U V hU hV dU dV N y
  calc
    Nat.card {x : V → ℕ // Capacity N y x} = Nat.card (SquarefreeClonedHall N y) := h N y
    _ = squareSum N y := card_squarefreeClonedHall N y

end ThawinrakRegroup
