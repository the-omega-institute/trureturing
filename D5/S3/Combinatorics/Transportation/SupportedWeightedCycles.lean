/- GID: D5/S3/Combinatorics/Transportation/SupportedWeightedCycles
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Transportation/SupportedWeightedCycles
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Dynamics.PeriodicPts.Defs, mathlib/module/Mathlib.Algebra.Order.BigOperators.Group.Finset, mathlib/module/Mathlib.Order.RelSeries]
   utility: none
   digest: Supported nonnegative tables over ordered additive groups admit bounded monotone simple cycle paths. -/

import D5.S3.Combinatorics.Transportation.SupportedBooleanCycles
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.RelSeries

/-! Finite fixed-margin tables over a linearly ordered additive group.
Weighted conservation supplies a signed simple cycle. An attained positive
bottleneck preserves feasibility and eliminates a disagreement. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Transportation.SupportedWeightedCycles

noncomputable section

open Finset Function
open SupportedBooleanCycles (Cycle red blue cells)
open scoped BigOperators

universe u v w
variable {U : Type u} {V : Type v} {G : Type w}
variable [Fintype U] [Fintype V]
variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

abbrev Table (U : Type u) (V : Type v) (G : Type w) := U → V → G

/-- Nonnegativity, allowed support, and every labeled margin of the reference table. -/
def Feasible (E : U → V → Prop) (N X : Table U V G) : Prop :=
  (∀ u v, 0 ≤ X u v) ∧ (∀ u v, ¬ E u v → X u v = 0) ∧
    (∀ u, ∑ v, X u v = ∑ v, N u v) ∧
    (∀ v, ∑ u, X u v = ∑ u, N u v)

/-- Both one-sided intervals are retained, including equality with the target. -/
def Toward (N X Y : Table U V G) : Prop :=
  ∀ u v, (X u v ≤ N u v → X u v ≤ Y u v ∧ Y u v ≤ N u v) ∧
    (N u v ≤ X u v → N u v ≤ Y u v ∧ Y u v ≤ X u v)

open Classical in
def disagreements (X N : Table U V G) : Finset (U × V) :=
  univ.filter fun z => X z.1 z.2 ≠ N z.1 z.2

open Classical in
/-- An actual uniform cycle update; the red half donates and the blue half receives. -/
def CycleMove (E : U → V → Prop) (X Y : Table U V G) : Prop :=
  ∃ (c : Cycle U V) (ε : G), 0 < ε ∧
    (∀ i, E (c.row i) (c.col i) ∧ E (c.row i) (c.col (finRotate c.k i))) ∧
    (∀ i, ε ≤ X (c.row i) (c.col i)) ∧
    (∀ u v, Y u v = if (u,v) ∈ red c then X u v - ε
      else if (u,v) ∈ blue c then X u v + ε else X u v)

private theorem signed_cycle (D : Table U V G)
    (hr : ∀ u, ∑ v, D u v = 0) (hc : ∀ v, ∑ u, D u v = 0)
    (hn : ∃ u v, D u v ≠ 0) :
    ∃ c : Cycle U V, ∀ i,
      D (c.row i) (c.col i) < 0 ∧
      0 < D (c.row i) (c.col (finRotate c.k i)) := by
  classical
  let A := {u : U // ∃ v, 0 < D u v}
  let B := {v : V // ∃ u, 0 < D u v}
  have hab (a : A) : ∃ b : B, 0 < D a.1 b.1 := by
    obtain ⟨v,hv⟩ := a.2
    exact ⟨⟨v,a.1,hv⟩,hv⟩
  have hba (b : B) : ∃ a : A, D a.1 b.1 < 0 := by
    obtain ⟨u,hu⟩ := b.2
    obtain ⟨r,_,hnr⟩ := exists_neg_of_sum_zero_of_exists_nonzero
      (fun r => D r b.1) (hc b.1) ⟨u,mem_univ _,ne_of_gt hu⟩
    obtain ⟨v,_,hp⟩ := exists_pos_of_sum_zero_of_exists_nonzero
      (D r) (hr r) ⟨b.1,mem_univ _,ne_of_lt hnr⟩
    exact ⟨⟨r,v,hp⟩,hnr⟩
  let a : A → B := fun r => (hab r).choose
  let b : B → A := fun c => (hba c).choose
  have ha (r : A) : 0 < D r.1 (a r).1 := (hab r).choose_spec
  have hb (c : B) : D (b c).1 c.1 < 0 := (hba c).choose_spec
  let f : A → A := b ∘ a
  obtain ⟨u,v,huv⟩ := hn
  obtain ⟨c,_,hpc⟩ := exists_pos_of_sum_zero_of_exists_nonzero
    (D u) (hr u) ⟨v,mem_univ _,huv⟩
  let x : A := ⟨u,c,hpc⟩
  obtain ⟨m,n,hmn,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] x)
  have hp : ∃ y : A, y ∈ periodicPts f := by
    rcases lt_or_gt_of_ne hmn with h | h
    · refine ⟨f^[m] x, mk_mem_periodicPts (Nat.sub_pos_of_lt h) ?_⟩
      change f^[n-m] (f^[m] x) = f^[m] x
      rw [← iterate_add_apply, Nat.sub_add_cancel h.le, he]
    · refine ⟨f^[n] x, mk_mem_periodicPts (Nat.sub_pos_of_lt h) ?_⟩
      change f^[m-n] (f^[n] x) = f^[n] x
      rw [← iterate_add_apply, Nat.sub_add_cancel h.le, he]
  obtain ⟨y,hy⟩ := hp
  let k := minimalPeriod f y
  have hk : 0 < k := minimalPeriod_pos_of_mem_periodicPts hy
  let p : Fin k → A := fun i => f^[i.1] y
  have pi : Injective p := by
    intro i j h
    exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod i.2 j.2).mp h)
  have pn (i : Fin k) : p (finRotate k i) = f (p i) := by
    haveI : NeZero k := ⟨hk.ne'⟩
    dsimp [p]
    rw [finRotate_apply]
    rw [show (↑(i+1) : ℕ) = (i.1+1)%k by
      simp only [Fin.val_add, Fin.val_one', Nat.add_mod_mod]]
    rw [iterate_mod_minimalPeriod_eq, iterate_succ_apply']
  have htwo : 2 ≤ k := by
    by_contra h
    have hk1 : k = 1 := by omega
    let i : Fin k := ⟨0,hk⟩
    have hf : p i = f (p i) := by
      have hi : finRotate k i = i := by
        apply Fin.ext
        have hlt := (finRotate k i).isLt
        have hlt' := i.isLt
        omega
      simpa only [hi] using pn i
    have hp' := ha (p i)
    have hn' := hb (a (p i))
    change D (f (p i)).1 (a (p i)).1 < 0 at hn'
    rw [← hf] at hn'
    exact (not_lt_of_ge hp'.le) hn'
  refine ⟨{
    k := k
    minimum := htwo
    row := fun i => (p (finRotate k i)).1
    col := fun i => (a (p i)).1
    row_injective := ?_
    col_injective := ?_ }, ?_⟩
  · intro i j h
    exact (finRotate k).injective (pi (Subtype.ext h))
  · intro i j h
    have hab' : a (p i) = a (p j) := Subtype.ext h
    have hf : f (p i) = f (p j) := congrArg b hab'
    rw [← pn i, ← pn j] at hf
    exact (finRotate k).injective (pi hf)
  · intro i
    constructor
    · simpa only [pn] using hb (a (p i))
    · exact ha (p (finRotate k i))

end
end D5.S3.Combinatorics.Transportation.SupportedWeightedCycles
