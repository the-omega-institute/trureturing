/- GID: D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowProbability
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowProbability
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Ring.Finset]
   utility: none
   digest: Finite independent color weights factor exactly on disjoint pairs of coordinates. -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FinCases

/-! A finite weighted counting law for simultaneous color equalities. -/

set_option autoImplicit false

namespace CirculantRainbow

open Finset
open scoped BigOperators

variable {I J : Type} [Fintype I] [Fintype J]

/-- The weight of an assignment is the product of its coordinate weights. -/
noncomputable def assignmentWeight (w : I → Fin 2 → ℝ) (k : I → Fin 2) : ℝ :=
  ∏ i, w i (k i)

/-- Total weight of assignments satisfying a predicate. -/
noncomputable def eventMass (w : I → Fin 2 → ℝ) (E : (I → Fin 2) → Prop) : ℝ := by
  classical
  exact ∑ k ∈ univ.filter E, assignmentWeight w k

/-- Normalized coordinate weights give total mass one. -/
theorem total_mass (w : I → Fin 2 → ℝ) (hnorm : ∀ i, ∑ c, w i c = 1) :
    eventMass w (fun _ => True) = 1 := by
  classical
  unfold eventMass assignmentWeight
  rw [filter_true]
  rw [← Fintype.prod_sum]
  simp [hnorm]

theorem mass_nonneg (w : I → Fin 2 → ℝ) (hw : ∀ i c, 0 ≤ w i c)
    (E : (I → Fin 2) → Prop) : 0 ≤ eventMass w E := by
  classical
  unfold eventMass assignmentWeight
  exact sum_nonneg fun k _ => prod_nonneg fun i _ => hw i (k i)

theorem mass_mono (w : I → Fin 2 → ℝ) (hw : ∀ i c, 0 ≤ w i c)
    {E F : (I → Fin 2) → Prop} (h : ∀ k, E k → F k) :
    eventMass w E ≤ eventMass w F := by
  classical
  unfold eventMass assignmentWeight
  exact sum_le_sum_of_subset_of_nonneg
    (fun k hk => mem_filter.mpr ⟨mem_univ _, h k (mem_filter.mp hk).2⟩)
    (fun k _ _ => prod_nonneg fun i _ => hw i (k i))

/-- A finite union bound: if the sum of the failure masses is below one,
some color assignment avoids every failure. -/
theorem exists_avoiding_events (w : I → Fin 2 → ℝ) (hw : ∀ i c, 0 ≤ w i c)
    (hnorm : ∀ i, ∑ c, w i c = 1) (E : J → (I → Fin 2) → Prop)
    (h : ∑ j, eventMass w (E j) < 1) :
    ∃ k : I → Fin 2, ∀ j, ¬ E j k := by
  classical
  by_contra! hf
  have he : eventMass w (fun _ => True) ≤ ∑ j, eventMass w (E j) := by
    unfold eventMass
    rw [filter_true]
    calc
      _ ≤ ∑ k : I → Fin 2, ∑ j : J, if E j k then assignmentWeight w k else 0 := by
        apply sum_le_sum
        intro k _
        obtain ⟨j, hj⟩ := hf k
        have hnon : 0 ≤ assignmentWeight w k := prod_nonneg fun i _ => hw i (k i)
        have hsum : (if E j k then assignmentWeight w k else 0) ≤
            ∑ j : J, if E j k then assignmentWeight w k else 0 :=
          single_le_sum (f := fun j => if E j k then assignmentWeight w k else 0)
            (fun j _ => by split_ifs <;> simp [hnon]) (mem_univ j)
        simpa [hj] using hsum
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        rw [sum_filter]
  rw [total_mass w hnorm] at he
  exact (not_lt_of_ge he) h

/-- If all coordinates of the selected pairs are distinct, their color-equality
events have product mass. The proof reindexes matching assignments by the common
color of each pair and by their individual colors on unused coordinates. -/
theorem disjoint_pair_mass (w : I → Fin 2 → ℝ) (hnorm : ∀ i, ∑ c, w i c = 1)
    (f : J × Fin 2 → I) (hf : Function.Injective f) :
    eventMass w (fun k => ∀ j, k (f (j, 0)) = k (f (j, 1))) =
      ∏ j, ∑ c : Fin 2, w (f (j, 0)) c * w (f (j, 1)) c := by
  classical
  let R := {i : I // i ∉ Set.range f}
  let e : (J × Fin 2) ⊕ R ≃ I :=
    (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl R)).trans
      (Equiv.sumCompl (· ∈ Set.range f))
  have eleft (j : J) (c : Fin 2) : e (.inl (j,c)) = f (j,c) := rfl
  have eright (i : R) : e (.inr i) = i := rfl
  let collapse : (J × Fin 2) ⊕ R → J ⊕ R := Sum.map Prod.fst id
  let A := {k : I → Fin 2 // ∀ j, k (f (j, 0)) = k (f (j, 1))}
  let E : A ≃ (J ⊕ R → Fin 2) :=
    { toFun := fun k => Sum.elim (fun j => k.val (f (j, 0))) (fun i => k.val i.val)
      invFun := fun g => ⟨fun i => g (collapse (e.symm i)), by
        intro j
        change g (collapse (e.symm (f (j, 0)))) = g (collapse (e.symm (f (j, 1))))
        rw [← eleft j 0, ← eleft j 1, e.symm_apply_apply, e.symm_apply_apply]
        rfl⟩
      left_inv := by
        intro k
        apply Subtype.ext
        funext i
        obtain ⟨x, rfl⟩ := e.surjective i
        change (Sum.elim _ _ (collapse (e.symm (e x)))) = k.val (e x)
        rw [e.symm_apply_apply]
        rcases x with ⟨j, c⟩ | i
        · fin_cases c
          · rfl
          · exact k.prop j
        · rfl
      right_inv := by
        intro g
        funext x
        rcases x with j | i
        · change g (collapse (e.symm (f (j, 0)))) = g (.inl j)
          rw [← eleft, e.symm_apply_apply]
          rfl
        · change g (collapse (e.symm i.val)) = g (.inr i)
          rw [← eright i, e.symm_apply_apply]
          rfl }
  let W : J ⊕ R → Fin 2 → ℝ :=
    Sum.elim (fun j c => w (f (j, 0)) c * w (f (j, 1)) c) (fun i c => w i.val c)
  have hfactor (k : A) : assignmentWeight w k.val = ∏ x, W x (E k x) := by
    unfold assignmentWeight
    calc
      _ = ∏ x : (J × Fin 2) ⊕ R, w (e x) (k.val (e x)) :=
        (e.prod_comp (fun i => w i (k.val i))).symm
      _ = _ := by
        rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type]
        congr 1
        · apply prod_congr rfl
          intro j _
          rw [Fin.prod_univ_two]
          change w (f (j, 0)) (k.val (f (j, 0))) * w (f (j, 1)) (k.val (f (j, 1))) =
            w (f (j, 0)) (k.val (f (j, 0))) * w (f (j, 1)) (k.val (f (j, 0)))
          rw [k.prop j]
  calc
    _ = ∑ k : A, assignmentWeight w k.val := by
      unfold eventMass
      exact sum_subtype _ (by simp) _
    _ = ∑ g : J ⊕ R → Fin 2, ∏ x, W x (g x) := Fintype.sum_equiv E _ _ hfactor
    _ = ∏ x : J ⊕ R, ∑ c : Fin 2, W x c := (Fintype.prod_sum W).symm
    _ = _ := by rw [Fintype.prod_sum_type]; simp [W, hnorm]

#print axioms disjoint_pair_mass
#print axioms exists_avoiding_events

end CirculantRainbow
