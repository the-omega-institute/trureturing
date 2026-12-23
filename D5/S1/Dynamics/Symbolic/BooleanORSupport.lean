/- GID: D5/S1/Dynamics/Symbolic/BooleanORSupport
   generality: G
   mirror-B: D5/B/S1/Dynamics/Symbolic/BooleanORSupport
   mirror-E: none(waiver:full-shift-support-comparison)
   anchors: []
   utility: none
   digest: Equal-length replacements characterize eventual simulation and bound OR entropy. -/

import D5.S1.Dynamics.Symbolic.MonoidCADichotomyRefutation
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Fintype.Pigeonhole

/-! Boolean join rules on additive supports. The forward implication and entropy
comparison come from trureturing-research #258. The reverse implication uses a
cycle in the finite set of residual sums. -/

set_option autoImplicit false

noncomputable section

namespace D5.S1.Dynamics.Symbolic.BooleanORSupport

open _root_.Dynamics ExpGrowth Filter Function Set
open MonoidCADichotomyRefutation (trace window_basis coverMincard_eq_traceCount)
open scoped Pointwise ENNReal

variable {G : Type} [AddCancelCommMonoid G] [DecidableEq G]

/-- A site is lit if some translate by an offset is lit. -/
def step (S : Finset G) (x : G → Bool) (z : G) : Bool :=
  decide (∃ u ∈ S, x (z + u) = true)

/-- Each new offset can be replaced by a nonempty block of old offsets of
the same length and total displacement. Multiplication of a finite set by a
natural number denotes its iterated Minkowski sum. -/
def Replacements (S T : Finset G) : Prop :=
  ∀ u ∈ T, ∃ k : ℕ, 0 < k ∧ k • u ∈ k • S

/-- After one uniform initial segment, every trajectory follows the old rule. -/
def Simulates (S T : Finset G) : Prop :=
  ∃ k : ℕ, ∀ (n : ℕ) (x : G → Bool), (step T)^[n + k] x = (step S)^[n] ((step T)^[k] x)

private theorem iterate_hit (S : Finset G) (x : G → Bool) (z : G) (n : ℕ) :
    (step S)^[n] x z = true ↔ ∃ u ∈ n • S, x (z + u) = true := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', step, decide_eq_true_eq, succ_nsmul, add_comm (n • S)]
    simp only [ih, Finset.mem_add]
    constructor
    · rintro ⟨a, ha, b, hb, h⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by rwa [← add_assoc]⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, h⟩
      exact ⟨a, ha, b, hb, by rwa [add_assoc]⟩

private theorem powers_mono {S T : Finset G} (h : S ⊆ T) (n : ℕ) :
    n • S ⊆ n • T := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul]
    exact Finset.add_subset_add ih h

private theorem lift_sum {S T : Finset G} (h : S ⊆ T) {u : G} (hu : u ∈ T)
    (n : ℕ) (x : G) (hx : x ∈ (n + 1) • insert u S) :
    x = (n + 1) • u ∨ x ∈ S + n • T := by
  induction n generalizing x with
  | zero =>
    simpa using hx
  | succ n ih =>
    rw [succ_nsmul, Finset.mem_add] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    have hsub : insert u S ⊆ T := Finset.insert_subset hu h
    rcases Finset.mem_insert.mp hz with rfl | hz
    · rcases ih y hy with rfl | hy'
      · left
        rw [succ_nsmul _ (n + 1)]
      · right
        rw [succ_nsmul, ← add_assoc]
        exact Finset.add_mem_add hy' hu
    · right
      rw [add_comm y z]
      exact Finset.add_mem_add hz (powers_mono hsub (n + 1) hy)

private theorem insert_sum (S : Finset G) (u : G) {k : ℕ}
    (h : (k + 1) • u ∈ (k + 1) • S) :
    (k + 1) • insert u S = S + k • insert u S := by
  have hsub : S ⊆ insert u S := Finset.subset_insert _ _
  apply Finset.Subset.antisymm
  · intro x hx
    rcases lift_sum hsub (Finset.mem_insert_self u S) k x hx with rfl | hmem
    · rw [succ_nsmul, add_comm] at h
      exact Finset.add_subset_add (Finset.Subset.refl S) (powers_mono hsub k) h
    · exact hmem
  · rw [succ_nsmul, add_comm (k • insert u S)]
    exact Finset.add_subset_add hsub (Finset.Subset.refl _)

private theorem propagate {S T : Finset G} {k : ℕ} (h : (k + 1) • T = S + k • T)
    (n : ℕ) : (n + k) • T = n • S + k • T := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = n • T + (k + 1) • T := by rw [← add_smul]; congr 1; omega
      _ = S + (n + k) • T := by rw [h, add_smul, add_left_comm]
      _ = _ := by rw [ih, succ_nsmul, ← add_assoc, add_comm S (n • S)]

private theorem sum_exists (S U : Finset G)
    (h : ∀ u ∈ U, ∃ k : ℕ, 0 < k ∧ k • u ∈ k • S) :
    ∃ k : ℕ, (k + 1) • (U ∪ S) = S + k • (U ∪ S) := by
  induction U using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert u U _ ih =>
    obtain ⟨l, hl⟩ := ih (fun v hv => h v (Finset.mem_insert_of_mem hv))
    obtain ⟨k, hk, hu⟩ := h u (Finset.mem_insert_self _ _)
    cases k with
    | zero => omega
    | succ k =>
      have hsub : S ⊆ U ∪ S := Finset.subset_union_right
      have ht := insert_sum (U ∪ S) u (powers_mono hsub (k + 1) hu)
      rw [Finset.insert_union]
      refine ⟨l + k, ?_⟩
      rw [show l + k+1 = l + 1+k by omega, propagate ht (l + 1), propagate ht l, hl, add_assoc]

private theorem simulates_of_sum {S T : Finset G} {k : ℕ} (h : (k + 1) • T = S + k • T) :
    Simulates S T := by
  refine ⟨k, fun n x => ?_⟩
  funext z
  apply Bool.eq_iff_iff.mpr
  rw [iterate_hit, iterate_hit, propagate h]
  simp only [Finset.mem_add, iterate_hit]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, h'⟩
    exact ⟨a, ha, b, hb, by rwa [add_assoc]⟩
  · rintro ⟨a, ha, b, hb, h'⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by rwa [← add_assoc]⟩

private theorem sum_of_simulates {S T : Finset G} (h : Simulates S T) :
    ∃ k : ℕ, (k + 1) • T = S + k • T := by
  obtain ⟨k, h⟩ := h
  refine ⟨k, ?_⟩
  ext u
  let x : G → Bool := fun z => decide (z = u)
  have heq := congrFun (h 1 x) 0
  rw [Nat.add_comm, iterate_one] at heq
  have hit := congrArg (fun b : Bool => b = true) heq
  change ((step T)^[k + 1] x 0 = true) = (step S ((step T)^[k] x) 0 = true) at hit
  rw [iterate_hit, step, decide_eq_true_eq] at hit
  simp only [iterate_hit, zero_add, x, decide_eq_true_eq, exists_eq_right] at hit
  simpa only [Finset.mem_add] using Iff.of_eq hit

private theorem forced_replacement {S T : Finset G} {k : ℕ}
    (h : (k + 1) • T = S + k • T) {u : G} (hu : u ∈ T) :
    ∃ n : ℕ, 0 < n ∧ n • u ∈ n • S := by
  let Q := ↥(k • T)
  have advance (x : Q) : ∃ y : Q, ∃ s ∈ S, (x : G) + u = s + (y : G) := by
    have hx : (x : G) + u ∈ (k + 1) • T := by
      rw [succ_nsmul]
      exact Finset.add_mem_add x.property hu
    rw [h, Finset.mem_add] at hx
    obtain ⟨s, hs, y, hy, he⟩ := hx
    exact ⟨⟨y, hy⟩, s, hs, he.symm⟩
  choose f hf using advance
  have path (y : Q) (n : ℕ) : ∃ a ∈ n • S, (y : G) + n • u = a + (f^[n] y : G) := by
    induction n with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨a, ha, he⟩ := ih
      obtain ⟨s, hs, hs'⟩ := hf (f^[n] y)
      refine ⟨a + s, ?_, ?_⟩
      · rw [succ_nsmul]
        exact Finset.add_mem_add ha hs
      · rw [succ_nsmul, ← add_assoc, he, add_assoc, hs', ← add_assoc, iterate_succ_apply']
  let x : Q := ⟨k • u, Finset.nsmul_mem_nsmul hu⟩
  have cycle (i j : ℕ) (hij : i < j) (he : f^[i] x = f^[j] x) :
      ∃ n : ℕ, 0 < n ∧ n • u ∈ n • S := by
    obtain ⟨a, ha, hs⟩ := path (f^[i] x) (j - i)
    rw [← iterate_add_apply, Nat.sub_add_cancel hij.le, ← he, add_comm a] at hs
    exact ⟨j - i, by omega, (add_left_cancel hs).symm ▸ ha⟩
  obtain ⟨i, j, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] x)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact cycle i j hlt he
  · exact cycle j i hlt he.symm

/-- On nested supports, eventual simulation holds exactly for insertions that
admit finite equal-length replacements. The reverse direction only needs cancellation. -/
theorem simulation_iff (S T : Finset G) (hST : S ⊆ T) :
    Simulates S T ↔ Replacements S T := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := sum_of_simulates h
    exact fun _ hu => forced_replacement hk hu
  · intro h
    obtain ⟨k, hk⟩ := sum_exists S T h
    rw [Finset.union_eq_left.mpr hST] at hk
    exact simulates_of_sum hk

private theorem trace_bound {I : Type} (F H : (I → Bool) → (I → Bool))
    (k : ℕ) (h : ∀ (n : ℕ) (x : I → Bool), H^[n + k] x = F^[n] (H^[k] x))
    (W : Finset I) (n : ℕ) :
    Nat.card (range (trace H W n)) ≤
      Nat.card (Fin k × W → Bool) * Nat.card (range (trace F W n)) := by
  classical
  let A := range (trace H W n)
  let B := range (trace F W n)
  let code : A → (Fin k × W → Bool) × B := fun t =>
    (trace H W k t.property.choose,
      ⟨trace F W n (H^[k] t.property.choose), mem_range_self _⟩)
  have hinj : Injective code := by
    intro t u he
    apply Subtype.ext
    rw [← t.property.choose_spec, ← u.property.choose_spec]
    funext p
    by_cases hp : p.1.val < k
    · exact congrFun (congrArg Prod.fst he) (⟨p.1.val, hp⟩, p.2)
    · let j : Fin n := ⟨p.1.val - k, lt_of_le_of_lt (Nat.sub_le _ _) p.1.isLt⟩
      have eq := congrFun (congrArg (fun q => q.2.val) he) (j, p.2)
      change F^[j.val] (H^[k] t.property.choose) p.2.val =
        F^[j.val] (H^[k] u.property.choose) p.2.val at eq
      rw [← h, ← h, show j.val + k = p.1.val from Nat.sub_add_cancel (le_of_not_gt hp)] at eq
      exact eq
  simpa only [Nat.card_prod] using Nat.card_le_card_of_injective code hinj

/-- Eventual agreement of trajectories gives an entropy comparison without
any continuity assumption, even on an infinite index set. -/
theorem entropy_of_tail {I : Type} (F H : (I → Bool) → (I → Bool))
    (k : ℕ) (h : ∀ (n : ℕ) (x : I → Bool), H^[n + k] x = F^[n] (H^[k] x)) :
    coverEntropy H univ ≤ coverEntropy F univ := by
  rw [coverEntropy_eq_iSup_basis (window_basis I Bool)]
  refine iSup₂_le fun W _ => ?_
  refine le_trans ?_ (coverEntropyEntourage_le_coverEntropy F univ
    ((window_basis I Bool).mem_of_mem (i := W) trivial))
  unfold coverEntropyEntourage
  apply expGrowthSup_le_of_eventually_le (b := (Nat.card (Fin k × W → Bool) : ℝ≥0∞))
    (by simp)
  refine Eventually.of_forall fun n => ?_
  rw [coverMincard_eq_traceCount, coverMincard_eq_traceCount, ENat.toENNReal_coe,
    ENat.toENNReal_coe]
  exact_mod_cast trace_bound F H k h W n

/-- Enlarging a support by replaceable offsets cannot increase entropy. -/
theorem result (S T : Finset G) (hST : S ⊆ T) (h : Replacements S T) :
    coverEntropy (step T) univ ≤ coverEntropy (step S) univ := by
  obtain ⟨k, hk⟩ := (simulation_iff S T hST).mpr h
  exact entropy_of_tail _ _ k hk

end D5.S1.Dynamics.Symbolic.BooleanORSupport
