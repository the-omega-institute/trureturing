/- GID: D5/S3/Topology/QuasiMetric/AgyingiGaba82
   generality: G
   mirror-B: D5/B/S3/Topology/QuasiMetric/AgyingiGaba82
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An asymmetric cube realizes every ordinal as a first fixed stage. -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Order.TransfiniteIteration
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Tactic.Linarith

/-! The interval cube in Agyingi–Gaba, arXiv:2611.32417v1, §2 and Problem 8.2. -/

noncomputable section

universe u v

namespace D5.S3.Topology.QuasiMetric.AgyingiGaba82

abbrev UnitI := Set.Icc (0 : ℝ) 1
local instance : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩

abbrev Index (α : Ordinal.{u}) := Set.Iio α
abbrev Cube (K : Type u) := K → UnitI

/-- The supremum after adjoining zero, also defined when the family is empty. -/
private def sup₀ {K : Type u} (f : K → ℝ) : ℝ :=
  sSup (insert 0 (Set.range f))

private theorem sup₀_le {K : Type u} {f : K → ℝ} {b : ℝ} (hb : 0 ≤ b) (hf : ∀ i, f i ≤ b) :
    sup₀ f ≤ b := by
  change sSup (insert 0 (Set.range f)) ≤ b
  apply csSup_le ⟨0, Set.mem_insert _ _⟩
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl | hz
  · exact hb
  · obtain ⟨i, rfl⟩ := hz
    exact hf i

private theorem le_sup₀ {K : Type u} {f : K → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ i, f i ≤ b) : ∀ z ∈ insert 0 (Set.range f), z ≤ sup₀ f := by
  intro z hz
  change z ≤ sSup (insert 0 (Set.range f))
  refine le_csSup ⟨b, ?_⟩ hz
  intro w hw
  rcases Set.mem_insert_iff.mp hw with rfl | hw
  · exact hb
  · obtain ⟨i, rfl⟩ := hw
    exact hf i

private theorem sup₀_nonneg {K : Type u} {f : K → ℝ} {b : ℝ} (hb : 0 ≤ b) (hf : ∀ i, f i ≤ b) :
    0 ≤ sup₀ f :=
  le_sup₀ hb hf _ (Set.mem_insert _ _)

private def positiveDiff {K : Type u} (x y : Cube K) (i : K) : ℝ :=
  max ((x i : ℝ) - (y i : ℝ)) 0

private theorem positiveDiff_le_one {K : Type u} (x y : Cube K) (i : K) :
    positiveDiff x y i ≤ 1 := by
  change max ((x i : ℝ) - (y i : ℝ)) 0 ≤ 1
  refine max_le_iff.mpr ⟨?_, zero_le_one⟩
  linarith only [(x i).property.2, (y i).property.1]

def d {K : Type u} (x y : Cube K) : ℝ := sup₀ (positiveDiff x y)

private theorem d_nonneg {K : Type u} (x y : Cube K) : 0 ≤ d x y :=
  sup₀_nonneg zero_le_one (positiveDiff_le_one x y)

private theorem d_bounded {K : Type u} (x y : Cube K) : d x y ≤ 1 :=
  sup₀_le zero_le_one (positiveDiff_le_one x y)

private theorem sub_le_d {K : Type u} (x y : Cube K) (i : K) :
    (x i : ℝ) - (y i : ℝ) ≤ d x y :=
  (le_max_left _ _).trans
    (le_sup₀ zero_le_one (positiveDiff_le_one x y) _
      (Set.mem_insert_of_mem _ ⟨i, rfl⟩))

private theorem d_le {K : Type u} (x y : Cube K) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, (x i : ℝ) - (y i : ℝ) ≤ r) : d x y ≤ r :=
  sup₀_le hr (fun i => max_le_iff.mpr ⟨h i, hr⟩)

private theorem d_eq_zero_iff {K : Type u} (x y : Cube K) : d x y = 0 ↔ x ≤ y := by
  constructor
  · intro h i
    change (x i : ℝ) ≤ (y i : ℝ)
    apply sub_nonpos.mp
    calc
      (x i : ℝ) - (y i : ℝ) ≤ d x y := sub_le_d x y i
      _ = 0 := h
  · intro h
    exact le_antisymm (d_le x y le_rfl (fun i => sub_nonpos.mpr (h i))) (d_nonneg x y)

private theorem d_refl {K : Type u} (x : Cube K) : d x x = 0 :=
  (d_eq_zero_iff x x).mpr le_rfl

private theorem d_T0 {K : Type u} (x y : Cube K) (hxy : d x y = 0) (hyx : d y x = 0) : x = y :=
  le_antisymm ((d_eq_zero_iff x y).mp hxy) ((d_eq_zero_iff y x).mp hyx)

private theorem d_triangle {K : Type u} (x y z : Cube K) : d x z ≤ d x y + d y z := by
  refine d_le x z (add_nonneg (d_nonneg x y) (d_nonneg y z)) ?_
  intro i
  linarith only [sub_le_d x y i, sub_le_d y z i]

private def lowerEnvelope {K : Type u} {J : Type v} (x : J → Cube K) (r : J → ℝ)
    (hr : ∀ j, 0 ≤ r j) : Cube K :=
  fun i => ⟨sup₀ (fun j => (x j i : ℝ) - r j), by
    have h : ∀ j, (x j i : ℝ) - r j ≤ 1 := by
      intro j
      linarith only [(x j i).property.2, hr j]
    exact ⟨sup₀_nonneg zero_le_one h, sup₀_le zero_le_one h⟩⟩

/-- Real, independently indexed nonnegative radii, including the empty family. -/
private theorem qHyperconvex {K : Type u} {J : Type v} (x : J → Cube K) (r s : J → ℝ)
    (hr : ∀ j, 0 ≤ r j) (hs : ∀ j, 0 ≤ s j)
    (h : ∀ j k, d (x j) (x k) ≤ r j + s k) :
    ∀ j, d (x j) (lowerEnvelope x r hr) ≤ r j ∧ d (lowerEnvelope x r hr) (x j) ≤ s j := by
  intro j
  constructor
  · refine d_le _ _ (hr j) (fun i => ?_)
    have hbound : ∀ k, (x k i : ℝ) - r k ≤ 1 := by
      intro k
      linarith only [(x k i).property.2, hr k]
    have hl := le_sup₀ zero_le_one hbound ((x j i : ℝ) - r j)
      (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
    change (x j i : ℝ) - sup₀ (fun k => (x k i : ℝ) - r k) ≤ r j
    linarith only [hl]
  · refine d_le _ _ (hs j) (fun i => ?_)
    have hu : sup₀ (fun k => (x k i : ℝ) - r k) ≤ (x j i : ℝ) + s j := by
      refine sup₀_le (add_nonneg (x j i).property.1 (hs j)) (fun k => ?_)
      linarith only [(sub_le_d (x k) (x j) i).trans (h k j)]
    change sup₀ (fun k => (x k i : ℝ) - r k) - (x j i : ℝ) ≤ s j
    linarith only [hu]

def step (α : Ordinal.{u}) (x : Cube (Index α)) : Cube (Index α) :=
  fun β => ⨅ γ : {γ : Index α // γ.val < β.val}, x γ.val

/-- The same estimate works for every ordered pair, including incomparable inputs. -/
private theorem step_nonexpansive (α : Ordinal.{u}) (x y : Cube (Index α)) :
    d (step α x) (step α y) ≤ d x y := by
  refine d_le _ _ (d_nonneg x y) (fun β => ?_)
  let l : UnitI := ⟨max ((step α x β : ℝ) - d x y) 0, by
    refine ⟨le_max_right _ _, max_le_iff.mpr ⟨?_, zero_le_one⟩⟩
    linarith only [(step α x β).property.2, d_nonneg x y]⟩
  have hl : l ≤ step α y β := by
    change l ≤ ⨅ γ : {γ : Index α // γ.val < β.val}, y γ.val
    apply le_iInf
    intro γ
    have hpred : step α x β ≤ x γ.val := iInf_le
      (fun p : {p : Index α // p.val < β.val} => x p.val) γ
    have hpred' : (step α x β : ℝ) ≤ (x γ.val : ℝ) := hpred
    change max ((step α x β : ℝ) - d x y) 0 ≤ (y γ.val : ℝ)
    refine max_le_iff.mpr ⟨?_, (y γ.val).property.1⟩
    linarith only [hpred', sub_le_d x y γ.val]
  have hmax : max ((step α x β : ℝ) - d x y) 0 ≤ (step α y β : ℝ) := hl
  linarith only [(le_max_left _ _).trans hmax]

private def indicator (α j : Ordinal.{u}) : Cube (Index α) :=
  fun β => if β.val < j then ⊤ else ⊥

private theorem indicator_zero (α : Ordinal.{u}) : indicator α 0 = ⊥ := by
  funext β
  have h : ¬ β.val < (0 : Ordinal.{u}) := not_lt_of_ge (bot_le (α := Ordinal.{u}))
  change (if β.val < 0 then (⊤ : UnitI) else ⊥) = ⊥
  exact ite_eq_right h

private theorem indicator_eq_top (α j : Ordinal.{u}) (h : α ≤ j) : indicator α j = ⊤ := by
  funext β
  change (if β.val < j then (⊤ : UnitI) else ⊥) = ⊤
  exact ite_eq_left (β.property.trans_le h)

private theorem step_indicator (α j : Ordinal.{u}) :
    step α (indicator α j) = indicator α (Order.succ j) := by
  funext β
  change (⨅ γ : {γ : Index α // γ.val < β.val}, indicator α j γ.val) =
    (if β.val < Order.succ j then (⊤ : UnitI) else ⊥)
  by_cases h : β.val ≤ j
  · rw [ite_eq_left (Order.lt_succ_iff.mpr h)]
    apply top_unique
    apply le_iInf
    intro γ
    rw [indicator, ite_eq_left (γ.property.trans_le h)]
  · rw [ite_eq_right (fun h' => h (Order.lt_succ_iff.mp h'))]
    have hj : j < β.val := lt_of_not_ge h
    let γ : Index α := ⟨j, hj.trans β.property⟩
    apply bot_unique
    refine (iInf_le (fun p : {p : Index α // p.val < β.val} => indicator α j p.val)
      ⟨γ, hj⟩).trans ?_
    have hγ : ¬ γ.val < j := lt_irrefl j
    rw [indicator, ite_eq_right hγ]

private theorem indicator_limit (α j : Ordinal.{u}) (hj : Order.IsSuccLimit j) :
    (⨆ k : Set.Iio j, indicator α k.val) = indicator α j := by
  funext β
  rw [iSup_apply]
  change (⨆ k : Set.Iio j, indicator α k.val β) =
    (if β.val < j then (⊤ : UnitI) else ⊥)
  by_cases h : β.val < j
  · rw [ite_eq_left h]
    let k : Set.Iio j := ⟨Order.succ β.val, hj.succ_lt h⟩
    have hk : β.val < k.val := Order.lt_succ β.val
    apply top_unique
    calc
      (⊤ : UnitI) = indicator α k.val β := (ite_eq_left hk).symm
      _ ≤ ⨆ l : Set.Iio j, indicator α l.val β :=
        le_iSup (fun l : Set.Iio j => indicator α l.val β) k
  · rw [ite_eq_right h]
    apply bot_unique
    apply iSup_le
    intro k
    have hk : ¬ β.val < k.val := fun h' => h (h'.trans k.property)
    rw [indicator, ite_eq_right hk]

/-- The library's transfinite iteration, started at the specialization-order bottom. -/
def orbit (α j : Ordinal.{u}) : Cube (Index α) :=
  transfiniteIterate (step α) j ⊥

private theorem orbit_zero (α : Ordinal.{u}) : orbit α 0 = ⊥ :=
  transfiniteIterate_bot (step α) _

private theorem orbit_succ (α j : Ordinal.{u}) : orbit α (Order.succ j) = step α (orbit α j) := by
  apply transfiniteIterate_succ
  exact not_isMax j

private theorem orbit_limit (α j : Ordinal.{u}) (hj : Order.IsSuccLimit j) :
    orbit α j = ⨆ k : Set.Iio j, orbit α k.val :=
  transfiniteIterate_limit (step α) _ j hj

private theorem orbit_indicator (α j : Ordinal.{u}) : orbit α j = indicator α j := by
  induction j using Ordinal.limitRecOn with
  | zero => rw [orbit_zero, indicator_zero]
  | add_one j ih =>
    rw [← Order.succ_eq_add_one, orbit_succ, ih, step_indicator]
  | limit j hj ih =>
    rw [orbit_limit α j hj, ← indicator_limit α j hj]
    exact congrArg iSup (funext (fun k : Set.Iio j => ih k.val k.property))

private theorem orbit_coord (α j : Ordinal.{u}) (β : Index α) :
    (orbit α j β : ℝ) = if β.val < j then 1 else 0 := by
  rw [orbit_indicator]
  by_cases h : β.val < j
  · have ht : indicator α j β = (⊤ : UnitI) := ite_eq_left h
    calc
      (indicator α j β : ℝ) = 1 :=
        congrArg (fun t : UnitI => (t : ℝ)) ht
      _ = (if β.val < j then (1 : ℝ) else 0) := (ite_eq_left h).symm
  · have hb : indicator α j β = (⊥ : UnitI) := ite_eq_right h
    calc
      (indicator α j β : ℝ) = 0 :=
        congrArg (fun t : UnitI => (t : ℝ)) hb
      _ = (if β.val < j then (1 : ℝ) else 0) := (ite_eq_right h).symm

private theorem orbit_fixed_iff (α j : Ordinal.{u}) : step α (orbit α j) = orbit α j ↔ α ≤ j := by
  constructor
  · intro h
    by_cases hj : α ≤ j
    · exact hj
    exfalso
    let β : Index α := ⟨j, lt_of_not_ge hj⟩
    have he := congrArg (fun x : Cube (Index α) => (x β : ℝ)) h
    change (step α (orbit α j) β : ℝ) = (orbit α j β : ℝ) at he
    have hsucc : β.val < Order.succ j := Order.lt_succ j
    have hself : ¬ β.val < j := lt_irrefl j
    have hl := orbit_coord α (Order.succ j) β
    have hr := orbit_coord α j β
    rw [ite_eq_left hsucc] at hl
    rw [ite_eq_right hself] at hr
    rw [← orbit_succ α j, hl, hr] at he
    exact (one_ne_zero : (1 : ℝ) ≠ 0) he
  · intro h
    rw [orbit_indicator, step_indicator,
      indicator_eq_top α (Order.succ j) (h.trans (Order.le_succ j)),
      indicator_eq_top α j h]

/-- All clauses of Problem 8.2 on the specified cube, at each ordinal universe. -/
theorem problem8_2 (α : Ordinal.{u}) :
    (∀ x y : Cube (Index α), 0 ≤ d x y ∧ d x y ≤ 1 ∧ (d x y = 0 ↔ x ≤ y)) ∧
    (∀ x : Cube (Index α), d x x = 0) ∧
    (∀ x y z : Cube (Index α), d x z ≤ d x y + d y z) ∧
    (∀ x y : Cube (Index α), d x y = 0 → d y x = 0 → x = y) ∧
    (∀ (J : Type v) (x : J → Cube (Index α)) (r s : J → ℝ),
      (∀ j, 0 ≤ r j) → (∀ j, 0 ≤ s j) → (∀ j k, d (x j) (x k) ≤ r j + s k) →
        ∃ z : Cube (Index α), ∀ j, d (x j) z ≤ r j ∧ d z (x j) ≤ s j) ∧
    (∀ x y : Cube (Index α), d (step α x) (step α y) ≤ d x y) ∧
    orbit α 0 = ⊥ ∧
    (∀ j : Ordinal.{u}, orbit α (Order.succ j) = step α (orbit α j)) ∧
    (∀ j : Ordinal.{u}, Order.IsSuccLimit j → orbit α j = ⨆ k : Set.Iio j, orbit α k.val) ∧
    (∀ j : Ordinal.{u}, (step α (orbit α j) = orbit α j ↔ α ≤ j)) ∧
    (∀ (j : Ordinal.{u}) (β : Index α), (orbit α j β : ℝ) = if β.val < j then 1 else 0) := by
  refine ⟨fun x y => ⟨d_nonneg x y, d_bounded x y, d_eq_zero_iff x y⟩,
    d_refl, d_triangle, d_T0, ?_, step_nonexpansive α, orbit_zero α,
    orbit_succ α, orbit_limit α, orbit_fixed_iff α, orbit_coord α⟩
  intro J x r s hr hs h
  exact ⟨lowerEnvelope x r hr, qHyperconvex x r s hr hs h⟩

end D5.S3.Topology.QuasiMetric.AgyingiGaba82
