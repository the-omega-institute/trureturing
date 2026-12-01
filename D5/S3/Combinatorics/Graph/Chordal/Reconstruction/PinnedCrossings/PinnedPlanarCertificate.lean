/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/PinnedCrossings/PinnedPlanarCertificate
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rational planar template and dual-gap certificate. -/

import D5.S3.Combinatorics.Graph.Chordal.Characterization
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.PinnedCrossings.PinnedEuclideanTemplates
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.PinnedCrossings.PinnedDualFlow
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.NormNum

/-! Omega original.

# Exact planar pinned certificate

The five old vertices form a clique. The fresh vertices 5, 6, and 7 have
earlier-neighbor sets 01234, 0135, and 02345. Gains are rational in
orthonormal coordinates. The seven nonzero flow entries have exact fresh
balance, and rational upper bounds certify every flow norm.
-/

open scoped BigOperators InnerProductSpace
open SimpleGraph.ChordalResidualExtension

namespace SimpleGraph.PinnedEuclidean.Planar

abbrev V := Fin 8
abbrev QVec := Fin 2 → ℚ
abbrev Space := EuclideanSpace ℝ (Fin 2)

def bag : Fin 4 → Finset V :=
  ![{0, 1, 2, 3, 4}, {0, 1, 2, 3, 4, 5}, {0, 1, 3, 5, 6}, {0, 2, 3, 4, 5, 7}]

def graph : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ k : Fin 4, u ∈ bag k ∧ v ∈ bag k
  symm := ⟨fun _ _ h => ⟨h.1.symm, by
    obtain ⟨k, hu, hv⟩ := h.2
    exact ⟨k, hv, hu⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel graph.Adj := fun u v => inferInstanceAs
  (Decidable (u ≠ v ∧ ∃ k : Fin 4, u ∈ bag k ∧ v ∈ bag k))

theorem graph_isPEO : graph.IsPEO (fun v => 7 - v.val) := by
  constructor
  · intro u v h
    apply Fin.ext
    change 7 - u.val = 7 - v.val at h
    have hu := u.isLt
    have hv := v.isLt
    omega
  · change ∀ (v u : V), (7 - v.val < 7 - u.val ∧ graph.Adj v u) →
          ∀ w : V, (7 - v.val < 7 - w.val ∧ graph.Adj v w) → u ≠ w → graph.Adj u w
    decide +kernel

theorem graph_isChordal : graph.IsChordal :=
  SimpleGraph.IsPEO.isChordal graph_isPEO

abbrev old (v : V) : Prop := v.val < 5

def gainRow (u v : V) : Fin 2 → ℤ :=
  match u.val, v.val with
  | 0, 1 => ![533678, 845688]
  | 0, 2 => ![-69314, 997595]
  | 0, 3 => ![-951092, 308908]
  | 0, 4 => ![-681276, 732026]
  | 1, 2 => ![-390444, 491036]
  | 1, 3 => ![-981393, -192010]
  | 1, 4 => ![-951093, 308904]
  | 2, 3 => ![-642257, -766489]
  | 2, 4 => ![-754537, 18171]
  | 3, 4 => ![65085, 997880]
  | 0, 5 => ![-494978, 864273]
  | 0, 6 => ![-198664, 1186204]
  | 0, 7 => ![-522959, 419610]
  | 1, 5 => ![-1034610, 18029]
  | 1, 6 => ![-1266020, -505171]
  | 2, 5 => ![-356355, -1130917]
  | 2, 7 => ![-428248, -439333]
  | 3, 5 => ![928176, 402047]
  | 3, 6 => ![696766, -121153]
  | 3, 7 => ![969763, 951319]
  | 4, 5 => ![867576, -599778]
  | 4, 7 => ![839596, -1044441]
  | 5, 6 => ![767917, -559880]
  | 5, 7 => ![-858152, 112845]
  | _, _ => 0

def qGain (u v : V) : QVec := fun k =>
  if u < v then (99998 / 100000000000 : ℚ) * gainRow u v k
  else -(99998 / 100000000000 : ℚ) * gainRow v u k

/-- Oriented flow, supported only on increasing edges. -/
def flowRow (u v : V) : Fin 2 → ℤ :=
  match u.val, v.val with
  | 0, 6 => ![3534, 151484]
  | 1, 6 => ![-138362, -69978]
  | 2, 5 => ![-22164, -68240]
  | 3, 7 => ![86152, 124652]
  | 4, 7 => ![70840, -137918]
  | 5, 6 => ![134828, -81506]
  | 5, 7 => ![-156992, 13266]
  | _, _ => 0

def qFlow (u v : V) : QVec := fun k => (flowRow u v k : ℚ) / 1000000

def rootRow (u v : V) : ℕ :=
  match u.val, v.val with
  | 0, 6 => 1515252171
  | 1, 6 => 1550514868
  | 2, 5 => 717491498
  | 3, 7 => 1515265265
  | 4, 7 => 1550473487
  | 5, 6 => 1575494133
  | 5, 7 => 1575514990
  | _, _ => 0

def qMass (u v : V) : ℚ := (rootRow u v : ℚ) / 10000000000
def squared (v : QVec) : ℚ := ∑ k, v k ^ 2
def dot (v w : QVec) : ℚ := ∑ k, v k * w k
def qDivergence (u : V) : QVec := ∑ v, (qFlow u v - qFlow v u)
def qNumerator : ℚ := ∑ u, ∑ v, dot (qFlow u v) (qGain u v)
def qMassUpper : ℚ := ∑ u, ∑ v, qMass u v
def qEnergy : ℚ := 5 * ∑ u : Fin 5, squared (qDivergence (u.castLE (by decide)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qGain_skew : ∀ u v : V, qGain v u = -qGain u v := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qOld_cap : ∀ u v : V, old u → old v → squared (qGain u v) ≤ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qTriangle_cap : ∀ u v w : V,
    graph.Adj u v → graph.Adj v w → graph.Adj u w →
      squared (qGain u v + qGain v w - qGain u w) ≤ 1 := by decide +kernel

theorem qFlow_supported : ∀ u v : V, ¬graph.Adj u v → qFlow u v = 0 := by decide +kernel
theorem qFlow_nonold : ∀ u v : V, old u → old v → qFlow u v = 0 := by decide +kernel
theorem qFresh_balance : ∀ u : V, ¬old u → qDivergence u = 0 := by decide +kernel

theorem qMass_nonneg : ∀ u v : V, 0 ≤ qMass u v := by decide +kernel
theorem qMass_squared : ∀ u v : V, squared (qFlow u v) ≤ qMass u v ^ 2 := by decide +kernel

theorem numerator_value : qNumerator = 5828014024838251 / 5000000000000000 := by decide +kernel
theorem massUpper_value : qMassUpper = 2500001603 / 2500000000 := by decide +kernel
theorem energy_value : qEnergy = 1549199437 / 3125000000 := by decide +kernel

theorem finite_copy_comparison :
    (0 : ℚ) < 1 / 100000 ∧
    qEnergy ≤ 1000000000000 * (1 / 100000 : ℚ) ^ 2 ∧
    qNumerator - 1 / 100000 >
      (116557 / 100000 : ℚ) * (qMassUpper + 1 / 100000) := by
  rw [numerator_value, massUpper_value, energy_value]
  norm_num

noncomputable def realVec (v : QVec) : Space := WithLp.toLp 2 (fun k => (v k : ℝ))
noncomputable def gain (u v : V) : Space := realVec (qGain u v)
noncomputable def flow (u v : V) : Space := realVec (qFlow u v)

private theorem realVec_zero : realVec 0 = 0 := by
  ext k
  simp [realVec]

private theorem realVec_add (v w : QVec) : realVec (v + w) = realVec v + realVec w := by
  ext k
  simp [realVec]

private theorem realVec_sub (v w : QVec) : realVec (v - w) = realVec v - realVec w := by
  ext k
  simp [realVec]

theorem realVec_norm_sq (v : QVec) : ‖realVec v‖ ^ 2 = (squared v : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [realVec, squared]

theorem realVec_inner (v w : QVec) : ⟪realVec v, realVec w⟫_ℝ = (dot v w : ℝ) := by
  simp [realVec, dot, PiLp.inner_apply]
  ring

private theorem realVec_norm_le (v : QVec) (R : ℚ) (hR : 0 ≤ R)
    (hv : squared v ≤ R ^ 2) : ‖realVec v‖ ≤ (R : ℝ) := by
  have hvR : (squared v : ℝ) ≤ (R : ℝ) ^ 2 := by exact_mod_cast hv
  have hRR : (0 : ℝ) ≤ R := by exact_mod_cast hR
  rw [← realVec_norm_sq] at hvR
  nlinarith [norm_nonneg (realVec v)]

theorem gain_skew : Skew gain := by
  intro u v
  have h := qGain_skew u v
  ext k
  have hk := congrFun h k
  simpa [gain, realVec] using congrArg (fun r : ℚ => (r : ℝ)) hk

theorem old_edge_cap (u v : V) (hu : old u) (hv : old v) : ‖gain u v‖ ≤ 1 := by
  have h := realVec_norm_le (qGain u v) 1 (by norm_num)
    (by simpa only [one_pow] using qOld_cap u v hu hv)
  simpa only [gain, Rat.cast_one] using h

theorem triangle_cap (u v w : V) (ht : Triangle graph u v w) :
    ‖holonomy gain u v w‖ ≤ 1 := by
  have h := realVec_norm_le (qGain u v + qGain v w - qGain u w) 1 (by norm_num)
    (by simpa only [one_pow] using qTriangle_cap u v w ht.1 ht.2.1 ht.2.2)
  simpa only [realVec_sub, realVec_add, gain, holonomy, Rat.cast_one] using h

theorem flow_supported (u v : V) (h : ¬graph.Adj u v) : flow u v = 0 := by
  rw [flow, qFlow_supported u v h, realVec_zero]

theorem flow_nonold (u v : V) (hu : old u) (hv : old v) : flow u v = 0 := by
  rw [flow, qFlow_nonold u v hu hv, realVec_zero]

theorem flow_divergence (u : V) :
    ∑ v, (flow u v - flow v u) = realVec (qDivergence u) := by
  ext k
  simp [flow, realVec, qDivergence]

theorem flow_fresh_balance (u : V) (hu : ¬old u) :
    ∑ v, (flow u v - flow v u) = 0 := by
  rw [flow_divergence, qFresh_balance u hu, realVec_zero]

theorem flow_pairing :
    (∑ u, ∑ v, ⟪flow u v, gain u v⟫_ℝ) =
      (5828014024838251 / 5000000000000000 : ℝ) := by
  simp only [flow, gain, realVec_inner]
  have h := congrArg (fun r : ℚ => (r : ℝ)) numerator_value
  simpa [qNumerator] using h

theorem flow_mass :
    (∑ u, ∑ v, ‖flow u v‖) ≤ (2500001603 / 2500000000 : ℝ) := by
  calc
    _ ≤ ∑ u : V, ∑ v : V, (qMass u v : ℝ) := by
      apply Finset.sum_le_sum
      intro u _
      apply Finset.sum_le_sum
      intro v _
      exact realVec_norm_le (qFlow u v) (qMass u v)
        (qMass_nonneg u v) (qMass_squared u v)
    _ = _ := by
      have h := congrArg (fun r : ℚ => (r : ℝ)) massUpper_value
      simpa [qMassUpper] using h

theorem flow_energy :
    5 * (∑ u : Fin 5, ‖∑ v : V,
      (flow (u.castLE (by decide)) v - flow v (u.castLE (by decide)))‖ ^ 2) =
      (1549199437 / 3125000000 : ℝ) := by
  simp only [flow_divergence, realVec_norm_sq]
  have h := congrArg (fun r : ℚ => (r : ℝ)) energy_value
  simpa [qEnergy] using h

theorem strict_planar_jung_comparison :
    Real.sqrt (4 / 3 : ℝ) < 116557 / 100000 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4 / 3)
  have hn := Real.sqrt_nonneg (4 / 3 : ℝ)
  nlinarith

/-- The skew continuous-dual flow used by the copying theorem. -/
noncomputable def dualFlow (u v : V) : PinnedFlow.Dual Space :=
  InnerProductSpace.toDualMap ℝ Space (flow u v - flow v u)

theorem dualFlow_skew : Skew dualFlow := by
  intro u v
  have he : flow v u - flow u v = -(flow u v - flow v u) := by abel
  simp only [dualFlow, he, map_neg]

theorem dualFlow_supported : PinnedFlow.Supported graph dualFlow := by
  intro u v huv
  have hvu : ¬graph.Adj v u := fun h => huv h.symm
  simp only [dualFlow, flow_supported u v huv, flow_supported v u hvu,
    sub_self, map_zero]

theorem dualFlow_nonold (u v : V) (hu : old u) (hv : old v) : dualFlow u v = 0 := by
  simp only [dualFlow, flow_nonold u v hu hv, flow_nonold v u hv hu, sub_self, map_zero]

theorem dualFlow_fresh_balance (u : V) (hu : ¬old u) :
    PinnedFlow.divergence dualFlow u = 0 := by
  unfold PinnedFlow.divergence dualFlow
  rw [← map_sum, flow_fresh_balance u hu, map_zero]

theorem dualFlow_pairing :
    PinnedFlow.pairing dualFlow gain = (5828014024838251 / 5000000000000000 : ℝ) := by
  have hrev : (∑ u : V, ∑ v : V, ⟪flow v u, gain u v⟫_ℝ) =
      -(∑ u : V, ∑ v : V, ⟪flow u v, gain u v⟫_ℝ) := by
    calc
      _ = ∑ u : V, ∑ v : V, ⟪flow u v, gain v u⟫_ℝ := Finset.sum_comm
      _ = ∑ u : V, ∑ v : V, -⟪flow u v, gain u v⟫_ℝ := by
        apply Finset.sum_congr rfl
        intro u _
        apply Finset.sum_congr rfl
        intro v _
        rw [gain_skew u v, inner_neg_right]
      _ = _ := by simp only [Finset.sum_neg_distrib]
  unfold PinnedFlow.pairing dualFlow
  simp only [InnerProductSpace.toDualMap_apply_apply, inner_sub_left,
    Finset.sum_sub_distrib, hrev, flow_pairing]
  ring

theorem dualFlow_mass :
    PinnedFlow.mass dualFlow ≤ (2500001603 / 2500000000 : ℝ) := by
  have hb : (∑ u : V, ∑ v : V, ‖dualFlow u v‖) ≤
      2 * (∑ u : V, ∑ v : V, ‖flow u v‖) := by
    calc
      _ = ∑ u : V, ∑ v : V, ‖flow u v - flow v u‖ := by
        simp only [dualFlow, LinearIsometry.norm_map]
      _ ≤ ∑ u : V, ∑ v : V, (‖flow u v‖ + ‖flow v u‖) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => norm_sub_le _ _
      _ = _ := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun u v : V => ‖flow v u‖)]
        ring
  unfold PinnedFlow.mass
  linarith [flow_mass]

theorem dualFlow_mass_pos : 0 < PinnedFlow.mass dualFlow := by
  have hf : flow (0 : V) 6 - flow 6 0 ≠ 0 := by
    intro h
    have hk := congrArg (fun v : Space => v 0) h
    norm_num [flow, realVec, qFlow, flowRow] at hk
  have hn : 0 < ‖dualFlow (0 : V) 6‖ := by
    rw [dualFlow, LinearIsometry.norm_map]
    exact norm_pos_iff.mpr hf
  have hrow : 0 < ∑ v : V, ‖dualFlow (0 : V) v‖ := by
    exact Finset.sum_pos' (fun _ _ => norm_nonneg _) ⟨6, Finset.mem_univ _, hn⟩
  have hsum : 0 < ∑ u : V, ∑ v : V, ‖dualFlow u v‖ := by
    exact Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      ⟨0, Finset.mem_univ _, hrow⟩
  unfold PinnedFlow.mass
  positivity

theorem dualFlow_strict_copy_margin :
    PinnedFlow.pairing dualFlow gain - 1 / 100000 >
      (116557 / 100000 : ℝ) * (PinnedFlow.mass dualFlow + 1 / 100000) := by
  rw [dualFlow_pairing]
  have hm := dualFlow_mass
  linarith


end SimpleGraph.PinnedEuclidean.Planar
