/- GID: D5/S3/Combinatorics/NonBacktracking/TailHittingTime
   generality: G
   mirror-B: D5/B/S3/Combinatorics/NonBacktracking/TailHittingTime
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Equality of the two vertex Kemeny constants forces locally uniform positive return times. -/

import OmegaBuild.Commands
import D5.S3.Estimation.SequentialDecisionRisk.FiniteMarkovEverHit
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

compile_only_with_mathlib

open scoped BigOperators Topology Classical
open Filter Matrix
open D5.S3.Estimation.SequentialDecisionRisk.FiniteMarkovEverHit

namespace D5.S3.Combinatorics.NonBacktracking.TailHittingTime

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The uniform transition to a dart with compatible tail, excluding the reverse dart. -/
noncomputable def transition : Matrix G.Dart G.Dart ℝ := fun a b =>
  if a.snd = b.fst ∧ b ≠ a.symm then 1 / ((G.degree a.snd : ℝ) - 1) else 0

omit [DecidableEq V] in
private theorem excess_pos (hd : ∀ v, 2 ≤ G.degree v) (v : V) :
    0 < (G.degree v : ℝ) - 1 := by
  have hv : (2 : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast hd v
  linarith

private theorem transition_nonneg (hd : ∀ v, 2 ≤ G.degree v) (a b : G.Dart) :
    0 ≤ transition G a b := by
  unfold transition
  split
  · exact (one_div_pos.mpr (excess_pos G hd a.snd)).le
  · exact le_rfl

private def successors (a : G.Dart) : Finset G.Dart :=
  ({b : G.Dart | b.fst = a.snd} : Finset _).erase a.symm

private theorem mem_successors {a b : G.Dart} :
    b ∈ successors G a ↔ a.snd = b.fst ∧ b ≠ a.symm := by
  simp [successors, eq_comm (a := b.fst), and_comm]

private theorem successors_card (a : G.Dart) :
    (successors G a).card + 1 = G.degree a.snd := by
  rw [successors, Finset.card_erase_add_one, SimpleGraph.dart_fst_fiber_card_eq_degree]
  simp

private theorem row_sum (hd : ∀ v, 2 ≤ G.degree v) (a : G.Dart) :
    ∑ b, transition G a b = 1 := by
  have hc : ((successors G a).card : ℝ) + 1 = G.degree a.snd := by
    exact_mod_cast successors_card G a
  calc
    _ = ∑ b : G.Dart, if b ∈ successors G a then 1 / ((G.degree a.snd : ℝ) - 1) else 0 :=
      Finset.sum_congr rfl (fun b _ => by simp [transition, mem_successors])
    _ = ∑ b ∈ successors G a, 1 / ((G.degree a.snd : ℝ) - 1) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = 1 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [show ((successors G a).card : ℝ) = G.degree a.snd - 1 by linarith]
      exact mul_one_div_cancel (ne_of_gt (excess_pos G hd a.snd))

private theorem transition_reverse (a b : G.Dart) :
    transition G a b = transition G b.symm a.symm := by
  change (if a.snd = b.fst ∧ b ≠ a.symm then 1 / ((G.degree a.snd : ℝ) - 1) else 0) =
    (if b.fst = a.snd ∧ a.symm ≠ b.symm.symm then 1 / ((G.degree b.fst : ℝ) - 1) else 0)
  by_cases h : a.snd = b.fst
  · by_cases hr : b = a.symm
    · have he : a.symm = b.symm.symm := hr.symm.trans b.symm_symm.symm
      rw [ite_eq_right (fun ht => ht.2 hr), ite_eq_right (fun ht => ht.2 he)]
    · have he : a.symm ≠ b.symm.symm := fun he => hr (b.symm_symm.symm.trans he.symm)
      rw [ite_eq_left ⟨h, hr⟩, ite_eq_left ⟨h.symm, he⟩]
      exact congrArg (fun v => 1 / ((G.degree v : ℝ) - 1)) h
  · rw [ite_eq_right (fun ht => h ht.1), ite_eq_right (fun ht => h ht.1.symm)]

private theorem col_sum (hd : ∀ v, 2 ≤ G.degree v) (b : G.Dart) :
    ∑ a, transition G a b = 1 := by
  let reverse : Equiv.Perm G.Dart := SimpleGraph.Dart.symm_involutive.toPerm _
  calc
    (∑ a : G.Dart, transition G a b) = ∑ a : G.Dart, transition G b.symm a.symm :=
      Finset.sum_congr rfl (fun a _ => transition_reverse G a b)
    _ = ∑ a : G.Dart, transition G b.symm a :=
      Fintype.sum_equiv reverse (fun a => transition G b.symm a.symm)
        (fun a => transition G b.symm a) (fun _ => rfl)
    _ = 1 := row_sum G hd b.symm

private theorem energy (hd : ∀ v, 2 ≤ G.degree v) (x : G.Dart → ℝ) :
    ∑ a, x a * (x a - ∑ b, transition G a b * x b) =
      (∑ a, ∑ b, transition G a b * (x a - x b) ^ 2) / 2 := by
  have hleft : (∑ a, ∑ b, transition G a b * x a ^ 2) = ∑ a, x a ^ 2 := by
    simp_rw [← Finset.sum_mul, row_sum G hd, one_mul]
  have hright : (∑ a, ∑ b, transition G a b * x b ^ 2) = ∑ a, x a ^ 2 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, col_sum G hd, one_mul]
  have hcross : (∑ a, ∑ b, transition G a b * (2 * x a * x b)) =
      2 * ∑ a, x a * ∑ b, transition G a b * x b := by
    simp only [Finset.mul_sum]
    congr 1
    ext a
    congr 1
    ext b
    ring
  simp_rw [show ∀ a b : G.Dart, transition G a b * (x a - x b) ^ 2 =
    transition G a b * x a ^ 2 + transition G a b * x b ^ 2 -
      transition G a b * (2 * x a * x b) from fun a b => by ring,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, hleft, hright, hcross,
    mul_sub, ← pow_two, Finset.sum_sub_distrib]
  ring

private theorem same_of_zero_energy (hd : ∀ v, 2 ≤ G.degree v) (x : G.Dart → ℝ)
    (hz : (∑ a, ∑ b, transition G a b * (x a - x b) ^ 2) = 0)
    {a b : G.Dart} (hab : b ∈ successors G a) : x a = x b := by
  have hn (i j : G.Dart) : 0 ≤ transition G i j * (x i - x j) ^ 2 :=
    mul_nonneg (transition_nonneg G hd i j) (sq_nonneg _)
  have ha := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg (fun j _ => hn i j))).mp hz a (Finset.mem_univ _)
  have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn a j)).mp ha b (Finset.mem_univ _)
  have hp : 0 < transition G a b := by
    change 0 < if a.snd = b.fst ∧ b ≠ a.symm then 1 / ((G.degree a.snd : ℝ) - 1) else 0
    rw [ite_eq_left ((mem_successors G).mp hab)]
    exact one_div_pos.mpr (excess_pos G hd a.snd)
  rcases mul_eq_zero.mp hb with h | h
  · exact (hp.ne' h).elim
  · exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp h)

/-- Move a prescribed value along an undirected graph walk using equality along
positive transitions in either direction. -/
private theorem value_reaches_tail (hd : ∀ v, 2 ≤ G.degree v) (x : G.Dart → ℝ)
    (hstep : ∀ {a b : G.Dart}, b ∈ successors G a → x a = x b)
    {u v : V} (p : G.Walk u v) (a : G.Dart) (ha : a.fst = u) :
    ∃ b : G.Dart, b.fst = v ∧ x a = x b := by
  induction p generalizing a with
  | nil => exact ⟨a, ha, rfl⟩
  | @cons u w v huw p ih =>
    let c : G.Dart := ⟨(w, u), huw.symm⟩
    by_cases hac : a = c.symm
    · have hpos : 0 < (successors G a).card := by
        have hc := successors_card G a
        have hdeg := hd a.snd
        omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
      obtain ⟨d, hdv, hxd⟩ := ih b (((mem_successors G).mp hb).1.symm.trans
        (show a.snd = w from congrArg (fun d : G.Dart => d.snd) hac))
      exact ⟨d, hdv, (hstep hb).trans hxd⟩
    · have hb : a ∈ successors G c := (mem_successors G).mpr ⟨ha.symm, hac⟩
      obtain ⟨d, hdv, hxd⟩ := ih c rfl
      exact ⟨d, hdv, (hstep hb).symm.trans hxd⟩

/-- The first time with tail v, censored at the number of future transitions. -/
def firstTail (v : V) : (n : ℕ) → G.Dart → Future G.Dart n → ℕ
  | 0 => fun _ _ => 0
  | n + 1 => fun a p => if a.fst = v then 0 else firstTail v n p.1 p.2 + 1

/-- The expectation of the censored first tail visit, summed over all finite futures. -/
noncomputable def truncatedMean (v : V) (n : ℕ) (a : G.Dart) : ℝ :=
  ∑ p, futureMass (transition G) n a p * (firstTail G v n a p : ℝ)

/-- The mean first tail visit including time zero, via increasing finite truncations. -/
noncomputable def hittingTime (v : V) (a : G.Dart) : ℝ :=
  ⨆ n, truncatedMean G v n a

/-- The expected censored waiting time after requiring one transition. When the starting
tail equals the target, this censors the first positive return at horizon `n + 1`. -/
noncomputable def truncatedReturnMean (v : V) (n : ℕ) (a : G.Dart) : ℝ :=
  ∑ p : G.Dart × Future G.Dart n, futureMass (transition G) (n + 1) a p *
    (1 + (firstTail G v n p.1 p.2 : ℝ))

/-- Expected time to visit the target at a strictly positive time. On the target fibre
this is the conditional mean return given the chosen first dart. -/
noncomputable def returnTime (v : V) (a : G.Dart) : ℝ :=
  1 + ∑ b, transition G a b * hittingTime G v b

/-- The indicator of the complement of the target's outgoing dart fibre. -/
noncomputable def outside (v : V) (a : G.Dart) : ℝ := if a.fst = v then 0 else 1

/-- Identity minus the transition matrix with its target-fibre rows killed. -/
noncomputable def dirichlet (v : V) : Matrix G.Dart G.Dart ℝ :=
  1 - diagonal (outside G v) * transition G

private theorem dirichlet_apply (v : V) (x : G.Dart → ℝ) (a : G.Dart) :
    (dirichlet G v *ᵥ x) a = x a - outside G v a * ∑ b, transition G a b * x b := by
  rw [dirichlet, Matrix.sub_mulVec, one_mulVec, ← mulVec_mulVec]
  rw [Pi.sub_apply, mulVec_diagonal]
  rfl

private theorem dirichlet_injective (hc : G.Connected) (hd : ∀ v, 2 ≤ G.degree v) (v : V) :
    Function.Injective ((dirichlet G v) *ᵥ ·) := by
  intro x y hxy
  change dirichlet G v *ᵥ x = dirichlet G v *ᵥ y at hxy
  suffices hzero : ∀ z : G.Dart → ℝ, dirichlet G v *ᵥ z = 0 → z = 0 by
    apply sub_eq_zero.mp
    apply hzero
    rw [Matrix.mulVec_sub, hxy, sub_self]
  intro z hz
  have heq (a : G.Dart) :
      z a - outside G v a * ∑ b, transition G a b * z b = 0 := by
    rw [← dirichlet_apply, hz]
    rfl
  have hboundary (a : G.Dart) (ha : a.fst = v) : z a = 0 := by
    simpa [outside, ha] using heq a
  have hprod (a : G.Dart) : z a * (z a - ∑ b, transition G a b * z b) = 0 := by
    by_cases ha : a.fst = v
    · simp [hboundary a ha]
    · have hh := heq a
      simp only [outside, ite_eq_right ha, one_mul] at hh
      rw [hh, mul_zero]
  have henergy := energy G hd z
  simp_rw [hprod, Finset.sum_const_zero] at henergy
  have hs : (∑ a, ∑ b, transition G a b * (z a - z b) ^ 2) = 0 := by linarith
  funext a
  obtain ⟨p⟩ := hc a.fst v
  obtain ⟨b, hb, hab⟩ := value_reaches_tail G hd z (same_of_zero_energy G hd z hs) p a rfl
  exact hab.trans (hboundary b hb)

private theorem return_recurrence (hd : ∀ v, 2 ≤ G.degree v) (v : V) (n : ℕ) (a : G.Dart) :
    truncatedReturnMean G v n a = 1 + ∑ b, transition G a b * truncatedMean G v n b := by
  unfold truncatedReturnMean
  simp_rw [futureMass, Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum, mul_add,
    Finset.sum_add_distrib, mul_one, future_mass_sum (transition G) (row_sum G hd)]
  change (∑ b, transition G a b * (1 + truncatedMean G v n b)) = _
  simp_rw [mul_add, mul_one, Finset.sum_add_distrib, row_sum G hd]

private theorem truncated_succ (hd : ∀ v, 2 ≤ G.degree v) (v : V) (n : ℕ) (a : G.Dart) :
    truncatedMean G v (n + 1) a =
      outside G v a * (1 + ∑ b, transition G a b * truncatedMean G v n b) := by
  rw [← return_recurrence G hd]
  by_cases ha : a.fst = v
  · simp [truncatedMean, firstTail, outside, ha]
  · change (∑ p : G.Dart × Future G.Dart n,
        futureMass (transition G) (n + 1) a p * (firstTail G v (n + 1) a p : ℝ)) = _
    simp only [firstTail, ite_eq_right ha, Nat.cast_add, Nat.cast_one, outside, one_mul,
      truncatedReturnMean, add_comm (b := (1 : ℝ))]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem outside_nonneg (v : V) (a : G.Dart) : 0 ≤ outside G v a := by
  unfold outside
  split <;> norm_num

/-- The path-based mean is finite and is the unique solution of the killed
system. The stochastic energy identity applies to every real dart function. -/
theorem hitting_time_dirichlet (hc : G.Connected) (hd : ∀ v, 2 ≤ G.degree v) (v : V) :
    IsUnit (dirichlet G v).det ∧
    (∀ a, Tendsto (fun n => truncatedMean G v n a) atTop (𝓝 (hittingTime G v a))) ∧
    (∀ a, 0 ≤ hittingTime G v a) ∧
    dirichlet G v *ᵥ hittingTime G v = outside G v ∧
    hittingTime G v = (dirichlet G v)⁻¹ *ᵥ outside G v ∧
    (∀ a, hittingTime G v a = outside G v a * returnTime G v a) ∧
    (∀ a, Tendsto (fun n => truncatedReturnMean G v n a) atTop (𝓝 (returnTime G v a))) ∧
    (∀ x : G.Dart → ℝ,
      ∑ a, x a * (x a - ∑ b, transition G a b * x b) =
        (∑ a, ∑ b, transition G a b * (x a - x b) ^ 2) / 2) := by
  have hi := dirichlet_injective G hc hd v
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hi)
  let H := (dirichlet G v)⁻¹ *ᵥ outside G v
  have hH : dirichlet G v *ᵥ H = outside G v := by
    change dirichlet G v *ᵥ ((dirichlet G v)⁻¹ *ᵥ outside G v) = outside G v
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  have hfix (a : G.Dart) : H a = outside G v a * (1 + ∑ b, transition G a b * H b) := by
    have hh := congrFun hH a
    rw [dirichlet_apply] at hh
    rw [mul_add, mul_one]
    linarith
  have hH0 (a : G.Dart) : 0 ≤ H a := by
    obtain ⟨b, _, hb⟩ := Finset.exists_min_image Finset.univ H ⟨a, Finset.mem_univ _⟩
    have hmin (c : G.Dart) := hb c (Finset.mem_univ c)
    by_contra! han
    have hbn := lt_of_le_of_lt (hmin a) han
    by_cases hv : b.fst = v
    · rw [hfix b, outside, ite_eq_left hv, zero_mul] at hbn
      exact (lt_irrefl _ hbn)
    · have hs : H b ≤ ∑ c, transition G b c * H c := by
        calc
          H b = ∑ c, transition G b c * H b := by rw [← Finset.sum_mul, row_sum G hd, one_mul]
          _ ≤ _ := Finset.sum_le_sum (fun c _ =>
            mul_le_mul_of_nonneg_left (hmin c) (transition_nonneg G hd b c))
      have hh := hfix b
      rw [outside, ite_eq_right hv, one_mul] at hh
      linarith
  have hzero (a : G.Dart) : truncatedMean G v 0 a = 0 := by simp [truncatedMean, firstTail]
  have hmono : ∀ n a, truncatedMean G v n a ≤ truncatedMean G v (n + 1) a := by
    intro n
    induction n with
    | zero =>
      intro a
      simp_rw [truncated_succ G hd, hzero, mul_zero, Finset.sum_const_zero, add_zero, mul_one]
      exact outside_nonneg G v a
    | succ n ih =>
      intro a
      rw [truncated_succ G hd v (n + 1), truncated_succ G hd v n]
      exact mul_le_mul_of_nonneg_left (add_le_add_right (Finset.sum_le_sum (fun b _ =>
        mul_le_mul_of_nonneg_left (ih b) (transition_nonneg G hd a b))) _) (outside_nonneg G v a)
  have hbound : ∀ n a, truncatedMean G v n a ≤ H a := by
    intro n
    induction n with
    | zero => intro a; rw [hzero]; exact hH0 a
    | succ n ih =>
      intro a
      rw [truncated_succ G hd, hfix a]
      exact mul_le_mul_of_nonneg_left (add_le_add_right (Finset.sum_le_sum (fun b _ =>
        mul_le_mul_of_nonneg_left (ih b) (transition_nonneg G hd a b))) _) (outside_nonneg G v a)
  have hbdd (a : G.Dart) : BddAbove (Set.range (fun n => truncatedMean G v n a)) :=
    ⟨H a, fun _ ⟨n, hn⟩ => hn ▸ hbound n a⟩
  have ht (a : G.Dart) :
      Tendsto (fun n => truncatedMean G v n a) atTop (𝓝 (hittingTime G v a)) :=
    tendsto_atTop_ciSup (monotone_nat_of_le_succ (fun n => hmono n a)) (hbdd a)
  have hr (a : G.Dart) :
      Tendsto (fun n => truncatedReturnMean G v n a) atTop (𝓝 (returnTime G v a)) := by
    have hs := tendsto_finsetSum _ (fun b (_ : b ∈ Finset.univ) =>
      (ht b).const_mul (transition G a b))
    simp_rw [return_recurrence G hd]
    exact hs.const_add 1
  have hfirst (a : G.Dart) : hittingTime G v a = outside G v a * returnTime G v a := by
    have hf := (hr a).const_mul (outside G v a)
    simp_rw [return_recurrence G hd] at hf
    have hshift : Tendsto (fun n => truncatedMean G v (n + 1) a) atTop
        (𝓝 (hittingTime G v a)) := (tendsto_add_atTop_iff_nat 1).mpr (ht a)
    simp_rw [truncated_succ G hd] at hshift
    exact tendsto_nhds_unique hshift hf
  have he : dirichlet G v *ᵥ hittingTime G v = outside G v := by
    funext a
    rw [dirichlet_apply, hfirst a, returnTime, mul_add, mul_one, add_sub_cancel_right]
  exact ⟨hdet, ht, fun a => (hzero a).symm ▸ le_ciSup (hbdd a) 0, he,
    hi (he.trans hH.symm), hfirst, hr, energy G hd⟩


/-- The uniform stationary matrix on darts. -/
noncomputable def stationary : Matrix G.Dart G.Dart ℝ :=
  fun _ _ => 1 / (Fintype.card G.Dart : ℝ)

/-- The arc-chain fundamental matrix in algebraic form. -/
noncomputable def fundamental : Matrix G.Dart G.Dart ℝ :=
  (1 - transition G + stationary G)⁻¹

private theorem value_on_tail_walk (x : G.Dart → ℝ) (k : ℝ)
    (hd : ∀ v, 2 ≤ G.degree v)
    (hstep : ∀ {a b : G.Dart}, b ∈ successors G a → x a = x b)
    {u v : V} (p : G.Walk u v) (hx : ∀ a : G.Dart, a.fst = u → x a = k) :
    ∀ b : G.Dart, b.fst = v → x b = k := by
  induction p with
  | nil => exact hx
  | @cons u w v huw p ih =>
    apply ih
    intro b hb
    let a : G.Dart := ⟨(u, w), huw⟩
    by_cases hba : b = a.symm
    · subst b
      have hpos : 0 < (successors G a.symm).card := by
        have hc := successors_card G a.symm
        have hv := hd a.symm.snd
        omega
      obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
      exact (hstep hc).trans (hx c ((mem_successors G).mp hc).1.symm)
    · exact (hstep ((mem_successors G).mpr ⟨hb.symm, hba⟩)).symm.trans (hx a rfl)

private theorem constant_of_zero_energy (hc : G.Connected) (hd : ∀ v, 2 ≤ G.degree v)
    (w : V) (hw : 3 ≤ G.degree w) (x : G.Dart → ℝ)
    (hz : (∑ a, ∑ b, transition G a b * (x a - x b) ^ 2) = 0) :
    ∃ k, ∀ a, x a = k := by
  let F : Finset G.Dart := {a : G.Dart | a.fst = w}
  have hF : F.card = G.degree w := SimpleGraph.dart_fst_fiber_card_eq_degree G w
  have memF (a : G.Dart) : a ∈ F ↔ a.fst = w := by simp [F]
  have hFpos : 0 < F.card := by omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hFpos
  have hstep : ∀ {i j : G.Dart}, j ∈ successors G i → x i = x j :=
    same_of_zero_energy G hd x hz
  have hx (b : G.Dart) (hb : b.fst = w) : x b = x a := by
    by_cases hba : b = a
    · rw [hba]
    have hb' : b ∈ F.erase a := Finset.mem_erase.mpr ⟨hba, (memF b).mpr hb⟩
    have ha' := Finset.card_erase_add_one ha
    have hb'' := Finset.card_erase_add_one hb'
    have hpos : 0 < ((F.erase a).erase b).card := by omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
    obtain ⟨hcb, hcm⟩ := Finset.mem_erase.mp hc
    obtain ⟨hca, hcF⟩ := Finset.mem_erase.mp hcm
    have hct := (memF c).mp hcF
    have hsa : a ∈ successors G c.symm :=
      (mem_successors G).mpr ⟨hct.trans ((memF a).mp ha).symm, by simpa using hca.symm⟩
    have hsb : b ∈ successors G c.symm :=
      (mem_successors G).mpr ⟨hct.trans hb.symm, by simpa using hcb.symm⟩
    exact (hstep hsb).symm.trans (hstep hsa)
  refine ⟨x a, fun b => ?_⟩
  obtain ⟨p⟩ := hc w b.fst
  exact value_on_tail_walk G x (x a) hd @hstep p hx b rfl

private theorem sum_transition_mulVec (hd : ∀ v, 2 ≤ G.degree v) (x : G.Dart → ℝ) :
    (∑ a, (transition G *ᵥ x) a) = ∑ a, x a := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, col_sum G hd, one_mul]

omit [DecidableEq V] in
private theorem stationary_mulVec (x : G.Dart → ℝ) (a : G.Dart) :
    (stationary G *ᵥ x) a = (1 / (Fintype.card G.Dart : ℝ)) * ∑ b, x b := by
  simp [Matrix.mulVec, dotProduct, stationary, Finset.mul_sum]

/-- The fundamental matrix exists for the uniform dart walk when the graph is connected
and has minimum degree two and some vertex of degree at least three. -/
private theorem isUnit_fundamental_system (hc : G.Connected) (hd : ∀ v, 2 ≤ G.degree v)
    (hbranch : ∃ v, 3 ≤ G.degree v) :
    IsUnit (1 - transition G + stationary G).det := by
  obtain ⟨w, hw⟩ := hbranch
  have hpos : 0 < Fintype.card G.Dart := by
    have hb : 0 < ({a : G.Dart | a.fst = w} : Finset _).card := by
      rw [SimpleGraph.dart_fst_fiber_card_eq_degree]
      omega
    obtain ⟨a, -⟩ := Finset.card_pos.mp hb
    exact Fintype.card_pos_iff.mpr ⟨a⟩
  have hcard : (Fintype.card G.Dart : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hpos)
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y hxy
  apply sub_eq_zero.mp
  let z := x - y
  have hz : (1 - transition G + stationary G) *ᵥ z = 0 := by
    change (1 - transition G + stationary G) *ᵥ x =
      (1 - transition G + stationary G) *ᵥ y at hxy
    change (1 - transition G + stationary G) *ᵥ (x - y) = 0
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have heq (a : G.Dart) :
      z a - (transition G *ᵥ z) a + (1 / (Fintype.card G.Dart : ℝ)) * ∑ b, z b = 0 := by
    have he := congrFun hz a
    rwa [Matrix.add_mulVec, Matrix.sub_mulVec, one_mulVec, Pi.add_apply, Pi.sub_apply,
      stationary_mulVec] at he
  have hsum : (∑ a, z a) = 0 := by
    have hsum := Finset.sum_eq_zero (fun a (_ : a ∈ Finset.univ) => heq a)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_transition_mulVec G hd,
      sub_self, zero_add, Finset.sum_const, nsmul_eq_mul] at hsum
    rwa [← Fintype.card, ← mul_assoc, mul_one_div_cancel hcard, one_mul] at hsum
  have hrow (a : G.Dart) : z a - ∑ b, transition G a b * z b = 0 := by
    simpa [hsum, Matrix.mulVec, dotProduct] using heq a
  have he := energy G hd z
  simp_rw [hrow, mul_zero, Finset.sum_const_zero] at he
  have hzeroEnergy : (∑ a, ∑ b, transition G a b * (z a - z b) ^ 2) = 0 := by linarith
  obtain ⟨k, hk⟩ := constant_of_zero_energy G hc hd w hw z hzeroEnergy
  have hk0 : k = 0 := by
    simp_rw [hk, Finset.sum_const, nsmul_eq_mul] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left hcard
  exact funext (fun a => (hk a).trans hk0)

/-- A connected finite simple graph of minimum degree two which is not a cycle
contains a vertex of degree at least three. -/
private theorem exists_degree_three_of_not_cycle {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hc : G.Connected) (hd : ∀ v, 2 ≤ G.degree v)
    (hnc : ¬ Nonempty (G ≃g SimpleGraph.cycleGraph n)) :
    ∃ v, 3 ≤ G.degree v := by
  by_contra! h
  have hdeg (v : Fin n) : G.degree v = 2 := by have := hd v; have := h v; omega
  obtain ⟨v⟩ := hc.nonempty
  have hn : 2 < n := by simpa [hdeg v] using G.degree_lt_card_verts v
  have his : G.IsCycles := by
    intro w _
    rw [Set.ncard_eq_toFinset_card']
    exact hdeg w
  have hvn : (G.neighborSet v).Nonempty := by
    have he : 0 < (G.neighborFinset v).card := by simp [hdeg v]
    obtain ⟨w, hw⟩ := Finset.card_pos.mp he
    exact ⟨w, by simpa using hw⟩
  obtain ⟨p, hp, hcover⟩ :=
    his.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (SimpleGraph.ConnectedComponent.connectedComponentMk_mem (G := G) (v := v)) hvn
  have hall (w : Fin n) : w ∈ p.tail.support := by
    have hw : w ∈ p.support := by
      rw [← SimpleGraph.Walk.mem_verts_toSubgraph, hcover,
        SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
      exact hc w v
    rw [← p.cons_support_tail hp.not_nil] at hw
    rcases List.mem_cons.mp hw with rfl | h
    · exact p.tail.end_mem_support
    · exact h
  have hlen : p.length = n := by
    have hcard : p.tail.support.toFinset.card = n := by
      rw [show p.tail.support.toFinset = Finset.univ from
        Finset.eq_univ_of_forall fun w => List.mem_toFinset.mpr (hall w)]
      simp
    rwa [List.toFinset_card_of_nodup hp.isPath_tail.support_nodup,
      SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_tail_add_one hp.not_nil] at hcard
  obtain ⟨f⟩ := (SimpleGraph.cycleGraph_isContained_iff hn).mpr ⟨v, p, hp, hlen⟩
  have hf : Function.Bijective f := ⟨f.injective, Finite.surjective_of_injective f.injective⟩
  let e : Fin n ≃ Fin n := Equiv.ofBijective f hf
  let C := SimpleGraph.cycleGraph n
  have hC (u : Fin n) : C.degree u = 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    exact SimpleGraph.cycleGraph_degree_three_le
  have hmap (u : Fin n) : (C.neighborFinset u).map e.toEmbedding = G.neighborFinset (f u) := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hw
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (f.toHom.map_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hz))
    · rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.card_neighborFinset_eq_degree, hC, hdeg]
  apply hnc
  refine ⟨(show C ≃g G from ⟨e, ?_⟩).symm⟩
  intro u w
  change G.Adj (f u) (f w) ↔ C.Adj u w
  constructor
  · intro h
    have hm := (SimpleGraph.mem_neighborFinset _ _ _).mpr h
    rw [← hmap u] at hm
    obtain ⟨z, hz, heq⟩ := Finset.mem_map.mp hm
    exact (SimpleGraph.mem_neighborFinset _ _ _).mp (f.injective heq ▸ hz)
  · exact f.toHom.map_adj

/-- The algebraic fundamental matrix is a two-sided inverse under the graph hypotheses
of Breen et al. Question 2, including graphs with periodic dart chains. -/
theorem fundamental_inverts {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : G.Connected) (hd : ∀ v, 2 ≤ G.degree v)
    (hnc : ¬ Nonempty (G ≃g SimpleGraph.cycleGraph n)) :
    IsUnit (1 - transition G + stationary G).det ∧
    (1 - transition G + stationary G) * fundamental G = 1 ∧
    fundamental G * (1 - transition G + stationary G) = 1 := by
  have hd' := isUnit_fundamental_system G hc hd (exists_degree_three_of_not_cycle G hc hd hnc)
  exact ⟨hd', Matrix.mul_nonsing_inv _ hd', Matrix.nonsing_inv_mul _ hd'⟩

section Projection

local notation "Q" => transition G
local notation "J" => stationary G
local notation "A" => (1 - Q + J)
local notation "Z" => fundamental G
local notation "N" => (Fintype.card G.Dart : ℝ)

private def ones : G.Dart → ℝ := fun _ => 1

/-- The indicator of the target's outgoing dart fibre. -/
noncomputable def tailIndicator (v : V) (a : G.Dart) : ℝ := if a.fst = v then 1 else 0

/-- The vertex marginal of the uniform stationary law on darts. -/
noncomputable def vertexMass (v : V) : ℝ := (G.degree v : ℝ) / N

/-- Definition 3.1's first-hit matrix obtained by a uniform outgoing start. -/
noncomputable def vertexMeans : Matrix V V ℝ :=
  fun u v => (tailIndicator G u ⬝ᵥ hittingTime G v) / (G.degree u : ℝ)

/-- Definition 3.6's projection of the arc fundamental matrix to vertices. -/
noncomputable def vertexFundamental : Matrix V V ℝ :=
  fun u v => (tailIndicator G u ⬝ᵥ (Z *ᵥ tailIndicator G v)) / (G.degree u : ℝ)

/-- The hitting-time expression in Breen et al., Definition 3.1. -/
noncomputable def hittingKemeny : ℝ :=
  ∑ u, ∑ v, vertexMass G u * vertexMeans G u v * vertexMass G v

/-- The trace expression in Breen et al., Definition 3.6. -/
noncomputable def traceKemeny : ℝ :=
  (∑ v, vertexFundamental G v v) - 1

private def reverseVec (x : G.Dart → ℝ) (a : G.Dart) : ℝ := x a.symm

private theorem transition_apply_reverse (x : G.Dart → ℝ) :
    reverseVec G x ᵥ* Q = reverseVec G (Q *ᵥ x) := by
  funext a
  change (∑ b, x (b : G.Dart).symm * Q b a) = ∑ b, Q a.symm b * x b
  let rev : Equiv.Perm G.Dart := SimpleGraph.Dart.symm_involutive.toPerm _
  apply Fintype.sum_equiv rev
  intro b
  rw [transition_reverse G b a, mul_comm]
  rfl

private theorem a_apply (x : G.Dart → ℝ) (a : G.Dart) :
    (A *ᵥ x) a = x a - (Q *ᵥ x) a + (1 / N) * ∑ b, x b := by
  rw [Matrix.add_mulVec, Matrix.sub_mulVec, one_mulVec, Pi.add_apply, Pi.sub_apply,
    stationary_mulVec]

private theorem right_inverse_vec (h : A * Z = 1) (x : G.Dart → ℝ) :
    A *ᵥ (Z *ᵥ x) = x := by rw [mulVec_mulVec, h, one_mulVec]

private theorem left_inverse_vec (h : Z * A = 1) (x : G.Dart → ℝ) :
    Z *ᵥ (A *ᵥ x) = x := by rw [mulVec_mulVec, h, one_mulVec]

private theorem sum_a_apply (hN : N ≠ 0) (hd : ∀ v, 2 ≤ G.degree v) (x : G.Dart → ℝ) :
    ∑ a, (A *ᵥ x) a = ∑ a, x a := by
  simp_rw [a_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_transition_mulVec G hd,
    sub_self, zero_add, Finset.sum_const, nsmul_eq_mul]
  rw [← Fintype.card, ← mul_assoc, mul_one_div_cancel hN, one_mul]

private theorem a_ones (hN : N ≠ 0) (hd : ∀ v, 2 ≤ G.degree v) :
    A *ᵥ ones G = ones G := by
  funext a
  rw [a_apply]
  change 1 - (∑ b, Q a b * 1) + (1 / N) * ∑ _ : G.Dart, (1 : ℝ) = 1
  simp only [mul_one, row_sum G hd, sub_self, zero_add, Finset.sum_const, nsmul_eq_mul]
  rw [← Fintype.card, one_div_mul_cancel hN]

private theorem a_comm_q (hd : ∀ v, 2 ≤ G.degree v) : A * Q = Q * A := by
  have hJQ : J * Q = J := by
    ext a b
    change (∑ c, (1 / N) * Q c b) = 1 / N
    rw [← Finset.mul_sum, col_sum G hd, mul_one]
  have hQJ : Q * J = J := by
    ext a b
    change (∑ c, Q a c * (1 / N)) = 1 / N
    rw [← Finset.sum_mul, row_sum G hd, one_mul]
  rw [add_mul, mul_add, sub_mul, mul_sub, hJQ, hQJ, one_mul, mul_one]

private theorem reverse_a (x : G.Dart → ℝ) :
    reverseVec G x ᵥ* A = reverseVec G (A *ᵥ x) := by
  have hJ : reverseVec G x ᵥ* J = reverseVec G (J *ᵥ x) := by
    funext a
    change (∑ b, x (b : G.Dart).symm * (1 / N)) = ∑ b, (1 / N) * x b
    let rev : Equiv.Perm G.Dart := SimpleGraph.Dart.symm_involutive.toPerm _
    exact Fintype.sum_equiv rev _ _ (fun b => mul_comm _ _)
  rw [vecMul_add, vecMul_sub, vecMul_one, transition_apply_reverse, hJ,
    add_mulVec, sub_mulVec, one_mulVec]
  rfl

omit [DecidableEq V] in
private theorem reverse_dot_left (x y : G.Dart → ℝ) :
    reverseVec G x ⬝ᵥ y = x ⬝ᵥ reverseVec G y := by
  let rev : Equiv.Perm G.Dart := SimpleGraph.Dart.symm_involutive.toPerm _
  exact Fintype.sum_equiv rev _ _ (fun a => by simp [reverseVec, rev])

private theorem tail_times_h (v : V) (hfirst : ∀ a, hittingTime G v a = outside G v a * returnTime G v a)
    (x : G.Dart → ℝ) (hsupp : ∀ a : G.Dart, a.fst ≠ v → x a = 0) :
    x ⬝ᵥ hittingTime G v = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : a.fst = v
  · rw [hfirst a, outside, ite_eq_left ha, zero_mul, mul_zero]
  · rw [hsupp a ha, zero_mul]

private theorem q_tail (hd : ∀ v, 2 ≤ G.degree v) (v : V) :
    Q *ᵥ tailIndicator G v = reverseVec G (tailIndicator G v) := by
  funext a
  change (∑ b, Q a b * tailIndicator G v b) = tailIndicator G v a.symm
  have hpoint (b : G.Dart) : Q a b * tailIndicator G v b = Q a b * tailIndicator G v a.symm := by
    by_cases hab : a.snd = b.fst
    · unfold tailIndicator
      rw [show a.symm.fst = a.snd from rfl, hab]
    · have hz : Q a b = 0 := by simp [transition, hab]
      simp [hz]
  simp_rw [hpoint]
  rw [← Finset.sum_mul, row_sum G hd, one_mul]

private theorem q_zero_sum_fibre (v : V) (x : G.Dart → ℝ)
    (hsupp : ∀ a, a.fst ≠ v → x a = 0) (hsum : ∑ a, x a = 0) :
    Q *ᵥ x = (-(1 / ((G.degree v : ℝ) - 1))) • reverseVec G x := by
  funext a
  change (∑ b, Q a b * x b) = -(1 / ((G.degree v : ℝ) - 1)) * x a.symm
  by_cases ha : a.snd = v
  · let w : ℝ := 1 / ((G.degree v : ℝ) - 1)
    have hpoint (b : G.Dart) : Q a b * x b = if b = a.symm then 0 else w * x b := by
      by_cases hb : b.fst = v
      · rw [transition]
        by_cases hba : b = a.symm
        · simp [hba]
        · rw [ite_eq_left ⟨ha.trans hb.symm, hba⟩, ite_eq_right hba]
          exact congrArg (fun y => (1 / ((G.degree y : ℝ) - 1)) * x b) ha
      · simp [hsupp b hb]
    simp_rw [hpoint]
    have hf : (Finset.univ.filter (fun b : G.Dart => ¬ b = a.symm)) =
        Finset.univ.erase a.symm := by ext b; simp [and_comm]
    -- The one excluded term is the reversed dart.
    rw [show (∑ b : G.Dart, if b = a.symm then 0 else w * x b) =
        ∑ b ∈ Finset.univ.erase a.symm, w * x b by
          calc
            _ = ∑ b : G.Dart, if b ≠ a.symm then w * x b else 0 := by
              apply Finset.sum_congr rfl
              intro b _
              by_cases hb : b = a.symm <;> simp [hb]
            _ = _ := by rw [← Finset.sum_filter, hf]]
    rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ _), hsum]
    simp [w]
  · apply (Finset.sum_eq_zero ?_).trans
    · simp [hsupp a.symm ha]
    · intro b _
      by_cases hb : b.fst = v
      · have hab : a.snd ≠ b.fst := fun h => ha (h.trans hb)
        simp [transition, hab]
      · simp [hsupp b hb]

private theorem energy_positive (hd : ∀ v, 2 ≤ G.degree v) (hN : N ≠ 0)
    (hz : A * Z = 1) (u : G.Dart → ℝ) (hus : ∑ a, u a = 0) :
    0 ≤ u ⬝ᵥ (Z *ᵥ u) ∧ (u ⬝ᵥ (Z *ᵥ u) = 0 → u = 0) := by
  let x := Z *ᵥ u
  have hx : A *ᵥ x = u := right_inverse_vec G hz u
  have hsum : ∑ a, x a = 0 := by rw [← sum_a_apply G hN hd x, hx, hus]
  have hu (a : G.Dart) : u a = x a - ∑ b, Q a b * x b := by
    have hm := congrFun hx a
    rw [a_apply, hsum, mul_zero, add_zero] at hm
    exact hm.symm
  have he : u ⬝ᵥ x = (∑ a, ∑ b, Q a b * (x a - x b) ^ 2) / 2 := by
    rw [dotProduct_comm, dotProduct]
    simp_rw [hu]
    exact energy G hd x
  constructor
  · change 0 ≤ u ⬝ᵥ x
    rw [he]
    exact div_nonneg (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (transition_nonneg G hd a b) (sq_nonneg _)) (by norm_num)
  · change u ⬝ᵥ x = 0 → u = 0
    intro h
    rw [he] at h
    have hs : (∑ a, ∑ b, Q a b * (x a - x b) ^ 2) = 0 := by linarith
    funext a
    have hpt (b : G.Dart) : Q a b * x b = Q a b * x a := by
      by_cases hab : b ∈ successors G a
      · rw [same_of_zero_energy G hd x hs hab]
      · have hn := mt (mem_successors G).mpr hab
        simp [transition, hn]
    rw [hu]
    simp_rw [hpt]
    rw [← Finset.sum_mul, row_sum G hd, one_mul, sub_self]
    rfl


private theorem sum_tail (v : V) : (∑ a, tailIndicator G v a) = (G.degree v : ℝ) := by
  simp only [tailIndicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast SimpleGraph.dart_fst_fiber_card_eq_degree G v

omit [DecidableEq V] in
private theorem sum_vertex_mass (hN : N ≠ 0) : (∑ v, vertexMass G v) = 1 := by
  simp only [vertexMass, div_eq_mul_inv, ← Finset.sum_mul]
  rw [show (∑ v, (G.degree v : ℝ)) = N by exact_mod_cast G.dart_card_eq_sum_degrees.symm,
    mul_inv_cancel₀ hN]

private theorem sum_tail_pairing (x : G.Dart → ℝ) :
    (∑ v, tailIndicator G v ⬝ᵥ x) = ∑ a, x a := by
  simp only [dotProduct, tailIndicator, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  congr 1
  funext a
  simp [eq_comm]

private theorem hitting_kemeny_reindex (hd : ∀ v, 2 ≤ G.degree v) :
    hittingKemeny G = ∑ v, vertexMass G v * ((∑ a, hittingTime G v a) / N) := by
  unfold hittingKemeny
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  have hpoint (u : V) :
      vertexMass G u * vertexMeans G u v * vertexMass G v =
      vertexMass G v * ((tailIndicator G u ⬝ᵥ hittingTime G v) / N) := by
    have hd0 : (G.degree u : ℝ) ≠ 0 := by
      exact_mod_cast (show G.degree u ≠ 0 by have := hd u; omega)
    unfold vertexMeans
    change (G.degree u : ℝ) / N * ((tailIndicator G u ⬝ᵥ hittingTime G v) /
      (G.degree u : ℝ)) * vertexMass G v = _
    by_cases hN : N = 0
    · simp [hN]
    · field_simp
  simp_rw [hpoint, ← Finset.mul_sum, div_eq_mul_inv, ← Finset.sum_mul, sum_tail_pairing]

private theorem reversal_pairing (hd : ∀ v, 2 ≤ G.degree v)
    (hr : A * Z = 1)
    (v : V) (u : G.Dart → ℝ) (husupp : ∀ a, a.fst ≠ v → u a = 0)
    (husum : ∑ a, u a = 0) :
    tailIndicator G v ⬝ᵥ (Z *ᵥ u) =
      -(1 / ((G.degree v : ℝ) - 1)) * (u ⬝ᵥ (Z *ᵥ tailIndicator G v)) := by
  let t := tailIndicator G v
  let x := Z *ᵥ t
  let y := Z *ᵥ u
  have hAu : A *ᵥ y = u := right_inverse_vec G hr _
  have hAt : A *ᵥ x = t := right_inverse_vec G hr _
  have hAqt : A *ᵥ (Q *ᵥ x) = reverseVec G t := by
    rw [mulVec_mulVec, a_comm_q G hd, ← mulVec_mulVec, hAt, q_tail G hd]
  change t ⬝ᵥ y = _
  calc
    t ⬝ᵥ y = reverseVec G (reverseVec G t) ⬝ᵥ y := by
      congr 1
    _ = (reverseVec G (Q *ᵥ x) ᵥ* A) ⬝ᵥ y := by
      rw [reverse_a G, hAqt]
    _ = reverseVec G (Q *ᵥ x) ⬝ᵥ u := by
      rw [← dotProduct_mulVec, hAu]
    _ = reverseVec G u ⬝ᵥ (Q *ᵥ x) := by
      rw [reverse_dot_left G, dotProduct_comm]
    _ = reverseVec G (Q *ᵥ u) ⬝ᵥ x := by
      rw [dotProduct_mulVec, transition_apply_reverse]
    _ = _ := by
      rw [q_zero_sum_fibre G v u husupp husum]
      have hv : reverseVec G ((-(1 / ((G.degree v : ℝ) - 1))) • reverseVec G u) =
          (-(1 / ((G.degree v : ℝ) - 1))) • u := by
        funext a
        simp [reverseVec, Pi.smul_apply]
      rw [hv, smul_dotProduct, smul_eq_mul]

private theorem fibre_gap (hc : G.Connected) (hd : ∀ v, 2 ≤ G.degree v) (hN : 0 < N)
    (hr : A * Z = 1) (hl : Z * A = 1) (v : V) :
    let diff := vertexMass G v * ((∑ a, hittingTime G v a) / N) -
      vertexFundamental G v v + vertexMass G v
    0 ≤ diff ∧ (diff = 0 →
      ∀ a b : G.Dart, a.fst = v → b.fst = v → returnTime G v a = returnTime G v b) := by
  let t := tailIndicator G v
  let p := vertexMass G v
  let D : ℝ := G.degree v
  let h := hittingTime G v
  let r : G.Dart → ℝ := fun a => t a * returnTime G v a
  let u := r - p⁻¹ • t
  let m := (∑ a, h a) / N
  have hN0 := hN.ne'
  have hD1 : 0 < D - 1 := excess_pos G hd v
  have hD : 0 < D := by linarith
  have hp : p = D / N := rfl
  have hp0 : 0 < p := hp ▸ div_pos hD hN
  obtain ⟨_, _, _, _, _, hfirst, _, _⟩ := hitting_time_dirichlet G hc hd v
  have hA : A *ᵥ h = (1 + m) • ones G - r := by
    funext a
    rw [a_apply]
    change h a - (∑ b, Q a b * h b) + (1 / N) * ∑ b, h b = (1 + m) * 1 - r a
    have he : h a = outside G v a * returnTime G v a := hfirst a
    change h a = outside G v a * (1 + ∑ b, Q a b * h b) at he
    change _ = (1 + m) * 1 - tailIndicator G v a * (1 + ∑ b, Q a b * h b)
    rw [he]
    by_cases hh : a.fst = v <;>
      simp [outside, tailIndicator, hh, m, div_eq_mul_inv, mul_comm, add_comm, sub_eq_add_neg]; ring
  have hrSum : ∑ a, r a = N := by
    have hs := sum_a_apply G hN0 hd h
    rw [hA] at hs
    change (∑ a : G.Dart, ((1 + m) * 1 - r a)) = (∑ a, h a) at hs
    simp only [Finset.sum_sub_distrib, mul_one, Finset.sum_const, nsmul_eq_mul] at hs
    rw [← Fintype.card, mul_add, mul_one] at hs
    have hm : N * m = (∑ a, h a) := by
      dsimp [m]
      field_simp
    rw [hm] at hs
    linarith
  have hsupp (a : G.Dart) (ha : a.fst ≠ v) : u a = 0 := by
    simp [u, r, t, tailIndicator, ha]
  have hus : ∑ a, u a = 0 := by
    have hscale : p⁻¹ * D = N := by rw [hp]; field_simp
    change (∑ a, (r a - p⁻¹ * t a)) = 0
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hrSum]
    change N - p⁻¹ * (∑ a, tailIndicator G v a) = 0
    rw [sum_tail, hscale, sub_self]
  have hZ1 : Z *ᵥ ones G = ones G := by
    have hi := left_inverse_vec G hl (ones G)
    rwa [a_ones G hN0 hd] at hi
  have hrepr : h = (1 + m) • ones G - Z *ᵥ r := by
    have hi := left_inverse_vec G hl h
    rw [hA, mulVec_sub, mulVec_smul, hZ1] at hi
    exact hi.symm
  have hsum_t : t ⬝ᵥ ones G = D := by
    change t ⬝ᵥ 1 = D
    rw [dotProduct_one, sum_tail]
  have hsum_u : u ⬝ᵥ ones G = 0 := by
    change u ⬝ᵥ 1 = 0
    rwa [dotProduct_one]
  have hrdecomp : r = u + p⁻¹ • t := by
    dsimp [u]
    rw [sub_add_cancel]
  have rep (x : G.Dart → ℝ) : x ⬝ᵥ h =
      (1 + m) * (x ⬝ᵥ ones G) - (x ⬝ᵥ (Z *ᵥ u) + p⁻¹ * (x ⬝ᵥ (Z *ᵥ t))) := by
    rw [hrepr, dotProduct_sub, dotProduct_smul, hrdecomp, mulVec_add, mulVec_smul,
      dotProduct_add, dotProduct_smul]
    rfl
  have h_t := rep t
  have h_u := rep u
  rw [tail_times_h G v hfirst t (fun a ha => by simp [t, tailIndicator, ha]), hsum_t] at h_t
  rw [tail_times_h G v hfirst u hsupp, hsum_u, mul_zero, zero_sub] at h_u
  have hpair := reversal_pairing G hd hr v u hsupp hus
  change t ⬝ᵥ (Z *ᵥ u) =
    -(1 / (D - 1)) * (u ⬝ᵥ (Z *ᵥ t)) at hpair
  have hcu : u ⬝ᵥ (Z *ᵥ t) = -p * (u ⬝ᵥ (Z *ᵥ u)) := by
    have he : (u ⬝ᵥ (Z *ᵥ u)) + p⁻¹ * (u ⬝ᵥ (Z *ᵥ t)) = 0 := by linarith
    have he' := congrArg (fun x : ℝ => p * x) he
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hp0.ne', one_mul, mul_zero] at he'
    linarith
  have hpos := energy_positive G hd hN0 hr u hus
  have hcoeff : 0 < (p / (D - 1)) / N := div_pos (div_pos hp0 hD1) hN
  have hgap :
      p * m - (t ⬝ᵥ (Z *ᵥ t)) / D + p =
        ((p / (D - 1)) / N) * (u ⬝ᵥ (Z *ᵥ u)) := by
    rw [hcu] at hpair
    rw [hpair] at h_t
    rw [hp] at h_t ⊢
    have hh := (eq_comm.mp h_t)
    field_simp [hD.ne', hN0, hD1.ne'] at hh ⊢
    linarith
  change 0 ≤ p * m - (t ⬝ᵥ (Z *ᵥ t)) / D + p ∧
    (p * m - (t ⬝ᵥ (Z *ᵥ t)) / D + p = 0 →
      ∀ a b : G.Dart, a.fst = v → b.fst = v → returnTime G v a = returnTime G v b)
  rw [hgap]
  refine ⟨mul_nonneg hcoeff.le hpos.1, fun he a b ha hb => ?_⟩
  have hu0 : u = 0 := hpos.2 ((mul_eq_zero.mp he).resolve_left hcoeff.ne')
  have hret (a : G.Dart) (ha : a.fst = v) : returnTime G v a = p⁻¹ := by
    have hh := congrFun hu0 a
    change r a - p⁻¹ * t a = 0 at hh
    simpa [r, t, tailIndicator, ha, sub_eq_zero] using hh
  exact (hret a ha).trans (hret b hb).symm

private theorem question_two_aux (hc : G.Connected) (hd : ∀ v, 2 ≤ G.degree v)
    (hr : A * Z = 1) (hl : Z * A = 1) (he : hittingKemeny G = traceKemeny G) :
    ∀ v (a b : G.Dart), a.fst = v → b.fst = v → returnTime G v a = returnTime G v b := by
  have hN : 0 < N := by
    obtain ⟨v⟩ := hc.nonempty
    have hpos : 0 < ({a : G.Dart | a.fst = v} : Finset _).card := by
      rw [SimpleGraph.dart_fst_fiber_card_eq_degree]
      exact lt_of_lt_of_le (by decide : 0 < 2) (hd v)
    obtain ⟨a, _⟩ := Finset.card_pos.mp hpos
    have hcard := Fintype.card_pos_iff.mpr ⟨a⟩
    exact_mod_cast hcard
  let d (v : V) := vertexMass G v * ((∑ a, hittingTime G v a) / N) -
    vertexFundamental G v v + vertexMass G v
  have hsum : (∑ v, d v) = 0 := by
    simp_rw [d, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_vertex_mass G hN.ne',
      ← hitting_kemeny_reindex G hd, he, traceKemeny]
    ring
  have hbound (v : V) : 0 ≤ d v := (fibre_gap G hc hd hN hr hl v).1
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hbound v)).mp hsum
  intro v
  exact (fibre_gap G hc hd hN hr hl v).2 (hz v (Finset.mem_univ v))

end Projection

/-- Breen et al., Question 2. Equality of Definitions 3.1 and 3.6 forces the
conditional positive returns to agree on each outgoing fibre, as in Condition 3.2. -/
theorem question_two {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : G.Connected) (hd : ∀ v, 2 ≤ G.degree v)
    (hnc : ¬ Nonempty (G ≃g SimpleGraph.cycleGraph n))
    (he : hittingKemeny G = traceKemeny G) :
    ∀ v (a b : G.Dart), a.fst = v → b.fst = v → returnTime G v a = returnTime G v b := by
  obtain ⟨_, hr, hl⟩ := fundamental_inverts G hc hd hnc
  exact question_two_aux G hc hd hr hl he
end D5.S3.Combinatorics.NonBacktracking.TailHittingTime
