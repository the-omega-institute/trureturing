/- GID: D5/S3/Combinatorics/NonBacktracking/TailHittingTime
   generality: G
   mirror-B: D5/B/S3/Combinatorics/NonBacktracking/TailHittingTime
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Expected non-backtracking tail hitting times solve an invertible finite Dirichlet system. -/

import OmegaBuild.Commands
import D5.S3.Estimation.SequentialDecisionRisk.FiniteMarkovEverHit
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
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

end D5.S3.Combinatorics.NonBacktracking.TailHittingTime
