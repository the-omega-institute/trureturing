/- GID: D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61PrimitiveValueLimit
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61Clock/Q61PrimitiveValueLimit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.Subadditive, mathlib/module/Mathlib.Data.Set.Finite.List]
   utility: none
   digest: Attained finite-horizon offline maxima and normalized value limits under one-edge connectivity. -/
import D5.S3.Combinatorics.Graph.Walks.Q61ApproximateReturnStability
import D5.S3.Combinatorics.Graph.Walks.Q61MarkedReturnPayoff
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Set.Finite.List

/-! Physical offline value limits for Alice graphs with a one-edge connector
between every ordered vertex pair. Bob has a finite nonempty complete state
graph and both of Bob's endpoints are free. -/

namespace Q61PrimitiveValueLimit

open Maths MeyerovitchYoungQ61Complete Q61AssignmentGuards Q61MarkedReturnPayoff
open Q61ApproximateReturnStability (matrixMinimum_add_le_append)
open Filter Set
open scoped Topology

noncomputable section

variable {V E W : Type*} [Fintype W] [Nonempty W]

/-- Physical payoffs from legal length-`n` walks with both Alice ends free. -/
def horizonPayoffs (G : EdgeGraph V E) (A : E → Matrix W W ℝ) (n : ℕ) : Set ℝ :=
  {v | ∃ (s t : V) (p : G.Walk s t), p.length = n ∧ matrixMinimum A p.edges = v}

theorem exists_best_horizons [Nonempty V] [Finite E]
    (G : EdgeGraph V E) (hconnect : ConnectsAt G 1) (A : E → Matrix W W ℝ) :
    ∃ best : ℕ → ℝ, ∀ n, IsGreatest (horizonPayoffs G A n) (best n) := by
  classical
  let s : V := Classical.choice ‹Nonempty V›
  obtain ⟨connector, hconnector⟩ := hconnect s s
  have hw (n : ℕ) : ∃ p : G.Walk s s, p.length = n := by
    induction n with
    | zero => exact ⟨.nil, rfl⟩
    | succ n ih =>
      obtain ⟨p, hp⟩ := ih
      exact ⟨p.append connector, by
        simp only [EdgeGraph.Walk.length_append, hp, hconnector, Nat.succ_eq_add_one]⟩
  have h (n : ℕ) : ∃ v, IsGreatest (horizonPayoffs G A n) v := by
    let paths : Set (List E) := {a | Legal G a ∧ a.length = n}
    have hfinite : paths.Finite := (List.finite_length_eq E n).subset fun _ ha => ha.2
    obtain ⟨p, hp⟩ := hw n
    have hnonempty : paths.Nonempty := ⟨p.edges, ⟨s, s, p, rfl⟩, p.edges_length.trans hp⟩
    obtain ⟨a, ha, hmax⟩ := paths.exists_max_image (matrixMinimum A) hfinite hnonempty
    obtain ⟨u, v, q, hq⟩ := ha.1
    refine ⟨matrixMinimum A a, ⟨⟨u, v, q, ?_, congrArg (matrixMinimum A) hq⟩, ?_⟩⟩
    · rw [← q.edges_length, hq]
      exact ha.2
    · rintro _ ⟨u', v', r, hr, rfl⟩
      exact hmax r.edges ⟨⟨u', v', r, rfl⟩, r.edges_length.trans hr⟩
  exact ⟨fun n => Classical.choose (h n), fun n => Classical.choose_spec (h n)⟩

private theorem matrixMinimum_bounds (A : E → Matrix W W ℝ) {C : ℝ}
    (hentry : ∀ e i j, |A e i j| ≤ C) (a : List E) :
    -((a.length : ℝ) * C) ≤ matrixMinimum A a ∧
      matrixMinimum A a ≤ (a.length : ℝ) * C := by
  let i : W := Classical.choice ‹Nonempty W›
  have hscore (a : List E) (j : W) :
      -((a.length : ℝ) * C) ≤ endpointScores A (fun _ => 0) a j ∧
        endpointScores A (fun _ => 0) a j ≤ (a.length : ℝ) * C := by
    induction a using List.reverseRecOn generalizing j with
    | nil => simp [endpointScores]
    | append_singleton a e ih =>
      rw [endpointScores_snoc, List.length_append, List.length_singleton,
        Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      constructor
      · unfold endpointUpdate
        apply Finset.le_inf' Finset.univ_nonempty _
        intro k _
        linarith only [(ih k).1, (abs_le.mp (hentry e k j)).1]
      · exact (endpointUpdate_le (A e) _ i j).trans
          (add_le_add (ih i).2 (abs_le.mp (hentry e i j)).2)
  rw [matrixMinimum_eq_inf]
  exact ⟨Finset.le_inf' Finset.univ_nonempty _ (fun j _ => (hscore a j).1),
    (Finset.inf'_le _ (Finset.mem_univ i)).trans (hscore a i).2⟩

/-- Attained physical maxima converge after normalization. The last inequality
gives the one-sided rate `best n / n ≤ value + (C + value) / n` for positive `n`. -/
theorem exists_value_with_upper_bound [Nonempty V] [Finite E]
    (G : EdgeGraph V E) (hconnect : ConnectsAt G 1) (A : E → Matrix W W ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hentry : ∀ e i j, |A e i j| ≤ C) :
    ∃ (value : ℝ) (best : ℕ → ℝ),
      (∀ n, IsGreatest (horizonPayoffs G A n) (best n)) ∧
      Tendsto (fun n : ℕ => best n / (n : ℝ)) atTop (𝓝 value) ∧
      ∀ n, best n ≤ C + ((n + 1 : ℕ) : ℝ) * value := by
  obtain ⟨best, hbest⟩ := exists_best_horizons G hconnect A
  have hupper (n : ℕ) : best n ≤ (n : ℝ) * C := by
    obtain ⟨s, t, p, hp, hpayoff⟩ := (hbest n).1
    simpa only [p.edges_length, hp, hpayoff] using (matrixMinimum_bounds A hentry p.edges).2
  have hjoin (n m : ℕ) : best n + best m - C ≤ best (n + m + 1) := by
    obtain ⟨s, t, p, hp, hpA⟩ := (hbest n).1
    obtain ⟨u, v, q, hq, hqA⟩ := (hbest m).1
    obtain ⟨r, hr⟩ := hconnect t u
    have hcost : -C ≤ matrixMinimum A r.edges := by
      simpa only [r.edges_length, hr, Nat.cast_one, one_mul] using
        (matrixMinimum_bounds A hentry r.edges).1
    have hwalk : matrixMinimum A ((p.append r).append q).edges ≤ best (n + m + 1) := by
      apply (hbest (n + m + 1)).2
      refine ⟨s, v, (p.append r).append q, ?_, rfl⟩
      simp only [EdgeGraph.Walk.length_append, hp, hr, hq]
      omega
    simp only [EdgeGraph.Walk.edges_append] at hwalk
    linarith only [hcost, hwalk, hpA, hqA, matrixMinimum_add_le_append A p.edges r.edges,
      matrixMinimum_add_le_append A (p.edges ++ r.edges) q.edges]
  let u : ℕ → ℝ
    | 0 => 0
    | n + 1 => C - best n
  have hu : Subadditive u := by
    intro n m
    cases n with
    | zero => simp [u]
    | succ n =>
      cases m with
      | zero => simp [u]
      | succ m =>
        rw [show n.succ + m.succ = (n + m + 1).succ by omega]
        change C - best (n + m + 1) ≤ (C - best n) + (C - best m)
        linarith only [hjoin n m]
  have hlower (n : ℕ) : -C * (n : ℝ) ≤ u n := by
    cases n with
    | zero => simp [u]
    | succ n =>
      change -C * ((n + 1 : ℕ) : ℝ) ≤ C - best n
      calc
        -C * ((n + 1 : ℕ) : ℝ) = -((n : ℝ) * C) - C := by
          simp only [Nat.cast_add, Nat.cast_one]
          ring
        _ ≤ C - best n := by linarith only [hupper n, hC]
  have hbdd : BddBelow (range fun n : ℕ => u n / (n : ℝ)) := by
    refine ⟨-C, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n = 0
    · simp [hn, hC]
    have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    exact (le_div_iff₀ hnR).2 (hlower n)
  have hshift : Tendsto (fun n : ℕ => u (n + 1) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 hu.lim) := (hu.tendsto_lim hbdd).comp (tendsto_add_atTop_nat 1)
  have hratio : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have hlim : Tendsto (fun n : ℕ => best n / (n : ℝ)) atTop (𝓝 (-hu.lim)) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat C).sub (hshift.mul hratio)
    rw [mul_one, zero_sub] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hsR : (n : ℝ) + 1 ≠ 0 := by positivity
    change C / (n : ℝ) - (C - best n) / ((n + 1 : ℕ) : ℝ) * (1 + 1 / (n : ℝ)) = _
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp [hnR, hsR] <;> ring
  refine ⟨-hu.lim, best, hbest, hlim, ?_⟩
  intro n
  have h := hu.lim_le_div hbdd (Nat.succ_ne_zero n)
  change hu.lim ≤ (C - best n) / ((n + 1 : ℕ) : ℝ) at h
  have hnR : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hmul := (le_div_iff₀ hnR).1 h
  calc
    best n ≤ C - hu.lim * ((n + 1 : ℕ) : ℝ) := by linarith only [hmul]
    _ = C + ((n + 1 : ℕ) : ℝ) * (-hu.lim) := by ring

/-- A single finite maximum bounds the entries at every horizon. -/
theorem exists_isValueLimit [Nonempty V] [Finite E]
    (G : EdgeGraph V E) (hconnect : ConnectsAt G 1) (A : E → Matrix W W ℝ) :
    ∃ value : ℝ, IsValueLimit G A value := by
  let entry (eij : E × W × W) : ℝ := |A eij.1 eij.2.1 eij.2.2|
  let entries : Set ℝ := insert 0 (range entry)
  let C := sSup entries
  have hbdd : BddAbove entries := ((finite_range entry).insert 0).bddAbove
  have hC : 0 ≤ C := le_csSup hbdd (mem_insert 0 (range entry))
  have hentry (e : E) (i j : W) : |A e i j| ≤ C :=
    le_csSup hbdd (mem_insert_of_mem 0 (mem_range_self (e, i, j)))
  obtain ⟨value, best, hbest, hlim, _⟩ := exists_value_with_upper_bound G hconnect A hC hentry
  exact ⟨value, best, hbest, hlim⟩

/-- Physical payoffs from legal length-`n` walks starting at `s`. -/
def fixedStartHorizonPayoffs (G : EdgeGraph V E) (A : E → Matrix W W ℝ)
    (s : V) (n : ℕ) : Set ℝ :=
  {v | ∃ (t : V) (p : G.Walk s t), p.length = n ∧ matrixMinimum A p.edges = v}

/-- One-edge connectivity transfers a free-start value limit to every fixed Alice start. -/
theorem fixed_start_value [Finite E]
    (G : EdgeGraph V E) (hconnect : ConnectsAt G 1) (A : E → Matrix W W ℝ)
    {value : ℝ} (hvalue : IsValueLimit G A value) (s : V) :
    ∃ best : ℕ → ℝ, (∀ n, IsGreatest (fixedStartHorizonPayoffs G A s n) (best n)) ∧
      Tendsto (fun n : ℕ => best n / (n : ℝ)) atTop (𝓝 value) := by
  classical
  obtain ⟨free, hfree, hfreeLimit⟩ := hvalue
  obtain ⟨C, hC⟩ := (finite_range (fun e : E => matrixMinimum A [e])).bddBelow
  have hprepend (n : ℕ) :
      ∃ v ∈ fixedStartHorizonPayoffs G A s (n + 1), C + free n ≤ v := by
    obtain ⟨u, t, p, hp, hpay⟩ := (hfree n).1
    obtain ⟨r, hr⟩ := hconnect s u
    obtain ⟨e, he⟩ := List.length_eq_one_iff.mp (r.edges_length.trans hr)
    have hcost : C ≤ matrixMinimum A r.edges := by
      rw [he]
      exact hC (mem_range_self e)
    refine ⟨matrixMinimum A (r.append p).edges, ⟨t, r.append p, ?_, rfl⟩, ?_⟩
    · rw [EdgeGraph.Walk.length_append, hr, hp, Nat.add_comm 1 n]
    · rw [EdgeGraph.Walk.edges_append, ← hpay]
      exact (add_le_add hcost (le_refl _)).trans (matrixMinimum_add_le_append A r.edges p.edges)
  have hgreatest (n : ℕ) : ∃ v, IsGreatest (fixedStartHorizonPayoffs G A s n) v := by
    have hfinite : (fixedStartHorizonPayoffs G A s n).Finite := by
      apply ((List.finite_length_eq E n).image (matrixMinimum A)).subset
      rintro _ ⟨t, p, hp, rfl⟩
      exact ⟨p.edges, p.edges_length.trans hp, rfl⟩
    have hnonempty : (fixedStartHorizonPayoffs G A s n).Nonempty := by
      cases n with
      | zero => exact ⟨matrixMinimum A [], s, .nil, rfl, rfl⟩
      | succ n =>
        obtain ⟨v, hv, _⟩ := hprepend n
        exact ⟨v, hv⟩
    obtain ⟨v, hv, hmax⟩ :=
      (fixedStartHorizonPayoffs G A s n).exists_max_image id hfinite hnonempty
    refine ⟨v, hv, ?_⟩
    intro x hx
    exact hmax x hx
  choose best hbest using hgreatest
  have hupper (n : ℕ) : best n ≤ free n := by
    obtain ⟨t, p, hp, hpay⟩ := (hbest n).1
    exact (hfree n).2 ⟨s, t, p, hp, hpay⟩
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using tendsto_natCast_div_add_atTop (1 : ℝ)
  have hlowerLimit : Tendsto (fun n : ℕ => (C + free n) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 value) := by
    have hcostLimit := (tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1)
    have hscaled := hcostLimit.add (hfreeLimit.mul hratio)
    rw [mul_one, zero_add] at hscaled
    refine hscaled.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    change C / ((n + 1 : ℕ) : ℝ) + free n / (n : ℝ) * ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) =
      (C + free n) / ((n + 1 : ℕ) : ℝ)
    rw [← mul_div_assoc, div_mul_cancel₀ _ hnR, ← add_div]
  refine ⟨best, hbest, (tendsto_add_atTop_iff_nat 1).mp ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlowerLimit
    (hfreeLimit.comp (tendsto_add_atTop_nat 1)) ?_ ?_
  · intro n
    obtain ⟨v, hv, hle⟩ := hprepend n
    exact div_le_div_of_nonneg_right (hle.trans ((hbest (n + 1)).2 hv)) (Nat.cast_nonneg _)
  · intro n
    exact div_le_div_of_nonneg_right (hupper (n + 1)) (Nat.cast_nonneg _)

end

end Q61PrimitiveValueLimit
