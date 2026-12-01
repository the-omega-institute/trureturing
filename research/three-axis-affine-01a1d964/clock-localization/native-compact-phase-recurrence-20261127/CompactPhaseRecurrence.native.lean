import Mathlib.Analysis.Complex.Circle

/-! Uniform returns for finite families of sampled phases. -/

open Set

namespace ClockPhaseRecurrence

/-- An open identity neighborhood in a compact topological group is visited by the
integer powers of any element in every integer interval of some fixed length. -/
theorem exists_bounded_gap_zpow_mem {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (g : G) {U : Set G}
    (hU : IsOpen U) (hOne : (1 : G) ∈ U) :
    ∃ M : ℕ, ∀ n : ℤ, ∃ k : ℤ, n ≤ k ∧ k ≤ n + (M : ℤ) ∧ g ^ k ∈ U := by
  let powers : Set G := Set.range (fun j : ℤ => g ^ j)
  let translate (j : ℤ) : Set G := (fun x : G => (g ^ j)⁻¹ * x) ⁻¹' U
  have hOpen (j : ℤ) : IsOpen (translate j) :=
    hU.preimage (continuous_const.mul continuous_id)
  have hCover : closure powers ⊆ ⋃ j, translate j := by
    intro x hx
    -- This preimage is xU⁻¹. An integer power in it supplies a translate containing x.
    let W : Set G := (fun y : G => y⁻¹ * x) ⁻¹' U
    have hW : IsOpen W := hU.preimage (continuous_inv.mul continuous_const)
    have hxW : x ∈ W := by
      change x⁻¹ * x ∈ U
      simpa only [inv_mul_cancel] using hOne
    obtain ⟨y, hyW, hyPowers⟩ := mem_closure_iff.mp hx W hW hxW
    obtain ⟨j, rfl⟩ := hyPowers
    exact Set.mem_iUnion.mpr ⟨j, hyW⟩
  have hCompact : IsCompact (closure powers) := isClosed_closure.isCompact
  obtain ⟨indices, hFiniteCover⟩ := hCompact.elim_finite_subcover translate hOpen hCover
  let radius : ℕ := indices.sup Int.natAbs
  refine ⟨radius + radius, ?_⟩
  intro n
  -- Center the interval at n + radius, so subtracting any covering index stays in it.
  have hCenter : g ^ (n + (radius : ℤ)) ∈ closure powers :=
    subset_closure (Set.mem_range_self (f := fun j : ℤ => g ^ j) (n + (radius : ℤ)))
  obtain ⟨j, hj, hTranslate⟩ := Set.mem_iUnion₂.mp (hFiniteCover hCenter)
  have hBound : j.natAbs ≤ radius := Finset.le_sup (f := Int.natAbs) hj
  have hAbs : |j| ≤ (radius : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr hBound
  obtain ⟨hLower, hUpper⟩ := abs_le.mp hAbs
  refine ⟨n + (radius : ℤ) - j, by omega, by omega, ?_⟩
  change (g ^ j)⁻¹ * g ^ (n + (radius : ℤ)) ∈ U at hTranslate
  have hExponent : -j + (n + (radius : ℤ)) = n + (radius : ℤ) - j := by omega
  rw [← zpow_neg g j, ← zpow_add, hExponent] at hTranslate
  exact hTranslate

/-- Joint returns for a finite family of exact real frequencies sampled at an arbitrary
real step. This applies to the clock steps `-1` and `Real.log 2` and allows exact aliases. -/
theorem exists_bounded_gap_exp_phase {ι : Type*} [Finite ι] (γ : ι → ℝ) (step : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ M : ℕ, ∀ n : ℤ, ∃ k : ℤ, n ≤ k ∧ k ≤ n + (M : ℤ) ∧
      ∀ i, ‖Complex.exp (↑((k : ℝ) * (step * γ i)) * Complex.I) - 1‖ < η := by
  let g : ι → Circle := fun i => Circle.exp (step * γ i)
  let U : Set (ι → Circle) :=
    ⋂ i : ι, (fun z : ι → Circle => (z i : ℂ)) ⁻¹' Metric.ball (1 : ℂ) η
  have hCoe : Continuous (fun z : Circle => (z : ℂ)) := by
    change Continuous (Subtype.val : Submonoid.unitSphere ℂ → ℂ)
    exact continuous_subtype_val
  have hU : IsOpen U :=
    isOpen_iInter_of_finite fun i => Metric.isOpen_ball.preimage (hCoe.comp (continuous_apply i))
  have hOne : (1 : ι → Circle) ∈ U := by
    refine Set.mem_iInter.mpr fun i => ?_
    change (((1 : ι → Circle) i) : ℂ) ∈ Metric.ball (1 : ℂ) η
    simpa only [Pi.one_apply, Circle.coe_one] using
      (Metric.mem_ball_self hη : (1 : ℂ) ∈ Metric.ball (1 : ℂ) η)
  obtain ⟨M, hM⟩ := exists_bounded_gap_zpow_mem g hU hOne
  refine ⟨M, fun n => ?_⟩
  obtain ⟨k, hLower, hUpper, hk⟩ := hM n
  refine ⟨k, hLower, hUpper, fun i => ?_⟩
  have hi := Set.mem_iInter.mp hk i
  change ((g ^ k) i : ℂ) ∈ Metric.ball (1 : ℂ) η at hi
  have hPhase : (g ^ k) i = Circle.exp ((k : ℝ) * (step * γ i)) := by
    calc
      (g ^ k) i = (g i) ^ k := map_zpow (Pi.evalMonoidHom (fun _ : ι => Circle) i) g k
      _ = Circle.exp ((k : ℝ) * (step * γ i)) := (Circle.exp_intCast_mul (step * γ i) k).symm
  simpa only [hPhase, Circle.coe_exp, Metric.mem_ball, dist_eq_norm] using hi

end ClockPhaseRecurrence

#print axioms ClockPhaseRecurrence.exists_bounded_gap_zpow_mem
#print axioms ClockPhaseRecurrence.exists_bounded_gap_exp_phase
