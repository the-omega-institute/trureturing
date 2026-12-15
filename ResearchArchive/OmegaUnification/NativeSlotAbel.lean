import D5.S3.Weil.ZeroData.CumulativeRiemannVonMangoldt
namespace NativeSlotAbel
open Real Filter Set MeasureTheory
noncomputable section

theorem abel (a b : ℝ) (f g : ℝ → ℝ)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (g t) t) (hg : ContinuousOn g (Icc a b)) :
    (∫ t in Icc a b, (Zeta23.Ncount a t : ℝ)*g t) =
    (Zeta23.Ncount a b : ℝ)*f b -
      ∑ ρ ∈ (Zeta23.zerosIn_finite a b).toFinset, (Zeta23.zeroMult ρ : ℝ)*f ρ.im := by
  classical
  let S := (Zeta23.zerosIn_finite a b).toFinset
  let k := fun (ρ : ℂ) => (Ici ρ.im).indicator (fun t => (Zeta23.zeroMult ρ : ℝ)*g t)
  have count (t : ℝ) : (Zeta23.Ncount a t : ℝ) =
      ∑ ρ ∈ (Zeta23.zerosIn_finite a t).toFinset, (Zeta23.zeroMult ρ : ℝ) := by
    rw [Zeta23.Ncount, finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite a t)]
    exact Nat.cast_sum _ _
  have eq : EqOn (fun t => (Zeta23.Ncount a t : ℝ)*g t)
      (fun t => ∑ ρ ∈ S, k ρ t) (Icc a b) := by
    intro t ht
    have e : (Zeta23.zerosIn_finite a t).toFinset = S.filter (fun ρ => ρ.im ≤ t) := by
      ext ρ
      simp only [S,Finset.mem_filter,Set.Finite.mem_toFinset,Zeta23.zerosIn,Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨⟨h.1,h.2.1,h.2.2.trans ht.2⟩,h.2.2⟩,
        fun h => ⟨h.1.1,h.1.2.1,h.2⟩⟩
    dsimp only
    rw [count t,e,Finset.sum_mul,Finset.sum_filter]
    simp only [k,Set.indicator,mem_Ici]
  have hi (ρ : ℂ) (_ : ρ ∈ S) : IntegrableOn (k ρ) (Icc a b) :=
    (hg.integrableOn_Icc.const_mul _).indicator measurableSet_Ici
  rw [setIntegral_congr_fun measurableSet_Icc eq,integral_finsetSum S hi,count b,
    Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ρ hr
  simp only [S,Set.Finite.mem_toFinset,Zeta23.zerosIn,Set.mem_ofPred_eq] at hr
  have e : Icc a b ∩ Ici ρ.im = Icc ρ.im b := by
    ext t
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hr.2.1.le.trans h.1,h.2⟩,h.1⟩⟩
  have sub : uIcc ρ.im b ⊆ Icc a b := by
    rw [uIcc_of_le hr.2.2]
    exact Icc_subset_Icc_left hr.2.1.le
  unfold k
  rw [setIntegral_indicator measurableSet_Ici,e,integral_const_mul,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hr.2.2,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t h => hf t (sub h))
      (hg.mono sub).intervalIntegrable,mul_sub]

#print axioms abel
end
end NativeSlotAbel
