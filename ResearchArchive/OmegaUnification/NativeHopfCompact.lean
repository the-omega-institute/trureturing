import NativeHopfInfluence
namespace NativeHopfCompact
open NativeWords NativeHopfBridge NativeHopfTwoSides NativeHopfInfluence Real
noncomputable section

theorem continuousRead (d n : ℕ) (a : ℕ → ℕ) (f : ℕ → ℝ) :
    Continuous (fun h : ℕ → ℝ => bridge d a (raw (f+h)) n) := by
  have c (r m : ℕ) : Continuous (fun h : ℕ → ℝ => delta2^[r] (f+h) m) := by
    induction r generalizing m with
    | zero => exact continuous_const.add (continuous_apply m)
    | succ r ih =>
      simp only [Function.iterate_succ_apply',delta2]
      exact (ih m).sub (ih (2*m))
  simp only [formula,fold,change]
  exact (continuous_const.mul (Real.continuous_arcsin.comp
    (Real.continuous_sin.comp ((continuous_const.mul
      ((c d n).sub (c d (jump a n)))).div_const _)))).div_const _

theorem compatible (d : ℕ) (a : ℕ → ℕ) (f z ε δ : ℕ → ℝ) :
    (∃ h : ℕ → ℝ, (∀ m, |h m| ≤ ε m) ∧
      ∀ n, |bridge d a (raw (f+h)) n - z n| ≤ δ n) ↔
    ∀ F : Finset ℕ, ∃ h : ℕ → ℝ, (∀ m, |h m| ≤ ε m) ∧
      ∀ n ∈ F, |bridge d a (raw (f+h)) n - z n| ≤ δ n := by
  constructor
  · rintro ⟨h,b,e⟩ F
    exact ⟨h,b,fun n _ => e n⟩
  · intro h
    let B := Set.pi Set.univ fun m : ℕ => Set.Icc (-ε m) (ε m)
    have cp : IsCompact B := isCompact_univ_pi (fun _ => isCompact_Icc)
    let C := fun n => {u : ℕ → ℝ | |bridge d a (raw (f+u)) n - z n| ≤ δ n}
    have cl (n : ℕ) : IsClosed (C n) :=
      isClosed_le ((continuousRead d n a f).sub continuous_const).abs continuous_const
    have fin (F : Finset ℕ) : (B ∩ ⋂ n ∈ F, C n).Nonempty := by
      obtain ⟨u,b,e⟩ := h F
      exact ⟨u,fun m _ => abs_le.mp (b m),
        Set.mem_iInter.mpr fun n => Set.mem_iInter.mpr fun hn => e n hn⟩
    obtain ⟨u,b,e⟩ := cp.inter_iInter_nonempty C cl fin
    exact ⟨u,fun m => abs_le.mpr (b m (Set.mem_univ _)),fun n => Set.mem_iInter.mp e n⟩

theorem localTests (d : ℕ) (a : ℕ → ℕ) (f z ε δ : ℕ → ℝ) (he : ∀ m, 0 ≤ ε m) :
    (∃ h : ℕ → ℝ, (∀ m, |h m| ≤ ε m) ∧
      ∀ n, |bridge d a (raw (f+h)) n - z n| ≤ δ n) ↔
    ∀ F : Finset ℕ, ∃ h : ℕ → ℝ, ∀ n ∈ F,
      (∀ k ≤ d, |h (2^k*n)| ≤ ε (2^k*n) ∧
        |h (2^k*jump a n)| ≤ ε (2^k*jump a n)) ∧
      |bridge d a (raw (f+h)) n - z n| ≤ δ n := by
  rw [compatible]
  constructor
  · intro t F
    obtain ⟨h,b,e⟩ := t F
    exact ⟨h,fun n hn => ⟨fun _ _ => ⟨b _,b _⟩,e n hn⟩⟩
  · intro t F
    obtain ⟨h,b⟩ := t F
    let v := fun m => if |h m| ≤ ε m then h m else 0
    refine ⟨v,fun m => ?_,fun n hn => ?_⟩
    · unfold v
      split
      · assumption
      · simpa using he m
    have eq (m : ℕ) (hm : |h m| ≤ ε m) :
        raw (f+v) m = raw (f+h) m := by
      simp [raw,NativeHopfFinitePhase.view,v,hm]
    have q : bridge d a (raw (f+v)) n = bridge d a (raw (f+h)) n :=
      support d n a _ _ fun k hk => ⟨eq _ ((b n hn).1 k hk).1,eq _ ((b n hn).1 k hk).2⟩
    rw [q]
    exact (b n hn).2

#print axioms localTests
#print axioms compatible
end
end NativeHopfCompact
