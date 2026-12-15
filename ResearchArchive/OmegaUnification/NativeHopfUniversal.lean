import NativeHopfReadout
namespace NativeHopfUniversal
open NativeHopfMinimax NativeHopfRectangle NativeHopfReadout Filter
open scoped Topology
noncomputable section

theorem universal (a b : ℕ → ℕ) :
    (∀ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) →
      Tendsto (fun j => rect (a j) (b j) (diff f)) atTop (𝓝 (f 0))) ↔
    Tendsto a atTop atTop ∧ Tendsto b atTop atTop := by
  constructor
  · intro h
    have both (k : ℕ) : ∀ᶠ j in atTop, k < a j ∧ k < b j := by
      let f := fun i : ℕ => if i ≤ k then (1:ℝ) else 0
      have hf : Tendsto f atTop (𝓝 0) := by
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_gt_atTop k] with i hi
        simp [f,hi.not_ge]
      have hp := (h f hf).eventually (lt_mem_nhds (show 0 < f 0 by simp [f]))
      filter_upwards [hp] with j hj
      change 0 < rect (a j) (b j) (diff f) at hj
      rw [rect,rectangle] at hj
      simp only [f,Nat.zero_le,ite_true] at hj
      split_ifs at hj <;> first | omega | norm_num at hj
    constructor
    · exact tendsto_atTop.2 fun k => (both k).mono fun _ h' => h'.1.le
    · exact tendsto_atTop.2 fun k => (both k).mono fun _ h' => h'.2.le
  · rintro ⟨ha,hb⟩ f hf
    have hab : Tendsto (fun j => a j+b j) atTop atTop :=
      tendsto_atTop_mono (fun j => Nat.le_add_right (a j) (b j)) ha
    have h := (((hf.comp ha).const_sub (f 0)).sub (hf.comp hb)).add (hf.comp hab)
    simpa only [rect,rectangle,Function.comp_def,sub_zero,add_zero] using h

theorem stable (a b : ℕ → ℕ) (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    (ε δ : ℕ → ℝ) (he : ∀ j, 0 ≤ ε j) (hd : ∀ j, 0 ≤ δ j) :
    (∀ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) →
      ∀ e u : ℕ → ℕ → ℝ, (∀ j i, |e j i| ≤ ε j) → (∀ j i, |u j i| ≤ δ j) →
      Tendsto (fun j => rect (a j) (b j)
        (fun i => diff f i + (diff (e j) i + u j i))) atTop (𝓝 (f 0))) ↔
    Tendsto a atTop atTop ∧ Tendsto b atTop atTop ∧
      Tendsto (fun j => 4*ε j + (a j:ℝ)*b j*δ j) atTop (𝓝 0) := by
  constructor
  · intro h
    have hc := (universal a b).mp (by
      intro f hf
      have z (i : ℕ) : diff (fun _ => 0) i = 0 := by simp [diff]
      simpa only [z,add_zero] using h f hf (fun _ _ => 0) (fun _ _ => 0)
        (fun j _ => by simpa using he j) (fun j _ => by simpa using hd j))
    refine ⟨hc.1,hc.2,?_⟩
    have witness (j : ℕ) := (mixed _ _ (ha j) (hb j) _ _ (he j) (hd j)).1
    simp only [Set.mem_ofPred_eq] at witness
    choose e u h1 h2 eq using witness
    have t := (h (fun _ => 0) tendsto_const_nhds e u h1 h2).abs
    simp only [diff,sub_zero,zero_add,abs_zero] at t
    simp only [funext eq,diff]
    exact t
  · rintro ⟨h1,h2,ht⟩ f hf e u h k
    have t := (universal a b).mpr ⟨h1,h2⟩ f hf
    have hn : Tendsto (fun j => rect (a j) (b j) (fun i => diff (e j) i + u j i))
        atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) ht
      rw [Real.norm_eq_abs]
      exact (mixed _ _ (ha j) (hb j) _ _ (he j) (hd j)).2 ⟨e j,u j,h j,k j,rfl⟩
    simpa only [rect,Finset.sum_add_distrib,add_zero] using t.add hn

#print axioms stable
#print axioms universal
end
end NativeHopfUniversal
