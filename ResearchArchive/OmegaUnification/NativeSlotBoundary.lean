import NativeSlotSign
namespace NativeSlotBoundary
open Real Filter NativeSlotSign NativeSlotZero
open scoped Topology
noncomputable section

def cutoff (a d : ℝ) := a * log (1/d) / d

theorem path (D : ℕ → ℝ) (hd : ∀ᶠ n in atTop, 0 < D n)
    (hD : Tendsto D atTop (𝓝 0)) (a : ℝ) (ha : 0 < a) :
    Tendsto (fun n => cutoff a (D n)) atTop atTop ∧
    Tendsto (fun n => cutoff a (D n)*D n/log (1/D n)) atTop (𝓝 a) := by
  have r : Tendsto (fun n => (D n)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hD,hd⟩)
  have l := tendsto_log_atTop.comp r
  constructor
  · simpa [cutoff,div_eq_mul_inv,Function.comp_def] using
      (l.const_mul_atTop ha).atTop_mul_atTop₀ r
  · apply tendsto_const_nhds.congr'
    filter_upwards [hd,l.eventually (eventually_gt_atTop 0)] with n p q
    have z : 0 < log (1/D n) := by simpa using q
    unfold cutoff
    field_simp

theorem opposite (D : ℕ → ℝ) (hd : ∀ᶠ n in atTop, 0 < D n)
    (hD : Tendsto D atTop (𝓝 0)) :
    ∃ (k : ℕ → ℕ) (L R : ℕ → ℝ),
      Tendsto k atTop atTop ∧ Tendsto L atTop atTop ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n => L n*D (k n)/log (1/D (k n))) atTop (𝓝 boundary) ∧
      Tendsto (fun n => R n*D (k n)/log (1/D (k n))) atTop (𝓝 boundary) ∧
      ∀ n, 0 < deficit L (D ∘ k) n ∧ deficit R (D ∘ k) n < 0 := by
  have p : 0 < boundary := by
    have := NativeSlotCutoff.positiveSix
    unfold boundary
    positivity
  let δ := fun n : ℕ => boundary / ((n:ℝ)+2)
  have e : Tendsto δ atTop (𝓝 0) :=
    (tendsto_const_nhds (x := boundary)).div_atTop (tendsto_atTop_mono (fun n : ℕ => show (n:ℝ) ≤ (n:ℝ)+2 by linarith) tendsto_natCast_atTop_atTop)
  have pick (n : ℕ) : ∃ i ≥ n,
      let l := fun j => cutoff (boundary-δ n) (D j)
      let r := fun j => cutoff (boundary+δ n) (D j)
      n ≤ l i ∧ n ≤ r i ∧ 0 < deficit l D i ∧ deficit r D i < 0 ∧
      l i*D i/log (1/D i) = boundary-δ n ∧ r i*D i/log (1/D i) = boundary+δ n := by
    have z : 0 < δ n := by unfold δ; positivity
    have t : δ n < boundary := by
      unfold δ
      exact div_lt_self p (by linarith [Nat.cast_nonneg (α := ℝ) n])
    obtain ⟨u,v⟩ := path D hd hD _ (sub_pos.mpr t)
    obtain ⟨w,y⟩ := path D hd hD _ (add_pos p z)
    have b := below _ D _ (sub_pos.mpr t) hd hD u v (by linarith)
    have c := above _ D _ (add_pos p z) hd hD w y (by linarith)
    have g := hD.eventually (gt_mem_nhds zero_lt_one)
    obtain ⟨i,h,a,f,s,m,d,j⟩ := ((eventually_ge_atTop n).and
      ((u.eventually (eventually_ge_atTop (n:ℝ))).and ((w.eventually (eventually_ge_atTop (n:ℝ))).and
        (b.and (c.and (hd.and g)))))).exists
    refine ⟨i,h,a,f,s,m,?_⟩
    have q := log_pos ((one_lt_div d).mpr (show D i < 1 from j))
    dsimp only [cutoff]
    constructor <;> field_simp
  choose k hk h using pick
  refine ⟨k,fun n => cutoff (boundary-δ n) (D (k n)),fun n => cutoff (boundary+δ n) (D (k n)),
    tendsto_atTop_mono hk tendsto_id, tendsto_atTop_mono (fun n => (h n).1) tendsto_natCast_atTop_atTop,
    tendsto_atTop_mono (fun n => (h n).2.1) tendsto_natCast_atTop_atTop,?_,?_,
    fun n => ⟨(h n).2.2.1,(h n).2.2.2.1⟩⟩
  · have a := e.const_sub boundary
    rw [sub_zero] at a
    exact a.congr' (Eventually.of_forall fun n => (h n).2.2.2.2.1.symm)
  · have a := e.const_add boundary
    rw [add_zero] at a
    exact a.congr' (Eventually.of_forall fun n => (h n).2.2.2.2.2.symm)

#print axioms path
#print axioms opposite
end
end NativeSlotBoundary
