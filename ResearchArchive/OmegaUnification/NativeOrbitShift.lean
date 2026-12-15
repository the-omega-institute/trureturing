import NativeOrbitNoiseRH
namespace NativeOrbitShift
open NativeWords NativeMeeting Real Filter
noncomputable section

theorem plus (F : ℕ → ℕ) (X Y : ℕ → ℝ) (hx : single F X) (hy : single F Y) :
    single F (fun i => X i + Y i) := by
  obtain ⟨A,hA,a⟩ := hx
  obtain ⟨B,hB,b⟩ := hy
  refine ⟨√(A^2+B^2),by positivity,?_⟩
  filter_upwards [a,b] with i u v
  simp only [mul_pow,sq_sqrt (by positivity : 0 ≤ A^2+B^2)]
  rw [abs_le] at u v ⊢
  constructor <;> linarith

theorem minus (F : ℕ → ℕ) (X Y : ℕ → ℝ) (hx : single F X) (hy : single F Y) :
    single F (fun i => X i - Y i) := by
  have n : single F (fun i => -Y i) := by
    obtain ⟨C,hC,c⟩ := hy
    refine ⟨C,hC,?_⟩
    filter_upwards [c] with i h
    rw [neg_sub_neg,abs_sub_comm]
    exact h
  simpa only [sub_eq_add_neg] using plus F X _ hx n

theorem classification (F : ℕ → ℕ) (d : ℕ → ℝ) :
    (∀ Y, single F Y ↔ single F (fun i => Y i-d i)) ↔ single F d := by
  constructor
  · intro h
    apply (h d).mpr
    refine ⟨0,le_rfl,?_⟩
    filter_upwards with i
    simp
  · intro hd Y
    refine ⟨fun h => minus F Y d h hd,fun h => ?_⟩
    simpa only [sub_add_cancel] using plus F _ d h hd

theorem criterion (F : ℕ → ℕ) (Y d : ℕ → ℝ) (a b B : ℝ)
    (g : ∀ᶠ i in atTop, 2*i ≤ F i) (hd : single F d)
    (ha : 0 < a) (hb : 0 < b) (hB : 0 ≤ B)
    (h : ∀ᶠ i in atTop, a*squareError i^2-B*windowRate i^2 ≤ Y i-d i ∧
      Y i-d i ≤ b*squareError i^2+B*windowRate i^2) :
    single F Y ↔ RiemannHypothesis := by
  rw [(classification F d).mpr hd Y]
  apply NativeOrbitNoiseRH.criterion F _ (fun _ => 0) a b B g
    (Eventually.of_forall fun _ => rfl) ha hb hB
  simpa only [sub_zero] using h

#print axioms classification
#print axioms criterion
end
end NativeOrbitShift
