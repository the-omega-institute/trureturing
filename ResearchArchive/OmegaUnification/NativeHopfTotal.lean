import NativeHopfWrapped
namespace NativeHopfTotal
open NativeWords NativeHopfNormal NativeHopfCanonical NativeHopfNoiseGain NativeHopfTruncate NativeHopfWrapped Finset
noncomputable section
local notation "D" => NativeHopfSharedNoise.diff

theorem shift (x : ℝ) (S : Finset ℕ) (n J : ℕ) (e : ℕ → ℝ) :
    circular (wrapped S n J e - x) =
      circular (measured S n J (D e) - x) := by
  let k (j : ℕ) : ℤ := -((j:ℤ)+1)*branch (signedArc S (2^j*n)+D e j)
  have h (m : ℕ) : wrapped S n m e = measured S n m (D e) +
      256*((∑ j ∈ range m, k j : ℤ):ℝ) := by
    induction m with
    | zero => simp [wrapped,measured]
    | succ m ih =>
      unfold wrapped measured at *
      rw [sum_range_succ,sum_range_succ,sum_range_succ,ih]
      unfold k reduceArc
      push_cast
      ring
  rw [h,add_sub_right_comm,circular_shift]


theorem reduce (x y : ℝ) :
    circular (x+y) = circular (reduceArc x+y) := by
  have e : x+y = reduceArc x+y+256*(branch x:ℝ) := by unfold reduceArc; ring
  conv_lhs => rw [e,circular_shift]

theorem attain (x R : ℝ) (hr : 0 ≤ R) :
    ∃ y, |y| ≤ R ∧ circular (x+y) = min 128 (circular x+R) := by
  let a := reduceArc x
  let t := min 128 (|a|+R)
  have lo : |a| ≤ t := le_min (by rw [← nearest]; exact (cap x).trans (min_le_left _ _))
    (le_add_of_nonneg_right hr)
  have hi : t ≤ 128 := min_le_left _ _
  have hu : t ≤ |a|+R := min_le_right _ _
  have ht : 0 ≤ t := (abs_nonneg _).trans lo
  rw [nearest]
  change ∃ y, |y| ≤ R ∧ circular (x+y) = t
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h] at lo hu
    refine ⟨t-a,abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
    rw [reduce,show reduceArc x+(t-a) = t by unfold a; ring,
      circular_small t (by rwa [abs_of_nonneg ht]),abs_of_nonneg ht]
  · rw [abs_of_nonpos h] at lo hu
    refine ⟨-t-a,abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
    rw [reduce,show reduceArc x+(-t-a) = -t by unfold a; ring,
      circular_small (-t) (by rwa [abs_neg,abs_of_nonneg ht]),abs_neg,abs_of_nonneg ht]

theorem total (S : Finset ℕ) (n J : ℕ) (hj : 0 < J) (x ε B : ℝ) (hε : 0 ≤ ε) :
    (∀ e : ℕ → ℝ, (∀ j ≤ J+1, |e j| ≤ ε) →
      circular (wrapped S n J e - x) ≤ B) ↔
      min 128 (circular (approx S n J-x) + 2*((J:ℝ)+1)*ε) ≤ B := by
  let L := 2*((J:ℝ)+1)
  have hl : 0 < L := by unfold L; positivity
  have ident (e : ℕ → ℝ) : circular (wrapped S n J e - x) =
      circular ((approx S n J-x)+(measured S n J (D e)-approx S n J)) := by
    rw [shift]
    congr 1
    ring
  constructor
  · intro h
    obtain ⟨y,hy,eq⟩ := attain (approx S n J-x) (L*ε) (mul_nonneg hl.le hε)
    let t := y/L
    have hu : |t| ≤ ε := by
      rw [show t = y/L by rfl,abs_div,abs_of_pos hl,div_le_iff₀ hl,mul_comm ε]
      exact hy
    let e := fun j : ℕ => if j = J then -t else t
    have he (j : ℕ) (_ : j ≤ J+1) : |e j| ≤ ε := by
      unfold e
      split <;> simpa only [abs_neg] using hu
    have w : e 0 - ((J:ℝ)+1)*e J + J*e (J+1) = y := by
      simp only [e,ite_eq_right (Ne.symm hj.ne'),ite_true,ite_eq_right (Nat.succ_ne_self J)]
      calc
        _ = t*L := by unfold L; ring
        _ = y := div_mul_cancel₀ y hl.ne'
    have a := h e he
    rw [ident,NativeHopfSharedNoise.endpoint,w,eq] at a
    exact a
  · intro h e he
    have a := (NativeHopfSharedNoise.sharp S n J hj ε _ hε).mpr le_rfl e he
    rw [ident,reduce]
    apply (cap _).trans
    apply le_trans _ h
    apply min_le_min le_rfl
    rw [nearest]
    exact (abs_add_le _ _).trans (add_le_add le_rfl a)

#print axioms total
end
end NativeHopfTotal
