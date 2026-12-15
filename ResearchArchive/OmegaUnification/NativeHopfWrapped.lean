import NativeHopfSharedNoise
namespace NativeHopfWrapped
open NativeWords NativeHopfNormal NativeHopfCanonical NativeHopfNoiseGain NativeHopfTruncate Finset
noncomputable section
local notation "D" => NativeHopfSharedNoise.diff

def wrapped (S : Finset ℕ) (n J : ℕ) (e : ℕ → ℝ) :=
  ∑ j ∈ range J, ((j:ℝ)+1)*reduceArc (signedArc S (2^j*n)+D e j)

theorem distance (S : Finset ℕ) (n J : ℕ) (e : ℕ → ℝ) :
    circular (wrapped S n J e - approx S n J) =
      circular (measured S n J (D e) - approx S n J) := by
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

theorem cap (x : ℝ) : circular x ≤ min 128 |x| := by
  have hb : BddBelow (Set.range (fun k : ℤ => |x - 256*(k:ℝ)|)) :=
    ⟨0,by rintro _ ⟨k,rfl⟩; exact abs_nonneg _⟩
  refine le_min ?_ ?_
  · rw [nearest,reduceArc,branch,abs_le]
    constructor <;> linarith [Int.floor_le (x/256+1/2),Int.lt_floor_add_one (x/256+1/2)]
  · simpa [circular] using ciInf_le hb (0:ℤ)

theorem sharp (S : Finset ℕ) (n J : ℕ) (hj : 0 < J) (ε B : ℝ) (hε : 0 ≤ ε) :
    (∀ e : ℕ → ℝ, (∀ j ≤ J+1, |e j| ≤ ε) →
      circular (wrapped S n J e - approx S n J) ≤ B) ↔
      min 128 (2*((J:ℝ)+1)*ε) ≤ B := by
  constructor
  · intro h
    let L := 2*((J:ℝ)+1)
    let M := min 128 (L*ε)
    have hl : 0 < L := by unfold L; positivity
    have hm : 0 ≤ M := le_min (by norm_num) (mul_nonneg hl.le hε)
    let t := M/L
    have ht : 0 ≤ t := div_nonneg hm hl.le
    have hu : t ≤ ε := (div_le_iff₀ hl).mpr (by rw [mul_comm]; exact min_le_right _ _)
    let e := fun j : ℕ => if j = J then -t else t
    have he (j : ℕ) (_ : j ≤ J+1) : |e j| ≤ ε := by
      unfold e
      split <;> simpa [abs_of_nonneg ht] using hu
    have w : e 0 - ((J:ℝ)+1)*e J + J*e (J+1) = M := by
      simp only [e,ite_eq_right (Ne.symm hj.ne'),ite_true,ite_eq_right (Nat.succ_ne_self J)]
      calc
        _ = t*L := by unfold L; ring
        _ = M := div_mul_cancel₀ M hl.ne'
    have a := h e he
    rw [distance,NativeHopfSharedNoise.endpoint,w,
      circular_small M (by rw [abs_of_nonneg hm]; exact min_le_left _ _),abs_of_nonneg hm] at a
    exact a
  · intro h e he
    rw [distance]
    have a := (NativeHopfSharedNoise.sharp S n J hj ε _ hε).mpr le_rfl e he
    exact (cap _).trans ((min_le_min le_rfl a).trans h)

#print axioms sharp
#print axioms distance
end
end NativeHopfWrapped
