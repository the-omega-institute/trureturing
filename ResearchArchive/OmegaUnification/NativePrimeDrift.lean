import NativePrimeCalibration
namespace NativePrimeDrift
open NativePrimeRadius NativePrimeCalibration NativeWords NativeGainRH Filter
noncomputable section

def fits (n : ℕ) (E : ℝ) (K : ℕ → ℕ → ℝ) :=
  ∃ y : ℕ → ℝ, (∀ i ≥ n, 0 < y i ∧ |y i-squareError i^2| ≤ E) ∧
    ∀ i ≥ n, ∀ j ≥ n, y i ≤ K i j * y j

theorem pairs (n : ℕ) (E : ℝ) (K : ℕ → ℕ → ℝ) (he : 0 < E)
    (one : ∀ i j, 1 ≤ K i j) (diag : ∀ i, K i i = 1)
    (tri : ∀ i j k, K i k ≤ K i j * K j k) :
    fits n E K ↔ ∀ i ≥ n, ∀ j ≥ n, squareError i^2-E ≤ K i j*(squareError j^2+E) := by
  have pos (i j) : 0 < K i j := lt_of_lt_of_le zero_lt_one (one i j)
  constructor
  · rintro ⟨y,a,b⟩ i hi j hj
    have c := abs_le.mp (a i hi).2
    have d := abs_le.mp (a j hj).2
    exact le_trans (by linarith : squareError i^2-E ≤ y i)
      ((b i hi j hj).trans (mul_le_mul_of_nonneg_left (by linarith) (pos i j).le))
  intro p
  let S (i : ℕ) := {x : ℝ | ∃ j ≥ n, x = K i j*(squareError j^2+E)}
  have ne (i) : (S i).Nonempty := ⟨_,n,le_rfl,rfl⟩
  have lb (i) : E ∈ lowerBounds (S i) := by
    rintro x ⟨j,_,rfl⟩
    exact le_trans (le_add_of_nonneg_left (sq_nonneg _))
      (le_mul_of_one_le_left (by positivity) (one i j))
  have up (i j) (hj : n ≤ j) : sInf (S i) ≤ K i j*(squareError j^2+E) :=
    csInf_le ⟨_,lb i⟩ ⟨j,hj,rfl⟩
  refine ⟨fun i => sInf (S i),?_,?_⟩
  · intro i hi
    refine ⟨he.trans_le (le_csInf (ne i) (lb i)),abs_le.mpr ⟨?_,?_⟩⟩
    · have a : squareError i^2-E ≤ sInf (S i) := by
        apply le_csInf (ne i)
        rintro x ⟨j,hj,rfl⟩
        exact p i hi j hj
      linarith
    · have a := up i i hi
      rw [diag,one_mul] at a
      linarith
  · intro i _ j _
    rw [← div_le_iff₀' (pos i j)]
    apply le_csInf (ne j)
    rintro x ⟨k,hk,rfl⟩
    rw [div_le_iff₀' (pos i j),← mul_assoc]
    exact (up i k hk).trans (mul_le_mul_of_nonneg_right (tri i j k) (by positivity))

theorem uniform (n : ℕ) (E K : ℝ) (hk : 1 ≤ K) :
    fits n E (fun _ _ => K) ↔ peak n/(1+K) ≤ E := by
  have pk : 0 < K := by linarith
  rw [div_le_iff₀ (by linarith : 0 < 1+K)]
  constructor
  · rintro ⟨y,a,b⟩
    apply csSup_le (show (values n).Nonempty from ⟨_,n,le_rfl,rfl⟩)
    rintro x ⟨i,hi,rfl⟩
    have c : y i ≤ K*((0:ℝ)^2+E) := by
      apply ge_of_tendsto (((vanishes.pow 2).add_const E).const_mul K)
      filter_upwards [eventually_ge_atTop n] with j hj
      apply (b i hi j hj).trans
      exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (a j hj).2).2]) pk.le
    linarith [(abs_le.mp (a i hi).2).1]
  · intro p
    have he : 0 < E := pos_of_mul_pos_left ((positive n).trans_le p) (by linarith)
    let y (i : ℕ) := max E (squareError i^2-E)
    have lo (i) : E ≤ y i := le_max_left _ _
    have up (i) (hi : n ≤ i) : y i ≤ K*E :=
      max_le (le_mul_of_one_le_left he.le hk) (by linarith [below hi])
    refine ⟨y,?_,fun i hi j _ => (up i hi).trans (mul_le_mul_of_nonneg_left (lo j) pk.le)⟩
    intro i _
    refine ⟨he.trans_le (lo i),abs_le.mpr ⟨?_,?_⟩⟩
    · linarith [show squareError i^2-E ≤ y i from le_max_right _ _]
    · rw [sub_le_iff_le_add]
      exact max_le (by linarith [sq_nonneg (squareError i)]) (by linarith)

theorem recover (n : ℕ) (E η : ℝ) (ht : 0 ≤ η) (hu : η < 1) :
    fits n E (fun _ _ => (1+η)/(1-η)) ↔ radius n η ≤ E := by
  have p := sub_pos.mpr hu
  rw [uniform n E _ ((le_div_iff₀ p).mpr (by linarith))]
  have a : 1+(1+η)/(1-η) = 2/(1-η) := by field_simp; ring
  rw [a,div_div_eq_mul_div]
  unfold radius
  ring_nf


theorem boundedRH (K : ℕ → ℕ → ℝ) (B : ℝ)
    (lo : ∀ i j, 1 ≤ K i j) (hi : ∀ i j, K i j ≤ B) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, fits n ((C*windowRate n)^2) K) ↔
    RiemannHypothesis := by
  have hb := (lo 0 0).trans (hi 0 0)
  rw [← radiusRH 0 le_rfl zero_lt_one]
  simp only [radius,sub_zero,one_mul]
  constructor
  · rintro ⟨C,hc,h⟩
    have p : 0 < 1+B := by linarith
    refine ⟨(1+B)*C,by positivity,?_⟩
    filter_upwards [h] with n a
    obtain ⟨y,f,g⟩ := a
    have d := (uniform n ((C*windowRate n)^2) B hb).mp
      ⟨y,f,fun i u j v => (g i u j v).trans
        (mul_le_mul_of_nonneg_right (hi i j) (f j v).1.le)⟩
    rw [div_le_iff₀ p] at d
    rw [mul_assoc,mul_pow (1+B)]
    have t : 1+B ≤ (1+B)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right t (sq_nonneg (C*windowRate n)),peak_nn n]
  · rintro ⟨C,hc,h⟩
    refine ⟨C,hc,?_⟩
    filter_upwards [h] with n a
    obtain ⟨y,f,g⟩ := (uniform n ((C*windowRate n)^2) 1 le_rfl).mpr (by norm_num; exact a)
    exact ⟨y,f,fun i u j v => (g i u j v).trans
      (mul_le_mul_of_nonneg_right (lo i j) (f j v).1.le)⟩

#print axioms boundedRH
#print axioms pairs
#print axioms uniform
#print axioms recover
end
end NativePrimeDrift
