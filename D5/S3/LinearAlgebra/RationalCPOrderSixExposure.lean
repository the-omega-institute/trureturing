/- GID: D5/S3/LinearAlgebra/RationalCPOrderSixExposure
   generality: I
   mirror-B: D5/B/S3/LinearAlgebra/RationalCPOrderSixExposure
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Actual copositive exposure and all zero-support arcs for the literal order-six CP witness. -/
import D5.S3.LinearAlgebra.RationalCPOrderSixStationarity
import D5.S3.LinearAlgebra.RationalCPOrderSixData

noncomputable section
open Matrix Set Filter
open scoped Matrix BigOperators
set_option autoImplicit false
namespace D5.S3.LinearAlgebra.RationalCPOrderSixExposure
open D5.S3.LinearAlgebra.RationalCPOrderSixStationarity
open D5.S3.LinearAlgebra.RationalCPOrderSixData

def S : Mat := fun i j => eval (Sdata i j)
theorem S_symm : S.IsSymm := by
  ext i j
  exact congrArg eval (Sdata_symm j i)

theorem mask_exists (x : Vec) : ∃ m : Fin 64, ∀ i : Fin 6,
    active m i = true ↔ 0 < x i := by
  classical
  let n : ℕ := (if 0 < x 0 then 1 else 0)+(if 0 < x 1 then 2 else 0)+
    (if 0 < x 2 then 4 else 0)+(if 0 < x 3 then 8 else 0)+
    (if 0 < x 4 then 16 else 0)+(if 0 < x 5 then 32 else 0)
  have hn : n < 64 := by dsimp [n]; split_ifs <;> decide
  refine ⟨⟨n,hn⟩,?_⟩
  intro i
  fin_cases i <;> simp only [active, n] <;>
    split_ifs <;> norm_num at * <;> simp_all

def extVec (x : Vec) (ell : ℝ) : Fin 7 → ℝ := fun j =>
  if hj : j.val < 6 then x (Fin.castLT j hj) else ell

theorem row_system (m : Fin 64) (x : Vec) (ell : ℝ) (hx : Simplex x)
    (hm : ∀ i : Fin 6, active m i = true ↔ 0 < x i)
    (hstat : ∀ i, 0 < x i → (S *ᵥ x) i = ell) :
    ∀ i : Fin 7, (∑ j : Fin 7, eval (coeff m i j) * extVec x ell j) =
      if i.val = 6 then 1 else 0 := by
  intro i
  by_cases hi : i.val < 6
  · let k : Fin 6 := Fin.castLT i hi
    have hki : k.val = i.val := rfl
    have hin : i.val ≠ 6 := Nat.ne_of_lt hi
    by_cases ha : active m k = true
    · have h := hstat k ((hm k).1 ha)
      rw [Fin.sum_univ_castSucc]
      simp only [coeff, hi, dite_eq_left, k, ha, ite_true, hin, ite_false, extVec,
        Fin.val_castSucc, Fin.val_last]
      have hcast : ∀ j : Fin 6, (Fin.castLT j.castSucc j.isLt : Fin 6) = j := by
        intro j; rfl
      simp only [Fin.isLt, dite_eq_left, hcast, Nat.lt_irrefl, eval]
      simp
      change (∑ j, S k j*x j) - ell = 0
      rw [← Matrix.mulVec_apply_eq_sum, h]
      ring
    · have hzero : x k = 0 := le_antisymm (le_of_not_gt (fun hp => ha ((hm k).2 hp))) (hx.1 k)
      have haf : active m k = false := Bool.eq_false_iff.mpr ha
      rw [Fin.sum_univ_castSucc]
      simp only [coeff, hi, dite_eq_left, k, haf, ite_false, hin, extVec, Fin.val_castSucc,
        Fin.val_last]
      have hlast : i ≠ Fin.last 6 := by intro h; exact hin (congrArg Fin.val h)
      have heq : ∀ j : Fin 6, i = j.castSucc ↔ k = j := by
        intro j
        constructor
        · intro h; apply Fin.ext; exact congrArg (fun z : Fin 7 => z.val) h
        · intro h; apply Fin.ext; exact congrArg (fun z : Fin 6 => z.val) h
      have hcast : ∀ j : Fin 6, (Fin.castLT j.castSucc j.isLt : Fin 6) = j := by intro j; rfl
      simp only [Fin.isLt, dite_eq_left, hcast, Nat.lt_irrefl, heq, hlast, ite_false]
      simp [eval]
      rw [Finset.sum_eq_single k]
      · simp [hzero]
      · intro j _ hj; simp [Ne.symm hj]
      · simp
  · have hi' : i.val = 6 := by omega
    rw [Fin.sum_univ_castSucc]
    simp only [coeff, extVec, Fin.val_castSucc, Fin.val_last, Fin.isLt,
      ite_true, dite_eq_left, Nat.lt_irrefl, ite_false, hi']
    have hcast : ∀ j : Fin 6, (Fin.castLT j.castSucc j.isLt : Fin 6) = j := by intro j; rfl
    simp [eval, hcast, hx.2]

theorem certificate_value (m : Fin 64) (x : Vec) (ell : ℝ) (hx : Simplex x)
    (hm : ∀ i : Fin 6, active m i = true ↔ 0 < x i)
    (hstat : ∀ i, 0 < x i → (S *ᵥ x) i = ell) :
    (∑ j : Fin 7, (if j.val=(mode m).val then 1 else 0 : ℝ) * extVec x ell j) =
      eval (cert m 6) := by
  have hrows := row_system m x ell hx hm hstat
  have hcert (j : Fin 7) :
      (∑ i : Fin 7, eval (cert m i) * eval (coeff m i j)) =
        if j.val=(mode m).val then 1 else 0 := by
    have h := congrArg eval (certificate_identity m j)
    rw [eval_sum] at h
    simp_rw [eval_mul] at h
    split_ifs at h ⊢ <;> simpa [eval] using h
  calc
    _ = ∑ j : Fin 7, (∑ i : Fin 7, eval (cert m i) * eval (coeff m i j)) * extVec x ell j := by
      simp_rw [hcert]
    _ = ∑ i : Fin 7, eval (cert m i) *
        (∑ j : Fin 7, eval (coeff m i j) * extVec x ell j) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ = eval (cert m 6) := by
      simp_rw [hrows]
      rw [Fin.sum_univ_castSucc]
      simp
      apply Finset.sum_eq_zero
      intro i _
      simp [Nat.ne_of_lt i.isLt]

theorem certificate_at_index (m : Fin 64) (x : Vec) (ell : ℝ) (hx : Simplex x)
    (hm : ∀ i : Fin 6, active m i = true ↔ 0 < x i)
    (hstat : ∀ i, 0 < x i → (S *ᵥ x) i = ell)
    (j : Fin 7) (hj : j.val = (mode m).val) :
    extVec x ell j = eval (cert m 6) := by
  have h := certificate_value m x ell hx hm hstat
  rw [← hj] at h
  simp_rw [← Fin.ext_iff, ite_mul, one_mul, zero_mul] at h
  simpa using h

theorem stationary_certificate (x : Vec) (ell : ℝ) (hx : Simplex x)
    (hstat : ∀ i, 0 < x i → (S *ᵥ x) i = ell) :
    0 ≤ ell ∧ (ell=0 → ∃ a : Fin 6, ∀ i, 0 < x i → arc a i) := by
  obtain ⟨m,hm⟩ := mask_exists x
  rcases certificate_mode m with h|h|h
  · obtain ⟨hm7,hpos,hn⟩ := h
    have hv := certificate_value m x ell hx hm hstat
    have hne : ∀ j : Fin 7, j.val ≠ 7 := fun j => Nat.ne_of_lt j.isLt
    simp [hm7,hne] at hv
    exact False.elim (hn (eval_eq_zero hv.symm))
  · obtain ⟨hm6,hact,hn⟩ := h
    let j : Fin 7 := ⟨(mode m).val, by omega⟩
    have hv := certificate_at_index m x ell hx hm hstat j rfl
    have he : extVec x ell j = x (targetIndex m) := by
      unfold extVec
      have hlt : j.val < 6 := hm6
      rw [dite_eq_left hlt]
      congr 1
      apply Fin.ext
      simp [targetIndex, j, Nat.mod_eq_of_lt hm6]
    have hpos := (hm (targetIndex m)).1 hact
    have hneg := eval_nn hn
    rw [eval_neg] at hneg
    rw [he] at hv
    linarith
  · obtain ⟨hm6,hn,harc⟩ := h
    have hv := certificate_at_index m x ell hx hm hstat (Fin.last 6) (by simpa using hm6.symm)
    have he : extVec x ell (Fin.last 6) = ell := by simp [extVec]
    rw [he] at hv
    refine ⟨hv.symm ▸ eval_nn hn, ?_⟩
    intro hz
    have hc : cert m 6 = 0 := eval_eq_zero (hv.symm.trans hz)
    exact ⟨arcStart m,fun i hi => harc hc i ((hm i).2 hi)⟩

theorem copositive (x : Vec) (hn : ∀ i, 0 ≤ x i) : 0 ≤ quad S x := by
  obtain ⟨y,hy,hmin⟩ := exists_minimum S
  have hmin0 := (stationary_certificate y (quad S y) hy
    (stationary_of_min S_symm y hy hmin)).1
  by_cases hzero : x = 0
  · simp [hzero, quad]
  have hsimplex := normalized_simplex x hn hzero
  have hpos := sum_pos_of_nonzero x hn hzero
  have hnq := hmin0.trans (hmin _ hsimplex)
  rw [quad_normalize S x _ hpos.ne'] at hnq
  have hh := mul_nonneg hnq (sq_nonneg (∑ i, x i))
  rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hpos.ne')] at hh

theorem arc_of_zero (x : Vec) (hn : ∀ i, 0 ≤ x i) (hq : quad S x = 0) :
    ∃ a : Fin 6, ∀ i, x i ≠ 0 → arc a i := by
  by_cases hzero : x = 0
  · exact ⟨0,fun i hi => (hi (congrFun hzero i)).elim⟩
  let y : Vec := fun i => x i / (∑ j, x j)
  have hy : Simplex y := normalized_simplex x hn hzero
  have hp := sum_pos_of_nonzero x hn hzero
  have hqy : quad S y = 0 := by
    dsimp [y]
    rw [quad_normalize S x _ hp.ne', hq, zero_div]
  have hmin : ∀ z : Vec, Simplex z → quad S y ≤ quad S z := fun z hz => hqy ▸ copositive z hz.1
  obtain ⟨a,ha⟩ := (stationary_certificate y (quad S y) hy
    (stationary_of_min S_symm y hy hmin)).2 hqy
  refine ⟨a,fun i hi => ha i ?_⟩
  exact div_pos (lt_of_le_of_ne (hn i) (Ne.symm hi)) hp

end D5.S3.LinearAlgebra.RationalCPOrderSixExposure
