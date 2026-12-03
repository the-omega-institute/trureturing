/- GID: D5/S3/StatisticalMechanics/Potts/StripDefects/HardinOneDefectRationalSeries
   generality: I
   mirror-B: D5/B/S3/StatisticalMechanics/Potts/StripDefects/HardinOneDefectRationalSeries
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact formal generating functions for five literal one-defect strip counts. -/

/-
admission_basis: escape-witness
escape_witness: coeff_conv identifies every coefficient of a polynomial times an arbitrary
integer series with a recursively truncated convolution. The induction is used by
ratio_of_recurrence to handle both the initial coefficients and the recurrence tail.
a229529_series, a229530_series, a229531_series, a229535_series, a229536_series:
proof_shape=content, using coeff_conv through ratio_of_recurrence.
-/

import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic
import D5.S3.StatisticalMechanics.Potts.CrossedStripDefects.HardinA229529Strip
import D5.S3.StatisticalMechanics.Potts.CrossedStripDefects.HardinA229530Strip
import D5.S3.StatisticalMechanics.Potts.CrossedStripDefects.HardinA229531Strip
import D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229535Strip
import D5.S3.StatisticalMechanics.Potts.CrossedStripDefects.HardinA229536Strip

/-! Rational generating functions with the size-one count as constant coefficient.
The five formulas use three colours and the adjacency rules of the five Hardin strips.
For another strip, the convolution argument requires its own recurrence and initial counts. -/

namespace D5.S3.StatisticalMechanics.Potts.StripDefects.HardinOneDefectRationalSeries

open PowerSeries
open scoped BigOperators
open DefectTransfer (bondDefects defects literalCount lumped_count forward forward_eq)
open D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233177Canonical
  (Canonical canonical_pattern_card)

/-- The polynomial with the given ascending integer coefficients, viewed as a series. -/
noncomputable def poly : List ℤ → PowerSeries ℤ
  | [] => 0
  | b :: bs => C b + X * poly bs

private def conv : List ℤ → (ℕ → ℤ) → ℕ → ℤ
  | [], _, _ => 0
  | b :: _, f, 0 => b * f 0
  | b :: bs, f, n + 1 => b * f (n + 1) + conv bs f n

private theorem conv_singleton (b : ℤ) (f : ℕ → ℤ) (n : ℕ) :
    conv [b] f n = b * f n := by
  cases n <;> simp [conv]

private theorem coeff_poly (bs : List ℤ) (n : ℕ) :
    coeff n (poly bs) = bs[n]?.getD 0 := by
  induction bs generalizing n with
  | nil => simp [poly]
  | cons b bs ih =>
    cases n with
    | zero => simp [poly]
    | succ n =>
      rw [poly, map_add, coeff_C, coeff_succ_X_mul, ih]
      simp

private theorem coeff_conv (bs : List ℤ) (f : ℕ → ℤ) (n : ℕ) :
    coeff n (poly bs * mk f) = conv bs f n := by
  induction bs generalizing n with
  | nil => simp [poly, conv]
  | cons b bs ih =>
    cases n with
    | zero => simp [poly, conv, add_mul, mul_assoc]
    | succ n => simp [poly, conv, add_mul, mul_assoc, ih]

private theorem conv_congr (bs : List ℤ) {f g : ℕ → ℤ} (n : ℕ)
    (h : ∀ j ≤ n, f j = g j) : conv bs f n = conv bs g n := by
  induction bs generalizing n with
  | nil => rfl
  | cons b bs ih =>
    cases n with
    | zero => rw [conv, conv, h 0 (le_refl _)]
    | succ n =>
      rw [conv, conv, h _ (le_refl _), ih n (fun j hj => h j (by omega))]

private theorem ratio_of_recurrence (f : ℕ → ℤ) (q d num seed : List ℤ) (k : ℕ)
    (hq : constantCoeff (poly q ^ 2) = 1) (hd : poly q ^ 2 = poly d)
    (hseed : ∀ n < k, f n = seed[n]?.getD 0)
    (hprefix : ∀ n : Fin k, conv d (fun j => seed[j]?.getD 0) n = num[n.val]?.getD 0)
    (hdegree : num.length ≤ k)
    (htail : ∀ n, conv d f (n + k) = 0) :
    mk f = poly num * invOfUnit (poly q ^ 2) 1 := by
  have hp : poly q ^ 2 * mk f = poly num := by
    rw [hd]
    ext n
    rw [coeff_conv, coeff_poly]
    by_cases hn : n < k
    · exact (conv_congr d n (fun j hj => hseed j (by omega))).trans (hprefix ⟨n, hn⟩)
    · obtain ⟨t, rfl⟩ : ∃ t, n = t + k := ⟨n-k, by omega⟩
      rw [htail, List.getElem?_eq_none (by omega : num.length ≤ _)]
      rfl
  have hi := PowerSeries.invOfUnit_mul (poly q ^ 2) (1 : ℤˣ) hq
  calc
    mk f = invOfUnit (poly q ^ 2) 1 * (poly q ^ 2 * mk f) := by
      rw [← mul_assoc, hi, one_mul]
    _ = _ := by rw [hp, mul_comm]

/-- Count row-major representatives while transferring along the supplied orientation. -/
private theorem canonical_scale {n width : ℕ} [NeZero width] {α : Type} [Fintype α]
    (o : LinearOrder α) (orient : Fin (n + 1) × Fin width ≃ α)
    (H V : Finset (Fin width × Fin width))
    (hconst : H.card + n * (V.card + H.card) ≠ 1) :
    literalCount (q := 3) H V 1 (n + 1) =
      6 * Nat.card {A : α → Fin 3 //
        defects H V (List.ofFn fun i j => A (orient (i, j))) = 1 ∧ @Canonical α o.toLT 3 A} := by
  classical
  let P : (α → Fin 3) → Prop := fun A =>
    defects H V (List.ofFn fun i j => A (orient (i, j))) = 1
  change _ = 6 * Nat.card {A // P A ∧ @Canonical α o.toLT 3 A}
  have invariant : ∀ e : Equiv.Perm (Fin 3), ∀ A, P (e ∘ A) ↔ P A := by
    intro e A
    change defects H V (List.ofFn fun i j => (e ∘ A) (orient (i, j))) = 1 ↔ P A
    rw [show (List.ofFn fun i j => (e ∘ A) (orient (i, j))) =
      (List.ofFn fun i j => A (orient (i, j))).map (fun r => e ∘ r) by rw [List.map_ofFn]; rfl,
      DefectTransfer.relabel_defects]
  have nonconstant : ∀ A, P A → ∃ x y, A x ≠ A y := by
    intro A hA
    by_contra! h
    have hA' : A = fun _ => A (orient (0, 0)) := by
      funext i
      exact h i (orient (0, 0))
    change defects H V _ = 1 at hA
    rw [hA'] at hA
    simp only [List.ofFn_const] at hA
    rw [DefectTransfer.constant_defects] at hA
    exact hconst hA
  let e := Equiv.arrowCongr orient (Equiv.refl (Fin 3))
  have card := Fintype.card_congr (e.subtypeEquiv
    (p := fun A => defects H V (List.ofFn fun i j => A (i, j)) = 1) (q := P)
    (fun A => by simp [P, e, Equiv.arrowCongr]))
  have orbit := @canonical_pattern_card α _ o P invariant nonconstant
  rw [← orbit, Nat.card_eq_fintype_card, ← card, Fintype.card_subtype]
  unfold literalCount
  apply congrArg Finset.card
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem forward_of_table {S : Type} [Fintype S] [DecidableEq S] {k : ℕ}
    {T : Matrix S S ℤ} {initial terminal : S → ℤ} {W : Fin (k + 1) → S → ℤ}
    (hW : W 0 = initial ∧ ∀ i : Fin k, W i.succ = Matrix.vecMul (W i.castSucc) T)
    (i : Fin (k + 1)) :
    dotProduct (W i) terminal = dotProduct initial ((T ^ i.val).mulVec terminal) := by
  have tab : forward T initial i.val = W i := by
    induction i using Fin.induction with
    | zero => exact hW.1.symm
    | succ i ih =>
      rw [Fin.val_succ, forward, Function.iterate_succ_apply']
      change Matrix.vecMul (forward T initial i.val) T = W i.succ
      change forward T initial i.val = W i.castSucc at ih
      rw [ih, hW.2 i]
  rw [← tab, forward_eq, Matrix.dotProduct_mulVec]

section A229529

open D5.S3.StatisticalMechanics.Potts.CrossedStripDefects.HardinA229529Strip

theorem seed529 (i : Fin 5) :
    (a (i.val + 1) : ℤ) = ([2, 8, 58, 356, 2038] : List ℤ)[i.val]?.getD 0 := by
  have labelled (n : ℕ) :
      (literalCount (q := 3) horizontal between 1 (n + 1) : ℤ) =
        dotProduct initial ((T ^ n).mulVec terminal) := by
    apply lumped_count horizontal between id (bondDefects between) Valid cl T initial terminal 1
      (fun _ _ => rfl)
    · intro p d h
      exact finite_certificate.1 p ⟨d, by have := h.1; omega⟩ h
    · intro p d h r hr
      exact finite_certificate.2.1 p ⟨d, by have := h.1; omega⟩ h r hr
    · intro p d h s
      exact finite_certificate.2.2.1 p ⟨d, by have := h.1; omega⟩ h s
    · exact finite_certificate.2.2.2.1
    · exact finite_certificate.2.2.2.2.1
  have scale (n : ℕ) : literalCount (q := 3) horizontal between 1 (n + 1) = 6 * a (n + 1) := by
    classical
    let order : LinearOrder (Fin (n + 1) × Fin 3) :=
      LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective
    have hH : horizontal.card = 2 := by decide +kernel
    have hV : between.card = 4 := by decide +kernel
    have h := canonical_scale order (Equiv.refl _) horizontal between
      (by rw [hH, hV]; omega)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    unfold a
    refine h.trans (congrArg (fun x : ℕ => 6 * x) (congrArg Finset.card ?_))
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [Equiv.refl_apply]
  have weight : ∀ j : Fin 5,
      dotProduct (W ⟨j.val, by omega⟩) terminal = 6 * ([2, 8, 58, 356, 2038] : List ℤ)[j.val]?.getD 0 := by
    decide +kernel
  have bridge := forward_of_table (terminal := terminal) finite_certificate.2.2.2.2.2.1
    (⟨i.val, by omega⟩ : Fin 6)
  rw [← labelled, scale, Nat.cast_mul] at bridge
  have hi := weight i
  exact (mul_left_cancel₀ (by decide : (6 : ℤ) ≠ 0)) (by
    simpa using bridge.symm.trans hi)

private theorem a229529_ratio (f : ℕ → ℤ)
    (hseed : ∀ n < 5, f n = ([2, 8, 58, 356, 2038] : List ℤ)[n]?.getD 0)
    (hrec : ∀ n, f (n + 5) = (10) * f (n + 4) + (-29) * f (n + 3) + (20) * f (n + 2) + (-4) * f (n + 1)) :
    mk f = poly [2, -12, 36, -32, 8] * invOfUnit (poly [1, -5, 2] ^ 2) 1 := by
  apply ratio_of_recurrence f [1, -5, 2] [1, -10, 29, -20, 4] [2, -12, 36, -32, 8] [2, 8, 58, 356, 2038] 5
  · norm_num [poly]
  · norm_num [poly]
    ring
  · exact hseed
  · decide +kernel
  · decide +kernel
  · intro n
    simp [conv]
    rw [hrec n]
    ring


/-- The shifted ordinary generating function for OEIS A229529. -/
theorem a229529_series :
    mk (fun j => (a (j + 1) : ℤ)) = poly [2, -12, 36, -32, 8] * invOfUnit (poly [1, -5, 2] ^ 2) 1 := by
  apply a229529_ratio
  · intro n hn
    exact seed529 ⟨n, hn⟩
  · intro n
    have h :=
      D5.S3.StatisticalMechanics.Potts.CrossedStripDefects.HardinA229529Strip.result n
    simp only [Nat.add_left_comm, Nat.add_comm] at h ⊢
    linarith only [h]

end A229529

section A229530

open D5.S3.StatisticalMechanics.Potts.CrossedStripDefects.HardinA229530Strip

theorem seed530 (i : Fin 5) :
    (a (i.val + 1) : ℤ) = ([6, 36, 361, 3064, 24344] : List ℤ)[i.val]?.getD 0 := by
  have labelled (n : ℕ) :
      (literalCount (q := 3) horizontal between 1 (n + 1) : ℤ) =
        dotProduct initial ((T ^ n).mulVec terminal) := by
    apply lumped_count horizontal between id (bondDefects between) Valid cl T initial terminal 1
      (fun _ _ => rfl)
    · intro p d h
      exact finite_certificate.1 p ⟨d, by have := h.1; omega⟩ h
    · intro p d h r hr
      exact finite_certificate.2.1 p ⟨d, by have := h.1; omega⟩ h r hr
    · intro p d h s
      exact finite_certificate.2.2.1 p ⟨d, by have := h.1; omega⟩ h s
    · exact finite_certificate.2.2.2.1
    · exact finite_certificate.2.2.2.2.1
  have scale (n : ℕ) : literalCount (q := 3) horizontal between 1 (n + 1) = 6 * a (n + 1) := by
    classical
    let order : LinearOrder (Fin (n + 1) × Fin 4) :=
      LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective
    have hH : horizontal.card = 3 := by decide +kernel
    have hV : between.card = 6 := by decide +kernel
    have h := canonical_scale order (Equiv.refl _) horizontal between
      (by rw [hH, hV]; omega)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    unfold a
    refine h.trans (congrArg (fun x : ℕ => 6 * x) (congrArg Finset.card ?_))
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [Equiv.refl_apply]
  have weight : ∀ j : Fin 5,
      dotProduct (W ⟨j.val, by omega⟩) terminal = 6 * ([6, 36, 361, 3064, 24344] : List ℤ)[j.val]?.getD 0 := by
    decide +kernel
  have bridge := forward_of_table (terminal := terminal) finite_certificate.2.2.2.2.2.1
    (⟨i.val, by omega⟩ : Fin 7)
  rw [← labelled, scale, Nat.cast_mul] at bridge
  have hi := weight i
  exact (mul_left_cancel₀ (by decide : (6 : ℤ) ≠ 0)) (by
    simpa using bridge.symm.trans hi)

private theorem a229530_ratio (f : ℕ → ℤ)
    (hseed : ∀ n < 5, f n = ([6, 36, 361, 3064, 24344] : List ℤ)[n]?.getD 0)
    (hrec : ∀ n, f (n + 5) = (14) * f (n + 4) + (-57) * f (n + 3) + (56) * f (n + 2) + (-16) * f (n + 1)) :
    mk f = poly [6, -48, 199, -274, 105] * invOfUnit (poly [1, -7, 4] ^ 2) 1 := by
  apply ratio_of_recurrence f [1, -7, 4] [1, -14, 57, -56, 16] [6, -48, 199, -274, 105] [6, 36, 361, 3064, 24344] 5
  · norm_num [poly]
  · norm_num [poly]
    ring
  · exact hseed
  · decide +kernel
  · decide +kernel
  · intro n
    simp [conv]
    rw [hrec n]
    ring


/-- The shifted ordinary generating function for OEIS A229530. -/
theorem a229530_series :
    mk (fun j => (a (j + 1) : ℤ)) = poly [6, -48, 199, -274, 105] * invOfUnit (poly [1, -7, 4] ^ 2) 1 := by
  apply a229530_ratio
  · intro n hn
    exact seed530 ⟨n, hn⟩
  · intro n
    have h :=
      D5.S3.StatisticalMechanics.Potts.CrossedStripDefects.HardinA229530Strip.result n
    simp only [Nat.add_left_comm, Nat.add_comm] at h ⊢
    linarith only [h]

end A229530

section A229531

open D5.S3.StatisticalMechanics.Potts.CrossedStripDefects.HardinA229531Strip
open D5.S3.StatisticalMechanics.Potts.CrossedStripDefects.HardinA229531StripData

theorem seed531 (i : Fin 13) :
    (a (i.val + 1) : ℤ) = ([16, 112, 1588, 19276, 221096, 2451728, 26566266, 283010776, 2975590424, 30959068528, 319352065652, 3270635802440, 33292532186562] : List ℤ)[i.val]?.getD 0 := by
  have labelled (n : ℕ) :
      (literalCount (q := 3) horizontal between 1 (n + 1) : ℤ) =
        dotProduct initial ((T ^ n).mulVec terminal) := by
    apply lumped_count horizontal between id (bondDefects between) Valid cl T initial terminal 1
      (fun _ _ => rfl)
    · intro p d h
      exact finite_certificate.1 p ⟨d, by have := h.1; omega⟩ h
    · intro p d h r hr
      exact finite_certificate.2.1 p ⟨d, by have := h.1; omega⟩ h r hr
    · intro p d h s
      exact finite_certificate.2.2.1 p ⟨d, by have := h.1; omega⟩ h s
    · exact finite_certificate.2.2.2.1
    · exact finite_certificate.2.2.2.2.1
  have scale (n : ℕ) : literalCount (q := 3) horizontal between 1 (n + 1) = 6 * a (n + 1) := by
    classical
    let order : LinearOrder (Fin (n + 1) × Fin 5) :=
      LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective
    have hH : horizontal.card = 4 := by decide +kernel
    have hV : between.card = 8 := by decide +kernel
    have h := canonical_scale order (Equiv.refl _) horizontal between
      (by rw [hH, hV]; omega)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    unfold a
    refine h.trans (congrArg (fun x : ℕ => 6 * x) (congrArg Finset.card ?_))
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [Equiv.refl_apply]
  have weight : ∀ j : Fin 13,
      dotProduct (W ⟨j.val, by omega⟩) terminal = 6 * ([16, 112, 1588, 19276, 221096, 2451728, 26566266, 283010776, 2975590424, 30959068528, 319352065652, 3270635802440, 33292532186562] : List ℤ)[j.val]?.getD 0 := by
    decide +kernel
  have bridge := forward_of_table (terminal := terminal) finite_certificate.2.2.2.2.2.1
    (⟨i.val, by omega⟩ : Fin 14)
  rw [← labelled, scale, Nat.cast_mul] at bridge
  have hi := weight i
  exact (mul_left_cancel₀ (by decide : (6 : ℤ) ≠ 0)) (by
    simpa using bridge.symm.trans hi)

private theorem a229531_ratio (f : ℕ → ℤ)
    (hseed : ∀ n < 13, f n = ([16, 112, 1588, 19276, 221096, 2451728, 26566266, 283010776, 2975590424, 30959068528, 319352065652, 3270635802440, 33292532186562] : List ℤ)[n]?.getD 0)
    (hrec : ∀ n, f (n + 13) = (28) * f (n + 12) + (-286) * f (n + 11) + (1290) * f (n + 10) + (-2373) * f (n + 9) + (304) * f (n + 8) + (3551) * f (n + 7) + (-2846) * f (n + 6) + (-546) * f (n + 5) + (1308) * f (n + 4) + (-505) * f (n + 3) + (76) * f (n + 2) + (-4) * f (n + 1)) :
    mk f = poly [16, -336, 3028, -13796, 29024, -13632, -37242, 42716, 1056, -16592, 7230, -1160, 64] * invOfUnit (poly [1, -14, 45, -15, -36, 19, -2] ^ 2) 1 := by
  apply ratio_of_recurrence f [1, -14, 45, -15, -36, 19, -2] [1, -28, 286, -1290, 2373, -304, -3551, 2846, 546, -1308, 505, -76, 4] [16, -336, 3028, -13796, 29024, -13632, -37242, 42716, 1056, -16592, 7230, -1160, 64] [16, 112, 1588, 19276, 221096, 2451728, 26566266, 283010776, 2975590424, 30959068528, 319352065652, 3270635802440, 33292532186562] 13
  · norm_num [poly]
  · norm_num [poly]
    ring
  · exact hseed
  · decide +kernel
  · decide +kernel
  · intro n
    simp [conv]
    rw [hrec n]
    ring


/-- The shifted ordinary generating function for OEIS A229531. -/
theorem a229531_series :
    mk (fun j => (a (j + 1) : ℤ)) = poly [16, -336, 3028, -13796, 29024, -13632, -37242, 42716, 1056, -16592, 7230, -1160, 64] * invOfUnit (poly [1, -14, 45, -15, -36, 19, -2] ^ 2) 1 := by
  apply a229531_ratio
  · intro n hn
    exact seed531 ⟨n, hn⟩
  · intro n
    have h :=
      D5.S3.StatisticalMechanics.Potts.CrossedStripDefects.HardinA229531Strip.result n
    simp only [Nat.add_left_comm, Nat.add_comm] at h ⊢
    linarith only [h]

end A229531

section A229535

open D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229535Strip

theorem seed535 (i : Fin 4) :
    (a (i.val + 1) : ℤ) = ([0, 4, 8, 36] : List ℤ)[i.val]?.getD 0 := by
  have labelled (n : ℕ) :
      (literalCount (q := 3) horizontal between 1 (n + 1) : ℤ) =
        dotProduct initial ((T ^ n).mulVec terminal) := by
    apply lumped_count horizontal between id (bondDefects between) Valid cl T initial terminal 1
      (fun _ _ => rfl)
    · intro p d h
      exact finite_certificate.1 p ⟨d, by change d ≤ 1 at h; omega⟩ h
    · intro p d h r hr
      exact finite_certificate.2.1 p ⟨d, by change d ≤ 1 at h; omega⟩ h r hr
    · intro p d h s
      exact finite_certificate.2.2.1 p ⟨d, by change d ≤ 1 at h; omega⟩ h s
    · exact finite_certificate.2.2.2.1
    · exact finite_certificate.2.2.2.2.1
  have scale (n : ℕ) : literalCount (q := 3) horizontal between 1 (n + 1) = 6 * a (n + 1) := by
    classical
    let order : LinearOrder (Fin 2 × Fin (n + 1)) :=
      LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective
    have hH : horizontal.card = 0 := by decide +kernel
    have hV : between.card = 4 := by decide +kernel
    have h := canonical_scale order (Equiv.prodComm _ _) horizontal between
      (by rw [hH, hV]; omega)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    unfold a
    refine h.trans (congrArg (fun x : ℕ => 6 * x) (congrArg Finset.card ?_))
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [Equiv.prodComm_apply, Prod.swap]
  have weight : ∀ j : Fin 4,
      dotProduct (W ⟨j.val, by omega⟩) terminal = 6 * ([0, 4, 8, 36] : List ℤ)[j.val]?.getD 0 := by
    decide +kernel
  have bridge := forward_of_table (terminal := terminal) finite_certificate.2.2.2.2.2.1
    (⟨i.val, by omega⟩ : Fin 5)
  rw [← labelled, scale, Nat.cast_mul] at bridge
  have hi := weight i
  exact (mul_left_cancel₀ (by decide : (6 : ℤ) ≠ 0)) (by
    simpa using bridge.symm.trans hi)

private theorem a229535_ratio (f : ℕ → ℤ)
    (hseed : ∀ n < 4, f n = ([0, 4, 8, 36] : List ℤ)[n]?.getD 0)
    (hrec : ∀ n, f (n + 4) = (4) * f (n + 3) + (-8) * f (n + 1) + (-4) * f (n + 0)) :
    mk f = poly [0, 4, -8, 4] * invOfUnit (poly [1, -2, -2] ^ 2) 1 := by
  apply ratio_of_recurrence f [1, -2, -2] [1, -4, 0, 8, 4] [0, 4, -8, 4] [0, 4, 8, 36] 4
  · norm_num [poly]
  · norm_num [poly]
    ring
  · exact hseed
  · decide +kernel
  · decide +kernel
  · intro n
    simp [conv, conv_singleton]
    rw [hrec n]
    ring


/-- The shifted ordinary generating function for OEIS A229535. -/
theorem a229535_series :
    mk (fun j => (a (j + 1) : ℤ)) = poly [0, 4, -8, 4] * invOfUnit (poly [1, -2, -2] ^ 2) 1 := by
  apply a229535_ratio
  · intro n hn
    exact seed535 ⟨n, hn⟩
  · intro n
    have h := HardinA229535Strip.result n
    simp only [Nat.add_left_comm, Nat.add_comm, Nat.add_zero] at h ⊢
    linarith only [h]

end A229535

section A229536

open D5.S3.StatisticalMechanics.Potts.CrossedStripDefects.HardinA229536Strip

theorem seed536 (i : Fin 8) :
    (a (i.val + 1) : ℤ) = ([0, 20, 58, 361, 1588, 7460, 33136, 146300] : List ℤ)[i.val]?.getD 0 := by
  have labelled (n : ℕ) :
      (literalCount (q := 3) horizontal between 1 (n + 1) : ℤ) =
        dotProduct initial ((T ^ n).mulVec terminal) := by
    apply lumped_count horizontal between id (bondDefects between) Valid cl T initial terminal 1
      (fun _ _ => rfl)
    · intro p d h
      exact finite_certificate.1 p ⟨d, by have := h.1; omega⟩ h
    · intro p d h r hr
      exact finite_certificate.2.1 p ⟨d, by have := h.1; omega⟩ h r hr
    · intro p d h s
      exact finite_certificate.2.2.1 p ⟨d, by have := h.1; omega⟩ h s
    · exact finite_certificate.2.2.2.1
    · exact finite_certificate.2.2.2.2.1
  have scale (n : ℕ) : literalCount (q := 3) horizontal between 1 (n + 1) = 6 * a (n + 1) := by
    classical
    let order : LinearOrder (Fin 3 × Fin (n + 1)) :=
      LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective
    have hH : horizontal.card = 0 := by decide +kernel
    have hV : between.card = 7 := by decide +kernel
    have h := canonical_scale order (Equiv.prodComm _ _) horizontal between
      (by rw [hH, hV]; omega)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    unfold a
    refine h.trans (congrArg (fun x : ℕ => 6 * x) (congrArg Finset.card ?_))
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [Equiv.prodComm_apply, Prod.swap]
  have weight : ∀ j : Fin 8,
      dotProduct (W ⟨j.val, by omega⟩) terminal = 6 * ([0, 20, 58, 361, 1588, 7460, 33136, 146300] : List ℤ)[j.val]?.getD 0 := by
    decide +kernel
  have bridge := forward_of_table (terminal := terminal) finite_certificate.2.2.2.2.2.1
    (⟨i.val, by omega⟩ : Fin 9)
  rw [← labelled, scale, Nat.cast_mul] at bridge
  have hi := weight i
  exact (mul_left_cancel₀ (by decide : (6 : ℤ) ≠ 0)) (by
    simpa using bridge.symm.trans hi)

private theorem a229536_ratio (f : ℕ → ℤ)
    (hseed : ∀ n < 8, f n = ([0, 20, 58, 361, 1588, 7460, 33136, 146300] : List ℤ)[n]?.getD 0)
    (hrec : ∀ n, f (n + 8) = (6) * f (n + 7) + (-1) * f (n + 6) + (-28) * f (n + 5) + (-4) * f (n + 4) + (16) * f (n + 3) + (-4) * f (n + 2)) :
    mk f = poly [0, 20, -62, 33, 40, -3, -16, 4] * invOfUnit (poly [1, -3, -4, 2] ^ 2) 1 := by
  apply ratio_of_recurrence f [1, -3, -4, 2] [1, -6, 1, 28, 4, -16, 4] [0, 20, -62, 33, 40, -3, -16, 4] [0, 20, 58, 361, 1588, 7460, 33136, 146300] 8
  · norm_num [poly]
  · norm_num [poly]
    ring
  · exact hseed
  · decide +kernel
  · decide +kernel
  · intro n
    simp [conv]
    rw [hrec n]
    ring


/-- The shifted ordinary generating function for OEIS A229536. -/
theorem a229536_series :
    mk (fun j => (a (j + 1) : ℤ)) = poly [0, 20, -62, 33, 40, -3, -16, 4] * invOfUnit (poly [1, -3, -4, 2] ^ 2) 1 := by
  apply a229536_ratio
  · intro n hn
    exact seed536 ⟨n, hn⟩
  · intro n
    have h :=
      D5.S3.StatisticalMechanics.Potts.CrossedStripDefects.HardinA229536Strip.result n
    simp only [Nat.add_left_comm, Nat.add_comm] at h ⊢
    linarith only [h]

end A229536

end D5.S3.StatisticalMechanics.Potts.StripDefects.HardinOneDefectRationalSeries
