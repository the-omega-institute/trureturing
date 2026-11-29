/- GID: D5/S3/Zeros/FiniteBessel/NativePolarization
   generality: G
   mirror-B: D5/B/S3/Zeros/FiniteBessel/NativePolarization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Direct transport of the native finite Bessel hook character. -/
import D5.S3.Zeros.FiniteBessel.NativeHook
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section
open Classical Matrix Finset NumberField
attribute [local instance] Classical.propDecidable

namespace FiniteBesselNative

section ClassSum

variable {G : Type} [Group G] {H : Subgroup G} [Fintype H]

private def kernel (χ : H →* ℂ) (f : G → ℂ) (g : G) : ℂ :=
  ∑ u : H, χ u * f (u.val * g)

private theorem char_ne_zero (χ : H →* ℂ) (u : H) : χ u ≠ 0 :=
  (isUnit u).map χ |>.ne_zero

private theorem kernel_left (χ : H →* ℂ) (f : G → ℂ) (c : H) (g : G) :
    kernel χ f (c.val * g) = (χ c)⁻¹ * kernel χ f g := by
  have hterm (u : H) : χ u * f (u.val * (c.val * g)) =
      (χ c)⁻¹ * (χ (u * c) * f ((u * c).val * g)) := by
    simp only [map_mul, Subgroup.coe_mul]
    simp only [mul_assoc]
    field_simp [char_ne_zero χ c]
  simp only [kernel, hterm, ← Finset.mul_sum]
  rw [(Equiv.mulRight c).sum_comp]

private theorem kernel_right (χ : H →* ℂ) (f : G → ℂ)
    (hf : ∀ a b, f (a * b) = f (b * a)) (c : H) (g : G) :
    kernel χ f (g * c.val) = (χ c)⁻¹ * kernel χ f g := by
  have hterm (u : H) : χ u * f (u.val * (g * c.val)) =
      (χ c)⁻¹ * (χ (c * u) * f ((c * u).val * g)) := by
    rw [← mul_assoc, hf (u.val * g) c.val]
    simp only [map_mul, Subgroup.coe_mul, mul_assoc]
    field_simp [char_ne_zero χ c]
  simp only [kernel, hterm, ← Finset.mul_sum]
  rw [(Equiv.mulLeft c).sum_comp]

private theorem kernel_annihilate (χ : H →* ℂ) (f : G → ℂ)
    (hf : ∀ a b, f (a * b) = f (b * a)) (g : G)
    (x h : H) (he : g * x.val = h.val * g) (hχ : χ x ≠ χ h) :
    kernel χ f g = 0 := by
  have hk : (χ x)⁻¹ * kernel χ f g = (χ h)⁻¹ * kernel χ f g := by
    rw [← kernel_right χ f hf, he, kernel_left]
  have hz : ((χ x)⁻¹ - (χ h)⁻¹) * kernel χ f g = 0 := by
    rw [sub_mul, hk, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (by
    intro hi
    exact hχ (inv_injective (sub_eq_zero.mp hi)))

/-- Finite double-sum cancellation only uses the two explicit factorizations and selectors. -/
private theorem class_sum_exchange
    {U B C : Subgroup G} [Fintype U] [Fintype B] [Fintype C]
    (hCU : C ≤ U) (hCB : C ≤ B)
    (χU : U →* ℂ) (χB : B →* ℂ)
    (hχC : ∀ c : C, χU ⟨c.val, hCU c.property⟩ = χB ⟨c.val, hCB c.property⟩)
    {X Y : Type} [Fintype X] [Fintype Y] [Zero X] [Zero Y]
    (x : X → U) (y : Y → B) (hx0 : x 0 = 1) (hy0 : y 0 = 1)
    (ux : C × X ≃ U) (byc : Y × C ≃ B)
    (hux : ∀ c t, (ux (c,t)).val = c.val * (x t).val)
    (hbyc : ∀ t c, (byc (t,c)).val = (y t).val * c.val)
    (hyχ : ∀ t, χB (y t) = 1)
    (hkillY : ∀ t, t ≠ 0 → ∃ x' h : U,
      (y t).val * x'.val = h.val * (y t).val ∧ χU x' ≠ χU h)
    (hkillX : ∀ t, t ≠ 0 → ∃ y' h : B,
      (x t).val * y'.val = h.val * (x t).val ∧ χB y' ≠ χB h)
    (f : G → ℂ) (hf : ∀ a b, f (a * b) = f (b * a)) :
    (∑ u : U, χU u * f u.val) = ∑ v : B, χB v * f v.val := by
  let D := ∑ u : U, χU u * ∑ v : B, χB v * f (u.val * v.val)
  have hY (t : Y) (ht : t ≠ 0) : kernel χU f (y t).val = 0 := by
    obtain ⟨x',h,he,hχ⟩ := hkillY t ht
    exact kernel_annihilate χU f hf _ x' h he hχ
  have hX (t : X) (ht : t ≠ 0) : kernel χB f (x t).val = 0 := by
    obtain ⟨y',h,he,hχ⟩ := hkillX t ht
    exact kernel_annihilate χB f hf _ y' h he hχ
  have hD_U : D = (Fintype.card C : ℂ) * kernel χU f 1 := by
    have hdouble : D = ∑ v : B, χB v * kernel χU f v.val := by
      dsimp only [D, kernel]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro u _
      ring
    rw [hdouble]
    rw [← byc.sum_comp, Fintype.sum_prod_type]
    have ht (t : Y) (c : C) :
        χB (byc (t,c)) * kernel χU f (byc (t,c)).val = kernel χU f (y t).val := by
      have hcU : (⟨c.val, hCU c.property⟩ : U).val = c.val := rfl
      have hcB : (⟨c.val, hCB c.property⟩ : B).val = c.val := rfl
      have hprod : byc (t,c) = y t * ⟨c.val, hCB c.property⟩ := Subtype.ext (hbyc t c)
      rw [hprod, map_mul, hyχ, one_mul, hbyc,
        ← hcU, kernel_right χU f hf, hcU, hχC]
      rw [← mul_assoc, mul_inv_cancel₀ (char_ne_zero χB _), one_mul]
    simp_rw [ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_eq_single (0 : Y)]
    · simp [hy0]
    · intro t _ ht
      simp [hY t ht]
    · simp
  have hD_B : D = (Fintype.card C : ℂ) * kernel χB f 1 := by
    have hdouble : D = ∑ u : U, χU u * kernel χB f u.val := by
      dsimp only [D,kernel]
      apply Finset.sum_congr rfl
      intro u _
      congr 1
      apply Finset.sum_congr rfl
      intro v _
      rw [hf u.val v.val]
    rw [hdouble]
    rw [← ux.sum_comp, Fintype.sum_prod_type]
    have ht (c : C) (t : X) :
        χU (ux (c,t)) * kernel χB f (ux (c,t)).val =
          χU (x t) * kernel χB f (x t).val := by
      have hcB : (⟨c.val, hCB c.property⟩ : B).val = c.val := rfl
      have hprod : ux (c,t) = (⟨c.val, hCU c.property⟩ : U) * x t :=
        Subtype.ext (hux c t)
      rw [hprod, map_mul, hux, ← hcB, kernel_left, hcB, hχC]
      field_simp [char_ne_zero χB (⟨c.val,hCB c.property⟩ : B)]
    simp_rw [ht]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    rw [Finset.sum_eq_single (0 : X)]
    · simp [hx0]
    · intro t _ ht
      simp [hX t ht]
    · simp
  have hc : (Fintype.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have := (mul_left_cancel₀ hc (hD_U.symm.trans hD_B))
  simpa [kernel] using this

end ClassSum


section NativeGeometry

variable (s : Shape) {F : Type} [Field F] [Fintype F]

/-- Only the original κ block changes level. -/
def terminalLevel : s.BesselIndex → ℕ
  | .inr (.inl (.inl _)) => 2 * s.ϱ
  | i => FI.level i

private abbrev U := unitriangular (n := s.BesselIndex) FI.level F
private abbrev B := unitriangular (terminalLevel s) F
private abbrev C := U (F := F) s ⊓ B (F := F) s

private def pred (a : Fin s.ϱ) : s.BesselIndex :=
  if ha : a.val + 1 < s.ϱ then eStar (⟨a.val+1,ha⟩ : Fin s.ϱ) else s.z

private theorem pred_injective : Function.Injective (pred s) := by
  intro a b h
  unfold pred at h
  split_ifs at h with ha hb hb
  · exact Fin.ext (by have := congrArg (fun i : s.BesselIndex ↦ FI.level i) h
                     simp only [FI.level] at this; omega)
  · cases h
  · cases h
  · exact Fin.ext (by have := a.isLt; have := b.isLt; omega)

private theorem pred_level (a : Fin s.ϱ) :
    FI.level (pred s a) + 1 = FI.level (eStar a : s.BesselIndex) := by
  unfold pred
  split_ifs with ha <;> dsimp [FI.level] <;> omega

private theorem terminal_pred_level (a : Fin s.ϱ) :
    terminalLevel s (pred s a) + 1 = terminalLevel s (eStar a : s.BesselIndex) := by
  simpa [terminalLevel, pred] using pred_level s a

private def wvec (v : s.κ → F) : s.BesselIndex → F
  | .inr (.inl (.inl w)) => v w
  | _ => 0

@[simp] private theorem wvec_right (v : s.κ → F) (a : Fin s.ϱ) :
    wvec s v (eStar a) = 0 := rfl
@[simp] private theorem wvec_pred (v : s.κ → F) (a : Fin s.ϱ) :
    wvec s v (pred s a) = 0 := by unfold pred; split_ifs <;> rfl
@[simp] private theorem wvec_kappa (v : s.κ → F) (w : s.κ) :
    wvec s v (s.indexX₀ w) = v w := rfl

private def xNil (t : Fin s.ϱ → s.κ → F) : Matrix s.BesselIndex s.BesselIndex F :=
  ∑ a, vecMulVec (wvec s (t a)) (Pi.single (eStar a) 1)
private def yNil (v : Fin s.ϱ → s.κ → F) : Matrix s.BesselIndex s.BesselIndex F :=
  ∑ a, vecMulVec (Pi.single (pred s a) 1) (wvec s (v a))

private theorem xNil_mul (t u : Fin s.ϱ → s.κ → F) : xNil s t * xNil s u = 0 := by
  simp [xNil, Finset.sum_mul, Finset.mul_sum, vecMulVec_mul_vecMulVec,
    dotProduct, wvec, Fintype.sum_sum_type]
private theorem yNil_mul (v w : Fin s.ϱ → s.κ → F) : yNil s v * yNil s w = 0 := by
  simp [yNil, Finset.sum_mul, Finset.mul_sum, vecMulVec_mul_vecMulVec,
    dotProduct, Pi.single_apply]

private def squareUnit (A : Matrix s.BesselIndex s.BesselIndex F) (hA : A*A=0) :
    GL s.BesselIndex F :=
  ⟨1+A,1-A, by simp [mul_sub, add_mul, hA], by simp [sub_mul, mul_add, hA]⟩
private def X (t : Fin s.ϱ → s.κ → F) : GL s.BesselIndex F :=
  squareUnit s (xNil s t) (xNil_mul s t t)
private def Y (v : Fin s.ϱ → s.κ → F) : GL s.BesselIndex F :=
  squareUnit s (yNil s v) (yNil_mul s v v)

private theorem X_mem (t : Fin s.ϱ → s.κ → F) : X s t ∈ U (F := F) s := by
  intro i j hij
  change (1 : Matrix ..) i j + xNil s t i j = _
  suffices xNil s t i j = 0 by rw [this, add_zero]
  rcases i with a | ((w | z) | a)
  · simp [xNil, vecMulVec, wvec]
  · rcases j with b | ((w' | z) | b)
    · simp [xNil, vecMulVec, Pi.single_apply]
    · simp [xNil, vecMulVec, Pi.single_apply]
    · simp [xNil, vecMulVec, Pi.single_apply]
    · dsimp [FI.level] at hij
      have := b.isLt
      omega
  · simp [xNil, vecMulVec, wvec]
  · simp [xNil, vecMulVec, wvec]

private theorem Y_mem (v : Fin s.ϱ → s.κ → F) : Y s v ∈ B (F := F) s := by
  intro i j hij
  change (1 : Matrix ..) i j + yNil s v i j = _
  suffices yNil s v i j = 0 by rw [this, add_zero]
  simp only [yNil, Finset.sum_apply, vecMulVec_apply]
  apply Finset.sum_eq_zero
  intro a _
  by_cases hi : pred s a = i
  · subst i
    rcases j with b | ((w | z) | b)
    · simp [wvec]
    · have hp := terminal_pred_level s a
      dsimp [terminalLevel, FI.level] at hij hp
      have := a.isLt
      omega
    · simp [wvec]
    · simp [wvec]
  · simp [Pi.single_apply, hi]

private theorem X_zero : X (F := F) s 0 = 1 := by
  apply Units.ext
  simp [X, squareUnit, xNil, wvec]
private theorem Y_zero : Y (F := F) s 0 = 1 := by
  apply Units.ext
  simp [Y, squareUnit, yNil, wvec]

private theorem adjacent_mul {lev : s.BesselIndex → ℕ}
    {A D : GL s.BesselIndex F} (hA : A ∈ unitriangular lev F)
    (hD : D ∈ unitriangular lev F) {i j : s.BesselIndex}
    (hij : lev j = lev i + 1) : (A*D) i j = A i j + D i j := by
  have hne : i ≠ j := by intro h; subst j; omega
  have hzero (t : s.BesselIndex) (ht : t ∉ ({i,j} : Finset s.BesselIndex)) :
      A i t * D t j = 0 := by
    have hti : t ≠ i := by simpa using (Finset.notMem_insert.mp ht).1
    have htj : t ≠ j := by simpa using (Finset.notMem_insert.mp ht).2
    by_cases hl : lev t ≤ lev i
    · simp [hA i t hl, Matrix.one_apply, hti.symm]
    · have hjl : lev j ≤ lev t := by omega
      simp [hD t j hjl, Matrix.one_apply, htj]
  change (∑ t, A i t * D t j) = _
  rw [← Finset.sum_subset (Finset.subset_univ {i,j}) (by
    intro t _ ht
    exact hzero t ht)]
  simp [hne, hA i i le_rfl, hD j j le_rfl, Matrix.one_apply, add_comm]

/-- Adjacent roots on the right tail use the original marked coefficient. -/
private def weight (N : F) (a : Fin s.ϱ) : F :=
  if a.val + 1 < s.ϱ then 1 else -N

def chain (N : F) (A : GL s.BesselIndex F) : F :=
  (∑ a : Fin s.ϱ, A (.inl a) (s.besselFrame a.succ)) +
  ∑ a : Fin s.ϱ, weight s N a * A (pred s a) (eStar a)

private def lastRight (hρ : 0 < s.ϱ) : Fin s.ϱ := ⟨s.ϱ-1, by omega⟩

def source (hρ : 0 < s.ϱ) (N : F) (A : GL s.BesselIndex F) : F :=
  chain s N A - A (s.indexX₀ s.k₀) (eStar (lastRight s hρ))


private theorem common_old {A : GL s.BesselIndex F} :
    A ∈ C (F := F) s ↔ A ∈ U s ∧
      ∀ (w : s.κ) (a : Fin s.ϱ), A (s.indexX₀ w) (eStar a) = 0 := by
  constructor
  · intro h
    refine ⟨h.1, fun w a ↦ ?_⟩
    have ha := a.isLt
    simpa [Matrix.one_apply] using h.2 (s.indexX₀ w) (eStar a)
      (by dsimp [terminalLevel, FI.level]; omega)
  · rintro ⟨hA,hz⟩
    refine ⟨hA, ?_⟩
    intro i j hij
    rcases i with a | ((w | u) | a) <;> rcases j with b | ((w' | v) | b)
    all_goals first
      | simpa [Matrix.one_apply] using hz _ _
      | apply hA; dsimp [terminalLevel, FI.level] at hij ⊢; omega

private theorem pred_last (hρ : 0 < s.ϱ) : pred s (lastRight s hρ) = s.z := by
  unfold pred lastRight
  exact dif_neg (by omega)

private theorem pred_prev (a : Fin s.ϱ) (ha : 0 < a.val) :
    pred s (⟨a.val-1, by omega⟩ : Fin s.ϱ) = eStar a := by
  unfold pred
  rw [dif_pos (by have := a.isLt; dsimp; omega)]
  congr 1
  apply Fin.ext
  dsimp
  omega

private theorem common_new (hρ : 0 < s.ϱ) {A : GL s.BesselIndex F} :
    A ∈ C (F := F) s ↔ A ∈ B s ∧
      ∀ (a : Fin s.ϱ) (w : s.κ), A (pred s a) (s.indexX₀ w) = 0 := by
  constructor
  · intro h
    refine ⟨h.2, fun a w ↦ ?_⟩
    have hp := pred_level s a
    have ha := a.isLt
    simpa [Matrix.one_apply, pred] using h.1 (pred s a) (s.indexX₀ w)
      (by dsimp [FI.level] at hp ⊢; omega)
  · rintro ⟨hA,hz⟩
    refine ⟨?_,hA⟩
    intro i j hij
    rcases i with a | ((w | u) | a) <;> rcases j with b | ((w' | v) | b)
    all_goals try
      (apply hA; dsimp [terminalLevel, FI.level] at hij ⊢; omega)
    · cases u
      simpa [pred_last, Matrix.one_apply] using hz (lastRight s hρ) w'
    · by_cases ha : a.val = 0
      · apply hA
        dsimp [terminalLevel, FI.level]
        omega
      · have hpos : 0 < a.val := by omega
        simpa [pred_prev s a hpos, Matrix.one_apply] using
          hz (⟨a.val-1, by omega⟩ : Fin s.ϱ) w'

private def xCoord (A : GL s.BesselIndex F) : Fin s.ϱ → s.κ → F :=
  fun a w ↦ A (s.indexX₀ w) (eStar a)
private def yCoord (A : GL s.BesselIndex F) : Fin s.ϱ → s.κ → F :=
  fun a w ↦ A (pred s a) (s.indexX₀ w)

private theorem X_inv (t : Fin s.ϱ → s.κ → F) : (X s t)⁻¹ = X s (-t) := by
  apply Units.ext
  change (1 : Matrix ..) - xNil s t = 1 + xNil s (-t)
  have ht : xNil s (-t) = -xNil s t := by simp [xNil, wvec, vecMulVec, ← sum_neg_distrib]
  rw [ht, sub_eq_add_neg]
private theorem Y_inv (v : Fin s.ϱ → s.κ → F) : (Y s v)⁻¹ = Y s (-v) := by
  apply Units.ext
  change (1 : Matrix ..) - yNil s v = 1 + yNil s (-v)
  have hv : yNil s (-v) = -yNil s v := by simp [yNil, wvec, vecMulVec, ← sum_neg_distrib]
  rw [hv, sub_eq_add_neg]

private theorem xCoord_mul_X {A : GL s.BesselIndex F} (hA : A ∈ U s)
    (t : Fin s.ϱ → s.κ → F) : xCoord s (A * X s t) = xCoord s A + t := by
  ext a w
  change (A.val * (1+xNil s t)) (s.indexX₀ w) (eStar a) = _
  rw [mul_add, mul_one]
  simp only [Matrix.add_apply, xNil, Finset.mul_sum, mul_vecMulVec, vecMulVec_apply,
    mulVec, dotProduct, wvec, Fintype.sum_sum_type, Pi.single_apply]
  have hdiag (w' : s.κ) : A (s.indexX₀ w) (s.indexX₀ w') =
      (1 : Matrix s.BesselIndex s.BesselIndex F) (s.indexX₀ w) (s.indexX₀ w') :=
    hA _ _ le_rfl
  simp [hdiag, Matrix.one_apply, xCoord]

private theorem yCoord_Y_mul {A : GL s.BesselIndex F} (hA : A ∈ B s)
    (v : Fin s.ϱ → s.κ → F) : yCoord s (Y s v * A) = v + yCoord s A := by
  ext a w
  change ((1+yNil s v) * A.val) (pred s a) (s.indexX₀ w) = _
  rw [add_mul, one_mul]
  simp only [Matrix.add_apply, yNil, Finset.sum_mul, vecMulVec_mul, vecMulVec_apply,
    vecMul, dotProduct, wvec, Fintype.sum_sum_type, Pi.single_apply]
  have hdiag (w' : s.κ) : A (s.indexX₀ w') (s.indexX₀ w) =
      (1 : Matrix s.BesselIndex s.BesselIndex F) (s.indexX₀ w') (s.indexX₀ w) :=
    hA _ _ le_rfl
  simp [hdiag, Matrix.one_apply, (pred_injective s).eq_iff, yCoord, add_comm]

private def factorOld : C (F := F) s × (Fin s.ϱ → s.κ → F) → U s :=
  fun p ↦ ⟨p.1.val * X s p.2, mul_mem p.1.property.1 (X_mem s p.2)⟩
private def factorNew : (Fin s.ϱ → s.κ → F) × C (F := F) s → B s :=
  fun p ↦ ⟨Y s p.1 * p.2.val, mul_mem (Y_mem s p.1) p.2.property.2⟩

private theorem factorOld_bijective : Function.Bijective (factorOld (F := F) s) := by
  constructor
  · rintro ⟨c,t⟩ ⟨d,u⟩ he
    have hcoords := congrArg (fun a : U (F := F) s ↦ xCoord s a.val) he
    simp only [factorOld, xCoord_mul_X c.property.1, xCoord_mul_X d.property.1] at hcoords
    have hc : xCoord s c.val = 0 := funext fun a ↦ funext fun w ↦
      (common_old s).mp c.property |>.2 w a
    have hd : xCoord s d.val = 0 := funext fun a ↦ funext fun w ↦
      (common_old s).mp d.property |>.2 w a
    rw [hc,hd,zero_add,zero_add] at hcoords
    subst u
    have hcd : c = d := Subtype.ext (mul_right_cancel (congrArg Subtype.val he))
    cases hcd
    rfl
  · intro A
    let t := xCoord s A.val
    have hC : A.val * (X s t)⁻¹ ∈ C s := by
      rw [common_old]
      refine ⟨mul_mem A.property (inv_mem (X_mem s t)), fun w a ↦ ?_⟩
      have hc := congrFun (congrFun (xCoord_mul_X s A.property (-t)) a) w
      simpa [X_inv, t, xCoord] using hc
    refine ⟨(⟨_,hC⟩,t), ?_⟩
    apply Subtype.ext
    simp [factorOld, mul_assoc]

private theorem factorNew_bijective (hρ : 0 < s.ϱ) :
    Function.Bijective (factorNew (F := F) s) := by
  constructor
  · rintro ⟨v,c⟩ ⟨w,d⟩ he
    have hcoords := congrArg (fun a : B (F := F) s ↦ yCoord s a.val) he
    simp only [factorNew, yCoord_Y_mul c.property.2, yCoord_Y_mul d.property.2] at hcoords
    have hc : yCoord s c.val = 0 := funext fun a ↦ funext fun w ↦
      (common_new s hρ).mp c.property |>.2 a w
    have hd : yCoord s d.val = 0 := funext fun a ↦ funext fun w ↦
      (common_new s hρ).mp d.property |>.2 a w
    rw [hc,hd,add_zero,add_zero] at hcoords
    subst w
    have hcd : c = d := Subtype.ext (mul_left_cancel (congrArg Subtype.val he))
    cases hcd
    rfl
  · intro A
    let v := yCoord s A.val
    have hC : (Y s v)⁻¹ * A.val ∈ C s := by
      rw [common_new s hρ]
      refine ⟨mul_mem (inv_mem (Y_mem s v)) A.property, fun a w ↦ ?_⟩
      have hc := congrFun (congrFun (yCoord_Y_mul s A.property (-v)) a) w
      simpa [Y_inv, v, yCoord] using hc
    refine ⟨(v,⟨_,hC⟩), ?_⟩
    apply Subtype.ext
    simp [factorNew, ← mul_assoc]


private theorem left_root_ne (a : Fin s.ϱ) :
    (Sum.inl a : s.BesselIndex) ≠ s.besselFrame a.succ := by
  intro he
  have ht := congrArg FI.level he
  rw [level_besselFrame] at ht
  dsimp [FI.level] at ht
  omega
private theorem right_root_ne (a : Fin s.ϱ) : pred s a ≠ eStar a := by
  intro he
  have ht := pred_level s a
  rw [he] at ht
  omega

private theorem terminal_frame_level (a : Fin (s.ϱ+1)) :
    terminalLevel s (s.besselFrame a) = a.val := by
  cases a using Fin.lastCases
  · simp [besselFrame_last, Shape.top, terminalLevel, FI.level]
  · simp [besselFrame_castSucc, terminalLevel, FI.level]

private theorem chain_one (N : F) : chain s N (1 : GL s.BesselIndex F) = 0 := by
  simp [chain, Matrix.one_apply, left_root_ne, right_root_ne]

private theorem chain_mul {lev : s.BesselIndex → ℕ} (N : F)
    {A D : GL s.BesselIndex F} (hA : A ∈ unitriangular lev F)
    (hD : D ∈ unitriangular lev F)
    (hL : ∀ a : Fin s.ϱ, lev (s.besselFrame a.succ) = lev (.inl a) + 1)
    (hR : ∀ a : Fin s.ϱ, lev (eStar a : s.BesselIndex) = lev (pred s a) + 1) :
    chain s N (A*D) = chain s N A + chain s N D := by
  unfold chain
  simp_rw [adjacent_mul s hA hD (hL _), adjacent_mul s hA hD (hR _), mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

private theorem source_mul (hρ : 0 < s.ϱ) (N : F)
    {A D : GL s.BesselIndex F} (hA : A ∈ U s) (hD : D ∈ U s) :
    source s hρ N (A*D) = source s hρ N A + source s hρ N D := by
  have hL (a : Fin s.ϱ) :
      FI.level (s.besselFrame a.succ) = FI.level (.inl a : s.BesselIndex) + 1 := by
    rw [level_besselFrame]
    rfl
  have hR := pred_level s
  have hlast : FI.level (eStar (lastRight s hρ) : s.BesselIndex) =
      FI.level (s.indexX₀ s.k₀) + 1 := by
    dsimp [lastRight, FI.level]
    omega
  unfold source
  rw [chain_mul s N hA hD hL (fun a ↦ (hR a).symm), adjacent_mul s hA hD hlast]
  ring

private def sourceChar (hρ : 0 < s.ϱ) (N : F) (θ : AddChar F ℂ) : U (F := F) s →* ℂ where
  toFun A := θ (source s hρ N A.val)
  map_one' := by simp [source, chain_one, Matrix.one_apply]
  map_mul' A D := by
    change θ (source s hρ N (A.val * D.val)) = _
    rw [source_mul s hρ N A.property D.property, AddChar.map_add_eq_mul]

private def terminalChar (N : F) (θ : AddChar F ℂ) : B (F := F) s →* ℂ where
  toFun A := θ (chain s N A.val)
  map_one' := by simp [chain_one]
  map_mul' A D := by
    have hL (a : Fin s.ϱ) : terminalLevel s (s.besselFrame a.succ) =
        terminalLevel s (.inl a) + 1 := by rw [terminal_frame_level]; rfl
    have hR (a : Fin s.ϱ) : terminalLevel s (eStar a : s.BesselIndex) =
        terminalLevel s (pred s a) + 1 := (terminal_pred_level s a).symm
    change θ (chain s N (A.val * D.val)) = _
    rw [chain_mul s N A.property D.property hL hR, AddChar.map_add_eq_mul]

private theorem char_common (hρ : 0 < s.ϱ) (N : F) (θ : AddChar F ℂ) (c : C (F := F) s) :
    sourceChar s hρ N θ ⟨c.val,c.property.1⟩ =
      terminalChar s N θ ⟨c.val,c.property.2⟩ := by
  have hz := (common_old s).mp c.property |>.2 s.k₀ (lastRight s hρ)
  change θ (chain s N c.val - _) = θ (chain s N c.val)
  rw [hz, sub_zero]

private theorem chain_Y (N : F) (v : Fin s.ϱ → s.κ → F) : chain s N (Y s v) = 0 := by
  unfold chain Y squareUnit
  simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  have hL (a : Fin s.ϱ) : yNil s v (.inl a) (s.besselFrame a.succ) = 0 := by
    simp [yNil, vecMulVec, pred, Pi.single_apply]
  have hR (a : Fin s.ϱ) : yNil s v (pred s a) (eStar a) = 0 := by
    simp [yNil, vecMulVec]
  simp only [hL,hR,mul_zero,Finset.sum_const_zero,add_zero]
  exact chain_one s N

private theorem terminalChar_Y (N : F) (θ : AddChar F ℂ) (v : Fin s.ϱ → s.κ → F) :
    terminalChar s N θ ⟨Y s v,Y_mem s v⟩ = 1 := by
  change θ (chain s N (Y s v)) = 1
  rw [chain_Y, AddChar.map_zero_eq_one]

private theorem separating_dot (θ : AddChar F ℂ) (hθ : θ ≠ 1) {c : F} (hc : c ≠ 0)
    {v : s.κ → F} (hv : v ≠ 0) :
    ∃ t : s.κ → F, θ (c * ∑ w, v w * t w) ≠ 1 := by
  obtain ⟨w,hw⟩ : ∃ w, v w ≠ 0 := by
    by_contra hn
    apply hv
    ext w
    exact not_not.mp (fun h ↦ hn ⟨w,h⟩)
  obtain ⟨z,hz⟩ : ∃ z, θ z ≠ 1 := by
    by_contra hn
    apply hθ
    ext z
    exact not_not.mp (fun h ↦ hn ⟨z,h⟩)
  refine ⟨Pi.single w (z/(c*v w)), ?_⟩
  have he : c * ∑ j, v j * Pi.single w (z/(c*v w)) j = z := by
    simp only [Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    field_simp [hc,hw]
  simpa [he] using hz

private theorem weight_ne_zero {N : F} (hN : N ≠ 0) (a : Fin s.ϱ) : weight s N a ≠ 0 := by
  unfold weight
  split_ifs
  · exact one_ne_zero
  · exact neg_ne_zero.mpr hN

private theorem pred_eq_right_iff (a b : Fin s.ϱ) :
    pred s b = eStar a ↔ b.val + 1 = a.val := by
  unfold pred
  split_ifs with hb
  · simp only [Sum.inr.injEq, Fin.ext_iff]
  · constructor
    · intro h; cases h
    · intro h; have := a.isLt; omega

private theorem xNil_single (a : Fin s.ϱ) (t : s.κ → F) :
    xNil s (Pi.single a t) = vecMulVec (wvec s t) (Pi.single (eStar a) 1) := by
  simp [xNil, Pi.single_apply, wvec]
private theorem yNil_single (a : Fin s.ϱ) (v : s.κ → F) :
    yNil s (Pi.single a v) = vecMulVec (Pi.single (pred s a) 1) (wvec s v) := by
  simp [yNil, Pi.single_apply, wvec]

private theorem xNil_single_yNil (a : Fin s.ϱ) (t : s.κ → F)
    (v : Fin s.ϱ → s.κ → F) (hbefore : ∀ b : Fin s.ϱ, b < a → v b = 0) :
    xNil s (Pi.single a t) * yNil s v = 0 := by
  rw [xNil_single]
  simp only [yNil, Finset.mul_sum, vecMulVec_mul_vecMulVec]
  apply Finset.sum_eq_zero
  intro b _
  by_cases he : pred s b = eStar a
  · have hba : b < a := by have := (pred_eq_right_iff s a b).mp he; change b.val < a.val; omega
    simp [hbefore b hba, wvec]
  · simp [dotProduct, Pi.single_apply, he, Ne.symm he]

private theorem xNil_yNil_single (a : Fin s.ϱ) (v : s.κ → F)
    (t : Fin s.ϱ → s.κ → F) (hafter : ∀ b : Fin s.ϱ, a < b → t b = 0) :
    xNil s t * yNil s (Pi.single a v) = 0 := by
  rw [yNil_single]
  simp only [xNil, Finset.sum_mul, vecMulVec_mul_vecMulVec]
  apply Finset.sum_eq_zero
  intro b _
  by_cases he : pred s a = eStar b
  · have hab : a < b := by have := (pred_eq_right_iff s b a).mp he; dsimp; omega
    simp [hafter b hab, wvec]
  · simp [dotProduct, Pi.single_apply, he, Ne.symm he]


private theorem corner_entry (v t : Fin s.ϱ → s.κ → F) (i j : s.BesselIndex) :
    (yNil s v * xNil s t) i j =
      ∑ a : Fin s.ϱ, ∑ b : Fin s.ϱ,
        Pi.single (pred s a) (1:F) i *
          ((∑ w : s.κ, v a w * t b w) * Pi.single (eStar b) (1:F) j) := by
  simp [yNil, xNil, Finset.sum_mul, Finset.mul_sum, vecMulVec_mul_vecMulVec,
    vecMulVec, dotProduct, wvec, Fintype.sum_sum_type, mul_assoc]

private theorem corner_root (v t : Fin s.ϱ → s.κ → F) (a : Fin s.ϱ) :
    (yNil s v * xNil s t) (pred s a) (eStar a) = ∑ w : s.κ, v a w * t a w := by
  rw [corner_entry]
  simp [Pi.single_apply, (pred_injective s).eq_iff]
private theorem corner_left (v t : Fin s.ϱ → s.κ → F) (a : Fin s.ϱ) :
    (yNil s v * xNil s t) (.inl a) (s.besselFrame a.succ) = 0 := by
  rw [corner_entry]
  simp [pred, Pi.single_apply]
private theorem corner_kappa (v t : Fin s.ϱ → s.κ → F) (w : s.κ) (j : s.BesselIndex) :
    (yNil s v * xNil s t) (s.indexX₀ w) j = 0 := by
  rw [corner_entry]
  simp [pred, Pi.single_apply]

private theorem corner_forbidden {lev : s.BesselIndex → ℕ}
    (v t : Fin s.ϱ → s.κ → F)
    (horder : ∀ a b : Fin s.ϱ,
      ¬lev (pred s a) < lev (eStar b : s.BesselIndex) → v a = 0 ∨ t b = 0)
    (i j : s.BesselIndex) (hij : lev j ≤ lev i) :
    (yNil s v * xNil s t) i j = 0 := by
  rw [corner_entry]
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  by_cases hi : pred s a = i
  · by_cases hj : (eStar b : s.BesselIndex) = j
    · obtain hv | ht := horder a b (by rw [hi,hj]; omega)
      · simp [hv]
      · simp [ht]
    · simp [Pi.single_apply, hj]
  · simp [Pi.single_apply, hi]

private theorem chain_add_corner (N : F) (v t : Fin s.ϱ → s.κ → F)
    {A H : GL s.BesselIndex F} (he : H.val = A.val + yNil s v * xNil s t) :
    chain s N H = chain s N A +
      ∑ a : Fin s.ϱ, weight s N a * ∑ w : s.κ, v a w * t a w := by
  unfold chain
  change (∑ a : Fin s.ϱ, H.val (.inl a) (s.besselFrame a.succ)) +
    (∑ a : Fin s.ϱ, weight s N a * H.val (pred s a) (eStar a)) = _
  rw [he]
  simp only [Matrix.add_apply, corner_left, corner_root, add_zero, mul_add,
    Finset.sum_add_distrib]
  ring

private theorem source_add_corner (hρ : 0 < s.ϱ) (N : F)
    (v t : Fin s.ϱ → s.κ → F) {A H : GL s.BesselIndex F}
    (he : H.val = A.val + yNil s v * xNil s t) :
    source s hρ N H = source s hρ N A +
      ∑ a : Fin s.ϱ, weight s N a * ∑ w : s.κ, v a w * t a w := by
  have hc := chain_add_corner s N v t he
  unfold source
  rw [hc]
  have hm : H (s.indexX₀ s.k₀) (eStar (lastRight s hρ)) =
      A (s.indexX₀ s.k₀) (eStar (lastRight s hρ)) := by
    change H.val _ _ = A.val _ _
    rw [he, Matrix.add_apply, corner_kappa, add_zero]
  rw [hm]
  ring

private theorem conjugate_Y_X (v t : Fin s.ϱ → s.κ → F)
    (hDA : xNil s t * yNil s v = 0) :
    (Y s v * X s t * (Y s v)⁻¹).val = (X s t).val + yNil s v * xNil s t := by
  change ((1+yNil s v) * (1+xNil s t)) * (1-yNil s v) =
    (1+xNil s t) + yNil s v * xNil s t
  simp only [mul_sub, add_mul, mul_add, mul_one, one_mul, sub_mul,
    mul_assoc, hDA, mul_zero, yNil_mul, zero_mul, sub_zero]
  noncomm_ring

private theorem conjugate_X_Y (v t : Fin s.ϱ → s.κ → F)
    (hDA : xNil s t * yNil s v = 0) :
    (X s t * Y s v * (X s t)⁻¹).val = (Y s v).val - yNil s v * xNil s t := by
  change ((1+xNil s t) * (1+yNil s v)) * (1-xNil s t) =
    (1+yNil s v) - yNil s v * xNil s t
  simp only [mul_sub, add_mul, mul_add, mul_one, one_mul, sub_mul,
    mul_assoc, hDA, mul_zero, xNil_mul, zero_mul, sub_zero]
  noncomm_ring

private theorem selectorY (hρ : 0 < s.ϱ) {N : F} (hN : N ≠ 0)
    (θ : AddChar F ℂ) (hθ : θ ≠ 1)
    (v : Fin s.ϱ → s.κ → F) (hv : v ≠ 0) :
    ∃ x h : U (F := F) s,
      Y s v * x.val = h.val * Y s v ∧
      sourceChar s hρ N θ x ≠ sourceChar s hρ N θ h := by
  have hnon : (Finset.univ.filter fun a : Fin s.ϱ ↦ v a ≠ 0).Nonempty := by
    by_contra hn
    apply hv
    ext a w
    have he : v a = 0 := by
      by_contra ha
      exact hn ⟨a, by simp [ha]⟩
    exact congrFun he w
  let a := (Finset.univ.filter fun a : Fin s.ϱ ↦ v a ≠ 0).min' hnon
  have ha : v a ≠ 0 := by
    have := Finset.min'_mem _ hnon
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this
  have hbefore (b : Fin s.ϱ) (hba : b < a) : v b = 0 := by
    by_contra hb
    have hh := Finset.min'_le _ b (by simp [hb])
    exact (not_le_of_gt hba) hh
  obtain ⟨t,ht⟩ := separating_dot s θ hθ (weight_ne_zero s hN a) ha
  let ts : Fin s.ϱ → s.κ → F := Pi.single a t
  have hDA : xNil s ts * yNil s v = 0 := xNil_single_yNil s a t v hbefore
  let h := Y s v * X s ts * (Y s v)⁻¹
  have hmat : h.val = (X s ts).val + yNil s v * xNil s ts := conjugate_Y_X s v ts hDA
  have hU : h ∈ U (F := F) s := by
    intro i j hij
    change h.val i j = _
    rw [hmat, Matrix.add_apply, (X_mem s ts) i j hij]
    suffices (yNil s v * xNil s ts) i j = 0 by rw [this, add_zero]
    apply corner_forbidden s v ts _ i j hij
    intro b c hbc
    by_cases hc : c = a
    · subst c
      left
      apply hbefore b
      have hp := pred_level s b
      dsimp [FI.level] at hp hbc
      change b.val < a.val
      omega
    · right
      simp [ts, Pi.single_apply, hc]
  have hsource : source s hρ N h = source s hρ N (X s ts) +
      weight s N a * ∑ w : s.κ, v a w * t w := by
    simpa [ts, Pi.single_apply] using source_add_corner s hρ N v ts hmat
  refine ⟨⟨X s ts,X_mem s ts⟩, ⟨h,hU⟩, ?_, ?_⟩
  · simp [h,mul_assoc]
  · change θ (source s hρ N (X s ts)) ≠ θ (source s hρ N h)
    rw [hsource, AddChar.map_add_eq_mul]
    intro he
    have hz : θ (source s hρ N (X s ts)) ≠ 0 :=
      char_ne_zero (sourceChar s hρ N θ) ⟨X s ts,X_mem s ts⟩
    exact ht (mul_left_cancel₀ hz (by simpa using he.symm))

private theorem selectorX (hρ : 0 < s.ϱ) {N : F} (hN : N ≠ 0)
    (θ : AddChar F ℂ) (hθ : θ ≠ 1)
    (t : Fin s.ϱ → s.κ → F) (ht : t ≠ 0) :
    ∃ y h : B (F := F) s,
      X s t * y.val = h.val * X s t ∧
      terminalChar s N θ y ≠ terminalChar s N θ h := by
  have hnon : (Finset.univ.filter fun a : Fin s.ϱ ↦ t a ≠ 0).Nonempty := by
    by_contra hn
    apply ht
    ext a w
    have he : t a = 0 := by
      by_contra ha
      exact hn ⟨a, by simp [ha]⟩
    exact congrFun he w
  let a := (Finset.univ.filter fun a : Fin s.ϱ ↦ t a ≠ 0).max' hnon
  have ha : t a ≠ 0 := by
    have := Finset.max'_mem _ hnon
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this
  have hafter (b : Fin s.ϱ) (hab : a < b) : t b = 0 := by
    by_contra hb
    have hh := Finset.le_max' _ b (by simp [hb])
    exact (not_le_of_gt hab) hh
  obtain ⟨v,hv⟩ := separating_dot s θ hθ (neg_ne_zero.mpr (weight_ne_zero s hN a)) ha
  let vs : Fin s.ϱ → s.κ → F := Pi.single a v
  have hDA : xNil s t * yNil s vs = 0 := xNil_yNil_single s a v t hafter
  let h := X s t * Y s vs * (X s t)⁻¹
  have hmat : h.val = (Y s vs).val - yNil s vs * xNil s t := conjugate_X_Y s vs t hDA
  have hB : h ∈ B (F := F) s := by
    intro i j hij
    change h.val i j = _
    rw [hmat, Matrix.sub_apply, (Y_mem s vs) i j hij]
    suffices (yNil s vs * xNil s t) i j = 0 by rw [this, sub_zero]
    apply corner_forbidden s vs t _ i j hij
    intro b c hbc
    by_cases hb : b = a
    · subst b
      right
      apply hafter c
      have hp := terminal_pred_level s a
      dsimp [terminalLevel, FI.level] at hp hbc
      change a.val < c.val
      omega
    · left
      simp [vs, Pi.single_apply, hb]
  have hneg : yNil s (-vs) = -yNil s vs := by
    simp [yNil, wvec, vecMulVec, ← sum_neg_distrib]
  have hchain : chain s N h = chain s N (Y s vs) +
      (-weight s N a) * ∑ w : s.κ, t a w * v w := by
    have he : h.val = (Y s vs).val + yNil s (-vs) * xNil s t := by
      rw [hneg, neg_mul, ← sub_eq_add_neg]
      exact hmat
    have hc := chain_add_corner s N (-vs) t he
    simpa [vs, Pi.single_apply, mul_comm, Finset.mul_sum] using hc
  refine ⟨⟨Y s vs,Y_mem s vs⟩,⟨h,hB⟩, ?_, ?_⟩
  · simp [h,mul_assoc]
  · change θ (chain s N (Y s vs)) ≠ θ (chain s N h)
    rw [hchain, AddChar.map_add_eq_mul]
    intro he
    have hz : θ (chain s N (Y s vs)) ≠ 0 := by simp [chain_Y]
    exact hv (mul_left_cancel₀ hz (by simpa using he.symm))

/-- Exact native transport preserves the marked source hook and its character. -/
theorem native_class_sum_transport (hρ : 0 < s.ϱ) {N : F} (hN : N ≠ 0)
    (θ : AddChar F ℂ) (hθ : θ ≠ 1)
    (f : GL s.BesselIndex F → ℂ)
    (hf : ∀ a b, f (a*b) = f (b*a)) :
    (∑ u : unitriangular (n := s.BesselIndex) FI.level F,
      θ (source s hρ N u.val) * f u.val) =
    ∑ v : unitriangular (terminalLevel s) F, θ (chain s N v.val) * f v.val := by
  let x (t : Fin s.ϱ → s.κ → F) : U (F := F) s := ⟨X s t,X_mem s t⟩
  let y (v : Fin s.ϱ → s.κ → F) : B (F := F) s := ⟨Y s v,Y_mem s v⟩
  let ux := Equiv.ofBijective (factorOld (F := F) s) (factorOld_bijective s)
  let byc := Equiv.ofBijective (factorNew (F := F) s) (factorNew_bijective s hρ)
  exact class_sum_exchange (fun _ h ↦ h.1) (fun _ h ↦ h.2)
    (sourceChar s hρ N θ) (terminalChar s N θ) (char_common s hρ N θ)
    x y (Subtype.ext (X_zero s)) (Subtype.ext (Y_zero s)) ux byc
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (terminalChar_Y s N θ)
    (fun v hv ↦ selectorY s hρ hN θ hθ v hv)
    (fun t ht ↦ selectorX s hρ hN θ hθ t ht) f hf

end NativeGeometry


section ActualFilling

attribute [local instance 0] starRingOfComm

variable {E : Type} [Field E] [CMType E] {s : Shape} (S : Filling E s)
  {F : Type} [Field F] [Fintype F]

private theorem source_eq_actual (hρ : 0 < s.ϱ) {A : GL s.BesselIndex F}
    (hA : A ∈ unitriangular FI.level F) :
    Filling.hookRootSum A - Filling.hookRootSum (S.idOrInvAdjoint true A) =
      source s hρ (S.N : F) A := by
  rw [S.native_hook_exponent hA]
  have hterm (a : Fin s.ϱ) :
      (if ha : a.val+1 < s.ϱ then
        A (eStar (⟨a.val+1,ha⟩ : Fin s.ϱ)) (eStar a)
      else -A (s.indexX₀ s.k₀) (eStar a) - (S.N : F)*A s.z (eStar a)) =
      weight s (S.N : F) a * A (pred s a) (eStar a) -
        if a = lastRight s hρ then A (s.indexX₀ s.k₀) (eStar a) else 0 := by
    by_cases ha : a.val+1 < s.ϱ
    · have hne : a ≠ lastRight s hρ := by
        intro he
        have := congrArg Fin.val he
        dsimp [lastRight] at this
        omega
      simp [ha,weight,pred,hne]
    · have he : a = lastRight s hρ := by
        apply Fin.ext
        dsimp [lastRight]
        have := a.isLt
        omega
      simp [ha,weight,pred,he]
      ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  unfold source chain
  ring

/-- The source Gram character at an actual chosen place transports for the same θ. -/
theorem _root_.Filling.native_hook_class_sum_transport
    (i : Fin 2) (w : S.chosenPlaces i)
    (θ : AddChar (ResField w.val) ℂ) (hθ : θ ≠ 1)
    (f : GL s.BesselIndex (ResField w.val) → ℂ)
    (hf : ∀ a b, f (a*b) = f (b*a)) :
    (∑ u : unitriangular (n := s.BesselIndex) FI.level (ResField w.val),
      θ (Filling.hookRootSum u.val -
        Filling.hookRootSum (S.idOrInvAdjoint true u.val)) * f u.val) =
    ∑ v : unitriangular (terminalLevel s) (ResField w.val),
      θ (chain s (S.N : ResField w.val) v.val) * f v.val := by
  have hρ : 0 < s.ϱ := by have := S.ϱ_le; omega
  letI : Fintype (ResField w.val) := Fintype.ofFinite _
  letI : Fact (S.levelPrime i).Prime := ⟨(S.levelPrime_prime i).1⟩
  have hcard : Fintype.card (ResField w.val) = S.levelPrime i := by
    simpa only [Nat.card_eq_fintype_card] using
      (card_ResField w.val).trans (S.chosenPlaces_q i w.val w.property)
  letI : CharP (ResField w.val) (S.levelPrime i) := charP_of_card_eq_prime hcard
  have hN0 : (S.N : ResField w.val) ≠ 0 := by
    intro hN
    have hdiv : S.levelPrime i ∣ S.N :=
      (CharP.cast_eq_zero_iff (ResField w.val) (S.levelPrime i) S.N).mp hN
    rcases (Nat.dvd_prime S.N_prime).mp hdiv with hp | hp
    · exact (S.levelPrime_prime i).1.ne_one hp
    · exact (S.levelPrime_prime i).2 hp
  calc
    _ = ∑ u : unitriangular (n := s.BesselIndex) FI.level (ResField w.val),
        θ (source s hρ (S.N : ResField w.val) u.val) * f u.val := by
      apply Finset.sum_congr rfl
      intro u _
      rw [source_eq_actual S hρ u.property]
    _ = _ := native_class_sum_transport s hρ hN0 θ hθ f hf

end ActualFilling

end FiniteBesselNative
