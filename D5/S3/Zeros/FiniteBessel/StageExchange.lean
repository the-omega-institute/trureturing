/- GID: D5/S3/Zeros/FiniteBessel/StageExchange
   generality: G
   mirror-B: D5/B/S3/Zeros/FiniteBessel/StageExchange
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Weighted class sums preserved by adjacent block polarization. -/
import OmegaBuild.Commands
import D5.S3.Zeros.GRH.Lib.General.LinearAlgebra.ExtendColumns

compile_only_with_mathlib

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section
open Matrix Finset Classical

namespace FiniteBesselSlide

variable {F K : Type} [Field F] [Fintype F] [Fintype K] {ell : ℕ}

abbrev Index (K : Type) (ell : ℕ) := Fin (ell + 1) ⊕ K

def level (t : ℕ) : Index K ell → ℕ
  | .inl a => a.val
  | .inr _ => t

abbrev U (t : ℕ) := unitriangular (level (K := K) (ell := ell) t) F

private abbrev p (a : Fin ell) : Index K ell := .inl a.castSucc
private abbrev q (a : Fin ell) : Index K ell := .inl a.succ

private def common (a : Fin ell) : Subgroup (GL (Index K ell) F) :=
  U (F := F) (K := K) a.val ⊓ U (F := F) (K := K) (a.val + 1)

private theorem adjacent_mul {t : ℕ} {A B : GL (Index K ell) F}
    (hA : A ∈ U t) (hB : B ∈ U t) {i j : Index K ell}
    (hij : level t j = level t i + 1) :
    (A * B) i j = A i j + B i j := by
  have hne : i ≠ j := by intro h; subst j; omega
  have hz (v : Index K ell) (hv : v ≠ i ∧ v ≠ j) : A i v * B v j = 0 := by
    by_cases hvi : level t v ≤ level t i
    · simp [hA i v hvi, Matrix.one_apply, hv.1, Ne.symm hv.1]
    · have hjv : level t j ≤ level t v := by omega
      simp [hB v j hjv, Matrix.one_apply, hv.2]
  change (∑ v, A i v * B v j) = _
  rw [Fintype.sum_eq_add i j hne hz]
  simp [hA i i le_rfl, hB j j le_rfl, Matrix.one_apply, add_comm]

private theorem adjacent_inv {t : ℕ} {A : GL (Index K ell) F}
    (hA : A ∈ U t) {i j : Index K ell}
    (hij : level t j = level t i + 1) : A⁻¹ i j = -A i j := by
  have h := adjacent_mul hA (inv_mem hA) hij
  have hne : i ≠ j := by intro h; subst j; omega
  have hz : A i j + A⁻¹ i j = 0 := by simpa [Matrix.one_apply, hne] using h.symm
  calc
    A⁻¹ i j = (A i j + A⁻¹ i j) - A i j := by ring
    _ = -A i j := by rw [hz]; simp

private theorem common_old (a : Fin ell) {A : GL (Index K ell) F} :
    A ∈ common a ↔ A ∈ U a.val ∧ ∀ w : K, A (.inr w) (q a) = 0 := by
  constructor
  · intro h
    refine ⟨h.1, fun w ↦ ?_⟩
    simpa [level, q, Matrix.one_apply] using
      h.2 (.inr w) (q a) (by simp [level, q])
  · rintro ⟨hA, hz⟩
    refine ⟨hA, ?_⟩
    intro i j hij
    by_cases hle : level a.val j ≤ level a.val i
    · exact hA i j hle
    · have hlt : level a.val i < level a.val j := by omega
      rcases i with i | w
      · rcases j with j | w'
        · simp only [level] at hij hlt
          omega
        · simp only [level] at hij hlt
          omega
      · rcases j with j | w'
        · have hj : j = a.succ := by
            apply Fin.ext
            simp only [level] at hij hlt
            omega
          subst j
          simpa [Matrix.one_apply, q] using hz w
        · simp only [level] at hlt
          omega

private theorem common_new (a : Fin ell) {A : GL (Index K ell) F} :
    A ∈ common a ↔ A ∈ U (a.val + 1) ∧ ∀ w : K, A (p a) (.inr w) = 0 := by
  constructor
  · intro h
    refine ⟨h.2, fun w ↦ ?_⟩
    simpa [level, p, Matrix.one_apply] using
      h.1 (p a) (.inr w) (by simp [level, p])
  · rintro ⟨hA, hz⟩
    refine ⟨?_, hA⟩
    intro i j hij
    by_cases hle : level (a.val + 1) j ≤ level (a.val + 1) i
    · exact hA i j hle
    · have hlt : level (a.val + 1) i < level (a.val + 1) j := by omega
      rcases j with j | w
      · rcases i with i | w'
        · simp only [level] at hij hlt
          omega
        · simp only [level] at hij hlt
          omega
      · rcases i with i | w'
        · have hi : i = a.castSucc := by
            apply Fin.ext
            simp only [level] at hij hlt
            omega
          subst i
          simpa [Matrix.one_apply, p] using hz w
        · simp only [level] at hlt
          omega

private theorem old_normalizes (a : Fin ell) {g u : GL (Index K ell) F}
    (hg : g ∈ U a.val) (hu : u ∈ common a) : g * u * g⁻¹ ∈ common a := by
  rw [common_old]
  refine ⟨mul_mem (mul_mem hg hu.1) (inv_mem hg), fun w ↦ ?_⟩
  have hadj : level a.val (q a) = level a.val (.inr w) + 1 := by simp [level, q]
  rw [adjacent_mul (mul_mem hg hu.1) (inv_mem hg) hadj,
    adjacent_mul hg hu.1 hadj, adjacent_inv hg hadj,
    (common_old a).mp hu |>.2 w]
  ring

private theorem new_normalizes (a : Fin ell) {g u : GL (Index K ell) F}
    (hg : g ∈ U (a.val + 1)) (hu : u ∈ common a) : g * u * g⁻¹ ∈ common a := by
  rw [common_new]
  refine ⟨mul_mem (mul_mem hg hu.2) (inv_mem hg), fun w ↦ ?_⟩
  have hadj : level (a.val + 1) (.inr w) = level (a.val + 1) (p a) + 1 :=
    by simp [level, p]
  rw [adjacent_mul (mul_mem hg hu.2) (inv_mem hg) hadj,
    adjacent_mul hg hu.2 hadj, adjacent_inv hg hadj,
    (common_new a).mp hu |>.2 w]
  ring

private def wvec (s : K → F) : Index K ell → F
  | .inl _ => 0
  | .inr w => s w

private def xn (a : Fin ell) (s : K → F) :=
  vecMulVec (wvec s) (Pi.single (q a) 1)
private def yn (a : Fin ell) (t : K → F) :=
  vecMulVec (Pi.single (p a) 1) (wvec t)
private def zn (a : Fin ell) (v : F) :=
  v • vecMulVec (Pi.single (p a) 1) (Pi.single (q a) 1)

private theorem p_ne_q (a : Fin ell) : p (K := K) a ≠ q a := by
  intro h
  have h' : a.castSucc = a.succ := Sum.inl.inj h
  have hval := congrArg Fin.val h'
  simp only [Fin.val_castSucc, Fin.val_succ] at hval
  omega

private theorem xn_sq (a : Fin ell) (s : K → F) : xn a s * xn a s = 0 := by
  simp [xn, vecMulVec_mul_vecMulVec, wvec, q]
private theorem yn_sq (a : Fin ell) (t : K → F) : yn a t * yn a t = 0 := by
  simp [yn, vecMulVec_mul_vecMulVec, wvec, p]
private theorem xn_yn (a : Fin ell) (s t : K → F) : xn a s * yn a t = 0 := by
  simp [xn, yn, vecMulVec_mul_vecMulVec, p, q, Pi.single_apply]
private theorem yn_xn (a : Fin ell) (s t : K → F) :
    yn a t * xn a s = zn a (∑ w, t w * s w) := by
  simp [xn, yn, zn, vecMulVec_mul_vecMulVec, dotProduct, wvec, Fintype.sum_sum_type]
private theorem zn_sq (a : Fin ell) (v : F) : zn a v * zn a v = 0 := by
  simp [zn, smul_mul_assoc, mul_smul_comm, vecMulVec_mul_vecMulVec,
    Pi.single_apply, p_ne_q, Ne.symm (p_ne_q a)]

private def sqUnit {I : Type} [Fintype I] (B : Matrix I I F) (hB : B * B = 0) : GL I F :=
  ⟨1 + B, 1 - B, by simp [mul_sub, add_mul, hB], by simp [sub_mul, mul_add, hB]⟩
private def X (a : Fin ell) (s : K → F) : GL (Index K ell) F := sqUnit (xn a s) (xn_sq a s)
private def Y (a : Fin ell) (t : K → F) : GL (Index K ell) F := sqUnit (yn a t) (yn_sq a t)
private def Z (a : Fin ell) (v : F) : GL (Index K ell) F := sqUnit (zn a v) (zn_sq a v)

private theorem X_apply (a : Fin ell) (s : K → F) (i j : Index K ell) :
    X a s i j = (1 : Matrix (Index K ell) (Index K ell) F) i j +
      wvec s i * Pi.single (q a) 1 j := rfl
private theorem Y_apply (a : Fin ell) (t : K → F) (i j : Index K ell) :
    Y a t i j = (1 : Matrix (Index K ell) (Index K ell) F) i j +
      Pi.single (p a) 1 i * wvec t j := rfl

private theorem X_mem (a : Fin ell) (s : K → F) : X a s ∈ U a.val := by
  intro i j hij
  rw [X_apply]
  rcases i with i | w
  · simp [wvec]
  · by_cases hj : j = q a
    · subst j
      simp only [level, q] at hij
      omega
    · simp [Pi.single_eq_of_ne hj]

private theorem Y_mem (a : Fin ell) (t : K → F) : Y a t ∈ U (a.val + 1) := by
  intro i j hij
  rw [Y_apply]
  rcases j with j | w
  · simp [wvec]
  · by_cases hi : i = p a
    · subst i
      simp only [level, p] at hij
      omega
    · simp [Pi.single_eq_of_ne hi]

private theorem Z_mem (a : Fin ell) (v : F) : Z a v ∈ common a := by
  refine ⟨?_, ?_⟩
  all_goals
    intro i j hij
    change (1 : Matrix (Index K ell) (Index K ell) F) i j +
      (v • vecMulVec (Pi.single (p a) 1) (Pi.single (q a) 1)) i j = _
    by_cases hi : i = p a
    · subst i
      by_cases hj : j = q a
      · subst j
        simp only [level, p, q] at hij
        omega
      · simp [vecMulVec_apply, Pi.single_eq_of_ne hj]
    · simp [vecMulVec_apply, Pi.single_eq_of_ne hi]

private theorem commutator (a : Fin ell) (s t : K → F) :
    Y a t * X a s * (Y a t)⁻¹ * (X a s)⁻¹ = Z a (∑ w, t w * s w) := by
  apply Units.ext
  change (1 + yn a t) * (1 + xn a s) * (1 - yn a t) * (1 - xn a s) =
    1 + zn a (∑ w, t w * s w)
  have hxyx : xn a s * (yn a t * xn a s) = 0 := by rw [← mul_assoc, xn_yn, zero_mul]
  calc
    _ = 1 + yn a t * xn a s := by
      simp only [mul_sub, sub_mul, add_mul, mul_add, one_mul, mul_one,
        mul_assoc, xn_sq, yn_sq, xn_yn, hxyx, mul_zero, zero_mul]
      abel
    _ = _ := by rw [yn_xn]

private theorem X_inv (a : Fin ell) (s : K → F) : (X a s)⁻¹ = X a (-s) := by
  apply Units.ext
  change 1 - xn a s = 1 + xn a (-s)
  have hneg : xn a (-s) = -xn a s := by
    ext i j
    rcases i with i | w <;> simp [xn, wvec, vecMulVec_apply]
  rw [hneg]
  simp only [sub_eq_add_neg]
private theorem Y_inv (a : Fin ell) (t : K → F) : (Y a t)⁻¹ = Y a (-t) := by
  apply Units.ext
  change 1 - yn a t = 1 + yn a (-t)
  have hneg : yn a (-t) = -yn a t := by
    ext i j
    rcases j with j | w <;> simp [yn, wvec, vecMulVec_apply]
  rw [hneg]
  simp only [sub_eq_add_neg]
private theorem Z_inv (a : Fin ell) (v : F) : (Z a v)⁻¹ = Z a (-v) := by
  apply Units.ext
  change 1 - zn a v = 1 + zn a (-v)
  simp [zn, sub_eq_add_neg]
private theorem commutator_reverse (a : Fin ell) (s t : K → F) :
    X a s * Y a t * (X a s)⁻¹ * (Y a t)⁻¹ = Z a (-(∑ w, t w * s w)) := by
  simpa [mul_inv_rev, Z_inv, mul_assoc] using congrArg Inv.inv (commutator a s t)

private def oldCoord (a : Fin ell) (A : GL (Index K ell) F) : K → F :=
  fun w ↦ A (.inr w) (q a)
private def newCoord (a : Fin ell) (A : GL (Index K ell) F) : K → F :=
  fun w ↦ A (p a) (.inr w)

private theorem oldCoord_mul (a : Fin ell) {A B : GL (Index K ell) F}
    (hA : A ∈ U a.val) (hB : B ∈ U a.val) :
    oldCoord a (A * B) = oldCoord a A + oldCoord a B := by
  ext w
  apply adjacent_mul hA hB
  simp [level, q]
private theorem newCoord_mul (a : Fin ell) {A B : GL (Index K ell) F}
    (hA : A ∈ U (a.val + 1)) (hB : B ∈ U (a.val + 1)) :
    newCoord a (A * B) = newCoord a A + newCoord a B := by
  ext w
  apply adjacent_mul hA hB
  simp [level, p]

private def oldFactor (a : Fin ell) : common (F := F) a × (K → F) → U a.val :=
  fun z ↦ ⟨z.1.val * X a z.2, mul_mem z.1.property.1 (X_mem a z.2)⟩
private theorem oldFactor_coord (a : Fin ell) (u : common (F := F) a) (s : K → F) :
    oldCoord a (oldFactor a (u, s)).val = s := by
  rw [oldCoord_mul a u.property.1 (X_mem a s)]
  ext w
  simp [oldCoord, (common_old a).mp u.property |>.2 w, X_apply, wvec, q, Matrix.one_apply]
private theorem oldFactor_bij (a : Fin ell) : Function.Bijective (oldFactor (F := F) a) := by
  constructor
  · rintro ⟨u, s⟩ ⟨v, t⟩ h
    have hst : s = t := by
      simpa only [Function.comp_apply, oldFactor_coord] using congrArg (oldCoord a ∘ Subtype.val) h
    cases hst
    exact Prod.ext (Subtype.ext (mul_right_cancel (congrArg Subtype.val h))) rfl
  · intro u
    let s := oldCoord a u.val
    have hmem : u.val * X a (-s) ∈ common a := by
      rw [common_old]
      refine ⟨mul_mem u.property (X_mem a (-s)), fun w ↦ ?_⟩
      have hh := congrFun (oldCoord_mul a u.property (X_mem a (-s))) w
      simpa [s, oldCoord, X_apply, wvec, q, Matrix.one_apply] using hh
    refine ⟨(⟨u.val * X a (-s), hmem⟩, s), ?_⟩
    apply Subtype.ext
    change (u.val * X a (-s)) * X a s = u.val
    rw [← X_inv, mul_assoc, inv_mul_cancel, mul_one]

private def newFactor (a : Fin ell) : common (F := F) a × (K → F) → U (a.val + 1) :=
  fun z ↦ ⟨z.1.val * Y a z.2, mul_mem z.1.property.2 (Y_mem a z.2)⟩
private theorem newFactor_coord (a : Fin ell) (u : common (F := F) a) (t : K → F) :
    newCoord a (newFactor a (u, t)).val = t := by
  rw [newCoord_mul a u.property.2 (Y_mem a t)]
  ext w
  simp [newCoord, (common_new a).mp u.property |>.2 w, Y_apply, wvec, p, Matrix.one_apply]
private theorem newFactor_bij (a : Fin ell) : Function.Bijective (newFactor (F := F) a) := by
  constructor
  · rintro ⟨u, s⟩ ⟨v, t⟩ h
    have hst : s = t := by
      simpa only [Function.comp_apply, newFactor_coord] using congrArg (newCoord a ∘ Subtype.val) h
    cases hst
    exact Prod.ext (Subtype.ext (mul_right_cancel (congrArg Subtype.val h))) rfl
  · intro u
    let t := newCoord a u.val
    have hmem : u.val * Y a (-t) ∈ common a := by
      rw [common_new]
      refine ⟨mul_mem u.property (Y_mem a (-t)), fun w ↦ ?_⟩
      have hh := congrFun (newCoord_mul a u.property (Y_mem a (-t))) w
      simpa [t, newCoord, Y_apply, wvec, p, Matrix.one_apply] using hh
    refine ⟨(⟨u.val * Y a (-t), hmem⟩, t), ?_⟩
    apply Subtype.ext
    change (u.val * Y a (-t)) * Y a t = u.val
    rw [← Y_inv, mul_assoc, inv_mul_cancel, mul_one]

/-- Crucially independent of the moving block level. -/
def chain (c : Fin ell → F) (A : GL (Index K ell) F) : F :=
  ∑ j : Fin ell, c j * A (.inl j.castSucc) (.inl j.succ)

private theorem chain_mul (t : ℕ) (c : Fin ell → F) {A B : GL (Index K ell) F}
    (hA : A ∈ U t) (hB : B ∈ U t) : chain c (A * B) = chain c A + chain c B := by
  calc
    _ = ∑ j : Fin ell, c j * (A (.inl j.castSucc) (.inl j.succ) +
        B (.inl j.castSucc) (.inl j.succ)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [adjacent_mul hA hB (show level t (Sum.inl j.succ) =
        level t (Sum.inl j.castSucc) + 1 from rfl)]
    _ = _ := by simp [chain, mul_add, Finset.sum_add_distrib]

private theorem chain_one (c : Fin ell → F) : chain (K := K) c (1 : GL (Index K ell) F) = 0 := by
  unfold chain
  apply Finset.sum_eq_zero
  intro j _
  have hne : (Sum.inl j.castSucc : Index K ell) ≠ Sum.inl j.succ := by
    intro h
    have h' := (Sum.inl.inj h)
    have := congrArg Fin.val h'
    omega
  simp [Matrix.one_apply, hne]

private def chainChar (t : ℕ) (c : Fin ell → F) (θ : AddChar F ℂ) : U t →* ℂ where
  toFun A := θ (chain c A.val)
  map_one' := by simp [chain_one]
  map_mul' A B := by rw [chain_mul t c A.property B.property, AddChar.map_add_eq_mul]
private def commonChar (a : Fin ell) (c : Fin ell → F) (θ : AddChar F ℂ) : common a →* ℂ where
  toFun A := θ (chain c A.val)
  map_one' := by simp [chain_one]
  map_mul' A B := by rw [chain_mul a.val c A.property.1 B.property.1, AddChar.map_add_eq_mul]

private theorem chain_X (a : Fin ell) (c : Fin ell → F) (s : K → F) : chain c (X a s) = 0 := by
  have h (j : Fin ell) : X a s (.inl j.castSucc) (.inl j.succ) =
      (1 : GL (Index K ell) F) (.inl j.castSucc) (.inl j.succ) := by simp [X_apply, wvec]
  simpa only [chain, h] using chain_one (K := K) c
private theorem chain_Y (a : Fin ell) (c : Fin ell → F) (t : K → F) : chain c (Y a t) = 0 := by
  have h (j : Fin ell) : Y a t (.inl j.castSucc) (.inl j.succ) =
      (1 : GL (Index K ell) F) (.inl j.castSucc) (.inl j.succ) := by simp [Y_apply, wvec]
  simpa only [chain, h] using chain_one (K := K) c
private theorem chain_Z (a : Fin ell) (c : Fin ell → F) (v : F) : chain c (Z a v) = c a * v := by
  unfold chain
  rw [Finset.sum_eq_single a]
  · simp [Z, sqUnit, zn, vecMulVec_apply, p, q, Matrix.one_apply]
  · intro j _ hja
    have hleft : (Sum.inl j.castSucc : Index K ell) ≠ Sum.inl a.castSucc := by
      intro h
      apply hja
      exact Fin.ext (congrArg Fin.val (Sum.inl.inj h))
    have hadj : (Sum.inl j.castSucc : Index K ell) ≠ Sum.inl j.succ := by
      intro h
      have := congrArg Fin.val (Sum.inl.inj h)
      omega
    simp [Z, sqUnit, zn, vecMulVec_apply, p, q, Pi.single_eq_of_ne hleft,
      Matrix.one_apply, hadj]
  · simp

private def conjOld (a : Fin ell) (g : U (F := F) a.val) : common a ≃* common a where
  toFun u := ⟨g.val * u.val * g.val⁻¹, old_normalizes a g.property u.property⟩
  invFun u := ⟨g.val⁻¹ * u.val * g.val, by
    simpa using old_normalizes a (inv_mem g.property) u.property⟩
  left_inv u := by apply Subtype.ext; simp [mul_assoc]
  right_inv u := by apply Subtype.ext; simp [mul_assoc]
  map_mul' u v := by apply Subtype.ext; simp [mul_assoc]
private def conjNew (a : Fin ell) (g : U (F := F) (a.val + 1)) : common a ≃* common a where
  toFun u := ⟨g.val * u.val * g.val⁻¹, new_normalizes a g.property u.property⟩
  invFun u := ⟨g.val⁻¹ * u.val * g.val, by
    simpa using new_normalizes a (inv_mem g.property) u.property⟩
  left_inv u := by apply Subtype.ext; simp [mul_assoc]
  right_inv u := by apply Subtype.ext; simp [mul_assoc]
  map_mul' u v := by apply Subtype.ext; simp [mul_assoc]

private theorem char_conj {H : Type} [Group H] (χ : H →* ℂ) (g u : H) :
    χ (g * u * g⁻¹) = χ u := by
  calc
    _ = χ u * (χ g * χ g⁻¹) := by simp only [map_mul]; ring
    _ = _ := by rw [← map_mul, mul_inv_cancel, map_one, mul_one]

private theorem cancel {G : Type} [Group G] (C : Subgroup G) [Fintype C]
    (χ : C →* ℂ) (f : G → ℂ) (hf : ∀ g z, f (g * z * g⁻¹) = f z)
    (x y : G) (e : C ≃* C) (he : ∀ u : C, (e u).val = y * u.val * y⁻¹)
    (hχ : ∀ u : C, χ (e u) = χ u)
    (d : C) (hd : d.val = y * x * y⁻¹ * x⁻¹) (hnd : χ d ≠ 1) :
    (∑ u : C, χ u * f (u.val * x)) = 0 := by
  let T : C ≃ C := e.toEquiv.trans (Equiv.mulRight d)
  have hmove (u : C) : f ((T u).val * x) = f (u.val * x) := by
    have harg : (T u).val * x = y * (u.val * x) * y⁻¹ := by simp [T, he, hd, mul_assoc]
    rw [harg, hf]
  have hweight (u : C) : χ (T u) = χ u * χ d := by simp [T, map_mul, hχ]
  have hs : (∑ u : C, χ u * f (u.val * x)) = χ d * (∑ u : C, χ u * f (u.val * x)) := by
    calc
      _ = ∑ u : C, χ (T u) * f ((T u).val * x) := (T.sum_comp _).symm
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        rw [hweight, hmove]
        ring
  have hz : (χ d - 1) * (∑ u : C, χ u * f (u.val * x)) = 0 := by
    calc
      _ = χ d * (∑ u : C, χ u * f (u.val * x)) - (∑ u : C, χ u * f (u.val * x)) := by ring
      _ = 0 := sub_eq_zero.mpr hs.symm
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hnd)

private theorem separating_dot (θ : AddChar F ℂ) (hθ : θ ≠ 1) {c : F} (hc : c ≠ 0)
    {s : K → F} (hs : s ≠ 0) : ∃ t : K → F, θ (c * ∑ w, t w * s w) ≠ 1 := by
  obtain ⟨w, hw⟩ : ∃ w, s w ≠ 0 := by
    by_contra h
    apply hs
    ext w
    simpa using not_exists.mp h w
  obtain ⟨u, hu⟩ : ∃ u, θ u ≠ 1 := by
    by_contra h
    apply hθ
    ext u
    simpa using not_exists.mp h u
  let t : K → F := Pi.single w (u / (c * s w))
  refine ⟨t, ?_⟩
  have ht : c * ∑ j, t j * s j = u := by
    have hsum : (∑ j, t j * s j) = (u / (c * s w)) * s w := by simp [t, Pi.single_apply]
    rw [hsum]
    field_simp [hc, hw] <;> ring
  simpa [ht] using hu

private theorem common_X_zero (a : Fin ell) (c : Fin ell → F) (θ : AddChar F ℂ)
    (hθ : θ ≠ 1) (hc : c a ≠ 0) (f : GL (Index K ell) F → ℂ)
    (hf : ∀ g z, f (g * z * g⁻¹) = f z) {s : K → F} (hs : s ≠ 0) :
    (∑ u : common a, commonChar a c θ u * f (u.val * X a s)) = 0 := by
  obtain ⟨t, ht⟩ := separating_dot θ hθ hc hs
  refine cancel (common a) (commonChar a c θ) f hf (X a s) (Y a t)
    (conjNew a ⟨Y a t, Y_mem a t⟩) (fun _ ↦ rfl) ?_
    ⟨Z a (∑ w, t w * s w), Z_mem a _⟩ (commutator a s t).symm ?_
  · intro u
    exact char_conj (chainChar (a.val + 1) c θ) ⟨Y a t, Y_mem a t⟩ ⟨u.val, u.property.2⟩
  · simpa [commonChar, chain_Z] using ht
private theorem common_Y_zero (a : Fin ell) (c : Fin ell → F) (θ : AddChar F ℂ)
    (hθ : θ ≠ 1) (hc : c a ≠ 0) (f : GL (Index K ell) F → ℂ)
    (hf : ∀ g z, f (g * z * g⁻¹) = f z) {t : K → F} (ht : t ≠ 0) :
    (∑ u : common a, commonChar a c θ u * f (u.val * Y a t)) = 0 := by
  obtain ⟨s, hs⟩ := separating_dot θ hθ (neg_ne_zero.mpr hc) ht
  refine cancel (common a) (commonChar a c θ) f hf (Y a t) (X a s)
    (conjOld a ⟨X a s, X_mem a s⟩) (fun _ ↦ rfl) ?_
    ⟨Z a (-(∑ w, t w * s w)), Z_mem a _⟩ (commutator_reverse a s t).symm ?_
  · intro u
    exact char_conj (chainChar a.val c θ) ⟨X a s, X_mem a s⟩ ⟨u.val, u.property.1⟩
  · have hsum : (∑ w, s w * t w) = ∑ w, t w * s w := by
      apply Finset.sum_congr rfl
      intro w _
      ring
    simpa [commonChar, chain_Z, hsum, mul_neg, neg_mul] using hs

private theorem X_zero (a : Fin ell) : X (F := F) (K := K) a 0 = 1 := by
  apply Units.ext
  ext i j
  simp [X_apply, wvec]
private theorem Y_zero (a : Fin ell) : Y (F := F) (K := K) a 0 = 1 := by
  apply Units.ext
  ext i j
  simp [Y_apply, wvec]

private theorem old_sum_common (a : Fin ell) (c : Fin ell → F) (θ : AddChar F ℂ)
    (hθ : θ ≠ 1) (hc : c a ≠ 0) (α : (K → F) → ℂ) (hα : α 0 = 1)
    (f : GL (Index K ell) F → ℂ) (hf : ∀ g z, f (g * z * g⁻¹) = f z) :
    (∑ u : U a.val, α (oldCoord a u.val) * θ (chain c u.val) * f u.val) =
      ∑ u : common a, commonChar a c θ u * f u.val := by
  let e := Equiv.ofBijective (oldFactor (F := F) a) (oldFactor_bij a)
  calc
    _ = ∑ z : common a × (K → F),
        α z.2 * (commonChar a c θ z.1 * f (z.1.val * X a z.2)) := by
      rw [← e.sum_comp]
      apply Finset.sum_congr rfl
      rintro ⟨u, s⟩ _
      change α (oldCoord a (oldFactor a (u, s)).val) *
        θ (chain c (u.val * X a s)) * f (u.val * X a s) = _
      rw [oldFactor_coord, chain_mul a.val c u.property.1 (X_mem a s), chain_X, add_zero]
      change (α s * θ (chain c u.val)) * f (u.val * X a s) =
        α s * (θ (chain c u.val) * f (u.val * X a s))
      ring
    _ = ∑ s : K → F, α s * (∑ u : common a, commonChar a c θ u * f (u.val * X a s)) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_eq_single 0]
      · simp [hα, X_zero]
      · intro s _ hs
        rw [common_X_zero a c θ hθ hc f hf hs, mul_zero]
      · simp
private theorem new_sum_common (a : Fin ell) (c : Fin ell → F) (θ : AddChar F ℂ)
    (hθ : θ ≠ 1) (hc : c a ≠ 0) (β : (K → F) → ℂ) (hβ : β 0 = 1)
    (f : GL (Index K ell) F → ℂ) (hf : ∀ g z, f (g * z * g⁻¹) = f z) :
    (∑ u : U (a.val + 1), β (newCoord a u.val) * θ (chain c u.val) * f u.val) =
      ∑ u : common a, commonChar a c θ u * f u.val := by
  let e := Equiv.ofBijective (newFactor (F := F) a) (newFactor_bij a)
  calc
    _ = ∑ z : common a × (K → F),
        β z.2 * (commonChar a c θ z.1 * f (z.1.val * Y a z.2)) := by
      rw [← e.sum_comp]
      apply Finset.sum_congr rfl
      rintro ⟨u, t⟩ _
      change β (newCoord a (newFactor a (u, t)).val) *
        θ (chain c (u.val * Y a t)) * f (u.val * Y a t) = _
      rw [newFactor_coord, chain_mul (a.val + 1) c u.property.2 (Y_mem a t), chain_Y, add_zero]
      change (β t * θ (chain c u.val)) * f (u.val * Y a t) =
        β t * (θ (chain c u.val) * f (u.val * Y a t))
      ring
    _ = ∑ t : K → F, β t * (∑ u : common a, commonChar a c θ u * f (u.val * Y a t)) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_eq_single 0]
      · simp [hβ, Y_zero]
      · intro t _ ht
        rw [common_Y_zero a c θ hθ hc f hf ht, mul_zero]
      · simp

/-- Adjacent block polarization preserves weighted class sums. The complement weights
may be arbitrary away from zero and both take value one at zero. -/
theorem slide_sum (a : Fin ell) (c : Fin ell → F) (θ : AddChar F ℂ)
    (hθ : θ ≠ 1) (hc : c a ≠ 0)
    (α β : (K → F) → ℂ) (hα : α 0 = 1) (hβ : β 0 = 1)
    (f : GL (Index K ell) F → ℂ) (hf : ∀ g z, f (g * z * g⁻¹) = f z) :
    (∑ u : U a.val, α (oldCoord a u.val) * θ (chain c u.val) * f u.val) =
      ∑ u : U (a.val + 1), β (newCoord a u.val) * θ (chain c u.val) * f u.val :=
  (old_sum_common a c θ hθ hc α hα f hf).trans
    (new_sum_common a c θ hθ hc β hβ f hf).symm

/-- The chain character and additive character are unchanged throughout the iteration. -/
theorem iterate_sum (c : Fin ell → F) (θ : AddChar F ℂ) (hθ : θ ≠ 1)
    (hc : ∀ j, c j ≠ 0) (f : GL (Index K ell) F → ℂ)
    (hf : ∀ g z, f (g * z * g⁻¹) = f z) (start steps : ℕ)
    (hbound : start + steps ≤ ell) :
    (∑ u : U start, θ (chain c u.val) * f u.val) =
      ∑ u : U (start + steps), θ (chain c u.val) * f u.val := by
  revert hbound
  induction steps with
  | zero => intro _; simp
  | succ steps ih =>
    intro hbound
    have hstep : start + steps < ell := by omega
    have hprev : start + steps ≤ ell := by omega
    have hh := slide_sum (K := K) ⟨start + steps, hstep⟩ c θ hθ
      (hc ⟨start + steps, hstep⟩) (fun _ ↦ 1) (fun _ ↦ 1) rfl rfl f hf
    simpa only [one_mul, Nat.add_succ] using (ih hprev).trans hh

end FiniteBesselSlide
