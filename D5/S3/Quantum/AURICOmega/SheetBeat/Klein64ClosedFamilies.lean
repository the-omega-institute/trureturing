/- GID: D5/S3/Quantum/AURICOmega/SheetBeat/Klein64ClosedFamilies
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/SheetBeat/Klein64ClosedFamilies
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every family cut out by relations in the three vertex frames is a symmetric space containing the identity and stable under dephasing in each frame for every retention, and a nonzero symmetric squaring-closed space stable under dephasing in two distinct frames with retentions other than one is the family of unique equivalence relations. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-! A linear family of single-sheet matrices is described by the values of the diagonal in
each of the three vertex frames. Stability under dephasing with a retention `c ≠ 1` in one frame
keeps the projection onto that frame; projections onto two distinct frames bring in the
identity, and with it the projection onto the third frame. Closure under squaring makes the
diagonal part in each frame a unital algebra of functions on four points, which is the algebra
of functions constant on the blocks of a partition. -/

namespace D5.S3.Quantum.AURICOmega.SheetBeat.Klein64ClosedFamilies

open Klein64TwoSheetPurity (Axis Mat)
open Klein64NineMatrixSquare
open scoped Matrix
open private frame_orthogonal from D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare

/-- The diagonal of `Y` in vertex frame `a`, as a function on the four frame vectors. -/
def frameDiagonal (a : Fin 3) (Y : Mat) : Axis → ℚ := fun t => ((frame a)ᵀ * Y * frame a) t t

/-- The family cut out by one relation on the vectors of each vertex frame: symmetric
matrices whose diagonal in frame `a` agrees on related vectors. -/
def family (r : Fin 3 → Axis → Axis → Prop) : Submodule ℚ Mat where
  carrier := {Y | Yᵀ = Y ∧ ∀ a t t', r a t t' → frameDiagonal a Y t = frameDiagonal a Y t'}
  add_mem' := by
    rintro X Y ⟨hX, hX'⟩ ⟨hY, hY'⟩
    refine ⟨by rw [Matrix.transpose_add, hX, hY], fun a t t' h => ?_⟩
    have e1 := hX' a t t' h
    have e2 := hY' a t t' h
    simp only [frameDiagonal, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply] at e1 e2 ⊢
    rw [e1, e2]
  zero_mem' := ⟨by simp, fun a t t' _ => by simp [frameDiagonal]⟩
  smul_mem' := by
    rintro s Y ⟨hY, hY'⟩
    refine ⟨by rw [Matrix.transpose_smul, hY], fun a t t' h => ?_⟩
    have e := hY' a t t' h
    simp only [frameDiagonal, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      smul_eq_mul] at e ⊢
    rw [e]

private theorem mem_family (r : Fin 3 → Axis → Axis → Prop) (Y : Mat) :
    Y ∈ family r ↔ Yᵀ = Y ∧ ∀ a t t', r a t t' → frameDiagonal a Y t = frameDiagonal a Y t' :=
  Iff.rfl

/-! ### Unital subalgebras of functions on four points -/

/-- A unital subalgebra of the rational functions on the four frame vectors is the algebra of
functions that agree on related points, for an equivalence relation. -/
private theorem subalgebra_eq_blocks (A : Subalgebra ℚ (Axis → ℚ)) :
    ∃ r : Axis → Axis → Prop, Equivalence r ∧ ∀ f : Axis → ℚ, f ∈ A ↔ ∀ t u, r t u → f t = f u := by
  classical
  let rel : Axis → Axis → Prop := fun t u => ∀ f ∈ A, f t = f u
  have hrefl : ∀ t, rel t t := fun t f _ => rfl
  have hsymm : ∀ {t u}, rel t u → rel u t := fun h f hf => (h f hf).symm
  have htrans : ∀ {t u v}, rel t u → rel u v → rel t v := fun h h' f hf => (h f hf).trans (h' f hf)
  have sep : ∀ t u, ¬ rel t u → ∃ e ∈ A, e t = 1 ∧ e u = 0 := by
    intro t u h
    simp only [rel, not_forall] at h
    obtain ⟨f, hf, hne⟩ := h
    have hd : f t - f u ≠ 0 := sub_ne_zero.mpr hne
    refine ⟨(f t - f u)⁻¹ • (f - algebraMap ℚ (Axis → ℚ) (f u)), ?_, ?_, ?_⟩
    · exact A.smul_mem (A.sub_mem hf (A.algebraMap_mem _)) _
    · simp [hd]
    · simp
  let e : Axis → Axis → (Axis → ℚ) := fun t u =>
    if h : rel t u then 1 else (sep t u h).choose
  have e_mem : ∀ t u, e t u ∈ A := by
    intro t u
    by_cases h : rel t u
    · simp only [e, dite_eq_left h]; exact A.one_mem
    · simp only [e, dite_eq_right h]; exact (sep t u h).choose_spec.1
  have e_self : ∀ t u, e t u t = 1 := by
    intro t u
    by_cases h : rel t u
    · simp [e, dite_eq_left h]
    · simp only [e, dite_eq_right h]; exact (sep t u h).choose_spec.2.1
  have e_zero : ∀ t u, ¬ rel t u → e t u u = 0 := by
    intro t u h
    simp only [e, dite_eq_right h]; exact (sep t u h).choose_spec.2.2
  let χ : Axis → (Axis → ℚ) := fun t => ∏ u, e t u
  have χ_mem : ∀ t, χ t ∈ A := fun t => Subalgebra.prod_mem A fun u _ => e_mem t u
  have χ_val : ∀ t v, χ t v = if rel t v then 1 else 0 := by
    intro t v
    simp only [χ, Finset.prod_apply]
    by_cases h : rel t v
    · rw [ite_eq_left h]
      exact Finset.prod_eq_one fun u _ => by rw [← h (e t u) (e_mem t u), e_self]
    · rw [ite_eq_right h]
      exact Finset.prod_eq_zero (Finset.mem_univ v) (e_zero t v h)
  refine ⟨rel, ⟨hrefl, hsymm, htrans⟩, fun f => ⟨fun hf t u h => h f hf, fun hf => ?_⟩⟩
  let n : Axis → ℚ := fun t => ((Finset.univ.filter (rel t)).card : ℚ)
  have hfilter : ∀ t u, rel t u → Finset.univ.filter (rel t) = Finset.univ.filter (rel u) := by
    intro t u h
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h' => htrans (hsymm h) h', fun h' => htrans h h'⟩
  have hn : ∀ t, n t ≠ 0 := by
    intro t
    have : t ∈ Finset.univ.filter (rel t) := by simp [hrefl t]
    exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero_of_mem this)
  have key : f = ∑ t, (f t / n t) • χ t := by
    funext v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, χ_val, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    have hc : ∀ t ∈ Finset.univ.filter (fun t => rel t v), f t / n t = f v / n v := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp only [n, hfilter t v ht, hf t v ht]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    have hcard : Finset.univ.filter (fun t => rel t v) = Finset.univ.filter (rel v) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hsymm, hsymm⟩
    rw [hcard]
    change f v = n v * (f v / n v)
    field_simp [hn v]
  rw [key]
  exact Subalgebra.sum_mem A fun t _ => A.smul_mem (χ_mem t) _

/-! ### Frame data of the nine-matrix square -/

private theorem square_transpose (b k : Fin 3) : (square b k)ᵀ = square b k := by
  fin_cases b <;> fin_cases k <;> decide +kernel

/-- Distinct vertex frames are unbiased: the matrices of row `a` have zero diagonal in every
other vertex frame. -/
private theorem frameDiagonal_square : ∀ (a b k : Fin 3) (t : Axis), b ≠ a →
    frameDiagonal b (square a k) t = 0 := by
  unfold frameDiagonal
  decide +kernel

private theorem frameDiagonal_add (a : Fin 3) (X Y : Mat) :
    frameDiagonal a (X + Y) = frameDiagonal a X + frameDiagonal a Y := by
  funext t
  simp [frameDiagonal, Matrix.mul_add, Matrix.add_mul]

private theorem frameDiagonal_smul (a : Fin 3) (s : ℚ) (X : Mat) :
    frameDiagonal a (s • X) = s • frameDiagonal a X := by
  funext t
  simp [frameDiagonal]

private theorem frameDiagonal_one (a : Fin 3) : frameDiagonal a 1 = fun _ => 1 := by
  funext t
  simp [frameDiagonal, (frame_orthogonal a).2]

/-- In another frame the projection onto row `a` has the constant diagonal `tr Y / 4`. -/
private theorem frameDiagonal_frameProj_ne (a b : Fin 3) (h : b ≠ a) (Y : Mat) :
    frameDiagonal b (frameProj a Y) = fun _ => Y.trace / 4 := by
  funext t
  have hs : frameDiagonal b (∑ k, ((Y * square a k).trace / 4) • square a k) t = 0 := by
    rw [Fin.sum_univ_three, frameDiagonal_add, frameDiagonal_add, frameDiagonal_smul,
      frameDiagonal_smul, frameDiagonal_smul]
    simp [frameDiagonal_square a b 0 t h, frameDiagonal_square a b 1 t h,
      frameDiagonal_square a b 2 t h]
  rw [frameProj, frameDiagonal_add, frameDiagonal_smul, frameDiagonal_one, Pi.add_apply, hs]
  simp

private theorem frameProj_transpose (a : Fin 3) (Y : Mat) : (frameProj a Y)ᵀ = frameProj a Y := by
  simp [frameProj, Matrix.transpose_sum, Matrix.transpose_smul, square_transpose]

/-- A symmetric matrix is the sum of its three frame projections minus twice its trace part. -/
private theorem sum_frameProj (Y : Mat) (hY : Yᵀ = Y) :
    Y = frameProj 0 Y + frameProj 1 Y + frameProj 2 Y - (2 * (Y.trace / 4)) • (1 : Mat) := by
  have h : (Y.trace / 4) • (1 : Mat) + comb (fun b k => (Y * square b k).trace / 4) = Y := by
    rw [expansion_eq_symm_part, hY, ← two_smul ℚ Y, smul_smul]
    norm_num
  conv_lhs => rw [← h]
  simp only [frameProj, comb, Fin.sum_univ_three]
  module

/-- The symmetric matrix with diagonal `f` in vertex frame `a`. -/
private def lift (a : Fin 3) (f : Axis → ℚ) : Mat := frame a * Matrix.diagonal f * (frame a)ᵀ

private theorem lift_mul (a : Fin 3) (f g : Axis → ℚ) : lift a f * lift a g = lift a (f * g) := by
  have hF := frame_orthogonal a
  calc frame a * Matrix.diagonal f * (frame a)ᵀ * (frame a * Matrix.diagonal g * (frame a)ᵀ)
      = frame a * Matrix.diagonal f * ((frame a)ᵀ * frame a) * Matrix.diagonal g *
          (frame a)ᵀ := by simp only [Matrix.mul_assoc]
    _ = frame a * Matrix.diagonal (f * g) * (frame a)ᵀ := by
        rw [hF.2, Matrix.mul_one, Matrix.mul_assoc (frame a), Matrix.diagonal_mul_diagonal']
        rfl

private theorem lift_transpose (a : Fin 3) (f : Axis → ℚ) : (lift a f)ᵀ = lift a f := by
  simp [lift, Matrix.transpose_mul, Matrix.mul_assoc]

private theorem frameDiagonal_lift (a : Fin 3) (f : Axis → ℚ) : frameDiagonal a (lift a f) = f := by
  funext t
  have hF := frame_orthogonal a
  simp only [frameDiagonal, lift]
  rw [show (frame a)ᵀ * (frame a * Matrix.diagonal f * (frame a)ᵀ) * frame a =
      ((frame a)ᵀ * frame a) * Matrix.diagonal f * ((frame a)ᵀ * frame a) by
    simp only [Matrix.mul_assoc], hF.2, Matrix.one_mul, Matrix.mul_one]
  simp

/-- Each frame projection is the lift of the frame diagonal. -/
private theorem proj_lift (a : Fin 3) (Y : Mat) : frameProj a Y = lift a (frameDiagonal a Y) := by
  have h0 := frameDephase_eq 0 a Y
  simp only [zero_smul, zero_add, sub_zero, one_smul] at h0
  rw [← h0]
  simp only [frameDephase, lift, frameDiagonal]
  congr 2
  ext i j
  by_cases h : i = j
  · subst h; simp [dephase, Matrix.diagonal_apply]; rfl
  · simp [dephase, Matrix.diagonal_apply, h]

/-- The diagonal in frame `a` of the projection onto row `a` is the diagonal of the matrix in
frame `a`. -/
private theorem frameDiagonal_frameProj_self (a : Fin 3) (Y : Mat) :
    frameDiagonal a (frameProj a Y) = frameDiagonal a Y := by
  rw [proj_lift, frameDiagonal_lift]

/-- A constant diagonal lifts to a multiple of the identity in every frame. -/
private theorem lift_const (a : Fin 3) (s : ℚ) : lift a (fun _ => s) = s • (1 : Mat) := by
  have hd : Matrix.diagonal (fun _ : Axis => s) = s • (1 : Mat) :=
    (Matrix.smul_one_eq_diagonal s).symm
  simp only [lift]
  rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, (frame_orthogonal a).1]

/-- Projecting onto row `a` and then onto another row `b` leaves the trace part. -/
private theorem frameProj_frameProj_ne (a b : Fin 3) (h : b ≠ a) (Y : Mat) :
    frameProj b (frameProj a Y) = (Y.trace / 4) • (1 : Mat) := by
  rw [proj_lift b, frameDiagonal_frameProj_ne a b h, lift_const]

/-- A family of equivalence relations is recovered from its family: two vectors of frame `a`
are related exactly when every matrix of the family has equal frame diagonal on them. -/
private theorem rel_iff (r : Fin 3 → Axis → Axis → Prop) (hr : ∀ a, Equivalence (r a))
    (a : Fin 3) (t u : Axis) :
    r a t u ↔ ∀ Y ∈ family r, frameDiagonal a Y t = frameDiagonal a Y u := by
  classical
  refine ⟨fun h Y hY => ((mem_family r Y).mp hY).2 a t u h, fun h => ?_⟩
  by_contra hn
  let f : Axis → ℚ := fun v => if r a t v then 1 else 0
  have hmem : lift a f ∈ family r := by
    refine (mem_family r _).mpr ⟨lift_transpose a f, fun b v w hvw => ?_⟩
    by_cases hb : b = a
    · rw [hb] at hvw ⊢
      rw [frameDiagonal_lift]
      have e : r a t v ↔ r a t w :=
        ⟨fun h1 => (hr a).trans h1 hvw, fun h1 => (hr a).trans h1 ((hr a).symm hvw)⟩
      by_cases hv : r a t v
      · simp only [f, ite_eq_left hv, ite_eq_left (e.mp hv)]
      · simp only [f, ite_eq_right hv, ite_eq_right (fun h' => hv (e.mpr h'))]
    · have hp : frameProj a (lift a f) = lift a f := by rw [proj_lift, frameDiagonal_lift]
      rw [← hp, frameDiagonal_frameProj_ne a b hb]
  have e := h _ hmem
  rw [frameDiagonal_lift] at e
  simp only [f, ite_eq_left ((hr a).refl t), ite_eq_right hn] at e
  exact one_ne_zero e

/-- Every family, for arbitrary relations, is a space of symmetric matrices that contains the
identity and is stable under dephasing in each vertex frame, for every retention. -/
private theorem family_stable (r : Fin 3 → Axis → Axis → Prop) (c : ℚ) :
    (∀ Y ∈ family r, Yᵀ = Y) ∧ (1 : Mat) ∈ family r ∧
      ∀ a, ∀ Y ∈ family r, frameDephase c a Y ∈ family r := by
  refine ⟨fun Y hY => ((mem_family r Y).mp hY).1, ?_, ?_⟩
  · exact (mem_family r 1).mpr
      ⟨Matrix.transpose_one, fun a t t' _ => by rw [frameDiagonal_one]⟩
  · intro a Y hY
    rw [frameDephase_eq]
    refine (family r).add_mem ((family r).smul_mem _ hY) ((family r).smul_mem _ ?_)
    refine (mem_family r _).mpr ⟨frameProj_transpose a Y, fun b t t' h => ?_⟩
    by_cases hb : b = a
    · subst hb
      rw [frameDiagonal_frameProj_self]
      exact ((mem_family r Y).mp hY).2 b t t' h
    · rw [frameDiagonal_frameProj_ne a b hb]

/-- The value at the third of three distinct indices. -/
private theorem third_frame (f : Fin 3 → Mat) (a b d : Fin 3) (hab : a ≠ b) (hda : ¬d = a)
    (hdb : ¬d = b) : f d = f 0 + f 1 + f 2 - f a - f b := by
  have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases h3 a with rfl | rfl | rfl <;> rcases h3 b with rfl | rfl | rfl <;>
    rcases h3 d with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab
    | exact absurd rfl hda
    | exact absurd rfl hdb
    | abel1

/-- Stability under dephasing in frame `a` with a retention `c ≠ 1` keeps the projection onto
row `a`. -/
private theorem frameProj_mem (U : Submodule ℚ Mat) (a : Fin 3) (c : ℚ) (hc : c ≠ 1)
    (h : ∀ Y ∈ U, frameDephase c a Y ∈ U) : ∀ Y ∈ U, frameProj a Y ∈ U := by
  intro Y hY
  have hc' : (1 - c) ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
  have hE := h Y hY
  rw [frameDephase_eq] at hE
  have : frameProj a Y = (1 - c)⁻¹ • ((c • Y + (1 - c) • frameProj a Y) - c • Y) := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc', one_smul]
  rw [this]
  exact U.smul_mem _ (U.sub_mem hE (U.smul_mem _ hY))

/-! ### The classification -/

/-- Closed linear families. Every family, for arbitrary relations on the vertex frames and every
rational retention, is a space of symmetric matrices that contains the identity and is stable
under the dephasing in each vertex frame. For two distinct vertex frames `a` and `b` with
retentions `ca ≠ 1` and `cb ≠ 1`, a space of rational matrices consists of symmetric matrices,
is nonzero, is closed under squaring and is stable under dephasing in frame `a` with retention
`ca` and in frame `b` with retention `cb` exactly when it is the squaring-closed family of unique
frame-wise equivalence relations on the vertex frames. -/
theorem closed_family_iff :
    (∀ (r : Fin 3 → Axis → Axis → Prop) (c : ℚ),
      (∀ Y ∈ family r, Yᵀ = Y) ∧ (1 : Mat) ∈ family r ∧
        ∀ a, ∀ Y ∈ family r, frameDephase c a Y ∈ family r) ∧
    ∀ (U : Submodule ℚ Mat) (a b : Fin 3) (ca cb : ℚ), a ≠ b → ca ≠ 1 → cb ≠ 1 →
      (((∀ Y ∈ U, Yᵀ = Y) ∧ U ≠ ⊥ ∧ (∀ Y ∈ U, Y * Y ∈ U) ∧
          (∀ Y ∈ U, frameDephase ca a Y ∈ U) ∧ ∀ Y ∈ U, frameDephase cb b Y ∈ U) ↔
        ∃! r : Fin 3 → Axis → Axis → Prop, (∀ a, Equivalence (r a)) ∧ U = family r ∧
          ∀ Y ∈ family r, Y * Y ∈ family r) := by
  refine ⟨family_stable, fun U a b ca cb hab hca hcb => ⟨?_, ?_⟩⟩
  swap
  · rintro ⟨r, ⟨_, rfl, hsq⟩, _⟩
    obtain ⟨hsym, h1, ha⟩ := family_stable r ca
    have hne : family r ≠ ⊥ := fun h => one_ne_zero ((Submodule.mem_bot ℚ).mp (h ▸ h1))
    exact ⟨hsym, hne, hsq, ha a, (family_stable r cb).2.2 b⟩
  rintro ⟨hsym, hne, hsq, hda, hdb⟩
  have pa := frameProj_mem U a ca hca hda
  have pb := frameProj_mem U b cb hcb hdb
  -- the identity lies in `U`
  have hone : (1 : Mat) ∈ U := by
    obtain ⟨Y, hY, hY0⟩ := (Submodule.ne_bot_iff U).mp hne
    have hs := hsym Y hY
    have hpos : (Y * Y).trace ≠ 0 := by
      have e : (Y * Y).trace = ∑ i, ∑ j, Y i j ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have : Y j i = Y i j := by simpa using congrFun (congrFun hs i) j
        rw [this, sq]
      rw [e]
      intro h0
      apply hY0
      ext i j
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        Finset.sum_nonneg fun j _ => sq_nonneg (Y i j))).mp h0 i (Finset.mem_univ i)
      have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (Y i j))).mp hi j
        (Finset.mem_univ j)
      simpa using hij
    have hW := pb _ (pa _ (hsq Y hY))
    rw [frameProj_frameProj_ne a b (Ne.symm hab)] at hW
    have : (1 : Mat) = ((Y * Y).trace / 4)⁻¹ • (((Y * Y).trace / 4) • (1 : Mat)) := by
      rw [smul_smul, inv_mul_cancel₀ (div_ne_zero hpos (by norm_num)), one_smul]
    rw [this]
    exact U.smul_mem _ hW
  -- the projections onto all three rows stay in `U`
  have hproj : ∀ d, ∀ Y ∈ U, frameProj d Y ∈ U := by
    intro d Y hY
    by_cases hda : d = a
    · rw [hda]; exact pa Y hY
    by_cases hdb : d = b
    · rw [hdb]; exact pb Y hY
    have hsum : frameProj 0 Y + frameProj 1 Y + frameProj 2 Y =
        Y + (2 * (Y.trace / 4)) • (1 : Mat) :=
      sub_eq_iff_eq_add.mp (sum_frameProj Y (hsym Y hY)).symm
    rw [third_frame (fun x => frameProj x Y) a b d hab hda hdb, hsum]
    exact U.sub_mem (U.sub_mem (U.add_mem hY (U.smul_mem _ hone)) (pa Y hY)) (pb Y hY)
  -- the diagonal part in each frame is a unital subalgebra of functions
  let A : Fin 3 → Subalgebra ℚ (Axis → ℚ) := fun a =>
    { carrier := {f | lift a f ∈ U}
      mul_mem' := by
        intro f g hf hg
        change lift a (f * g) ∈ U
        have h2 : lift a f * lift a g + lift a g * lift a f =
            (lift a f + lift a g) * (lift a f + lift a g) - lift a f * lift a f -
              lift a g * lift a g := by noncomm_ring
        have hm : lift a f * lift a g + lift a g * lift a f ∈ U := by
          rw [h2]
          exact U.sub_mem (U.sub_mem (hsq _ (U.add_mem hf hg)) (hsq _ hf)) (hsq _ hg)
        rw [lift_mul, lift_mul, mul_comm g f, ← two_smul ℚ] at hm
        have := U.smul_mem (1/2 : ℚ) hm
        rwa [smul_smul, show (1/2 : ℚ) * 2 = 1 by norm_num, one_smul] at this
      add_mem' := by
        intro f g hf hg
        change lift a (f + g) ∈ U
        have : lift a (f + g) = lift a f + lift a g := by
          have hd : Matrix.diagonal (f + g) = Matrix.diagonal f + Matrix.diagonal g :=
            (Matrix.diagonal_add f g).symm
          simp only [lift]
          rw [hd, Matrix.mul_add, Matrix.add_mul]
        rw [this]; exact U.add_mem hf hg
      algebraMap_mem' := by
        intro s
        change lift a (fun _ => s) ∈ U
        rw [lift_const]
        exact U.smul_mem _ hone }
  choose r hr hrA using fun a => subalgebra_eq_blocks (A a)
  have memU : ∀ Y, Y ∈ U ↔ Yᵀ = Y ∧ ∀ a, frameDiagonal a Y ∈ A a := by
    intro Y
    constructor
    · intro hY
      refine ⟨hsym Y hY, fun a => ?_⟩
      change lift a (frameDiagonal a Y) ∈ U
      rw [← proj_lift]; exact hproj a Y hY
    · rintro ⟨hY, hA⟩
      have hp : ∀ a, frameProj a Y ∈ U := fun a => by rw [proj_lift]; exact hA a
      rw [sum_frameProj Y hY]
      exact U.sub_mem (U.add_mem (U.add_mem (hp 0) (hp 1)) (hp 2)) (U.smul_mem _ hone)
  have hUfam : U = family r := by
    ext Y
    rw [memU, mem_family]
    exact and_congr_right fun _ => forall_congr' fun a => (hrA a _)
  refine ⟨r, ⟨hr, hUfam, ?_⟩, ?_⟩
  · rw [← hUfam]
    exact hsq
  · rintro r' ⟨hr', hU', _⟩
    funext a t u
    refine propext ((rel_iff r' hr' a t u).trans ?_)
    rw [← hU', hUfam]
    exact (rel_iff r hr a t u).symm

end D5.S3.Quantum.AURICOmega.SheetBeat.Klein64ClosedFamilies
