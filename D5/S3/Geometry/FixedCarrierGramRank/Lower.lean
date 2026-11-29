/- GID: D5/S3/Geometry/FixedCarrierGramRank/Lower
   generality: G
   mirror-B: D5/B/S3/Geometry/FixedCarrierGramRank/Lower
   mirror-E: none(waiver:exact-symbolic-construction)
   anchors: []
   utility: none
   digest: Exclude Gram rank four at overlap eight ninths and contrast one third. -/

module

public import D5.S3.Geometry.FixedCarrierGramRank.Upper
import D5.S3.Geometry.PositiveKernels.KernelRowRank
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
meta import Mathlib.Tactic.Abel
meta import Mathlib.Tactic.FieldSimp
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.LinearCombination
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.NormNum.IsSquare
meta import Mathlib.Tactic.Positivity
meta import Mathlib.Tactic.Push
meta import Mathlib.Tactic.Ring

/-!
Omega original.

The reflected four-point Gram identity bounds the signed contrast at arbitrary
diagonal value. At unit-diagonal saturation it yields an identity of full kernel
rows. The readings `(t, d) = (8/9, 1/3)` force rank at least five on the fixed carrier.
-/

set_option autoImplicit false

public section

namespace Omega.Geometry.FixedCarrierGramRank

open scoped Matrix BigOperators

/-- The Gram quadratic form on a finite sample. -/
@[expose] def gramQuadratic {G R : Type*} [AddCommMonoid R] [Mul R] {n : ℕ}
    (K : G → G → R) (p : Fin n → G) (a : Fin n → R) : R :=
  ∑ i, a i * ∑ j, K (p i) (p j) * a j

/-- On `0, g, h, g - h` with coefficients `1, -1, -c, c`, simultaneous translation
fixes the diagonal at `K 0 0`, and the off-diagonal contributions use both orientations. -/
theorem reflected_gram_quadratic {G : Type*} [AddCommGroup G] {R : Type*} [CommRing R]
    {K : G → G → R} (htrans : ∀ x y z, K (x + z) (y + z) = K x y)
    (g h : G) (c : R) :
    gramQuadratic K ![0, g, h, g - h] ![1, -1, -c, c] =
      2 * K 0 0 - (K 0 g + K g 0) - 2 * c * ((K 0 h - K g h) + (K h 0 - K h g)) +
        c ^ 2 * (2 * K 0 0 - (K 0 (g - h - h) + K (g - h - h) 0)) := by
  have diag (x : G) : K x x = K 0 0 := by simpa using htrans 0 0 x
  have shift (x : G) : h + (x - h) = x := by rw [add_comm, sub_add_cancel]
  have h₁ : K 0 (g - h) = K h g := by
    simpa [sub_eq_add_neg] using htrans h g (-h)
  have h₂ : K (g - h) 0 = K g h := by
    simpa [sub_eq_add_neg] using htrans g h (-h)
  have h₃ : K g (g - h) = K h 0 := by simpa [shift] using htrans h 0 (g - h)
  have h₄ : K (g - h) g = K 0 h := by simpa [shift] using htrans 0 h (g - h)
  have h₅ : K h (g - h) = K 0 (g - h - h) := by
    simpa [sub_eq_add_neg] using (htrans h (g - h) (-h)).symm
  have h₆ : K (g - h) h = K (g - h - h) 0 := by
    simpa [sub_eq_add_neg] using (htrans (g - h) h (-h)).symm
  simp only [gramQuadratic, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero, diag, h₁, h₂, h₃, h₄, h₅, h₆]
  ring

/-- A symmetric, translation-invariant kernel satisfies the reflected contrast bound with
diagonal `K 0 0` if the reflected Gram form is nonnegative for every scalar coefficient. -/
theorem reflected_contrast_bound {G : Type*} [AddCommGroup G]
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {K : G → G → R}
    (g h : G) (hsymm : ∀ x y, K x y = K y x)
    (htrans : ∀ x y z, K (x + z) (y + z) = K x y)
    (hpos : ∀ c : R, 0 ≤ gramQuadratic K ![0, g, h, g - h] ![1, -1, -c, c]) :
    (K 0 h - K g h) ^ 2 ≤ (K 0 0 - K 0 g) * (K 0 0 - K 0 (g - h - h)) := by
  let e := K 0 0
  let t := K 0 g
  let d := K 0 h - K g h
  let s := K 0 (g - h - h)
  have hpoly (c : R) : 0 ≤ (e - s) * (c * c) + (-2 * d) * c + (e - t) := by
    have hc := hpos c
    rw [reflected_gram_quadratic htrans, hsymm g 0, hsymm h 0, hsymm h g,
      hsymm (g - h - h) 0] at hc
    change 0 ≤ 2 * e - (t + t) - 2 * c * (d + d) + c ^ 2 * (2 * e - (s + s)) at hc
    linarith only [hc]
  have hdisc := discrim_le_zero hpoly
  change d ^ 2 ≤ (e - t) * (e - s)
  unfold discrim at hdisc
  linarith only [hdisc]

private abbrev Eisenstein := QuadraticAlgebra ℚ (-3) 0

private abbrev Row := Carrier → ℚ

private def gramReal {n : ℕ} (K : Carrier → Carrier → ℚ) (p : Fin n → Carrier) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => K (p i) (p j)

private theorem quadratic_nonneg {n : ℕ} {K : Carrier → Carrier → ℚ} {p : Fin n → Carrier}
    (hpsd : (gramReal K p).PosSemidef) (a : Fin n → ℚ) :
    0 ≤ gramQuadratic K p a := by
  have h := hpsd.dotProduct_mulVec_nonneg (fun i => (a i : ℝ))
  have hcast : (gramQuadratic (R := ℚ) K p a : ℝ) =
      star (fun i => (a i : ℝ)) ⬝ᵥ (gramReal K p *ᵥ fun i => (a i : ℝ)) := by
    simp [gramQuadratic, gramReal, Matrix.mulVec, dotProduct, star_trivial]
  exact_mod_cast (show (0 : ℝ) ≤ (gramQuadratic (R := ℚ) K p a : ℝ) from hcast.symm ▸ h)

private theorem quadratic_zero_rows {n : ℕ} {K : Carrier → Carrier → ℚ}
    {p : Fin n → Carrier} {a : Fin n → ℚ} (ha : gramQuadratic K p a = 0) (x : Carrier)
    (hpsd : (gramReal K (Fin.cons x p)).PosSemidef) :
    (∑ j, K x (p j) * a j) = 0 := by
  let p' : Fin (n + 1) → Carrier := Fin.cons x p
  let a' : Fin (n + 1) → ℚ := Fin.cons 0 a
  have hq : gramQuadratic K p' a' = 0 := by
    simpa [gramQuadratic, p', a', Fin.sum_univ_succ] using ha
  let b : Fin (n + 1) → ℝ := fun i => a' i
  have hzero : star b ⬝ᵥ (gramReal K p' *ᵥ b) = 0 := by
    have hc : (gramQuadratic (R := ℚ) K p' a' : ℝ) = 0 := by exact_mod_cast hq
    simpa [gramQuadratic, b, gramReal, Matrix.mulVec, dotProduct, star_trivial] using hc
  have hv := (hpsd.dotProduct_mulVec_zero_iff (x := b)).mp hzero
  have h := congrFun hv 0
  have h' : (∑ j, (K x (p j) : ℝ) * (a j : ℝ)) = 0 := by
    simpa [gramReal, b, p', a', Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using h
  exact_mod_cast h'

/-- Every independent finite family of rational kernel rows has size at most the real Gram bound. -/
private theorem independent_rows_card {n bound : ℕ} {K : Carrier → Carrier → ℚ}
    (hk : IsGramKernel bound K) (p : Fin n → Carrier)
    (hi : LinearIndependent ℚ (fun i => K (p i))) : n ≤ bound := by
  have full :=
    (OmegaMath.KernelRowRank.linearIndependent_iff_rank_map_eq (Rat.castHom ℝ) p
      (fun x _ _ => ⟨_, hk.psd _ (Fin.cons x p), fun _ _ => rfl⟩)).mp hi
  rw [← full]
  exact hk.rank n p

/-- At a nontrivial saturated contrast the reflected overlap vanishes and the full rows agree. -/
private theorem saturation_rows {bound : ℕ} {K : Carrier → Carrier → ℚ}
    (hk : IsGramKernel bound K) {g h : Carrier} {d : ℚ} (hd : d ≠ 0)
    (ht : K 0 g = 1 - d ^ 2) (hc : K 0 h - K g h = d) :
    K 0 (g - h - h) = 0 ∧ ∀ x, K 0 x - K g x = d * (K h x - K (g - h) x) := by
  let p : Fin 4 → Carrier := ![0, g, h, g - h]
  let a : Fin 4 → ℚ := ![1, -1, -d, d]
  have hb := reflected_contrast_bound g h hk.symmetric hk.translate
    (fun c => quadratic_nonneg (hk.psd 4 p) ![1, -1, -c, c])
  rw [hk.normalized 0, ht, hc, sub_sub_cancel] at hb
  have hz : K 0 (g - h - h) = 0 := by
    have hmul : d ^ 2 * 1 ≤ d ^ 2 * (1 - K 0 (g - h - h)) := by simpa only [mul_one] using hb
    have hs := (mul_le_mul_iff_right₀ (sq_pos_of_ne_zero hd)).mp hmul
    exact le_antisymm (by linarith only [hs]) (hk.bounds 0 (g - h - h)).1
  have hqz : gramQuadratic K p a = 0 := by
    change gramQuadratic K ![0, g, h, g - h] ![1, -1, -d, d] = 0
    rw [reflected_gram_quadratic hk.translate, hk.normalized 0, hk.symmetric g 0,
      hk.symmetric h 0, hk.symmetric h g, hk.symmetric (g - h - h) 0, ht, hc, hz]
    ring
  refine ⟨hz, fun x => ?_⟩
  have hrow := quadratic_zero_rows hqz x (hk.psd 5 (Fin.cons x p))
  simp only [p, a, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero, hk.symmetric x] at hrow
  linear_combination hrow

/-- The rational vector space generated by the rows. -/
private def Rows (K : Carrier → Carrier → ℚ) : Submodule ℚ Row :=
  Submodule.span ℚ (Set.range K)

private theorem rows_finite_rank {bound : ℕ} {K : Carrier → Carrier → ℚ}
    (hk : IsGramKernel bound K) :
    Module.Finite ℚ (Rows K) ∧ Module.finrank ℚ (Rows K) ≤ bound := by
  classical
  obtain ⟨b, hb, hspan, hind⟩ := exists_linearIndependent ℚ (Set.range K)
  choose p hp using fun i : b => hb i.property
  have hc : Cardinal.mk b ≤ (bound : Cardinal) := by
    by_contra! hn
    have hd : Cardinal.mk (Fin (bound + 1)) ≤ Cardinal.mk b := by
      simpa only [Cardinal.mk_fin, Cardinal.succ_natCast, Nat.cast_add, Nat.cast_one] using
        (Order.succ_le_iff.mpr hn : Order.succ (bound : Cardinal) ≤ _)
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hd
    have he := hind.comp e e.injective
    have hpi : (fun i => K (p (e i))) = (fun i => (e i : Row)) :=
      funext fun i => hp (e i)
    have := independent_rows_card hk (p ∘ e) (hpi.symm ▸ he)
    omega
  have : Finite b := Cardinal.lt_aleph0_iff_finite.mp
    (hc.trans_lt (Cardinal.natCast_lt_aleph0))
  have rankeq : Module.rank ℚ (Rows K) = Cardinal.mk b := by
    rw [Rows, ← hspan, rank_span_set hind]
  have : Module.Finite ℚ (Rows K) := Module.rank_lt_aleph0_iff.mp
    (rankeq ▸ (Cardinal.lt_aleph0_of_finite b))
  exact ⟨inferInstance, by
    exact_mod_cast (show (Module.finrank ℚ (Rows K) : Cardinal) ≤ (bound : Cardinal) by
      rwa [Module.finrank_eq_rank, rankeq])⟩

private def shift (s : Carrier) : Row →ₗ[ℚ] Row where
  toFun f x := f (x + s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem shift_row {bound : ℕ} {K : Carrier → Carrier → ℚ}
    (hk : IsGramKernel bound K) (s y : Carrier) : shift s (K y) = K (y - s) := by
  ext x
  change K y (x + s) = K (y - s) x
  simpa [sub_eq_add_neg, add_assoc] using (hk.translate y (x + s) (-s)).symm

private theorem shift_mem {bound : ℕ} {K : Carrier → Carrier → ℚ}
    (hk : IsGramKernel bound K) (s : Carrier) {f : Row} (hf : f ∈ Rows K) :
    shift s f ∈ Rows K := by
  refine Submodule.span_induction (fun f ⟨x, hx⟩ => ?_) (by simp)
    (fun x y _ _ hx hy => by rw [map_add]; exact (Rows K).add_mem hx hy)
    (fun a x _ hx => by rw [map_smul]; exact (Rows K).smul_mem a hx) hf
  rw [← hx, shift_row hk]
  exact Submodule.subset_span (Set.mem_range_self _)

private def r : Carrier := (2, 0)

private theorem r_order : r + r + r = 0 := by decide +kernel
private theorem r_ne : r ≠ 0 := by decide +kernel

private def average (f : Row) : Row := (1 / 3 : ℚ) • (f + shift r f + shift (r + r) f)

private theorem average_mem {bound : ℕ} {K : Carrier → Carrier → ℚ}
    (hk : IsGramKernel bound K) {f : Row} (hf : f ∈ Rows K) : average f ∈ Rows K :=
  (Rows K).smul_mem _ ((Rows K).add_mem ((Rows K).add_mem hf (shift_mem hk _ hf))
    (shift_mem hk _ hf))

private theorem average_apply (f : Row) (x : Carrier) :
    average f x = (f x + f (x + r) + f (x + (r + r))) / 3 := by
  change (1 / 3 : ℚ) * (f x + f (x + r) + f (x + (r + r))) = _
  ring

private theorem average_fixed (f : Row) : shift r (average f) = average f := by
  ext x
  change average f (x + r) = average f x
  rw [average_apply, average_apply, show x + r + r = x + (r + r) by abel,
    show x + r + (r + r) = x by
      rw [add_assoc x, ← add_assoc r, r_order, add_zero]]
  ring

private theorem average_eq_self {f : Row} (hf : shift r f = f) : average f = f := by
  have hh (x : Carrier) : f (x + r) = f x := congrFun hf x
  ext x
  rw [average_apply, ← add_assoc, hh (x + r), hh x]
  ring

/-- The order-three average of the row at zero is positive at zero. -/
private theorem positive_order_three_average {bound : ℕ} {K : Carrier → Carrier → ℚ}
    (hk : IsGramKernel bound K) : 0 < average (K 0) 0 := by
  rw [average_apply, hk.normalized]
  have h₁ := (hk.bounds 0 (0 + r)).1
  have h₂ := (hk.bounds 0 (0 + (r + r))).1
  linarith

private theorem average_shift (s : Carrier) (f : Row) :
    average (shift s f) = shift s (average f) := by
  ext x
  change average (shift s f) x = average f (x + s)
  rw [average_apply, average_apply]
  change (f (x + s) + f ((x + r) + s) + f ((x + (r + r)) + s)) / 3 = _
  rw [add_right_comm x r s, add_right_comm x (r + r) s]

private def averaging {bound : ℕ} {K : Carrier → Carrier → ℚ}
    (hk : IsGramKernel bound K) : Rows K →ₗ[ℚ] Rows K where
  toFun f := ⟨average f.val, average_mem hk f.property⟩
  map_add' f g := by
    apply Subtype.ext
    ext x
    change average (f.val + g.val) x = average f.val x + average g.val x
    simp only [average_apply, Pi.add_apply]
    ring
  map_smul' a f := by
    apply Subtype.ext
    ext x
    change average (a • f.val) x = a * average f.val x
    simp only [average_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- The subspace on which the order-three average vanishes. -/
private abbrev Rotating {bound : ℕ} {K : Carrier → Carrier → ℚ}
    (hk : IsGramKernel bound K) :=
  LinearMap.ker (averaging hk)

private def rowVector {K : Carrier → Carrier → ℚ} (s : Carrier) : Rows K :=
  ⟨K s, Submodule.subset_span (Set.mem_range_self s)⟩

private def difference {bound : ℕ} {K : Carrier → Carrier → ℚ} (hk : IsGramKernel bound K) :
    Rotating hk :=
  ⟨rowVector 0 - averaging hk (rowVector 0), by
    change averaging hk (rowVector 0 - averaging hk (rowVector 0)) = 0
    rw [map_sub, sub_eq_zero]
    apply Subtype.ext
    exact (average_eq_self (average_fixed _)).symm⟩

private def rotatingShift {bound : ℕ} {K : Carrier → Carrier → ℚ}
    (hk : IsGramKernel bound K) (s : Carrier) : Rotating hk →ₗ[ℚ] Rotating hk where
  toFun f := ⟨⟨shift s f.val.val, shift_mem hk s f.val.property⟩, by
    apply Subtype.ext
    change average (shift s f.val.val) = 0
    rw [average_shift, show average f.val.val = 0 from congrArg Subtype.val f.property, map_zero]⟩
  map_add' _ _ := by apply Subtype.ext; apply Subtype.ext; rfl
  map_smul' _ _ := by apply Subtype.ext; apply Subtype.ext; rfl

private theorem rotating_polynomial {bound : ℕ} {K : Carrier → Carrier → ℚ}
    (hk : IsGramKernel bound K) (f : Rotating hk) (x : Carrier) :
    f.val.val x + f.val.val (x + r) + f.val.val (x + (r + r)) = 0 := by
  have he : average f.val.val x = 0 := congrFun (congrArg Subtype.val f.property) x
  rw [average_apply] at he
  linarith only [he]

private theorem rotating_det {bound : ℕ} {K : Carrier → Carrier → ℚ}
    (hk : IsGramKernel bound K) [Module.Finite ℚ (Rows K)] :
    0 ≤ (-3 : ℚ) ^ Module.finrank ℚ (Rotating hk) := by
  classical
  let : Module.Free ℚ (Rotating hk) :=
    Module.Free.of_basis (Module.Basis.ofVectorSpace ℚ (Rotating hk))
  let J := LinearMap.id + (2 : ℚ) • rotatingShift hk r
  have hj : J * J = (-3 : ℚ) • LinearMap.id := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply Subtype.ext
    ext x
    change f.val.val x + 2 * f.val.val (x + r) +
      2 * (f.val.val (x + r) + 2 * f.val.val (x + r + r)) = -3 * f.val.val x
    rw [add_assoc x r r]
    linear_combination 4 * rotating_polynomial hk f x
  have hd := congrArg
    (fun f : Rotating hk →ₗ[ℚ] Rotating hk => LinearMap.det (A := ℚ) (M := Rotating hk) f) hj
  rw [map_mul, LinearMap.det_smul, LinearMap.det_id, mul_one] at hd
  rw [← hd]
  exact mul_self_nonneg _

private theorem difference_pos {bound : ℕ} {K : Carrier → Carrier → ℚ}
    (hk : IsGramKernel bound K) : 0 < (difference hk).val.val 0 := by
  change 0 < K 0 0 - average (K 0) 0
  rw [average_apply, zero_add, zero_add, hk.normalized]
  have hr : K 0 r < 1 := lt_of_le_of_ne (hk.bounds 0 r).2
    (fun h => r_ne (hk.separates 0 r h).symm)
  linarith only [hr, (hk.bounds 0 (r + r)).2]

/-- The nontrivial order-three component has rational dimension two. -/
private theorem rotating_finrank {K : Carrier → Carrier → ℚ} (hk : IsGramKernel 4 K) :
    Module.finrank ℚ (Rotating hk) = 2 := by
  obtain ⟨hfin, hdim⟩ := rows_finite_rank hk
  have : Nontrivial (LinearMap.range (averaging hk)) :=
    nontrivial_of_ne (⟨averaging hk (rowVector 0), ⟨rowVector 0, rfl⟩⟩ :
      LinearMap.range (averaging hk)) 0 (by
        intro h
        have he : average (K 0) 0 = 0 :=
          congrArg (fun f : LinearMap.range (averaging hk) => f.val.val 0) h
        exact (positive_order_three_average hk).ne' he)
  have : Nontrivial (Rotating hk) := nontrivial_of_ne (difference hk) 0 (by
    intro h
    exact (difference_pos hk).ne' (congrArg (fun f : Rotating hk => f.val.val 0) h))
  have hrange := Module.finrank_pos (R := ℚ) (M := LinearMap.range (averaging hk))
  have hker := Module.finrank_pos (R := ℚ) (M := Rotating hk)
  have hsum : Module.finrank ℚ (LinearMap.range (averaging hk)) +
      Module.finrank ℚ (Rotating hk) = Module.finrank ℚ (Rows K) :=
    LinearMap.finrank_range_add_finrank_ker (averaging hk)
  have hcases : Module.finrank ℚ (Rotating hk) = 1 ∨
      Module.finrank ℚ (Rotating hk) = 2 ∨ Module.finrank ℚ (Rotating hk) = 3 := by omega
  have hdet := rotating_det hk
  rcases hcases with h | h | h <;> first | exact h | norm_num [h] at hdet

private abbrev mode {bound : ℕ} {K : Carrier → Carrier → ℚ}
    (hk : IsGramKernel bound K) : Row :=
  (difference hk).val.val

private theorem row_even {bound : ℕ} {K : Carrier → Carrier → ℚ}
    (hk : IsGramKernel bound K) (x : Carrier) : K 0 (-x) = K 0 x := by
  simpa [hk.symmetric x 0] using (hk.translate 0 (-x) x).symm

private theorem average_even {f : Row} (hf : ∀ x, f (-x) = f x) (x : Carrier) :
    average f (-x) = average f x := by
  have hn : -(r + r) = r := (neg_eq_iff_add_eq_zero).mpr r_order
  have hr : -r = r + r := (neg_eq_iff_add_eq_zero).mpr (by rw [← add_assoc, r_order])
  rw [average_apply, average_apply, hf,
    show -x + r = -(x + (r + r)) by rw [neg_add, hn],
    show -x + (r + r) = -(x + r) by rw [neg_add, hr], hf, hf]
  ring

private theorem mode_even {bound : ℕ} {K : Carrier → Carrier → ℚ}
    (hk : IsGramKernel bound K) (x : Carrier) : mode hk (-x) = mode hk x := by
  change K 0 (-x) - average (K 0) (-x) = K 0 x - average (K 0) x
  rw [row_even hk, average_even (row_even hk)]

private theorem mode_at_r {bound : ℕ} {K : Carrier → Carrier → ℚ}
    (hk : IsGramKernel bound K) : mode hk r = -mode hk 0 / 2 := by
  have hp := rotating_polynomial hk (difference hk) 0
  change mode hk 0 + mode hk (0 + r) + mode hk (0 + (r + r)) = 0 at hp
  rw [zero_add, zero_add, ← show -r = r + r from
    (neg_eq_iff_add_eq_zero).mpr (by rw [← add_assoc, r_order]), mode_even hk] at hp
  linarith only [hp]

private def quadrature {bound : ℕ} {K : Carrier → Carrier → ℚ}
    (hk : IsGramKernel bound K) : Rotating hk :=
  difference hk + 2 • rotatingShift hk r (difference hk)

private theorem quadrature_zero {bound : ℕ} {K : Carrier → Carrier → ℚ}
    (hk : IsGramKernel bound K) : (quadrature hk).val.val 0 = 0 := by
  change mode hk 0 + 2 * mode hk (0 + r) = 0
  rw [zero_add, mode_at_r]
  ring

private theorem quadrature_at_r {bound : ℕ} {K : Carrier → Carrier → ℚ}
    (hk : IsGramKernel bound K) : (quadrature hk).val.val r = -(3/2) * mode hk 0 := by
  change mode hk r + 2 * mode hk (r + r) = _
  rw [← show -r = r + r from (neg_eq_iff_add_eq_zero).mpr (by rw [← add_assoc, r_order]),
    mode_even hk, mode_at_r]
  ring

private def rotatingEval {K : Carrier → Carrier → ℚ} (hk : IsGramKernel 4 K) :
    Rotating hk →ₗ[ℚ] ℚ × ℚ where
  toFun f := (f.val.val 0, f.val.val r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem rotatingEval_injective {K : Carrier → Carrier → ℚ} (hk : IsGramKernel 4 K) :
    Function.Injective (rotatingEval hk) := by
  have hfin := (rows_finite_rank hk).1
  have hd : Module.finrank ℚ (Rotating hk) = Module.finrank ℚ (ℚ × ℚ) := by
    simp [rotating_finrank hk, Module.finrank_prod]
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℚ)
    (V := Rotating hk) (V₂ := ℚ × ℚ) hd (f := rotatingEval hk)).mpr ?_
  rintro ⟨a, b⟩
  let c := mode hk 0
  have hc : c ≠ 0 := (difference_pos hk).ne'
  refine ⟨(a / c) • difference hk + ((- a - 2 * b) / (3 * c)) • quadrature hk, ?_⟩
  apply Prod.ext
  · change (a / c) * c + ((-a - 2 * b) / (3 * c)) * (quadrature hk).val.val 0 = a
    rw [quadrature_zero, mul_zero, add_zero]
    field_simp
  · change (a / c) * mode hk r +
      ((-a - 2 * b) / (3 * c)) * (quadrature hk).val.val r = b
    rw [quadrature_at_r, mode_at_r]
    change (a / c) * (-c / 2) + ((-a - 2 * b) / (3 * c)) * (-(3/2) * c) = b
    field_simp
    ring

private def phase {K : Carrier → Carrier → ℚ} (hk : IsGramKernel 4 K) (s : Carrier) :
    Eisenstein := ⟨mode hk s / mode hk 0, (-mode hk s - 2 * mode hk (r + s)) / (3 * mode hk 0)⟩

private theorem mode_shift {K : Carrier → Carrier → ℚ} (hk : IsGramKernel 4 K)
    (s x : Carrier) : mode hk (x + s) = (phase hk s).re * mode hk x +
      (phase hk s).im * (quadrature hk).val.val x := by
  have hc : mode hk 0 ≠ 0 := (difference_pos hk).ne'
  have he : rotatingShift hk s (difference hk) =
      (phase hk s).re • difference hk + (phase hk s).im • quadrature hk := by
    apply rotatingEval_injective hk
    apply Prod.ext
    · change mode hk (0 + s) = (phase hk s).re * mode hk 0 +
        (phase hk s).im * (quadrature hk).val.val 0
      rw [zero_add, quadrature_zero, mul_zero, add_zero]
      simp [phase, hc]
    · change mode hk (r + s) = (phase hk s).re * mode hk r +
        (phase hk s).im * (quadrature hk).val.val r
      rw [quadrature_at_r, mode_at_r]
      simp only [phase]
      field_simp
      ring
  exact congrArg (fun f : Rotating hk => f.val.val x) he

private theorem quadrature_shift {K : Carrier → Carrier → ℚ} (hk : IsGramKernel 4 K)
    (s x : Carrier) : (quadrature hk).val.val (x + s) =
      (phase hk s).re * (quadrature hk).val.val x - 3 * (phase hk s).im * mode hk x := by
  change mode hk (x + s) + 2 * mode hk (x + s + r) =
    _ * (mode hk x + 2 * mode hk (x + r)) - _
  rw [add_right_comm x s r, mode_shift hk s x, mode_shift hk s (x + r)]
  change _ + 2 * (_ * _ + _ * (mode hk (x + r) + 2 * mode hk (x + r + r))) = _
  rw [add_assoc x r r]
  simp only [show ∀ x, (quadrature hk).val.val x = mode hk x + 2 * mode hk (x + r) from
    fun _ => rfl]
  linear_combination 4 * (phase hk s).im * rotating_polynomial hk (difference hk) x

private theorem phase_zero {K : Carrier → Carrier → ℚ} (hk : IsGramKernel 4 K) :
    phase hk 0 = 1 := by
  have hc : mode hk 0 ≠ 0 := (difference_pos hk).ne'
  apply QuadraticAlgebra.ext
  · simp [phase, hc, QuadraticAlgebra.re_one]
  · change (-mode hk 0 - 2 * mode hk (r + 0)) / (3 * mode hk 0) = 0
    rw [add_zero, mode_at_r]
    ring

private theorem phase_add {K : Carrier → Carrier → ℚ} (hk : IsGramKernel 4 K)
    (s t : Carrier) : phase hk (s + t) = phase hk s * phase hk t := by
  have hn := mode_shift hk t s
  have hq := quadrature_shift hk t s
  have hr (x : Carrier) : mode hk x = (phase hk x).re * mode hk 0 := by
    have hh := mode_shift hk x 0
    simpa [quadrature_zero] using hh
  have hi (x : Carrier) : (quadrature hk).val.val x = -3 * (phase hk x).im * mode hk 0 := by
    have hh := quadrature_shift hk x 0
    simpa [quadrature_zero] using hh
  rw [hr (s + t), hr s, hi s] at hn
  rw [hi (s + t), hi s, hr s] at hq
  have hn' : ((phase hk (s + t)).re -
      ((phase hk s).re * (phase hk t).re - 3 * (phase hk s).im * (phase hk t).im)) *
      mode hk 0 = 0 := by linear_combination hn
  have hq' : ((phase hk (s + t)).im -
      ((phase hk s).re * (phase hk t).im + (phase hk s).im * (phase hk t).re)) *
      mode hk 0 = 0 := by linear_combination (-1/3 : ℚ) * hq
  have hc : mode hk 0 ≠ 0 := (difference_pos hk).ne'
  have hnr := sub_eq_zero.mp ((mul_eq_zero.mp hn').resolve_right hc)
  have hqi := sub_eq_zero.mp ((mul_eq_zero.mp hq').resolve_right hc)
  apply QuadraticAlgebra.ext
  · simpa [sub_eq_add_neg] using hnr
  · simpa [add_comm, mul_comm, add_left_comm] using hqi

private theorem phase_neg {K : Carrier → Carrier → ℚ} (hk : IsGramKernel 4 K) (s : Carrier) :
    phase hk (-s) = star (phase hk s) := by
  have hr : -r = r + r := (neg_eq_iff_add_eq_zero).mpr (by rw [← add_assoc, r_order])
  apply QuadraticAlgebra.ext
  · simp [phase, mode_even hk]
  · simp only [phase, QuadraticAlgebra.im_star, mode_even hk]
    rw [show r + -s = -(s + (r + r)) by rw [neg_add, ← hr, neg_neg, add_comm],
      mode_even hk]
    have hp := rotating_polynomial hk (difference hk) s
    rw [add_comm r s]
    change mode hk s + mode hk (s + r) + mode hk (s + (r + r)) = 0 at hp
    change (-mode hk s - 2 * mode hk (s + (r + r))) / (3 * mode hk 0) =
      -((-mode hk s - 2 * mode hk (s + r)) / (3 * mode hk 0))
    linear_combination (-2 / (3 * mode hk 0)) * hp

private theorem phase_unit {K : Carrier → Carrier → ℚ} (hk : IsGramKernel 4 K) (s : Carrier) :
    (phase hk s).re ^ 2 + 3 * (phase hk s).im ^ 2 = 1 := by
  have hp := phase_add hk s (-s)
  rw [add_neg_cancel, phase_neg, phase_zero] at hp
  have hr := congrArg QuadraticAlgebra.re hp
  simp [QuadraticAlgebra.re_one] at hr
  linear_combination -hr

private theorem bounded_convex_step (a : ℕ → ℚ) (B : ℚ) (hb : ∀ n, a n ≤ B)
    (hc : ∀ n, 2 * a (n + 1) ≤ a n + a (n + 2)) : a 1 ≤ a 0 := by
  by_contra! hn
  have hδ : 0 < a 1 - a 0 := sub_pos.mpr hn
  have hs (n : ℕ) : a 1 - a 0 ≤ a (n + 1) - a n := by
    induction n with
    | zero => simp
    | succ n ih => linarith only [ih, hc n]
  have hg (n : ℕ) : a 0 + (n : ℚ) * (a 1 - a 0) ≤ a n := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      linarith only [ih, hs n]
  obtain ⟨n, hn'⟩ := exists_nat_gt ((B - a 0) / (a 1 - a 0))
  have hm := (div_lt_iff₀ hδ).mp hn'
  linarith only [hg n, hb n, hm]

private theorem symmetric_recurrence_constant {f : Row} {s : Carrier} {a : ℚ}
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hr : ∀ x, f (x + s) + f (x - s) = a * f x) :
    ∀ x, f (x + s) = f x := by
  have forward (F : Row) (u : Carrier) (B : ℚ) (hB : ∀ x, F x ≤ B)
      (hF : ∀ x, 2 * F x ≤ F (x + u) + F (x - u)) (x : Carrier) :
      F (x + u) ≤ F x := by
    let v (n : ℕ) := F (x + n • u)
    have hstep (n : ℕ) : 2 * v (n + 1) ≤ v n + v (n + 2) := by
      dsimp [v]
      have h := hF (x + (n + 1) • u)
      rw [show x + (n + 1) • u + u = x + (n + 2) • u by
        calc
          x + (n + 1) • u + u = x + ((n + 1) • u + 1 • u) := by rw [one_nsmul, add_assoc]
          _ = x + (n + 2) • u := by rw [← add_nsmul],
        show x + (n + 1) • u - u = x + n • u by
          rw [add_nsmul, one_nsmul, ← add_assoc, add_sub_cancel_right]] at h
      linarith only [h]
    simpa [v] using bounded_convex_step v B (fun n => hB _) hstep
  intro x
  rcases le_total 2 a with ha | ha
  · have hp (y : Carrier) : 2 * f y ≤ f (y + s) + f (y - s) := by
      rw [hr]
      exact mul_le_mul_of_nonneg_right ha (hb y).1
    have hp' (y : Carrier) : 2 * f y ≤ f (y + -s) + f (y - -s) := by
      simpa [sub_eq_add_neg, add_comm] using hp y
    have h₁ := forward f s 1 (fun y => (hb y).2) hp x
    have h₂ := forward f (-s) 1 (fun y => (hb y).2) hp' (x + s)
    rw [add_neg_cancel_right] at h₂
    exact le_antisymm h₁ h₂
  · let F : Row := -f
    have hp (y : Carrier) : 2 * F y ≤ F (y + s) + F (y - s) := by
      change 2 * (-f y) ≤ -f (y + s) + -f (y - s)
      have hh := mul_le_mul_of_nonneg_right ha (hb y).1
      linarith only [hh, hr y]
    have hp' (y : Carrier) : 2 * F y ≤ F (y + -s) + F (y - -s) := by
      simpa [sub_eq_add_neg, add_comm] using hp y
    have h₁ := forward F s 0 (fun y => neg_nonpos.mpr (hb y).1) hp x
    have h₂ := forward F (-s) 0 (fun y => neg_nonpos.mpr (hb y).1) hp' (x + s)
    rw [add_neg_cancel_right] at h₂
    exact neg_injective (le_antisymm h₁ h₂)

private theorem fixed_finrank_le_two {K : Carrier → Carrier → ℚ} (hk : IsGramKernel 4 K) :
    Module.finrank ℚ (LinearMap.range (averaging hk)) ≤ 2 := by
  have ⟨_, hd⟩ := rows_finite_rank hk
  have hs : Module.finrank ℚ (LinearMap.range (averaging hk)) +
      Module.finrank ℚ (Rotating hk) = Module.finrank ℚ (Rows K) :=
    LinearMap.finrank_range_add_finrank_ker (averaging hk)
  rw [rotating_finrank hk] at hs
  omega

private abbrev base (K : Carrier → Carrier → ℚ) : Row := average (K 0)

private theorem base_bounds {bound : ℕ} {K : Carrier → Carrier → ℚ}
    (hk : IsGramKernel bound K) (x : Carrier) : 0 ≤ base K x ∧ base K x ≤ 1 := by
  change 0 ≤ average (K 0) x ∧ average (K 0) x ≤ 1
  rw [average_apply]
  have h₀ := hk.bounds 0 x
  have h₁ := hk.bounds 0 (x + r)
  have h₂ := hk.bounds 0 (x + (r + r))
  constructor <;> linarith only [h₀.1, h₀.2, h₁.1, h₁.2, h₂.1, h₂.2]

private theorem three_dependent {V : Type} [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] (hd : Module.finrank ℚ V ≤ 2) (u v w : V) :
    ∃ a b c : ℚ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ a • u + b • v + c • w = 0 := by
  let family : Fin 3 → V := ![u, v, w]
  have hli : ¬LinearIndependent ℚ family := by
    intro hi
    have hc := hi.fintype_card_le_finrank
    rw [Fintype.card_fin] at hc
    omega
  obtain ⟨c, hsum, ⟨i, hi⟩⟩ := Fintype.not_linearIndependent_iff.mp hli
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, family, Matrix.cons_val_zero,
    Matrix.cons_val_succ] at hsum
  have hsum' : c 0 • u + (c 1 • v + c 2 • w) = 0 := hsum
  refine ⟨c 0, c 1, c 2, ?_, by rwa [add_assoc]⟩
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr hi)

private def baseTranslate {K : Carrier → Carrier → ℚ} (hk : IsGramKernel 4 K) (j : Carrier) :
    LinearMap.range (averaging hk) :=
  ⟨averaging hk (rowVector (-j)), ⟨rowVector (-j), rfl⟩⟩

private theorem baseTranslate_apply {K : Carrier → Carrier → ℚ} (hk : IsGramKernel 4 K)
    (j y : Carrier) : (baseTranslate hk j).val.val y = base K (y + j) := by
  change average (K (-j)) y = _
  rw [← show shift j (K 0) = K (-j) by simpa using shift_row hk j 0, average_shift]
  rfl

/-- The order-three average is invariant under every doubled translation. -/
private theorem base_period_two {K : Carrier → Carrier → ℚ} (hk : IsGramKernel 4 K)
    (s x : Carrier) : base K (x + s + s) = base K x := by
  have hf : Module.Finite ℚ (Rows K) := (rows_finite_rank hk).1
  obtain ⟨a, b, c, hne, hz⟩ := three_dependent
    (V := LinearMap.range (averaging hk)) (fixed_finrank_le_two hk)
    (baseTranslate hk 0) (baseTranslate hk s) (baseTranslate hk (-s))
  have he (y : Carrier) :
      a * base K y + b * base K (y + s) + c * base K (y - s) = 0 := by
    have hh := congrArg (fun z : LinearMap.range (averaging hk) => z.val.val y) hz
    change a * (baseTranslate hk 0).val.val y + b * (baseTranslate hk s).val.val y +
      c * (baseTranslate hk (-s)).val.val y = 0 at hh
    simpa only [baseTranslate_apply, add_zero, sub_eq_add_neg] using hh
  by_cases hbc : b = c
  · have hb : b ≠ 0 := by
      intro hb
      have hc : c = 0 := hbc.symm.trans hb
      have h₀ := he 0
      rw [hb, hc, zero_mul, zero_mul, add_zero, add_zero] at h₀
      have ha := (mul_eq_zero.mp h₀).resolve_right (positive_order_three_average hk).ne'
      exact hne.elim (fun h => h ha) (fun h => h.elim (fun h => h hb) (fun h => h hc))
    have hrec (y : Carrier) : base K (y + s) + base K (y - s) = (-a / b) * base K y := by
      have h := he y
      rw [← hbc] at h
      field_simp
      linarith only [h]
    let heq := symmetric_recurrence_constant (base_bounds hk) hrec
    exact (heq (x + s)).trans (heq x)
  · have hop := he (-(x + s))
    have h₀ := he (x + s)
    have hEven (y : Carrier) : base K (-y) = base K y := average_even (row_even hk) y
    rw [hEven, show -(x + s) + s = -x by abel, hEven,
      show -(x + s) - s = -(x + s + s) by abel, hEven] at hop
    rw [add_sub_cancel_right] at h₀
    have hp : (b - c) * (base K (x + s + s) - base K x) = 0 := by
      linear_combination h₀ - hop
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hbc))

private noncomputable def complexPlane : Eisenstein →+* ℂ where
  toFun z := ⟨(z.re : ℝ), Real.sqrt 3 * (z.im : ℝ)⟩
  map_zero' := by
    apply Complex.ext <;> norm_num [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero]
  map_one' := by
    apply Complex.ext <;> norm_num [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' z w := by
    apply Complex.ext
    · simp
    · simp
      ring
  map_mul' z w := by
    have h : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
    apply Complex.ext <;> simp <;> nlinarith only [h,
      congrArg (fun a : ℝ => a * (z.im : ℝ) * (w.im : ℝ)) h]

private theorem complexPlane_injective : Function.Injective complexPlane := by
  intro z w h
  apply QuadraticAlgebra.ext
  · have he : (z.re : ℝ) = w.re := congrArg Complex.re h
    exact_mod_cast he
  · have he : Real.sqrt 3 * (z.im : ℝ) = Real.sqrt 3 * (w.im : ℝ) := congrArg Complex.im h
    have ht := mul_left_cancel₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne' he
    exact_mod_cast ht

private noncomputable def circlePhase {K : Carrier → Carrier → ℚ} (hk : IsGramKernel 4 K)
    (s : Carrier) : Circle :=
  ⟨complexPlane (phase hk s), mem_sphere_zero_iff_norm.mpr (by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hn : ((phase hk s).re : ℝ)^2 + 3 * ((phase hk s).im : ℝ)^2 = 1 := by
      exact_mod_cast phase_unit hk s
    change ((phase hk s).re : ℝ) * ((phase hk s).re : ℝ) +
      (Real.sqrt 3 * ((phase hk s).im : ℝ)) * (Real.sqrt 3 * ((phase hk s).im : ℝ)) = 1 ^ 2
    have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith only [hn, congrArg (fun a : ℝ => a * ((phase hk s).im : ℝ)^2) hs])⟩

private noncomputable def circleHom {K : Carrier → Carrier → ℚ} (hk : IsGramKernel 4 K) :
    Multiplicative Carrier →* Circle where
  toFun s := circlePhase hk s.toAdd
  map_one' := Subtype.ext (by
    change complexPlane (phase hk 0) = (1 : ℂ)
    rw [phase_zero, map_one])
  map_mul' s t := Subtype.ext (by
    change complexPlane (phase hk (s.toAdd + t.toAdd)) = _
    rw [phase_add, map_mul]
    rfl)

private theorem circlePhase_zsmul {K : Carrier → Carrier → ℚ} (hk : IsGramKernel 4 K)
    (n : ℤ) (s : Carrier) : circlePhase hk (n • s) = circlePhase hk s ^ n :=
  map_zpow (circleHom hk) (Multiplicative.ofAdd s) n

private theorem dense_circle_powers {u : Circle} (hu : ¬ IsOfFinOrder u) :
    DenseRange (fun n : ℤ => u ^ n) := by
  let e := AddCircle.homeomorphCircle (T := 1) (by norm_num)
  let x := e.symm u
  have hx : AddCircle.toCircle x = u := by
    rw [← AddCircle.homeomorphCircle_apply (by norm_num : (1 : ℝ) ≠ 0)]
    exact e.apply_symm_apply u
  have hxord : ¬ IsOfFinAddOrder x := by
    intro ho
    apply hu
    obtain ⟨n, hn, he⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp ho
    refine isOfFinOrder_iff_zpow_eq_one.mpr ⟨n, hn, ?_⟩
    rw [← hx, ← AddCircle.toCircle_zsmul, he, AddCircle.toCircle_zero]
  let : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  have hd := (AddCircle.denseRange_zsmul_iff (a := x)).mpr (addOrderOf_eq_zero_iff.mpr hxord)
  have he := e.surjective.denseRange.comp hd e.continuous
  have hh : (⇑e ∘ fun n : ℤ => n • x) = fun n : ℤ => u ^ n := by
    funext n
    change e (n • x) = u ^ n
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zsmul, hx]
  rwa [← hh]

private theorem base_even_multiple {K : Carrier → Carrier → ℚ} (hk : IsGramKernel 4 K)
    (s t : Carrier) (n : ℤ) : base K (s + n • (t + t)) = base K s := by
  have hp (x : Carrier) : base K (x + (t + t)) = base K x := by
    rw [← add_assoc, base_period_two hk]
  simpa using (show Function.Periodic (base K) (t + t) from hp).zsmul n s

private theorem phase_even_generator_infinite {K : Carrier → Carrier → ℚ}
    (hk : IsGramKernel 4 K) : ¬ IsOfFinOrder (circlePhase hk ((0, 1) + (0, 1))) := by
  intro ht
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_zpow_eq_one.mp ht
  let t : Carrier := (0, 1)
  let s : Carrier := n • (t + t)
  have hcs : circlePhase hk s = 1 := (circlePhase_zsmul hk n (t + t)).trans he
  have hps : phase hk s = 1 := complexPlane_injective (by
    rw [map_one]
    exact congrArg Subtype.val hcs)
  have hb : base K s = base K 0 := by simpa [s] using base_even_multiple hk 0 t n
  have hv : mode hk s = mode hk 0 := by
    have hp := mode_shift hk s 0
    simpa [hps, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] using hp
  have heq : K 0 s = 1 := by
    change K 0 s - base K s = K 0 0 - base K 0 at hv
    rw [hb, hk.normalized] at hv
    linarith only [hv]
  have hs := congrArg Prod.snd (hk.separates 0 s heq)
  change 0 = n * (1 + 1) at hs
  omega

private theorem base_envelope {K : Carrier → Carrier → ℚ} (hk : IsGramKernel 4 K)
    (s : Carrier) : mode hk 0 ≤ base K s ∧ base K s + mode hk 0 ≤ 1 := by
  let t : Carrier := (0, 1)
  let u := circlePhase hk (t + t)
  let F (z : Circle) : ℝ := (base K s : ℝ) +
    ((circlePhase hk s * z : Circle) : ℂ).re * (mode hk 0 : ℝ)
  have hf : Continuous F := by
    unfold F
    exact continuous_const.add ((Complex.continuous_re.comp
      (continuous_subtype_val.comp (continuous_const.mul continuous_id))).mul continuous_const)
  have hr (n : ℤ) : F (u ^ n) ∈ Set.Icc (0 : ℝ) 1 := by
    have hbase := base_even_multiple hk s t n
    have hm := mode_shift hk (s + n • (t + t)) 0
    simp only [zero_add, quadrature_zero, mul_zero, add_zero] at hm
    have hF : F (u ^ n) = (K 0 (s + n • (t + t)) : ℝ) := by
      unfold F u
      have hmapped : circlePhase hk s * circlePhase hk (n • (t + t)) =
          circlePhase hk (s + n • (t + t)) :=
        ((circleHom hk).map_mul (Multiplicative.ofAdd s)
          (Multiplicative.ofAdd (n • (t + t)))).symm
      rw [← circlePhase_zsmul, hmapped]
      change (base K s : ℝ) + ((phase hk (s + n • (t + t))).re : ℝ) * (mode hk 0 : ℝ) = _
      exact_mod_cast (show base K s + (phase hk (s + n • (t + t))).re * mode hk 0 =
        K 0 (s + n • (t + t)) by
          rw [← hm, ← hbase]
          change _ + (K 0 _ - base K _) = _
          ring)
    rw [hF]
    constructor
    · exact_mod_cast (hk.bounds 0 (s + n • (t + t))).1
    · exact_mod_cast (hk.bounds 0 (s + n • (t + t))).2
  have hd := dense_circle_powers (phase_even_generator_infinite hk)
  have hclosed : IsClosed (F ⁻¹' Set.Icc (0 : ℝ) 1) := isClosed_Icc.preimage hf
  have hF (z : Circle) : F z ∈ Set.Icc (0 : ℝ) 1 :=
    hclosed.closure_subset_iff.mpr (Set.range_subset_iff.mpr hr) (hd z)
  have hneg := (hF (-(circlePhase hk s)⁻¹)).1
  have hpos := (hF ((circlePhase hk s)⁻¹)).2
  change 0 ≤ F (-(circlePhase hk s)⁻¹) at hneg
  change F ((circlePhase hk s)⁻¹) ≤ 1 at hpos
  have hn : circlePhase hk s * -(circlePhase hk s)⁻¹ = -1 := by
    apply Subtype.ext
    simp only [Circle.coe_mul, Circle.coe_neg, Circle.coe_inv, Circle.coe_one]
    rw [mul_neg, mul_inv_cancel₀ (circlePhase hk s).coe_ne_zero]
  unfold F at hneg hpos
  rw [mul_inv_cancel] at hpos
  simp only [Circle.coe_one, Complex.one_re, one_mul] at hpos
  rw [hn] at hneg
  simp only [Circle.coe_neg, Circle.coe_one, Complex.neg_re, Complex.one_re] at hneg
  exact ⟨by exact_mod_cast (show (mode hk 0 : ℝ) ≤ (base K s : ℝ) by linarith only [hneg]),
    by exact_mod_cast hpos⟩

private theorem zero_phase_of_kernel_zero {K : Carrier → Carrier → ℚ} (hk : IsGramKernel 4 K)
    {s : Carrier} (hs : K 0 s = 0) : phase hk s = -1 := by
  have hu := phase_unit hk s
  have hc := difference_pos hk
  have henv := (base_envelope hk s).1
  have hv := mode_shift hk s 0
  simp only [zero_add, quadrature_zero, mul_zero, add_zero] at hv
  change K 0 s - base K s = _ at hv
  rw [hs, zero_sub] at hv
  have hre₁ : -1 ≤ (phase hk s).re := by nlinarith only [hu, sq_nonneg (phase hk s).im]
  have hre₂ : (phase hk s).re ≤ -1 := by
    apply le_of_not_gt
    intro hn
    have hp := mul_pos (show 0 < (phase hk s).re + 1 by linarith) hc
    change 0 < mode hk 0 at hc
    linarith only [hv, henv, hp]
  have hre := le_antisymm hre₂ hre₁
  have him : (phase hk s).im = 0 := by
    rw [hre] at hu
    nlinarith only [hu]
  apply QuadraticAlgebra.ext <;> simp [hre, him, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

private theorem row_as_displacement {bound : ℕ} {K : Carrier → Carrier → ℚ}
    (hk : IsGramKernel bound K) (s x : Carrier) : K s x = K 0 (x - s) := by
  simpa [sub_eq_add_neg] using (hk.translate s x (-s)).symm

private theorem saturation_phase {K : Carrier → Carrier → ℚ} (hk : IsGramKernel 4 K)
    {g h : Carrier} {d : ℚ} (hrow : ∀ x,
      K 0 x - K g x = d * (K h x - K (g - h) x)) :
    1 - phase hk g = d • (phase hk h - phase hk (g - h)) := by
  have hd (x : Carrier) : mode hk x - mode hk (x - g) =
      d * (mode hk (x - h) - mode hk (x - (g - h))) := by
    have eqs (y : Carrier) := hrow y
    simp only [row_as_displacement hk g, row_as_displacement hk h,
      row_as_displacement hk (g - h)] at eqs
    change K 0 x - base K x - (K 0 (x - g) - base K (x - g)) =
      d * (K 0 (x - h) - base K (x - h) - (K 0 (x - (g - h)) - base K (x - (g - h))))
    simp only [base, average_apply]
    simp only [show ∀ a b, a - b + r = a + r - b from fun a b => by abel,
      show ∀ a b, a - b + (r + r) = a + (r + r) - b from fun a b => by abel]
    linear_combination (2 / 3 : ℚ) * eqs x -
      (1 / 3 : ℚ) * eqs (x + r) - (1 / 3 : ℚ) * eqs (x + (r + r))
  have hx (x : Carrier) : mode hk x = (phase hk x).re * mode hk 0 := by
    simpa only [zero_add, quadrature_zero, mul_zero, add_zero] using mode_shift hk x 0
  have hn (x : Carrier) : (phase hk (-x)).re = (phase hk x).re := by
    rw [phase_neg, QuadraticAlgebra.re_star]
    simp
  have hh₀ := hd 0
  simp only [zero_sub, hx (-g), hx (-h), hx (-(g - h)), hn] at hh₀
  have hr := hd r
  rw [sub_eq_add_neg r g, sub_eq_add_neg r h, sub_eq_add_neg r (g - h)] at hr
  simp only [mode_shift hk _ r, phase_neg, QuadraticAlgebra.re_star,
    QuadraticAlgebra.im_star, mode_at_r, quadrature_at_r, zero_mul, add_zero] at hr
  have hc : mode hk 0 ≠ 0 := (difference_pos hk).ne'
  have hre : (1 - (phase hk g).re - d * ((phase hk h).re - (phase hk (g - h)).re)) *
      mode hk 0 = 0 := by linear_combination hh₀
  have him : (-(phase hk g).im - d * ((phase hk h).im - (phase hk (g - h)).im)) *
      mode hk 0 = 0 := by linear_combination (2 / 3 : ℚ) * hr + (1 / 3 : ℚ) * hh₀
  apply QuadraticAlgebra.ext
  · simpa [QuadraticAlgebra.re_one] using sub_eq_zero.mp ((mul_eq_zero.mp hre).resolve_right hc)
  · simpa [QuadraticAlgebra.im_one] using sub_eq_zero.mp ((mul_eq_zero.mp him).resolve_right hc)

private theorem obstruction_at_third : ¬ ∃ b : ℚ, (1 / 3 : ℚ) ^ 2 + 3 * b ^ 2 = 1 := by
  rintro ⟨b, hb⟩
  exact (by norm_num : ¬ IsSquare (8 / 27 : ℚ)) ⟨b, by nlinarith⟩

/-- Every nonzero saturated contrast at rank four lies on the rational ellipse
`d² + 3 b² = 1`. The kernel need not be assumed to attain zero. -/
theorem saturated_phase_constraint {K : Carrier → Carrier → ℚ} (hk : IsGramKernel 4 K)
    (g h : Carrier) {d : ℚ} (hd : d ≠ 0) (ht : K 0 g = 1 - d ^ 2)
    (hc : K 0 h - K g h = d) : ∃ b : ℚ, d ^ 2 + 3 * b ^ 2 = 1 := by
  obtain ⟨hz, hrow⟩ := saturation_rows hk hd ht hc
  have hneg := zero_phase_of_kernel_zero hk hz
  have hp := saturation_phase hk hrow
  let q := phase hk h
  have hg1 : phase hk (g - h) = -q := by
    rw [show g - h = g - h - h + h by abel, phase_add, hneg, neg_one_mul]
  have hg2 : phase hk g = -(q * q) := by
    rw [show g = g - h + h by abel, phase_add, hg1, neg_mul]
  rw [hg1, hg2] at hp
  have hre : 1 + q.re ^ 2 - 3 * q.im ^ 2 = 2 * d * q.re := by
    have hh := congrArg QuadraticAlgebra.re hp
    simp [QuadraticAlgebra.re_one] at hh
    linear_combination hh
  have him : 2 * q.re * q.im = 2 * d * q.im := by
    have hh := congrArg QuadraticAlgebra.im hp
    simp [QuadraticAlgebra.im_one] at hh
    linear_combination hh
  have hunit : q.re ^ 2 + 3 * q.im ^ 2 = 1 := phase_unit hk h
  have hx : q.re * (q.re - d) = 0 := by nlinarith only [hre, hunit]
  have hreal : q.re = d := by
    rcases mul_eq_zero.mp hx with hq | hq
    · rw [hq] at him hunit
      have hprod : d * q.im = 0 := by linarith only [him]
      have hi := (mul_eq_zero.mp hprod).resolve_left hd
      norm_num [hi] at hunit
    · exact sub_eq_zero.mp hq
  exact ⟨q.im, hreal ▸ hunit⟩

/-- Overlap `8 / 9` and contrast `1 / 3` force rank at least five. -/
theorem impossible_rank_four {K : Carrier → Carrier → ℚ} (hk : IsGramKernel 4 K)
    (g h : Carrier) (ht : K 0 g = 8 / 9) (hd : K 0 h - K g h = 1 / 3) : False :=
  obstruction_at_third (saturated_phase_constraint hk g h (by norm_num)
    (by rw [ht]; norm_num) hd)

end Omega.Geometry.FixedCarrierGramRank
