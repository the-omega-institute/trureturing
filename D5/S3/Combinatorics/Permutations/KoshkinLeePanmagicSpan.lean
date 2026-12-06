/- GID: D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Computes the affine panmagic rank in every Pólya order and refutes the affine alternative of Koshkin and Lee's span question in order 25. -/

import D5.S3.Combinatorics.Permutations.PanmagicSupportCount
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.Free

namespace D5.Combinatorics.Permutations.KoshkinLeePanmagicSpan

open scoped BigOperators
open Finset

def IsPolya (n : ℕ) : Prop := 1 < n ∧ ¬ 2 ∣ n ∧ ¬ 3 ∣ n

def IsPanmagic (n : ℕ) [NeZero n] (M : Matrix (ZMod n) (ZMod n) ℝ) : Prop :=
  ∃ magicSum : ℝ,
    (∀ i : ZMod n, ∑ j : ZMod n, M i j = magicSum) ∧
    (∀ j : ZMod n, ∑ i : ZMod n, M i j = magicSum) ∧
    (∀ k : ZMod n, ∑ i : ZMod n, M i (i - k) = magicSum) ∧
    (∀ k : ZMod n, ∑ i : ZMod n, M i (k - i) = magicSum)

def affinePermutation (n : ℕ) (a : (ZMod n)ˣ) (b : ZMod n) : Equiv.Perm (ZMod n) :=
  a.mulLeft.trans (Equiv.addRight b)

def affineMatrix (n : ℕ) (a : (ZMod n)ˣ) (b : ZMod n) : Matrix (ZMod n) (ZMod n) ℝ :=
  ((affinePermutation n a b).permMatrix ℝ).transpose

def affinePanmagicMatrices (n : ℕ) [NeZero n] : Set (Matrix (ZMod n) (ZMod n) ℝ) :=
  {M | ∃ (a : (ZMod n)ˣ) (b : ZMod n), M = affineMatrix n a b ∧ IsPanmagic n M}

def affineSpan (n : ℕ) [NeZero n] : Submodule ℝ (Matrix (ZMod n) (ZMod n) ℝ) :=
  Submodule.span ℝ (affinePanmagicMatrices n)

def claim : Prop :=
  ∀ n : ℕ, ∀ hn : 1 < n, ¬ 2 ∣ n → ¬ 3 ∣ n →
    letI : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
    ∀ M : Matrix (ZMod n) (ZMod n) ℝ, M ∈ affineSpan n ↔ IsPanmagic n M

section Fourier
variable {n : ℕ} [NeZero n]

/-- The character indexed by a pair, in the source's column-input orientation. -/
private noncomputable def mode (z : ZMod n × ZMod n) : AddChar (ZMod n × ZMod n) ℂ where
  toFun w := ZMod.stdAddChar (z.1 * w.1 + z.2 * w.2)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    simp only [Prod.fst_add, Prod.snd_add, mul_add, ← AddChar.map_add_eq_mul]
    congr 1
    ring

@[simp] private theorem mode_apply (z w : ZMod n × ZMod n) :
    mode z w = ZMod.stdAddChar (z.1 * w.1 + z.2 * w.2) := rfl

private theorem mode_injective : Function.Injective (mode (n := n)) := by
  intro z w h
  apply Prod.ext
  · simpa using ZMod.injective_stdAddChar (DFunLike.congr_fun h (1, 0))
  · simpa using ZMod.injective_stdAddChar (DFunLike.congr_fun h (0, 1))

private theorem mode_independent :
    LinearIndependent ℂ (fun z : ZMod n × ZMod n => (mode z : ZMod n × ZMod n → ℂ)) :=
  (AddChar.linearIndependent (ZMod n × ZMod n) ℂ).comp _ mode_injective

/-- The affine generator with row coordinate first and column coordinate second. -/
private def graph (K : Type*) [Zero K] [One K] (a b : ZMod n)
    (w : ZMod n × ZMod n) : K :=
  if w.1 = a * w.2 + b then 1 else 0

omit [NeZero n] in
private theorem affineMatrix_apply (a : (ZMod n)ˣ) (b x y : ZMod n) :
    affineMatrix n a b x y = graph ℝ (a : ZMod n) b (x, y) := by
  simp [affineMatrix, affinePermutation, graph, Equiv.Perm.permMatrix, eq_comm]

private theorem sum_char (t : ZMod n) :
    ∑ r : ZMod n, ZMod.stdAddChar (r * t) = if t = 0 then (n : ℂ) else 0 := by
  by_cases ht : t = 0
  · simp [ht, ZMod.card]
  · rw [ite_eq_right ht]
    simpa only [mul_comm, AddChar.mulShift_apply] using AddChar.sum_eq_zero_of_ne_one
      (ZMod.isPrimitive_stdAddChar n ht)

private theorem mode_eq_sum_graph (a r : ZMod n) :
    (mode (r, -(a * r)) : ZMod n × ZMod n → ℂ) =
      ∑ b : ZMod n, ZMod.stdAddChar (r * b) • graph ℂ a b := by
  classical
  ext w
  simp only [mode_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, graph]
  have hb (b : ZMod n) : (w.1 = a * w.2 + b) ↔ b = w.1 - a * w.2 := by
    rw [eq_sub_iff_add_eq, add_comm, eq_comm]
  simp_rw [hb, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ]
  simp only [Finset.mem_univ, ite_true]
  congr 1
  ring

private theorem sum_mode_eq_graph (a b : ZMod n) :
    (∑ r : ZMod n, ZMod.stdAddChar (-(r * b)) •
      (mode (r, -(a * r)) : ZMod n × ZMod n → ℂ)) = (n : ℂ) • graph ℂ a b := by
  classical
  ext w
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mode_apply, graph]
  simp_rw [← AddChar.map_add_eq_mul]
  trans ∑ r : ZMod n, ZMod.stdAddChar (r * (w.1 - (a * w.2 + b)))
  · apply Finset.sum_congr rfl
    intro r _
    congr 1
    ring
  simp only [sum_char, sub_eq_zero]
  split <;> simp

/-- Intercept Fourier inversion gives exact support for every chosen family of slopes. -/
private theorem span_graph_eq_span_mode (slopes : Set (ZMod n)) :
    Submodule.span ℂ {f | ∃ a ∈ slopes, ∃ b, f = graph ℂ a b} =
      Submodule.span ℂ {f | ∃ a ∈ slopes, ∃ r, f = (mode (r, -(a * r)) : _ → ℂ)} := by
  classical
  apply le_antisymm <;> apply Submodule.span_le.2
  · rintro f ⟨a, ha, b, rfl⟩
    have h : (n : ℂ) • graph ℂ a b ∈
        Submodule.span ℂ {f | ∃ a ∈ slopes, ∃ r, f = (mode (r, -(a * r)) : _ → ℂ)} := by
      rw [← sum_mode_eq_graph]
      exact Submodule.sum_mem _ (fun r _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, r, rfl⟩))
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
    simpa [smul_smul, inv_mul_cancel₀ hn] using (Submodule.smul_mem _ (n : ℂ)⁻¹ h)
  · rintro f ⟨a, ha, r, rfl⟩
    rw [mode_eq_sum_graph]
    exact Submodule.sum_mem _ (fun b _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, b, rfl⟩))

end Fourier

open Finset

noncomputable section

private def intoComplex (ι : Type*) : (ι → ℝ) →ₗ[ℝ] (ι → ℂ) where
  toFun f x := f x
  map_add' f g := funext fun x => by simp
  map_smul' c f := funext fun x => by simp [Algebra.smul_def]

private theorem complex_independent {ι σ : Type*} [Fintype σ] {f : σ → ι → ℝ}
    (hf : LinearIndependent ℝ f) :
    LinearIndependent ℂ (fun i => intoComplex ι (f i)) := by
  classical
  rw [Fintype.linearIndependent_iff] at hf ⊢
  intro c hc i
  have h (x : ι) : ∑ j, c j * (f j x : ℂ) = 0 := by
    simpa [intoComplex, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun hc x
  apply Complex.ext
  · apply hf (fun j => (c j).re) _ i
    funext x
    simpa [Complex.re_sum, Complex.mul_re, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      congrArg Complex.re (h x)
  · apply hf (fun j => (c j).im) _ i
    funext x
    simpa [Complex.im_sum, Complex.mul_im, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      congrArg Complex.im (h x)

private theorem finrank_complex_span {ι : Type*} [Fintype ι] (s : Set (ι → ℝ)) :
    Module.finrank ℂ (Submodule.span ℂ (intoComplex ι '' s)) =
      Module.finrank ℝ (Submodule.span ℝ s) := by
  classical
  let U := Submodule.span ℝ s
  let B := Module.finBasis ℝ U
  let v : Fin (Module.finrank ℝ U) → (ι → ℝ) := fun i => (B i : ι → ℝ)
  have hv : LinearIndependent ℝ v := B.linearIndependent.map' U.subtype (by simp)
  have hspan : Submodule.span ℝ (Set.range v) = U := by
    rw [show Set.range v = U.subtype '' Set.range B by
      rw [← Set.range_comp]; rfl]
    rw [← Submodule.map_span, B.span_eq, Submodule.map_top, Submodule.range_subtype]
  have heq : Submodule.span ℂ (intoComplex ι '' s) =
      Submodule.span ℂ (Set.range (fun i => intoComplex ι (v i))) := by
    change _ = Submodule.span ℂ (Set.range (intoComplex ι ∘ v))
    rw [Set.range_comp]
    rw [← Submodule.span_span_of_tower ℝ ℂ, ← Submodule.span_span_of_tower ℝ ℂ
      (intoComplex ι '' Set.range v)]
    rw [← Submodule.map_span, ← Submodule.map_span, hspan]
  rw [heq, finrank_span_eq_card (complex_independent hv), Fintype.card_fin]

variable {n : ℕ} [NeZero n]

/-- The rank of any prescribed affine graph family is its restricted Fourier support size. -/
private theorem graph_span_finrank (slopes : Set (ZMod n)) :
    Module.finrank ℝ (Submodule.span ℝ {f | ∃ a ∈ slopes, ∃ b, f = graph ℝ a b}) =
      Nat.card {z : ZMod n × ZMod n // ∃ a ∈ slopes, z.2 = -(a * z.1)} := by
  classical
  rw [← finrank_complex_span]
  have himage : intoComplex (ZMod n × ZMod n) '' {f | ∃ a ∈ slopes, ∃ b, f = graph ℝ a b} =
      {f | ∃ a ∈ slopes, ∃ b, f = graph ℂ a b} := by
    have hgraph (a b : ZMod n) : intoComplex _ (graph ℝ a b) = graph ℂ a b := by
      funext x
      simp only [intoComplex, LinearMap.coe_mk, AddHom.coe_mk, graph]
      split <;> simp
    ext f
    constructor
    · rintro ⟨g, ⟨a, ha, b, rfl⟩, rfl⟩
      exact ⟨a, ha, b, hgraph a b⟩
    · rintro ⟨a, ha, b, rfl⟩
      exact ⟨graph ℝ a b, ⟨a, ha, b, rfl⟩, hgraph a b⟩
  rw [himage, span_graph_eq_span_mode]
  let I := {z : ZMod n × ZMod n // ∃ a ∈ slopes, z.2 = -(a * z.1)}
  let : Fintype I := Fintype.ofFinite I
  let f : I → (ZMod n × ZMod n → ℂ) := fun z => mode z.1
  have hset : {f | ∃ a ∈ slopes, ∃ r, f = (mode (r, -(a * r)) : _ → ℂ)} =
      Set.range f := by
    ext g
    constructor
    · rintro ⟨a, ha, r, rfl⟩
      exact ⟨⟨(r, -(a * r)), a, ha, rfl⟩, rfl⟩
    · rintro ⟨⟨⟨r, s⟩, a, ha, h⟩, rfl⟩
      exact ⟨a, ha, r, by simpa [f] using congrArg (fun s => (mode (r, s) : _ → ℂ)) h⟩
  have hf : LinearIndependent ℂ f := mode_independent.comp Subtype.val Subtype.val_injective
  rw [hset, finrank_span_eq_card hf]
  exact Eq.symm Nat.card_eq_fintype_card

end

open Finset

noncomputable section
variable {n : ℕ} [NeZero n]

private theorem unit_iff_delta (a b : ZMod n) :
    IsUnit a ↔ ∀ k : ZMod n, ∑ j : ZMod n, (if k = a * j + b then (1 : ℝ) else 0) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩ k
    let e := u.mulLeft.trans (Equiv.addRight b)
    have h (j : ZMod n) : (k = (u : ZMod n) * j + b) ↔ j = e.symm k :=
      ⟨fun hj => e.injective (hj.symm.trans (e.apply_symm_apply k).symm),
        fun hj => by rw [hj]; exact (e.apply_symm_apply k).symm⟩
    simp [h]
  · intro h
    apply isUnit_iff_exists_inv.2
    by_contra! h'
    have hz (j : ZMod n) : 1 + b ≠ a * j + b := by
      intro he
      exact h' j (add_right_cancel he).symm
    simpa [hz] using h (1 + b)

private theorem affine_panmagic_iff (a : (ZMod n)ˣ) (b : ZMod n) :
    IsPanmagic n (affineMatrix n a b) ↔ Allowed (a : ZMod n) := by
  have hcol (j : ZMod n) : ∑ i, affineMatrix n a b i j = 1 := by
    simp [affineMatrix_apply, graph]
  have hrow (i : ZMod n) : ∑ j, affineMatrix n a b i j = 1 := by
    simpa only [affineMatrix_apply, graph] using (unit_iff_delta _ b).1 a.isUnit i
  have hdiag (k : ZMod n) :
      ∑ i, affineMatrix n a b i (i - k) =
        ∑ j : ZMod n, (if k = ((a : ZMod n) - 1) * j + b then (1 : ℝ) else 0) := by
    apply Fintype.sum_equiv (Equiv.subRight k)
    intro i
    simp only [affineMatrix_apply, graph, Equiv.subRight_apply]
    have h (j : ZMod n) :
        (j + k = (a : ZMod n) * j + b) ↔ k = ((a : ZMod n) - 1) * j + b := by
      rw [show ((a : ZMod n) - 1) * j + b = (a : ZMod n) * j + b - j by ring]
      rw [eq_sub_iff_add_eq, add_comm k]
    have hi := h (i - k)
    rw [sub_add_cancel] at hi
    simp only [hi]
  have hanti (k : ZMod n) :
      ∑ i, affineMatrix n a b i (k - i) =
        ∑ j : ZMod n, (if k = ((a : ZMod n) + 1) * j + b then (1 : ℝ) else 0) := by
    apply Fintype.sum_equiv (Equiv.subLeft k)
    intro i
    simp only [affineMatrix_apply, graph, Equiv.subLeft_apply]
    have h (j : ZMod n) :
        (k - j = (a : ZMod n) * j + b) ↔ k = ((a : ZMod n) + 1) * j + b := by
      rw [sub_eq_iff_eq_add]
      rw [show (a : ZMod n) * j + b + j = ((a : ZMod n) + 1) * j + b by ring]
    have hi := h (k - i)
    rw [sub_sub_cancel] at hi
    simp only [hi]
  constructor
  · rintro ⟨c, _, hc, hd, ha⟩
    have hc1 : c = 1 := (hc 0).symm.trans (hcol 0)
    subst c
    exact ⟨a.isUnit, (unit_iff_delta _ b).2 fun k => (hdiag k).symm.trans (hd k),
      (unit_iff_delta _ b).2 fun k => (hanti k).symm.trans (ha k)⟩
  · rintro ⟨_, hd, ha⟩
    exact ⟨1, hrow, hcol, fun k => (hdiag k).trans ((unit_iff_delta _ b).1 hd k),
      fun k => (hanti k).trans ((unit_iff_delta _ b).1 ha k)⟩

private def uncurrySquare : Matrix (ZMod n) (ZMod n) ℝ ≃ₗ[ℝ] (ZMod n × ZMod n → ℝ) where
  toEquiv := (Equiv.curry _ _ _).symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem affine_span_finrank :
    Module.finrank ℝ (affineSpan n) = Nat.card ↥(Support (ZMod n)) := by
  let e := uncurrySquare (n := n)
  have himage : e '' affinePanmagicMatrices n =
      {f | ∃ a : ZMod n, Allowed a ∧ ∃ b, f = graph ℝ a b} := by
    ext f
    constructor
    · rintro ⟨_, ⟨a, b, rfl, ha⟩, rfl⟩
      exact ⟨a, (affine_panmagic_iff a b).1 ha, b, funext fun x =>
        affineMatrix_apply a b x.1 x.2⟩
    · rintro ⟨a, ha, b, rfl⟩
      obtain ⟨u, rfl⟩ := ha.1
      exact ⟨_, ⟨u, b, rfl, (affine_panmagic_iff u b).2 ha⟩,
        funext fun x => affineMatrix_apply u b x.1 x.2⟩
  calc
    _ = Module.finrank ℝ ((affineSpan n).map e.toLinearMap) :=
      (e.finrank_map_eq _).symm
    _ = Module.finrank ℝ (Submodule.span ℝ
          {f | ∃ a : ZMod n, Allowed a ∧ ∃ b, f = graph ℝ a b}) := by
      rw [affineSpan, Submodule.map_span]
      change Module.finrank ℝ (Submodule.span ℝ (e '' affinePanmagicMatrices n)) = _
      rw [himage]
    _ = Nat.card ↥(Support (ZMod n)) := by
      change Module.finrank ℝ (Submodule.span ℝ {f | ∃ a ∈ ({a | Allowed a} : Set (ZMod n)),
        ∃ b, f = graph ℝ a b}) = _
      rw [graph_span_finrank]
      exact Nat.card_congr ((Equiv.prodComm _ _).subtypeEquiv fun _ => Iff.rfl)

end

open Finset

noncomputable section

private inductive Family
  | row | column | difference | sum

private def line {R : Type*} [Ring R] (f : Family) (k j : R) : R × R :=
  match f with
  | .row => (k, j)
  | .column => (j, k)
  | .difference => (j, j - k)
  | .sum => (j, k - j)

private def direction {R : Type*} [Ring R] (f : Family) (z : R × R) : R :=
  match f with
  | .row => z.2
  | .column => z.1
  | .difference => z.1 + z.2
  | .sum => z.1 - z.2

private def offset {R : Type*} [Ring R] (f : Family) (z : R × R) : R :=
  match f with
  | .row => z.1
  | .column => z.2
  | .difference => -z.2
  | .sum => z.2

private theorem freq_injective {R : Type*} [Ring R] (f : Family) :
    Function.Injective (fun z : R × R => (direction f z, offset f z)) := by
  intro ⟨r, s⟩ ⟨t, u⟩ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  cases f <;> simp only [direction, offset, Prod.mk.injEq, neg_inj] at h1 h2 ⊢ <;>
    subst_vars <;> simp_all

variable {n : ℕ} [NeZero n]

private def lineSum (K : Type*) [Semiring K] (f : Family) (k : ZMod n) :
    (ZMod n × ZMod n → K) →ₗ[K] K where
  toFun M := ∑ j : ZMod n, M (line f k j)
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' c M := by
    change (∑ j, c * M (line f k j)) = c * ∑ j, M (line f k j)
    rw [Finset.mul_sum]

private def panmagic (K : Type*) [Field K] : Submodule K (ZMod n × ZMod n → K) :=
  ⨅ f : Family, ⨅ k : ZMod n, LinearMap.ker (lineSum K f k - lineSum K .row 0)

private theorem mem_panmagic {K : Type*} [Field K] {M : ZMod n × ZMod n → K} :
    M ∈ panmagic K ↔ ∃ c, ∀ (f : Family) (k : ZMod n), lineSum K f k M = c := by
  simp only [panmagic, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨c, h⟩ f k => (h f k).trans (h .row 0).symm⟩

private theorem square_panmagic (M : Matrix (ZMod n) (ZMod n) ℝ) :
    uncurrySquare M ∈ panmagic ℝ ↔ IsPanmagic n M := by
  rw [mem_panmagic]
  constructor
  · rintro ⟨c, h⟩
    exact ⟨c, h .row, h .column, h .difference, h .sum⟩
  · rintro ⟨c, h₀, h₁, h₂, h₃⟩
    exact ⟨c, fun f => by cases f; exact h₀; exact h₁; exact h₂; exact h₃⟩

private def Good (R : Type*) [Ring R] : Set (R × R) :=
  {z | z = 0 ∨ ∀ f : Family, direction f z ≠ 0}

private theorem sum_mode_line (z : ZMod n × ZMod n) (f : Family) (k : ZMod n) :
    lineSum ℂ f k (mode z) =
      ZMod.stdAddChar (offset f z * k) *
        (if direction f z = 0 then (n : ℂ) else 0) := by
  change (∑ j, mode z (line f k j)) = _
  rw [← sum_char, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mode_apply, ← AddChar.map_add_eq_mul]
  congr 1
  cases f <;> simp only [line, direction, offset] <;> ring

private theorem good_mode {z : ZMod n × ZMod n} (hz : z ∈ Good (ZMod n)) :
    (mode z : _ → ℂ) ∈ panmagic ℂ := by
  apply mem_panmagic.2
  rcases hz with h | h
  · subst z
    refine ⟨n, fun f k => ?_⟩
    cases f <;> simp [sum_mode_line, direction, offset]
  · exact ⟨0, fun f k => by simp [sum_mode_line, h f]⟩

private def modeBasis : Module.Basis (ZMod n × ZMod n) ℂ (ZMod n × ZMod n → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank mode_independent
    (Module.finrank_fintype_fun_eq_card ℂ).symm

private theorem modeBasis_apply (z : ZMod n × ZMod n) : modeBasis z = (mode z : _ → ℂ) :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) z

private def readout (f : Family) (t : ZMod n) : (ZMod n × ZMod n → ℂ) →ₗ[ℂ] ℂ :=
  ∑ k : ZMod n, ZMod.stdAddChar (-(t * k)) • lineSum ℂ f k

private theorem readout_mode (f : Family) (t : ZMod n) (z : ZMod n × ZMod n) :
    readout f t (mode z) =
      if direction f z = 0 ∧ offset f z = t then (n : ℂ) * n else 0 := by
  classical
  simp only [readout, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, sum_mode_line,
    ← mul_assoc, ← AddChar.map_add_eq_mul, ← neg_mul, ← add_mul, ← Finset.sum_mul]
  have h : -t + offset f z = offset f z - t := by ring
  rw [h]
  simp_rw [mul_comm (offset f z - t), sum_char]
  by_cases hd : direction f z = 0 <;> by_cases ht : offset f z = t <;>
    simp [hd, ht, sub_eq_zero]

private theorem readout_panmagic (f : Family) (t : ZMod n) (ht : t ≠ 0)
    {M : ZMod n × ZMod n → ℂ} (hM : M ∈ panmagic ℂ) : readout f t M = 0 := by
  obtain ⟨c, hc⟩ := mem_panmagic.mp hM
  simp only [readout, LinearMap.sum_apply, LinearMap.smul_apply, hc, smul_eq_mul,
    ← neg_mul, ← Finset.sum_mul]
  simp_rw [mul_comm (-t), sum_char]
  simp [ht]

private theorem panmagic_complex_span :
    panmagic (n := n) ℂ =
      Submodule.span ℂ (Set.range fun z : ↥(Good (ZMod n)) => (mode z.val : _ → ℂ)) := by
  classical
  apply le_antisymm
  · intro M hM
    let b := modeBasis (n := n)
    rw [← b.sum_repr M]
    apply Submodule.sum_mem
    intro z _
    by_cases hz : z ∈ Good (ZMod n)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨z, hz⟩, (modeBasis_apply z).symm⟩)
    · have hnz : z ≠ 0 := fun hz0 => hz (.inl hz0)
      obtain ⟨f, hf⟩ : ∃ f : Family, direction f z = 0 := by
        by_contra! h
        exact hz (.inr h)
      have ht : offset f z ≠ 0 := by
        intro ht
        apply hnz
        apply freq_injective f
        have h0 : (direction f (0 : ZMod n × ZMod n), offset f (0 : ZMod n × ZMod n)) =
            (0, 0) := by cases f <;> simp [direction, offset]
        simpa [hf, ht] using h0.symm
      have hm := readout_panmagic f (offset f z) ht hM
      rw [← b.sum_repr M, map_sum] at hm
      simp only [map_smul, smul_eq_mul] at hm
      change (∑ w, b.repr M w * readout f (offset f z) (modeBasis w)) = 0 at hm
      simp only [modeBasis_apply, readout_mode] at hm
      have heq (w : ZMod n × ZMod n) :
          (direction f w = 0 ∧ offset f w = offset f z) ↔ w = z := by
        rw [← hf, ← Prod.mk.injEq, (freq_injective f).eq_iff]
      simp_rw [heq, mul_ite, mul_zero] at hm
      rw [Finset.sum_ite_eq' Finset.univ] at hm
      have hN : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
      have hzero := (mul_eq_zero.mp (by simpa using hm :
        b.repr M z * ((n : ℂ) * n) = 0)).resolve_right (mul_ne_zero hN hN)
      simp [hzero]
  · apply Submodule.span_le.2
    rintro _ ⟨z, rfl⟩
    exact good_mode z.property

omit [NeZero n] in
private theorem support_subset_good : Support (ZMod n) ⊆ Good (ZMod n) := by
  rintro ⟨r, s⟩ ⟨a, ha, hr⟩
  change r = -(a * s) at hr
  subst r
  by_cases hs : s = 0
  · subst s
    exact Or.inl (by simp)
  · apply Or.inr
    have hc (b : ZMod n) (hb : IsUnit b) : b * s ≠ 0 := by
      obtain ⟨u, rfl⟩ := hb
      exact fun h => hs (u.mulLeft.injective (by simpa using h))
    intro f
    cases f
    · exact hs
    · simpa [direction] using hc a ha.1
    · rw [direction, show -(a * s) + s = -((a - 1) * s) by ring]
      simpa using hc (a - 1) ha.2.1
    · rw [direction, show -(a * s) - s = -((a + 1) * s) by ring]
      simpa using hc (a + 1) ha.2.2


private theorem panmagic_complexification :
    Submodule.span ℂ (intoComplex (ZMod n × ZMod n) ''
      (panmagic (n := n) ℝ : Set (ZMod n × ZMod n → ℝ))) = panmagic ℂ := by
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro _ ⟨M, hM, rfl⟩
    obtain ⟨c, hc⟩ := mem_panmagic.1 hM
    refine mem_panmagic.2 ⟨(c : ℂ), fun f k => ?_⟩
    simpa [lineSum, intoComplex] using congrArg Complex.ofReal (hc f k)
  · intro M hM
    obtain ⟨c, hc⟩ := mem_panmagic.1 hM
    have hr : (fun x => (M x).re) ∈ panmagic ℝ :=
      mem_panmagic.2 ⟨c.re, fun f k => by
        simpa [lineSum, Complex.re_sum] using congrArg Complex.re (hc f k)⟩
    have hi : (fun x => (M x).im) ∈ panmagic ℝ :=
      mem_panmagic.2 ⟨c.im, fun f k => by
        simpa [lineSum, Complex.im_sum] using congrArg Complex.im (hc f k)⟩
    let V := Submodule.span ℂ (intoComplex (ZMod n × ZMod n) ''
      (panmagic (n := n) ℝ : Set (ZMod n × ZMod n → ℝ)))
    have hr' : intoComplex _ (fun x => (M x).re) ∈ V :=
      Submodule.subset_span ⟨_, hr, rfl⟩
    have hi' : intoComplex _ (fun x => (M x).im) ∈ V :=
      Submodule.subset_span ⟨_, hi, rfl⟩
    have h := V.add_mem hr' (V.smul_mem Complex.I hi')
    convert h using 1
    funext x
    change M x = ((M x).re : ℂ) + Complex.I * (M x).im
    rw [mul_comm, Complex.re_add_im]

private theorem panmagic_finrank :
    Module.finrank ℝ (panmagic (n := n) ℝ) = Nat.card ↥(Good (ZMod n)) := by
  rw [← Submodule.span_eq (R := ℝ) (p := panmagic (n := n) ℝ),
    ← finrank_complex_span, panmagic_complexification, panmagic_complex_span]
  let : Fintype ↥(Good (ZMod n)) := Fintype.ofFinite _
  have hi : LinearIndependent ℂ (fun z : ↥(Good (ZMod n)) => (mode z.val : _ → ℂ)) :=
    mode_independent.comp Subtype.val Subtype.val_injective
  rw [finrank_span_eq_card hi, Nat.card_eq_fintype_card]

private theorem affine_le_panmagic :
    (affineSpan n).map (uncurrySquare (n := n)).toLinearMap ≤ panmagic ℝ := by
  rw [affineSpan, Submodule.map_span]
  apply Submodule.span_le.2
  rintro _ ⟨_, ⟨a, b, rfl, h⟩, rfl⟩
  exact (square_panmagic _).2 h

private theorem affine_iff_eq_panmagic :
    (∀ M : Matrix (ZMod n) (ZMod n) ℝ, M ∈ affineSpan n ↔ IsPanmagic n M) ↔
      (affineSpan n).map (uncurrySquare (n := n)).toLinearMap = panmagic ℝ := by
  constructor
  · intro h
    apply le_antisymm affine_le_panmagic
    intro f hf
    obtain ⟨M, rfl⟩ := (uncurrySquare (n := n)).surjective f
    exact ⟨M, (h M).2 ((square_panmagic M).1 hf), rfl⟩
  · intro h M
    rw [← square_panmagic, ← h]
    exact ⟨fun hm => ⟨M, hm, rfl⟩, fun ⟨N, hN, hNM⟩ =>
      (uncurrySquare.injective hNM) ▸ hN⟩

omit [NeZero n] in
private theorem good_eq_support_prime (hp : n.Prime) (h5 : 5 ≤ n) :
    Good (ZMod n) = Support (ZMod n) := by
  let : Fact n.Prime := ⟨hp⟩
  refine Set.Subset.antisymm ?_ support_subset_good
  rintro ⟨r, s⟩ h
  rcases h with h | h
  · obtain ⟨hr, hs⟩ := Prod.ext_iff.mp h
    have h2 : (2 : ZMod n) ≠ 0 := by
      rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have h3 : (3 : ZMod n) ≠ 0 := by
      rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    refine ⟨2, ⟨isUnit_iff_ne_zero.2 h2, ?_, ?_⟩, ?_⟩
    · rw [show (2 : ZMod n) - 1 = 1 by ring]
      exact isUnit_one
    · rw [show (2 : ZMod n) + 1 = 3 by ring]
      exact isUnit_iff_ne_zero.2 h3
    · change r = 0 at hr
      change s = 0 at hs
      simp [hr, hs]
  · have hs : s ≠ 0 := h .row
    have hr : r ≠ 0 := h .column
    have hd : r + s ≠ 0 := h .difference
    have ha : r - s ≠ 0 := h .sum
    let a := -r / s
    have has : a * s = -r := div_mul_cancel₀ _ hs
    refine ⟨a, ⟨?_, ?_, ?_⟩, by simp [has]⟩
    all_goals
      rw [isUnit_iff_ne_zero]
      intro hz
      have hh := congrArg (fun x : ZMod n => x * s) hz
      simp only [sub_mul, add_mul, has, one_mul, zero_mul] at hh
    · exact hr (neg_eq_zero.mp hh)
    · exact hd (by linear_combination -hh)
    · exact ha (by linear_combination -hh)

/-- Exact real rank of the affine span in every Pólya order. -/
theorem affine_span_rank_formula (hn : IsPolya n) :
    Module.finrank ℝ (affineSpan n) =
      ∏ p ∈ n.primeFactors, localFactor p (n.factorization p) :=
  affine_span_finrank.trans (support_card_factorization (NeZero.ne n) hn.2.1 hn.2.2)

omit [NeZero n] in
private theorem good_nonzero (r s : ZMod n) :
    (∀ f : Family, direction f (r, s) ≠ 0) ↔ s ≠ 0 ∧ r ≠ 0 ∧ r ≠ s ∧ r ≠ -s := by
  constructor
  · intro h
    exact ⟨h .row, h .column, fun hr => h .sum (sub_eq_zero.mpr hr),
      fun hr => h .difference (eq_neg_iff_add_eq_zero.mp hr)⟩
  · rintro ⟨hs, hr, hdiff, hsum⟩ f
    cases f
    · exact hs
    · exact hr
    · exact fun h => hsum (eq_neg_iff_add_eq_zero.mpr h)
    · exact fun h => hdiff (sub_eq_zero.mp h)

private theorem good_count (h2 : IsUnit (2 : ZMod n)) :
    Nat.card ↥(Good (ZMod n)) = 1 + (n - 1) * (n - 3) := by
  classical
  let J := {s : ZMod n // s ≠ 0}
  let B (s : J) := {r : ZMod n // r ≠ 0 ∧ r ≠ s.val ∧ r ≠ -s.val}
  let h0 : (0 : ZMod n × ZMod n) ∈ Good (ZMod n) := Or.inl rfl
  let map : Unit ⊕ (Σ s : J, B s) → ↥(Good (ZMod n)) :=
    Sum.elim (fun _ => ⟨0, h0⟩) (fun z =>
      ⟨(z.2.val, z.1.val), Or.inr ((good_nonzero _ _).2 ⟨z.1.property, z.2.property⟩)⟩)
  have hmap : Function.Bijective map := by
    constructor
    · intro x y h
      have he := congrArg Subtype.val h
      cases x with
      | inl u =>
        cases y with
        | inl v => cases u; cases v; rfl
        | inr v => exact (v.1.property (congrArg Prod.snd he).symm).elim
      | inr u =>
        cases y with
        | inl v => exact (u.1.property (congrArg Prod.snd he)).elim
        | inr v =>
          obtain ⟨⟨s, hs⟩, ⟨r, hr⟩⟩ := u
          obtain ⟨⟨t, ht⟩, ⟨q, hq⟩⟩ := v
          have hst : s = t := congrArg Prod.snd he
          have hrq : r = q := congrArg Prod.fst he
          subst t
          subst q
          rfl
    · rintro ⟨⟨r, s⟩, h | h⟩
      · exact ⟨.inl (), Subtype.ext h.symm⟩
      · obtain ⟨hs, hr⟩ := (good_nonzero r s).1 h
        exact ⟨.inr ⟨⟨s, hs⟩, r, hr⟩, rfl⟩
  have hc (s : J) : Nat.card (B s) = n - 3 := by
    let bad : Finset (ZMod n) := {0, s.val, -s.val}
    have hne : s.val ≠ -s.val := by
      intro h
      have hz : (2 : ZMod n) * s.val = 0 := by
        rw [two_mul]
        nth_rw 1 [h]
        simp
      obtain ⟨u, hu⟩ := h2
      exact s.property (u.mulLeft.injective (by simpa [hu] using hz))
    have hb : bad.card = 3 := by simp [bad, s.property, Ne.symm s.property, hne]
    have he (r : ZMod n) : (r ≠ 0 ∧ r ≠ s.val ∧ r ≠ -s.val) ↔ r ∉ bad := by
      simp [bad]
    change Nat.card {r : ZMod n // r ≠ 0 ∧ r ≠ s.val ∧ r ≠ -s.val} = _
    rw [Nat.card_congr ((Equiv.refl _).subtypeEquiv (q := fun r => r ∉ bad) he)]
    simp only [Nat.card_eq_fintype_card]
    rw [Fintype.card_subtype_compl (· ∈ bad), ZMod.card, Fintype.card_coe, hb]
  have hJ : Nat.card J = n - 1 := by
    change Nat.card {x : ZMod n // x ≠ 0} = _
    simp only [Nat.card_eq_fintype_card]
    rw [Fintype.card_subtype_compl (fun x : ZMod n => x = 0), ZMod.card]
    simp
  let : Fintype J := Fintype.ofFinite J
  rw [← Nat.card_congr (Equiv.ofBijective map hmap), Nat.card_sum, Nat.card_unique,
    Nat.card_sigma]
  simp_rw [hc]
  rw [sum_const, card_univ, ← Nat.card_eq_fintype_card, hJ, nsmul_eq_mul]
  rfl

private theorem panmagic_rank_formula (hn : IsPolya n) :
    Module.finrank ℝ (panmagic (n := n) ℝ) = (n - 2)^2 := by
  have h2 : IsUnit (2 : ZMod n) := by
    rw [← Nat.cast_two]
    exact ZMod.isUnit_prime_of_not_dvd Nat.prime_two hn.2.1
  rw [panmagic_finrank, good_count h2]
  have h3 : 3 ≤ n := by
    have hne : n ≠ 2 := by intro h; exact hn.2.1 (h.symm ▸ dvd_refl 2)
    have := hn.1
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h3
  subst n
  simp only [Nat.add_sub_cancel_left, show 3 + k - 1 = k + 2 by omega,
    show 3 + k - 2 = k + 1 by omega]
  ring

/-- The geometric sum in the local count can be cleared without division. -/
private theorem localFactor_scaled {p : ℕ} (hp : 5 ≤ p) (e : ℕ) :
    ((p : ℤ) + 1) * (localFactor p e : ℤ) =
      ((p : ℤ) - 3) * ((p : ℤ) ^ e) ^ 2 + 4 := by
  induction e with
  | zero =>
    simp [localFactor]
    ring
  | succ e ih =>
    have hstep : localFactor p (e + 1) =
        localFactor p e + (p - 1) * (p - 3) * (p ^ e) ^ 2 := by
      simp only [localFactor, sum_range_succ, mul_add]
      rw [Nat.mul_comm 2 e, pow_mul]
      ac_rfl
    rw [hstep]
    push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 3 ≤ p)]
    rw [mul_add, ih, pow_succ]
    ring

/-- Each prime-power contribution is bounded by the full dimension at that modulus.
Equality forces the modulus to be the underlying prime. -/
private theorem localFactor_bound {p e : ℕ} (hp : 5 ≤ p) (he : 0 < e) :
    localFactor p e ≤ (p ^ e - 2) ^ 2 ∧
      (localFactor p e = (p ^ e - 2) ^ 2 → p ^ e = p) := by
  have hpN : p ≤ p ^ e := Nat.le_self_pow he.ne' _
  have hscaled := localFactor_scaled hp e
  have hdifference :
      ((p : ℤ) + 1) * (((p : ℤ) ^ e - 2) ^ 2 - (localFactor p e : ℤ)) =
        4 * ((p : ℤ) ^ e - 1) * ((p : ℤ) ^ e - p) := by
    rw [mul_sub, hscaled]
    ring
  have hN : (p : ℤ) ≤ (p : ℤ) ^ e := by exact_mod_cast hpN
  have hp' : (5 : ℤ) ≤ p := by exact_mod_cast hp
  have hpos : 0 < (p : ℤ) + 1 := by omega
  have hfirst : 0 < (p : ℤ) ^ e - 1 := by omega
  have hnonneg : 0 ≤ ((p : ℤ) ^ e - 2) ^ 2 - (localFactor p e : ℤ) :=
    nonneg_of_mul_nonneg_right
      (hdifference ▸ mul_nonneg (mul_nonneg (by decide) hfirst.le) (sub_nonneg.mpr hN)) hpos
  have hcast : (((p ^ e - 2) ^ 2 : ℕ) : ℤ) = ((p : ℤ) ^ e - 2) ^ 2 := by
    push_cast [Nat.cast_sub (by omega : 2 ≤ p ^ e)]
    rfl
  refine ⟨?_, ?_⟩
  · have hle : (localFactor p e : ℤ) ≤ (((p ^ e - 2) ^ 2 : ℕ) : ℤ) :=
      hcast.symm ▸ sub_nonneg.mp hnonneg
    exact_mod_cast hle
  · intro h
    have hzero : (localFactor p e : ℤ) = ((p : ℤ) ^ e - 2) ^ 2 :=
      (congrArg (fun k : ℕ => (k : ℤ)) h).trans hcast
    rw [hzero, sub_self, mul_zero, eq_comm, mul_eq_zero] at hdifference
    have hz := hdifference.resolve_left (mul_ne_zero (by decide) hfirst.ne')
    have hEq := sub_eq_zero.mp hz
    exact_mod_cast hEq

private theorem product_dimension_lt {x y : ℕ} (hx : 5 ≤ x) (hy : 5 ≤ y) :
    (x - 2) ^ 2 * (y - 2) ^ 2 < (x * y - 2) ^ 2 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hx
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hy
  rw [← mul_pow]
  apply Nat.pow_lt_pow_left _ (by decide : 2 ≠ 0)
  have h1 : 5 + a - 2 = 3 + a := by omega
  have h2 : 5 + b - 2 = 3 + b := by omega
  rw [h1, h2, Nat.lt_sub_iff_add_lt]
  nlinarith

/-- The product is bounded by the full dimension, with equality possible only for a single
prime factor of exponent one. -/
private theorem factor_product_bound (s : Finset ℕ) (e : ℕ → ℕ) (hne : s.Nonempty)
    (hs : ∀ p ∈ s, p.Prime ∧ 5 ≤ p ∧ 0 < e p) :
    let m := ∏ p ∈ s, p ^ e p
    let f := ∏ p ∈ s, localFactor p (e p)
    5 ≤ m ∧ f ≤ (m - 2) ^ 2 ∧ (f = (m - 2) ^ 2 → m.Prime) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | @insert p s hp ih =>
    dsimp only
    rw [prod_insert hp, prod_insert hp]
    obtain ⟨hprime, h5, he⟩ := hs p (mem_insert_self p s)
    have hpN := h5.trans (Nat.le_self_pow he.ne' p)
    obtain ⟨hle, heq⟩ := localFactor_bound h5 he
    by_cases hs' : s.Nonempty
    · obtain ⟨hsN, hsle, _⟩ := ih hs' (fun q hq => hs q (mem_insert_of_mem hq))
      have hlt := (Nat.mul_le_mul hle hsle).trans_lt (product_dimension_lt hpN hsN)
      exact ⟨hpN.trans (Nat.le_mul_of_pos_right _ (by omega)), hlt.le,
        fun h => (hlt.ne h).elim⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs', prod_empty, prod_empty, mul_one, mul_one]
      exact ⟨hpN, hle, fun h => (heq h).symm ▸ hprime⟩

omit [NeZero n] in
private theorem factor_product_lt (hn : IsPolya n) (hc : ¬ n.Prime) :
    (∏ p ∈ n.primeFactors, localFactor p (n.factorization p)) < (n - 2) ^ 2 := by
  have hn0 : n ≠ 0 := by have := hn.1; omega
  have hm := Nat.prod_primeFactors_pow_factorization hn0
  have hne : n.primeFactors.Nonempty := by
    by_contra! h
    rw [h, prod_empty] at hm
    exact (ne_of_gt hn.1) hm
  obtain ⟨_, hle, heq⟩ := factor_product_bound n.primeFactors n.factorization hne
    (fun p hp => by
      obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
      have h2 : p ≠ 2 := by rintro rfl; exact hn.2.1 hd
      have h3 : p ≠ 3 := by rintro rfl; exact hn.2.2 hd
      have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hprime
      exact ⟨hprime, by have := hprime.two_le; omega, hprime.factorization_pos_of_dvd hn0 hd⟩)
  rw [← hm] at hle heq
  exact lt_of_le_of_ne hle (fun h => hc (heq h))

/-- In each Pólya order, the affine matrices span precisely in prime order. -/
theorem affine_spans_iff_prime (hn : IsPolya n) :
    (∀ M : Matrix (ZMod n) (ZMod n) ℝ, M ∈ affineSpan n ↔ IsPanmagic n M) ↔ n.Prime := by
  rw [affine_iff_eq_panmagic]
  have hrank : Module.finrank ℝ ((affineSpan n).map (uncurrySquare (n := n)).toLinearMap) =
      Nat.card ↥(Support (ZMod n)) :=
    ((uncurrySquare (n := n)).finrank_map_eq _).trans affine_span_finrank
  constructor
  · intro h
    by_contra hc
    have hlt := factor_product_lt hn hc
    rw [← affine_span_rank_formula hn,
      ← (uncurrySquare (n := n)).finrank_map_eq (affineSpan n), h,
      panmagic_rank_formula hn] at hlt
    exact (lt_irrefl _) hlt
  · intro hp
    apply Submodule.eq_of_le_of_finrank_le affine_le_panmagic
    rw [hrank, panmagic_finrank, good_eq_support_prime hp]
    have h2 : n ≠ 2 := by intro h; exact hn.2.1 (h.symm ▸ dvd_refl 2)
    have h3 : n ≠ 3 := by intro h; exact hn.2.2 (h.symm ▸ dvd_refl 3)
    have h4 : n ≠ 4 := by intro h; exact hn.2.1 (h.symm ▸ (by decide : 2 ∣ 4))
    have := hp.two_le
    omega

/-- The affine alternative in Koshkin–Lee §8 fails at order 25. -/
theorem result : ¬ claim := by
  intro h
  have hn : IsPolya 25 := by unfold IsPolya; decide
  have h25 : ¬ (∀ M : Matrix (ZMod 25) (ZMod 25) ℝ,
      M ∈ affineSpan 25 ↔ IsPanmagic 25 M) := by
    rw [affine_spans_iff_prime hn]
    decide
  exact h25 (h 25 hn.1 hn.2.1 hn.2.2)

end

end D5.Combinatorics.Permutations.KoshkinLeePanmagicSpan
