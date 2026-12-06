/- GID: D5/S3/Combinatorics/MarkedBinaryFlows/CutRank
   generality: G
   mirror-B: D5/B/S3/Combinatorics/MarkedBinaryFlows/CutRank
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rational rank of the signed two-replica character-block normal form. -/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Tactic
import Mathlib.Algebra.Group.AddChar

/-!
# Signed cut rank

The raw four-state matrix has zero entries where a decoder fails. Its side
signs multiply a character table whose blocks match the quotient labels.
-/

public section

open scoped BigOperators
open Matrix

namespace D5.Combinatorics.SignedCutRank

abbrev F₂ := ZMod 2

/-- The rational sign of a binary exponent. -/
@[expose] def sign (a : F₂) : ℚ := if a = 0 then 1 else -1

@[simp] lemma sign_one : sign 1 = -1 := by decide

private lemma bit_cases (a : F₂) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma sign_add (a b : F₂) : sign (a + b) = sign a * sign b := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl
  · simp [sign]
  · simp [sign]
  · simp [sign]
  · rw [show (1 : F₂) + 1 = 0 by decide]
    norm_num [sign]

@[simp] lemma sign_mul_self (a : F₂) : sign a * sign a = 1 := by
  rcases bit_cases a with rfl | rfl <;> norm_num [sign]

private lemma sum_sign {V : Type*} [AddCommGroup V] [Module F₂ V] [Fintype V]
    (f : V →ₗ[F₂] F₂) (hf : f ≠ 0) : ∑ v, sign (f v) = 0 := by
  let ψ : AddChar V ℚ :=
    { toFun := fun v => sign (f v)
      map_zero_eq_one' := by rw [map_zero]; rfl
      map_add_eq_mul' := fun a b => by rw [map_add, sign_add] }
  apply (AddChar.sum_eq_zero_iff_ne_zero (ψ := ψ)).mpr
  intro hψ
  apply hf
  apply LinearMap.ext
  intro v
  change f v = 0
  rcases bit_cases (f v) with h₀ | h₁
  · exact h₀
  · have hv : sign (f v) = 1 := by
      change ψ v = 1
      rw [hψ, AddChar.zero_apply]
    rw [h₁, sign_one] at hv
    norm_num at hv

/-- Entries pulled back along partial maps, with zero padding and arbitrary side signs. -/
@[expose] noncomputable def padded {I J M N : Type*} (A : Matrix I J ℚ)
    (row : M → Option I) (col : N → Option J) (s : M → F₂) (t : N → F₂) :
    Matrix M N ℚ := fun i j =>
  match row i, col j with
  | some a, some b => sign (s i) * A a b * sign (t j)
  | _, _ => 0

/-- Adding proportional copies and zero rows or columns preserves rank, provided every
row and column of the original matrix occurs. -/
private theorem rank_padded {I J M N : Type*} [Finite I] [Fintype J] [Fintype N]
    (A : Matrix I J ℚ) (row : M → Option I) (col : N → Option J) (s : M → F₂) (t : N → F₂)
    (r : I → M) (c : J → N) (hr : ∀ i, row (r i) = some i)
    (hc : ∀ j, col (c j) = some j) :
    (padded A row col s t).rank = A.rank := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let P : Matrix M I ℚ := fun i a => if row i = some a then sign (s i) else 0
  let Q : Matrix J N ℚ := fun b j => if col j = some b then sign (t j) else 0
  have hfactor : padded A row col s t = P * A * Q := by
    ext i j
    simp only [Matrix.mul_apply]
    cases hrow : row i <;> cases hcol : col j <;>
      simp [padded, P, Q, hrow, hcol]
  let S : Matrix I I ℚ := diagonal (fun i => sign (s (r i)))
  let T : Matrix J J ℚ := diagonal (fun j => sign (t (c j)))
  have hrecover : (padded A row col s t).submatrix r c = S * A * T := by
    ext i j
    simp [padded, hr i, hc j, S, T, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hS : S.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ h =>
      by
        have hs := sign_mul_self (s (r i))
        rw [h, zero_mul] at hs
        exact zero_ne_one hs
  have hT : T.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun j _ h =>
      by
        have ht := sign_mul_self (t (c j))
        rw [h, zero_mul] at ht
        exact zero_ne_one ht
  apply le_antisymm
  · rw [hfactor]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · calc
      A.rank = (S * A * T).rank := by
        rw [Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hT,
          Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hS]
      _ = ((padded A row col s t).submatrix r c).rank := by rw [hrecover]
      _ ≤ (padded A row col s t).rank := Matrix.rank_submatrix_le _ _ _

/-- Each diagonal block is the table of signs of distinct binary linear functionals. -/
noncomputable def characterBlocks {D V : Type*} [AddCommGroup V] [Module F₂ V]
    (W : Submodule F₂ (V →ₗ[F₂] F₂)) : Matrix (D × W) (D × V) ℚ := by
  classical
  exact fun i j => if i.1 = j.1 then sign (i.2.val j.2) else 0

private theorem rank_characterBlocks {D V : Type*} [Fintype D] [Fintype V]
    [AddCommGroup V] [Module F₂ V]
    (W : Submodule F₂ (V →ₗ[F₂] F₂)) [Fintype W] :
    (characterBlocks (D := D) W).rank = Fintype.card D * Fintype.card W := by
  classical
  let A := characterBlocks (D := D) W
  have hgram : A * Aᵀ = (Fintype.card V : ℚ) • (1 : Matrix (D × W) (D × W) ℚ) := by
    ext ⟨d, f⟩ ⟨e, g⟩
    by_cases hde : d = e
    · subst e
      simp only [A, Matrix.mul_apply, Matrix.transpose_apply, characterBlocks,
        Fintype.sum_prod_type, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero]
      by_cases hfg : f = g
      · subst g
        simp
      · have hsum : (f.val + g.val : V →ₗ[F₂] F₂) ≠ 0 := by
          intro h
          apply hfg
          apply Subtype.ext
          ext v
          have hv := LinearMap.congr_fun h v
          change f.val v + g.val v = 0 at hv
          rcases bit_cases (f.val v) with hf | hf <;>
            rcases bit_cases (g.val v) with hg | hg <;> simp_all
        simpa [Matrix.one_apply, hfg, sign_add] using sum_sign (f.val + g.val) hsum
    · have hp : (d, f) ≠ (e, g) := fun h => hde (congrArg Prod.fst h)
      simp only [A, Matrix.mul_apply, Matrix.transpose_apply, characterBlocks, Matrix.smul_apply,
        Matrix.one_apply, hp, ite_false, smul_zero]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hdj : d = j.1
      · simp [hdj, show e ≠ j.1 from fun he => hde (hdj.trans he.symm)]
      · simp [hdj]
  have hcard : (Fintype.card V : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card V ≠ 0)
  have hfull : (A * Aᵀ).rank = Fintype.card (D × W) := by
    rw [hgram, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hcard),
      Matrix.rank_one]
  rw [← Fintype.card_prod]
  apply le_antisymm
  · rw [← Matrix.rank_transpose]
    exact Matrix.rank_le_card_width _
  · rw [← hfull]
    exact Matrix.rank_mul_le_left _ _

/-- The two-replica pairing sends `(u₁,u₂)` to the character with exponent
`B(u₁,v₂) + B(u₂,v₁)`. -/
def replicaPairing {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module F₂ U] [Module F₂ V] (B : U →ₗ[F₂] V →ₗ[F₂] F₂) :
    (U × U) →ₗ[F₂] (V × V) →ₗ[F₂] F₂ :=
  (B.comp (LinearMap.fst F₂ U U)).compl₂ (LinearMap.snd F₂ V V) +
    (B.comp (LinearMap.snd F₂ U U)).compl₂ (LinearMap.fst F₂ V V)

@[simp] lemma replicaPairing_apply {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module F₂ U] [Module F₂ V] (B : U →ₗ[F₂] V →ₗ[F₂] F₂)
    (u : U × U) (v : V × V) :
    replicaPairing B u v = B u.1 v.2 + B u.2 v.1 := by
  simp [replicaPairing]

private def replicaRangeEquiv {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module F₂ U] [Module F₂ V] (B : U →ₗ[F₂] V →ₗ[F₂] F₂) :
    LinearMap.range (replicaPairing B) ≃ (LinearMap.range B × LinearMap.range B) where
  toFun f :=
    (⟨f.val.comp (LinearMap.inr F₂ V V), by
        obtain ⟨u, hu⟩ := f.property
        exact ⟨u.1, by rw [← hu]; ext v; simp⟩⟩,
     ⟨f.val.comp (LinearMap.inl F₂ V V), by
        obtain ⟨u, hu⟩ := f.property
        exact ⟨u.2, by rw [← hu]; ext v; simp⟩⟩)
  invFun f := ⟨f.2.val.coprod f.1.val, by
    obtain ⟨u₁, hu₁⟩ := f.1.property
    obtain ⟨u₂, hu₂⟩ := f.2.property
    refine ⟨(u₁, u₂), ?_⟩
    apply LinearMap.ext
    intro v
    simp [replicaPairing_apply, LinearMap.coprod_apply, hu₁, hu₂, add_comm]
    ⟩
  left_inv f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change f.val (v.1, 0) + f.val (0, v.2) = f.val v
    rw [← map_add]
    simp
  right_inv f := by ext <;> simp

/-- The unscaled matching-quotient blocks on the two shortened spaces. -/
@[expose] noncomputable def replicaBlocks {D U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module F₂ U] [Module F₂ V] (B : U →ₗ[F₂] V →ₗ[F₂] F₂) :
    Matrix ((D × D) × (U × U)) ((D × D) × (V × V)) ℚ := by
  classical
  exact fun i j => if i.1 = j.1 then sign (replicaPairing B i.2 j.2) else 0

private lemma card_square {V : Type*} [AddCommGroup V] [Module F₂ V] [Fintype V] :
    Fintype.card (V × V) = 4 ^ Module.finrank F₂ V := by
  rw [Fintype.card_prod, Module.card_eq_pow_finrank (K := F₂), ZMod.card,
    ← mul_pow]
  rfl

/-- The raw matrix of decoded states, side signs, and zero padding. -/
@[expose] noncomputable def rawFourState {D U V M N : Type*}
    [AddCommGroup U] [AddCommGroup V] [Module F₂ U] [Module F₂ V]
    (B : U →ₗ[F₂] V →ₗ[F₂] F₂)
    (row : M → Option ((D × D) × (U × U)))
    (col : N → Option ((D × D) × (V × V)))
    (s : M → F₂) (t : N → F₂) : Matrix M N ℚ :=
  padded (replicaBlocks (D := D) B) row col s t

theorem rank_rawFourState {D U V M N : Type*}
    [AddCommGroup D] [Module F₂ D]
    [AddCommGroup U] [AddCommGroup V] [Module F₂ U] [Module F₂ V]
    [Fintype N]
    (B : U →ₗ[F₂] V →ₗ[F₂] F₂)
    (row : M → Option ((D × D) × (U × U)))
    (col : N → Option ((D × D) × (V × V)))
    (s : M → F₂) (t : N → F₂)
    (r : ((D × D) × (U × U)) → M)
    (c : ((D × D) × (V × V)) → N)
    (hr : ∀ i, row (r i) = some i)
    (hc : ∀ j, col (c j) = some j) :
    (rawFourState B row col s t).rank =
      4 ^ (Module.finrank F₂ D + Module.finrank F₂ (LinearMap.range B)) := by
  classical
  have hc_inj : Function.Injective c := by
    intro i j h
    apply Option.some.inj
    rw [← hc i, ← hc j, h]
  let : Finite D := Finite.of_injective (fun d => c ((d, 0), (0, 0))) fun _ _ h =>
    congrArg (fun j => j.1.1) (hc_inj h)
  let : Finite V := Finite.of_injective (fun v => c ((0, 0), (v, 0))) fun _ _ h =>
    congrArg (fun j => j.2.1) (hc_inj h)
  let : Fintype D := Fintype.ofFinite _
  let : Fintype V := Fintype.ofFinite _
  let f := replicaPairing B
  let : Finite (V →ₗ[F₂] F₂) :=
    Finite.of_injective (fun g => (g : V → F₂)) DFunLike.coe_injective
  let : Finite ((V × V) →ₗ[F₂] F₂) :=
    Finite.of_injective (fun g => (g : V × V → F₂)) DFunLike.coe_injective
  let : Fintype (LinearMap.range f) := Fintype.ofFinite _
  let : Fintype (LinearMap.range B) := Fintype.ofFinite _
  let A := characterBlocks (D := D × D) (LinearMap.range f)
  let compress := fun (i : (D × D) × (U × U)) => (i.1, f.rangeRestrict i.2)
  let row' := fun m => (row m).map compress
  obtain ⟨liftRow, hliftRow⟩ := (LinearMap.surjective_rangeRestrict f).hasRightInverse
  have hrow' (i : (D × D) × LinearMap.range f) :
      row' (r (i.1, liftRow i.2)) = some i := by
    simp [row', hr, compress, hliftRow i.2]
  have h : rawFourState B row col s t = padded A row' col s t := by
    ext m n
    cases hm : row m <;> cases hn : col n <;>
      simp [rawFourState, padded, replicaBlocks, A, characterBlocks, row', hm, hn, compress, f]
  rw [h, rank_padded A row' col s t _ c hrow' hc, rank_characterBlocks,
    Fintype.card_congr (replicaRangeEquiv B), card_square, card_square, pow_add]

end D5.Combinatorics.SignedCutRank
