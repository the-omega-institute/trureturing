/- GID: D5/S3/Combinatorics/SpectralGraph/VisibleDimension/ExtremalRealization
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/VisibleDimension/ExtremalRealization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Groups of type A and B are the automorphism groups of extremal matrices. -/

import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic
import D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ExtremalClassification

/-!
# Extremal matrices with prescribed automorphism group

Let `A` be an abelian group of odd order and `C = A × F_2^r`.  By Fourier inversion every function
on the characters of `C` with equal values at `ψ` and `ψ⁻¹` is the Fourier transform of an even
function `k` on `C`.  Choose one that takes different values at characters that are not inverse to
each other.  The matrix `k(y - x)` then has the maximal visible dimension.

Its automorphism group can be larger than wanted.  Adding a small multiple of a second invariant
matrix does not decrease the visible dimension, because linear independence is an open condition,
and for all but finitely many multiples it separates all entries that the second matrix separates.
With a second matrix that separates the classes `{z, -z}` of differences the automorphism group
becomes the group of type A.  With one that separates the classes `{z, z⁻¹}` for the multiplication
of `Dih(A) × F_2^s` it becomes the group of type B.

Together with the classification this determines the transitive groups that preserve an extremal
matrix.
-/

set_option autoImplicit false

universe u

open scoped Matrix
open Module

namespace D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ExtremalRealization

open SpectralDecomposition SignCharacters TranslationMatrices FullVisibility ExtremalActions
  ExtremalClassification

open private mem_spectrum_iff_mult finite_spectrum from
  D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition

open private two_mul_spectrum_le from
  D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SignCharacters

open private translationMatrix_isSymm translationMatrix_inv mult_translationMatrix
  spectrum_translationMatrix zmod2_cases from
  D5.S3.Combinatorics.SpectralGraph.VisibleDimension.TranslationMatrices

open private visibleDim_relabel from
  D5.S3.Combinatorics.SpectralGraph.VisibleDimension.FullVisibility

open private typeB_regular typeB_le_typeA from
  D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ExtremalActions

section Separation

/-- A function separating exactly the classes `{a, i a}` of an involution. -/
private theorem exists_class_fun {α : Type*} [Finite α] (i : α → α) (hi : ∀ a, i (i a) = a) :
    ∃ h : α → ℝ, (∀ a, h (i a) = h a) ∧ ∀ a b, h a = h b → b = a ∨ b = i a := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  refine ⟨fun a => ((min (e a : ℕ) (e (i a) : ℕ) : ℕ) : ℝ), fun a => ?_, fun a b h => ?_⟩
  · simp only [hi, min_comm]
  · have h : min (e a : ℕ) (e (i a) : ℕ) = min (e b : ℕ) (e (i b) : ℕ) :=
      Nat.cast_injective (R := ℝ) h
    have inj : ∀ x y, (e x : ℕ) = e y → x = y := fun x y h => e.injective (Fin.ext h)
    rcases min_choice (e a : ℕ) (e (i a)) with h1 | h1 <;>
      rcases min_choice (e b : ℕ) (e (i b)) with h2 | h2 <;> rw [h1, h2] at h <;> have := inj _ _ h
    · exact Or.inl this.symm
    · right; rw [this, hi]
    · exact Or.inr this.symm
    · left; rw [← hi b, ← this, hi]

/-- Fourier inversion: every inversion-invariant real function on the characters is the transform
of an even real function. -/
private theorem exists_fourierR_eq {C : Type*} [AddCommGroup C] [Fintype C]
    (h : AddChar C ℂ → ℝ) (hh : ∀ ψ, h ψ⁻¹ = h ψ) :
    ∃ k : C → ℝ, (∀ z, k (-z) = k z) ∧ ∀ ψ, fourierR k ψ = h ψ := by
  classical
  let k' : C → ℂ := fun z => (Fintype.card C : ℂ)⁻¹ * ∑ ψ : AddChar C ℂ, (h ψ : ℂ) * ψ z
  have hneg : ∀ z, k' (-z) = k' z := by
    intro z
    simp only [k']
    congr 1
    rw [← Equiv.sum_comp (Equiv.inv (AddChar C ℂ))]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [Equiv.inv_apply, hh, AddChar.inv_apply, neg_neg]
  have hreal : ∀ z, ((k' z).re : ℂ) = k' z := by
    intro z
    rw [← Complex.conj_eq_iff_re]
    conv_rhs => rw [← hneg]
    simp only [k', map_mul, map_inv₀, map_sum, map_natCast, Complex.conj_ofReal,
      AddChar.map_neg_eq_conj]
  refine ⟨fun z => (k' z).re, fun z => congrArg Complex.re (hneg z), fun φ => ?_⟩
  have h1 : ∑ z, (((k' z).re : ℝ) : ℂ) * φ z = h φ := by
    simp_rw [hreal]
    simp only [k', mul_assoc, Finset.sum_mul]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h2 : ∀ ψ : AddChar C ℂ, ∑ z, (h ψ : ℂ) * (ψ z * φ z)
        = if ψ = φ⁻¹ then (h φ : ℂ) * Fintype.card C else 0 := by
      intro ψ
      rw [← Finset.mul_sum]
      have h3 := AddChar.sum_eq_ite (ψ * φ)
      simp only [AddChar.mul_apply] at h3
      rw [h3]
      have h4 : (ψ * φ = 0) ↔ ψ = φ⁻¹ := by
        rw [← mul_eq_one_iff_eq_inv]; exact Iff.rfl
      by_cases h5 : ψ = φ⁻¹
      · rw [ite_eq_left (h4.2 h5), ite_eq_left h5, h5, hh]
      · rw [ite_eq_right (fun h => h5 (h4.1 h)), ite_eq_right h5, mul_zero]
    rw [Finset.sum_congr rfl fun ψ _ => h2 ψ, Finset.sum_ite_eq' Finset.univ φ⁻¹,
      ite_eq_left (Finset.mem_univ _)]
    have : (Fintype.card C : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  rw [fourierR, h1, Complex.ofReal_re]

/-- Perturbation: a small generic multiple of `D` does not decrease the visible dimension and
separates all pairs of entries separated by `D`. -/
private theorem exists_perturbation {X : Type*} [Fintype X] [DecidableEq X] (K D : Matrix X X ℝ)
    (x : X) :
    ∃ t : ℝ, visibleDim K x ≤ visibleDim (K + t • D) x ∧
      ∀ y z y' z', (K + t • D) y z = (K + t • D) y' z' → D y z = D y' z' := by
  let v : ℝ → ℕ → X → ℝ := fun t j => ((K + t • D) ^ j) *ᵥ Pi.single x 1
  obtain ⟨κ, a, -, hsp, hli⟩ := exists_linearIndependent' ℝ (v 0)
  have : Finite κ := hli.finite
  have : Fintype κ := Fintype.ofFinite κ
  have hv0 : visibleDim K x = Fintype.card κ := by
    have h1 : v 0 = fun j : ℕ => (K ^ j) *ᵥ Pi.single x (1 : ℝ) := by
      funext j; simp only [v, zero_smul, add_zero]
    rw [visibleDim, ← h1, ← hsp]
    exact finrank_span_eq_card hli
  have hcont : Continuous fun t : ℝ => (v t ∘ a : κ → X → ℝ) := by
    refine continuous_pi fun i => ?_
    have h1 : Continuous fun t : ℝ => (K + t • D) ^ (a i) := by fun_prop
    exact h1.matrix_mulVec continuous_const
  have hopen : IsOpen {t : ℝ | LinearIndependent ℝ (v t ∘ a)} :=
    isOpen_setOfPred_linearIndependent.preimage hcont
  have hinf := infinite_of_mem_nhds (0 : ℝ) (hopen.mem_nhds hli)
  let bad : X × X × X × X → ℝ := fun p =>
    (K p.2.2.1 p.2.2.2 - K p.1 p.2.1) / (D p.1 p.2.1 - D p.2.2.1 p.2.2.2)
  obtain ⟨t, ht, hbad⟩ := hinf.exists_notMem_finset (Finset.univ.image bad)
  refine ⟨t, ?_, fun y z y' z' h => ?_⟩
  · rw [hv0, ← finrank_span_eq_card (R := ℝ) (show LinearIndependent ℝ (v t ∘ a) from ht)]
    refine Submodule.finrank_mono (Submodule.span_mono ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨a i, rfl⟩
  · by_contra hne
    apply hbad
    refine Finset.mem_image.2 ⟨(y, z, y', z'), Finset.mem_univ _, ?_⟩
    simp only [bad]
    rw [div_eq_iff (sub_ne_zero.2 hne)]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h
    linarith

end Separation

section Realization

variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]

/-- For `A` of odd order `m`, some even function on `A × F_2^r` gives a matrix with the
maximal visible dimension. -/
private theorem exists_extremal_translation (hA : Odd (Fintype.card A)) (r : ℕ) :
    ∃ k : A × (Fin r → ZMod 2) → ℝ, (∀ z, k (-z) = k z) ∧
      ∀ x, 2 * visibleDim (translationMatrix k) x = 2 ^ r * (Fintype.card A + 1) := by
  classical
  obtain ⟨h, h1, h2⟩ := exists_class_fun (α := AddChar (A × (Fin r → ZMod 2)) ℂ)
    (fun ψ => ψ⁻¹) inv_inv
  obtain ⟨k, hk, hkh⟩ := exists_fourierR_eq h h1
  refine ⟨k, hk, fun x => ?_⟩
  have hsymm := translationMatrix_isSymm hk
  have hinv : ∀ (g : Multiplicative (A × (Fin r → ZMod 2))) (x y : A × (Fin r → ZMod 2)),
      translationMatrix k (g • x) (g • y) = translationMatrix k x y :=
    fun g x y => translationMatrix_inv k g.toAdd x y
  have hcard : Fintype.card (A × (Fin r → ZMod 2)) = 2 ^ r * Fintype.card A := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, mul_comm]
  have hmult : ∀ μ, mult (translationMatrix k) μ = Nat.card {ψ // h ψ = μ} := by
    intro μ
    rw [mult_translationMatrix hk]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun ψ => by rw [hkh])
  have hle : ∀ ψ, mult (translationMatrix k) (h ψ) ≤ 2 := by
    intro ψ
    rw [hmult]
    change Nat.card {φ | h φ = h ψ} ≤ 2
    rw [Nat.card_coe_set_eq]
    refine (Set.ncard_le_ncard (t := {ψ, ψ⁻¹}) ?_).trans
        ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
    intro φ hφ
    exact h2 ψ φ (Eq.symm hφ)
  have h12 : ∀ μ ∈ spectrum ℝ (translationMatrix k), mult (translationMatrix k) μ = 1 ∨
      mult (translationMatrix k) μ = 2 := by
    intro μ hμ
    have h3 := mem_spectrum_iff_mult.1 hμ
    rw [spectrum_translationMatrix hk] at hμ
    obtain ⟨ψ, rfl⟩ := hμ
    rw [hkh] at h3 ⊢
    have := hle ψ
    omega
  have h3 := (two_mul_spectrum_le hsymm).2.2 h12
  rw [← visibleDim_eq_card_spectrum hsymm hinv x] at h3
  -- the characters factoring through `F_2^r` give simple eigenvalues
  have h4 : 2 ^ r ≤ (simpleEigenvalues (translationMatrix k)).ncard := by
    let ι : AddChar (Fin r → ZMod 2) ℂ → AddChar (A × (Fin r → ZMod 2)) ℂ := fun φ =>
      φ.compAddMonoidHom (AddMonoidHom.snd _ _)
    have hι : Function.Injective ι := by
      intro φ φ' he
      ext t
      exact DFunLike.congr_fun he (0, t)
    have hιi : ∀ φ, (ι φ)⁻¹ = ι φ := by
      intro φ
      ext ⟨a, t⟩
      change φ (-t) = φ t
      rw [ZModModule.neg_eq_self]
    have h5 : ∀ φ, mult (translationMatrix k) (h (ι φ)) = 1 := by
      intro φ
      rw [hmult, Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨ι φ, rfl⟩⟩⟩
      have ha := h2 _ _ a.2.symm
      have hb := h2 _ _ b.2.symm
      rw [hιi, or_self] at ha hb
      rw [ha, hb]
    have h6 : Nat.card (AddChar (Fin r → ZMod 2) ℂ) = 2 ^ r := by
      rw [Nat.card_eq_fintype_card, AddChar.card_eq, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [← h6, ← Nat.card_coe_set_eq]
    have hf : Finite (simpleEigenvalues (translationMatrix k)) :=
      ((finite_spectrum (translationMatrix k)).subset fun μ hμ =>
        mem_spectrum_iff_mult.2 (by rw [hμ]; exact one_pos)).to_subtype
    refine Nat.card_le_card_of_injective
      (fun φ => (⟨h (ι φ), h5 φ⟩ : simpleEigenvalues (translationMatrix k))) ?_
    intro φ φ' he
    have h7 := h2 _ _ (congrArg Subtype.val he)
    rw [hιi, or_self] at h7
    exact (hι h7).symm
  obtain ⟨-, -, -, -, -, -, h5⟩ := visibleDim_bound hsymm hinv hA hcard x
  rw [hcard] at h3
  rw [mul_add] at h5 ⊢
  omega

/-- Every group of type A is the full automorphism group of an extremal matrix. -/
private theorem exists_extremal_typeA (hA : Odd (Fintype.card A)) (r : ℕ) :
    ∃ K : Matrix (A × (Fin r → ZMod 2)) (A × (Fin r → ZMod 2)) ℝ, K.IsSymm ∧
      autGroup K = typeA A r ∧ ∀ x, 2 * visibleDim K x = 2 ^ r * (Fintype.card A + 1) := by
  classical
  obtain ⟨k₀, hk₀, hv₀⟩ := exists_extremal_translation hA r
  obtain ⟨d, hd, hdc⟩ := exists_class_fun (α := A × (Fin r → ZMod 2)) (fun z => -z) neg_neg
  obtain ⟨t, ht, hsep⟩ := exists_perturbation (translationMatrix k₀) (translationMatrix d) 0
  set k : A × (Fin r → ZMod 2) → ℝ := fun z => k₀ z + t * d z with hk
  have hK : translationMatrix k₀ + t • translationMatrix d = translationMatrix k := by
    ext x y; simp [translationMatrix, hk]
  rw [hK] at ht hsep
  have hkneg : ∀ z, k (-z) = k z := fun z => by simp only [hk, hk₀, hd]
  have hkc : ∀ z z', k z = k z' → z' = z ∨ z' = -z := by
    intro z z' h
    apply hdc
    have := hsep 0 z 0 z' (by simpa [translationMatrix] using h)
    simpa [translationMatrix] using this
  have hcard : Fintype.card (A × (Fin r → ZMod 2)) = 2 ^ r * Fintype.card A := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, mul_comm]
  have hinv : ∀ (g : Multiplicative (A × (Fin r → ZMod 2))) (x y : A × (Fin r → ZMod 2)),
      translationMatrix k (g • x) (g • y) = translationMatrix k x y :=
    fun g x y => translationMatrix_inv k g.toAdd x y
  have hsymm := translationMatrix_isSymm hkneg
  refine ⟨translationMatrix k, hsymm, ?_, fun x => ?_⟩
  · ext σ
    constructor
    · intro hσ
      have h1 : ∀ x y, σ y - σ x = y - x ∨ σ y - σ x = -(y - x) := fun x y =>
        hkc _ _ (hσ x y).symm
      set c := σ 0 with hc
      have h2 : ∀ x, σ x - c = x ∨ σ x - c = -x := fun x => by
        have := h1 0 x; rwa [sub_zero] at this
      by_cases h3 : ∀ x, σ x - c = x
      · exact ⟨c.1, c.2, Or.inl fun x => by rw [sub_eq_iff_eq_add'.1 (h3 x)]; rfl⟩
      · push Not at h3
        obtain ⟨p, hp⟩ := h3
        have hp' := (h2 p).resolve_left hp
        have h4 : ∀ x, σ x - c = -x := by
          intro x
          by_contra hx
          have hx' := (h2 x).resolve_right hx
          have h5 : σ x - σ p = x + p := by
            rw [← sub_sub_sub_cancel_right (σ x) (σ p) c, hx', hp', sub_neg_eq_add]
          rcases h1 p x with h6 | h6
          · rw [h5, sub_eq_add_neg, add_right_inj] at h6
            exact hp (hp'.trans h6.symm)
          · rw [h5, neg_sub, sub_eq_add_neg, add_comm, add_right_inj] at h6
            exact hx (hx'.trans h6)
        refine ⟨c.1, c.2, Or.inr fun x => ?_⟩
        have h5 := sub_eq_iff_eq_add'.1 (h4 x)
        rw [h5]
        ext
        · simp [sub_eq_add_neg]
        · simp [ZModModule.neg_eq_self]
    · rintro ⟨a, b, h | h⟩ x y
      · change k (σ y - σ x) = k (y - x)
        rw [h, h]; congr 1; ext <;> simp
      · change k (σ y - σ x) = k (y - x)
        rw [← hkneg (y - x), h, h]; congr 1; ext
        · simp
        · simp only [Prod.snd_sub, Prod.snd_neg, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
            add_sub_add_left_eq_sub, ZModModule.neg_eq_self]
  · have h0 : visibleDim (translationMatrix k) x = visibleDim (translationMatrix k) 0 := by
      rw [visibleDim_eq_card_spectrum hsymm hinv, visibleDim_eq_card_spectrum hsymm hinv]
    obtain ⟨-, -, -, -, -, -, h5⟩ := visibleDim_bound hsymm hinv hA hcard 0
    have := hv₀ 0
    omega

set_option synthInstance.maxHeartbeats 400000 in
-- the instances of the nested product `A × (Fin (s + 1) → ZMod 2)` are found by long searches
/-- Every group of type B is the full automorphism group of an extremal matrix. -/
private theorem exists_extremal_typeB (hA : Odd (Fintype.card A)) (s : ℕ) :
    ∃ K : Matrix (A × (Fin (s + 1) → ZMod 2)) (A × (Fin (s + 1) → ZMod 2)) ℝ, K.IsSymm ∧
      autGroup K = typeB A s ∧ ∀ x, 2 * visibleDim K x = 2 ^ (s + 1) * (Fintype.card A + 1) := by
  classical
  obtain ⟨K₀, hK₀, hKA, hv₀⟩ := exists_extremal_typeA hA (s + 1)
  -- the difference `x⁻¹ y` and the inversion of the group `Dih(A) × (ℤ/2)^s`
  let q : A × (Fin (s + 1) → ZMod 2) → A × (Fin (s + 1) → ZMod 2) → A × (Fin (s + 1) → ZMod 2) :=
    fun x y => (if x.2 0 = 0 then y.1 - x.1 else x.1 - y.1, x.2 + y.2)
  let ι : A × (Fin (s + 1) → ZMod 2) → A × (Fin (s + 1) → ZMod 2) := fun z =>
    (if z.2 0 = 0 then -z.1 else z.1, z.2)
  have hιι : ∀ z, ι (ι z) = z := by
    intro z; ext1
    · by_cases h : z.2 0 = 0 <;> simp [ι, h]
    · rfl
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  have hqι : ∀ x y, q y x = ι (q x y) := by
    intro x y; ext1
    · rcases zmod2_cases (x.2 0) with h | h <;> rcases zmod2_cases (y.2 0) with h' | h' <;>
        simp [ι, q, h, h', h11]
    · exact add_comm _ _
  obtain ⟨d, hd, hdc⟩ := exists_class_fun ι hιι
  let D : Matrix (A × (Fin (s + 1) → ZMod 2)) (A × (Fin (s + 1) → ZMod 2)) ℝ :=
    Matrix.of fun x y => d (q x y)
  obtain ⟨t, ht, hsep⟩ := exists_perturbation K₀ D 0
  have hDs : D.IsSymm := by
    ext x y; change d (q y x) = d (q x y); rw [hqι, hd]
  have hqB : ∀ σ ∈ typeB A s, ∀ x y, q (σ x) (σ y) = q x y := by
    rintro σ ⟨a, b, h⟩ x y
    have h2 : b + x.2 + (b + y.2) = x.2 + y.2 := by
      rw [add_add_add_comm, ZModModule.add_self, zero_add]
    ext1
    · simp only [q, h, Pi.add_apply]
      rcases zmod2_cases (x.2 0) with h | h <;> rcases zmod2_cases (b 0) with h' | h' <;>
        simp [h, h', h11]
    · simp only [q, h, h2]
  have hBK : typeB A s ≤ autGroup (K₀ + t • D) := by
    intro σ hσ x y
    have h1 : σ ∈ autGroup K₀ := hKA ▸ typeB_le_typeA s hσ
    change K₀ (σ x) (σ y) + t * d (q (σ x) (σ y)) = K₀ x y + t * d (q x y)
    rw [h1 x y, hqB σ hσ]
  have hsymm : (K₀ + t • D).IsSymm := hK₀.add (hDs.smul t)
  have hG : ∀ (g : typeB A s) (x y : A × (Fin (s + 1) → ZMod 2)),
      (K₀ + t • D) (g • x) (g • y) = (K₀ + t • D) x y := fun g x y => hBK g.2 x y
  have htrans : MulAction.IsPretransitive (typeB A s) (A × (Fin (s + 1) → ZMod 2)) :=
    ⟨fun x y => by obtain ⟨σ, hσ, -⟩ := typeB_regular x y; exact ⟨⟨σ, hσ.1⟩, hσ.2⟩⟩
  have hcard : Fintype.card (A × (Fin (s + 1) → ZMod 2)) = 2 ^ (s + 1) * Fintype.card A := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, mul_comm]
  refine ⟨K₀ + t • D, hsymm, le_antisymm ?_ hBK, fun x => ?_⟩
  · intro σ hσ
    obtain ⟨ρ, ⟨hρB, hρ⟩, -⟩ := typeB_regular (A := A) 0 (σ 0)
    set τ := ρ⁻¹ * σ with hτ
    have hτK : τ ∈ autGroup (K₀ + t • D) :=
      (autGroup _).mul_mem ((autGroup _).inv_mem (hBK hρB)) hσ
    have hτ0 : τ 0 = 0 := by
      rw [hτ, Equiv.Perm.mul_apply, ← hρ]; exact ρ.symm_apply_apply 0
    have h1 : ∀ x y, q (τ x) (τ y) = q x y ∨ q (τ x) (τ y) = ι (q x y) := fun x y =>
      hdc _ _ (hsep _ _ _ _ (hτK x y).symm)
    have hq0 : ∀ y, q 0 y = y := fun y => by ext1 <;> simp [q]
    have h2 : ∀ y, τ y = y ∨ τ y = ι y := fun y => by
      have := h1 0 y; rwa [hτ0, hq0, hq0] at this
    have h3 : ∀ y, y.2 0 = 1 → τ y = y := by
      intro y hy
      have h4 : ι y = y := by ext1 <;> simp [ι, hy]
      rcases h2 y with h | h
      · exact h
      · exact h.trans h4
    have h5 : τ = 1 := by
      ext1 y
      rcases zmod2_cases (y.2 0) with hy | hy
      · let w : A × (Fin (s + 1) → ZMod 2) := (0, Pi.single 0 1)
        have hw : τ w = w := h3 w (by simp [w])
        have hτ2 : (τ y).2 = y.2 := by rcases h2 y with h | h <;> rw [h]
        have h6 : ι (q y w) = q y w := by
          ext1
          · simp [ι, q, hy, w]
          · rfl
        have h7 := h1 y w
        rw [h6, or_self, hw] at h7
        have h8 := congrArg Prod.fst h7
        simp only [q, hτ2, hy, ite_true] at h8
        change τ y = y
        ext1
        · exact sub_right_injective h8
        · exact hτ2
      · exact h3 y hy
    have h6 : σ = ρ := (inv_mul_eq_one.1 h5).symm
    rw [h6]; exact hρB
  · have h0 : visibleDim (K₀ + t • D) x = visibleDim (K₀ + t • D) 0 := by
      rw [visibleDim_eq_card_spectrum hsymm hG, visibleDim_eq_card_spectrum hsymm hG]
    obtain ⟨-, -, -, -, -, -, h5⟩ := visibleDim_bound hsymm hG hA hcard 0
    have := hv₀ 0
    omega

/-- **Every group of type A or B is the full automorphism group of an extremal matrix.**  Let `A` be
an abelian group of odd order.  Each of the groups `typeA A r` and `typeB A s` is equal to `Aut(K)`
for a real symmetric matrix `K` whose visible dimension has the maximal value, `2^r (|A| + 1) / 2`
or `2^(s+1) (|A| + 1) / 2`. -/
theorem exists_extremal (hA : Odd (Fintype.card A)) :
    (∀ r, ∃ K : Matrix (A × (Fin r → ZMod 2)) (A × (Fin r → ZMod 2)) ℝ, K.IsSymm ∧
      autGroup K = typeA A r ∧ ∀ x, 2 * visibleDim K x = 2 ^ r * (Fintype.card A + 1)) ∧
    ∀ s, ∃ K : Matrix (A × (Fin (s + 1) → ZMod 2)) (A × (Fin (s + 1) → ZMod 2)) ℝ, K.IsSymm ∧
      autGroup K = typeB A s ∧ ∀ x, 2 * visibleDim K x = 2 ^ (s + 1) * (Fintype.card A + 1) :=
  ⟨exists_extremal_typeA hA, exists_extremal_typeB hA⟩

end Realization

section Classification

variable {X : Type u} [Fintype X] [DecidableEq X]

/-- **Which symmetry groups admit an extremal matrix.**  A transitive permutation group `G` of
`2^r m` points, `m` odd, preserves some real symmetric matrix with visible dimension `2^r (m+1) / 2`
if and only if it is permutation-isomorphic to a subgroup of a group of type A or B with an abelian
group of order `m`. -/
theorem admits_extremal_iff (G : Subgroup (Equiv.Perm X)) [MulAction.IsPretransitive G X]
    {r m : ℕ} (hm : Odd m) (hN : Fintype.card X = 2 ^ r * m) :
    (∃ K : Matrix X X ℝ, K.IsSymm ∧ G ≤ autGroup K ∧
        ∀ x, 2 * visibleDim K x = 2 ^ r * (m + 1)) ↔
      ∃ (A : Type u) (_ : AddCommGroup A) (_ : Fintype A), Fintype.card A = m ∧
        ((∃ e : X ≃ A × (Fin r → ZMod 2), ∀ σ ∈ G, e.permCongr σ ∈ typeA A r) ∨
          ∃ s, r = s + 1 ∧
            ∃ e : X ≃ A × (Fin (s + 1) → ZMod 2), ∀ σ ∈ G, e.permCongr σ ∈ typeB A s) := by
  classical
  constructor
  · rintro ⟨K, hK, hGK, hv⟩
    have hne : Nonempty X :=
      Fintype.card_pos_iff.1 (by rw [hN]; exact Nat.mul_pos (by positivity) hm.pos)
    obtain ⟨x⟩ := hne
    have : MulAction.IsPretransitive (autGroup K) X := ⟨fun x y => by
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
      exact ⟨⟨g.1, hGK g.2⟩, hg⟩⟩
    obtain ⟨A, i1, i2, hA, ⟨e, he⟩ | ⟨s, hs, e, he⟩⟩ := extremal_classification hK hm hN (hv x)
    · exact ⟨A, i1, i2, hA, Or.inl ⟨e, fun σ hσ => (he σ).1 (hGK hσ)⟩⟩
    · exact ⟨A, i1, i2, hA, Or.inr ⟨s, hs, e, fun σ hσ => (he σ).1 (hGK hσ)⟩⟩
  · have key : ∀ {Y : Type u} [Fintype Y] [DecidableEq Y] (e : X ≃ Y) (K : Matrix Y Y ℝ),
        K.IsSymm → (∀ σ ∈ G, e.permCongr σ ∈ autGroup K) →
        (∀ y, 2 * visibleDim K y = 2 ^ r * (m + 1)) →
        ∃ K : Matrix X X ℝ, K.IsSymm ∧ G ≤ autGroup K ∧
          ∀ x, 2 * visibleDim K x = 2 ^ r * (m + 1) := by
      intro Y _ _ e K hK hG hv
      refine ⟨Matrix.of fun x y => K (e x) (e y), ?_, ?_, fun x => ?_⟩
      · ext x y; exact hK.apply _ _
      · intro σ hσ x y
        have := hG σ hσ (e x) (e y)
        simpa [Equiv.permCongr_apply] using this
      · rw [visibleDim_relabel (K := Matrix.of fun x y => K (e x) (e y)) (K' := K) e
          (fun _ _ => rfl)]; exact hv _
    rintro ⟨A, i1, i2, rfl, ⟨e, he⟩ | ⟨s, rfl, e, he⟩⟩
    · obtain ⟨K, hK, hKA, hv⟩ := exists_extremal_typeA hm r
      exact key e K hK (fun σ hσ => hKA ▸ he σ hσ) hv
    · obtain ⟨K, hK, hKA, hv⟩ := exists_extremal_typeB hm s
      exact key e K hK (fun σ hσ => hKA ▸ he σ hσ) hv

end Classification

end D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ExtremalRealization
