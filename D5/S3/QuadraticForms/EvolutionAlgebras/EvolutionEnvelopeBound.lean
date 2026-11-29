/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/EvolutionEnvelopeBound
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/EvolutionEnvelopeBound
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Evolution envelopes save at least one dimension from the triangular bound in dimension at least four. -/

import D5.S3.QuadraticForms.EvolutionAlgebras.DerivationAnnihilatorObstruction
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import OmegaBuild.Commands

compile_only_with_mathlib

set_option autoImplicit false

open scoped BigOperators
open D5.S3.QuadraticForms.EvolutionAlgebras.DerivationAnnihilatorObstruction

/-!
# Evolution envelopes in dimension at least four

The coordinate construction follows Costoya, Fernández Ouaridi and Viruel, Theorem 3.5
(https://arxiv.org/html/2609.32784v1#S3.Thmtheorem5). A kernel relation among cross products
saves one coordinate in dimensions at least five. In dimension four, a separate
argument produces a zero product or opposite products on independent vectors, giving
the same saving over every field. Together these address Question 3.7 for every n ≥ 4.
-/

namespace D5.S3.QuadraticForms.EvolutionAlgebras.EvolutionEnvelopeBound

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]

/-- A coordinatewise product with values prescribed on the coordinate basis squares. -/
private noncomputable def diagonal {I : Type} [Fintype I] (v : I → A) :
    (I → K) →ₗ[K] (I → K) →ₗ[K] A :=
  LinearMap.mk₂ K (fun x y => ∑ i, (x i * y i) • v i)
    (by intros; simp [add_mul, add_smul, Finset.sum_add_distrib])
    (by intros; simp [Finset.smul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_smul])
    (by intros; simp [mul_add, add_smul, Finset.sum_add_distrib])
    (by intros; simp [Finset.smul_sum, Pi.smul_apply, smul_eq_mul, mul_smul, mul_left_comm])

private theorem diagonal_apply {I : Type} [Fintype I] (v : I → A) (x y : I → K) :
    diagonal v x y = ∑ i, (x i * y i) • v i := rfl

private theorem diagonal_comm {I : Type} [Fintype I] (v : I → A) (x y : I → K) :
    diagonal v x y = diagonal v y x := by
  simp only [diagonal_apply, mul_comm]

/-- Realize an off-diagonal expansion by adding one coordinate per form. Subtract the
contributions of the forms from the original diagonal entries. -/
private theorem coordinateEnvelope {I S : Type} [Fintype I] [Fintype S]
    (b : Module.Basis I K A) (μ : A →ₗ[K] A →ₗ[K] A)
    (form : S → A →ₗ[K] K) (value : S → A)
    (offDiag : ∀ i j, i ≠ j → μ (b i) (b j) =
      ∑ s, (form s (b i) * form s (b j)) • value s) :
    ∃ (ν : (I ⊕ S → K) →ₗ[K] (I ⊕ S → K) →ₗ[K] (I ⊕ S → K))
      (f : A →ₗ[K] (I ⊕ S → K)),
      IsEvolutionAlgebra ν ∧ Function.Injective f ∧
        (∀ x y, f (μ x y) = ν (f x) (f y)) ∧ Annihilator.square ν ≤ LinearMap.range f := by
  classical
  let f := LinearMap.pi (Sum.elim b.coord form)
  let v := Sum.elim
    (fun i => μ (b i) (b i) - ∑ s, (form s (b i) * form s (b i)) • value s) value
  let ν := (diagonal v).compr₂ f
  refine ⟨ν, f, ⟨fun x y => congrArg f (diagonal_comm v x y), ?_⟩, ?_, ?_, ?_⟩
  · refine ⟨I ⊕ S, Pi.basisFun K (I ⊕ S), fun i j hij => ?_⟩
    change f (diagonal v (Pi.basisFun K (I ⊕ S) i) (Pi.basisFun K (I ⊕ S) j)) = 0
    rw [diagonal_apply, Finset.sum_eq_zero]
    · exact map_zero f
    intro l _
    by_cases hi : l = i
    · subst l
      simp [Pi.basisFun_apply, hij]
    · simp [Pi.basisFun_apply, Pi.single_apply, hi]
  · intro x y h
    exact b.ext_elem_iff.mpr (fun i => congrFun h (Sum.inl i))
  · suffices h : μ = (diagonal v).compl₁₂ f f from
      fun x y => congrArg f (congrArg (fun m : A →ₗ[K] A →ₗ[K] A => m x y) h)
    apply LinearMap.ext_basis b b
    intro i j
    rw [LinearMap.compl₁₂_apply, diagonal_apply, Fintype.sum_sum_type]
    change μ (b i) (b j) =
      (∑ l, (b.coord l (b i) * b.coord l (b j)) • v (Sum.inl l)) +
        ∑ s, (form s (b i) * form s (b j)) • value s
    rw [Finset.sum_eq_single i]
    · by_cases h : i = j
      · subst j
        simp [v]
      · simpa [Module.Basis.coord_apply, Finsupp.single_apply, h, Ne.symm h] using offDiag i j h
    · intro l _ hli
      simp [Module.Basis.coord_apply, Finsupp.single_apply, hli]
    · simp
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, y, rfl⟩
    exact ⟨diagonal v x y, rfl⟩

private abbrev Pair (I : Type) := {p : Sym2 I // ¬ p.IsDiag}

private def pair {I : Type} {i j : I} (h : i ≠ j) : Pair I :=
  ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr h⟩

private noncomputable def pairForm {I : Type} (b : Module.Basis I K A) (p : Pair I) :
    A →ₗ[K] K :=
  Sym2.lift ⟨fun i j => b.coord i + b.coord j, fun _ _ => add_comm _ _⟩ p.val

private theorem pairForm_apply {I : Type} [DecidableEq I] (b : Module.Basis I K A) (p : Pair I) (i : I) :
    pairForm b p (b i) = if i ∈ p.val then 1 else 0 := by
  classical
  obtain ⟨⟨j, l⟩, h⟩ := p
  have hjl : j ≠ l := Sym2.mk_isDiag_iff.not.mp h
  by_cases hij : i = j
  · subst j
    simp [pairForm, Sym2.mem_iff, Module.Basis.coord_apply, hjl, Ne.symm hjl]
  · by_cases hil : i = l
    · subst l
      simp [pairForm, Sym2.mem_iff, Module.Basis.coord_apply, hij, Ne.symm hij]
    · simp [pairForm, Sym2.mem_iff, Module.Basis.coord_apply,
        hij, Ne.symm hij, hil, Ne.symm hil]

private noncomputable def pairValue {I : Type} (b : Module.Basis I K A)
    (μ : A →ₗ[K] A →ₗ[K] A) (comm : ∀ x y, μ x y = μ y x) (p : Pair I) : A :=
  Sym2.lift ⟨fun i j => μ (b i) (b j), fun i j => comm (b i) (b j)⟩ p.val

private theorem pairExpansion {I : Type} [Fintype I] [DecidableEq I] (b : Module.Basis I K A)
    (μ : A →ₗ[K] A →ₗ[K] A) (comm : ∀ x y, μ x y = μ y x)
    (omitPairs : Finset (Pair I))
    (vanishes : ∀ p ∈ omitPairs, pairValue b μ comm p = 0)
    {i j : I} (hij : i ≠ j) :
    μ (b i) (b j) = ∑ p : {p : Pair I // p ∉ omitPairs},
      (pairForm b p.val (b i) * pairForm b p.val (b j)) • pairValue b μ comm p.val := by
  classical
  let p₀ := pair hij
  have zero_other (p : Pair I) (hp : p ≠ p₀) :
      (pairForm b p (b i) * pairForm b p (b j)) • pairValue b μ comm p = 0 := by
    rw [pairForm_apply, pairForm_apply]
    by_cases hi : i ∈ p.val
    · have hj : j ∉ p.val := fun hj =>
        hp (Subtype.ext ((Sym2.mem_and_mem_iff hij).mp ⟨hi, hj⟩))
      simp [hj]
    · simp [hi]
  by_cases h : p₀ ∈ omitPairs
  · rw [Finset.sum_eq_zero]
    · exact vanishes p₀ h
    intro p _
    exact zero_other p.val (fun hp => p.property (hp.symm ▸ h))
  · rw [Finset.sum_eq_single (⟨p₀, h⟩ : {p : Pair I // p ∉ omitPairs})]
    · simp [pairForm_apply, p₀, pair, pairValue, Sym2.mem_iff]
    · intro p _ hp
      exact zero_other p.val (fun eq => hp (Subtype.ext eq))
    · simp


private noncomputable def correction {S : Type} [Fintype S]
    (form : S → A →ₗ[K] K) (value : S → A) : A →ₗ[K] A →ₗ[K] A :=
  (diagonal value).compl₁₂ (LinearMap.pi form) (LinearMap.pi form)

private theorem correction_comm {S : Type} [Fintype S]
    (form : S → A →ₗ[K] K) (value : S → A) (x y : A) :
    correction form value x y = correction form value y x :=
  diagonal_comm value _ _

private def HasEnvelope (μ : A →ₗ[K] A →ₗ[K] A) (bound : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I)
    (ν : (I → K) →ₗ[K] (I → K) →ₗ[K] (I → K)) (f : A →ₗ[K] (I → K)),
    IsEvolutionAlgebra ν ∧ Function.Injective f ∧
      (∀ x y, f (μ x y) = ν (f x) (f y)) ∧
      Annihilator.square ν ≤ LinearMap.range f ∧ Module.finrank K (I → K) ≤ bound

/-- Use ordinary pair terms for the residual product after subtracting the correction.
Omitted pairs must vanish in that residual product. -/
private theorem envelopeOfPairSaving {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (b : Module.Basis I K A) (μ : A →ₗ[K] A →ₗ[K] A) (comm : ∀ x y, μ x y = μ y x)
    (omitted : Finset (Pair I)) (form : S → A →ₗ[K] K) (value : S → A)
    (saving : Fintype.card S < omitted.card)
    (vanishes : ∀ p ∈ omitted, pairValue b μ comm p =
      pairValue b (correction form value) (correction_comm form value) p) :
    HasEnvelope μ (Module.finrank K A * (Module.finrank K A + 1) / 2 - 1) := by
  classical
  let residual := μ - correction form value
  have residual_comm (x y : A) : residual x y = residual y x := by
    simp [residual, comm x y, correction_comm form value x y]
  have residual_zero (p : Pair I) (hp : p ∈ omitted) : pairValue b residual residual_comm p = 0 := by
    have h := vanishes p hp
    obtain ⟨⟨i, j⟩, _⟩ := p
    exact sub_eq_zero.mpr h
  let P := {p : Pair I // p ∉ omitted}
  let forms : P ⊕ S → A →ₗ[K] K := Sum.elim (fun p => pairForm b p.val) form
  let values : P ⊕ S → A := Sum.elim (fun p => pairValue b residual residual_comm p.val) value
  have offDiag (i j : I) (hij : i ≠ j) : μ (b i) (b j) =
      ∑ s, (forms s (b i) * forms s (b j)) • values s := by
    rw [Fintype.sum_sum_type]
    change μ (b i) (b j) =
      (∑ p : P, (pairForm b p.val (b i) * pairForm b p.val (b j)) •
        pairValue b residual residual_comm p.val) + correction form value (b i) (b j)
    rw [← pairExpansion b residual residual_comm omitted residual_zero hij]
    simp [residual]
  obtain ⟨ν, f, he, hf, hm, hs⟩ := coordinateEnvelope b μ forms values offDiag
  refine ⟨I ⊕ (P ⊕ S), inferInstance, ν, f, he, hf, hm, hs, ?_⟩
  have hcard : Fintype.card (Pair I) = (Fintype.card I).choose 2 :=
    Sym2.card_subtype_not_diag
  have hsub : Fintype.card P = (Fintype.card I).choose 2 - omitted.card := by
    dsimp [P]
    rw [Fintype.card_subtype_compl (fun p : Pair I => p ∈ omitted), Fintype.card_coe, hcard]
  have hle : omitted.card ≤ (Fintype.card I).choose 2 := hcard ▸ Finset.card_le_univ omitted
  rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_sum, hsub,
    Module.finrank_eq_card_basis b]
  have hchoose : (Fintype.card I + 1).choose 2 =
      Fintype.card I + (Fintype.card I).choose 2 := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
  have hcount : (Fintype.card I + 1).choose 2 =
      Fintype.card I * (Fintype.card I + 1) / 2 := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]
  rw [← hcount, hchoose]
  omega

private theorem envelopeOfZeroPair {I : Type} [Fintype I] [DecidableEq I]
    (b : Module.Basis I K A) (μ : A →ₗ[K] A →ₗ[K] A) (comm : ∀ x y, μ x y = μ y x)
    {i j : I} (hij : i ≠ j) (hzero : μ (b i) (b j) = 0) :
    HasEnvelope μ (Module.finrank K A * (Module.finrank K A + 1) / 2 - 1) := by
  classical
  refine envelopeOfPairSaving b μ comm {pair hij}
    (fun s : Fin 0 => s.elim0) (fun s => s.elim0) (by simp) ?_
  intro p hp
  rw [Finset.mem_singleton] at hp
  subst p
  simpa [pairValue, pair, correction, diagonal_apply] using hzero

private theorem envelopeOfOppositePairs {I : Type} [Fintype I] [DecidableEq I]
    (b : Module.Basis I K A) (μ : A →ₗ[K] A →ₗ[K] A) (comm : ∀ x y, μ x y = μ y x)
    (index : (Fin 2 ⊕ Fin 2) ↪ I)
    (hop : μ (b (index (.inl 0))) (b (index (.inr 0))) +
      μ (b (index (.inl 1))) (b (index (.inr 1))) = 0) :
    HasEnvelope μ (Module.finrank K A * (Module.finrank K A + 1) / 2 - 1) := by
  classical
  let i₀ := index (.inl 0)
  let i₁ := index (.inl 1)
  let j₀ := index (.inr 0)
  let j₁ := index (.inr 1)
  have hii : i₀ ≠ i₁ := fun h => by simpa using index.injective h
  have hjj : j₀ ≠ j₁ := fun h => by simpa using index.injective h
  have hij₀₀ : i₀ ≠ j₀ := fun h => by simpa using index.injective h
  have hij₁₁ : i₁ ≠ j₁ := fun h => by simpa using index.injective h
  have hij₀₁ : i₀ ≠ j₁ := fun h => by simpa using index.injective h
  have hij₁₀ : i₁ ≠ j₀ := fun h => by simpa using index.injective h
  let p₀ := pair hij₀₀
  let p₁ := pair hij₁₁
  have hp : p₀ ≠ p₁ := by
    intro h
    have hm : i₀ ∈ (p₁ : Pair I).val := by rw [← h]; exact Sym2.mem_iff.mpr (Or.inl rfl)
    exact (Sym2.mem_iff.mp hm).elim hii hij₀₁
  let special := b.coord i₀ + b.coord i₁ + b.coord j₀ - b.coord j₁
  have hi₀ : special (b i₀) = 1 := by
    simp [special, Module.Basis.coord_apply, hii, hij₀₀, hij₀₁]
  have hi₁ : special (b i₁) = 1 := by
    simp [special, Module.Basis.coord_apply, hii.symm, hij₁₀, hij₁₁]
  have hj₀ : special (b j₀) = 1 := by
    simp [special, Module.Basis.coord_apply, hij₀₀.symm, hij₁₀.symm, hjj]
  have hj₁ : special (b j₁) = -1 := by
    simp [special, Module.Basis.coord_apply,
      hij₀₁.symm, hij₁₁.symm, hjj.symm]
  refine envelopeOfPairSaving b μ comm {p₀, p₁} (fun _ : Unit => special)
    (fun _ => μ (b i₀) (b j₀)) (by simp [hp]) ?_
  intro p hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl
  · simp [p₀, pairValue, pair, correction, diagonal_apply, hi₀, hj₀]
  · simpa [p₁, pairValue, pair, correction, diagonal_apply, hi₁, hj₁] using
      (eq_neg_of_add_eq_zero_right hop)

private theorem basisContaining [FiniteDimensional K A] {J : Type} {v : J → A}
    (hv : LinearIndependent K v) :
    ∃ (b : Module.Basis (Fin (Module.finrank K A)) K A)
      (index : J ↪ Fin (Module.finrank K A)), ∀ j, b (index j) = v j := by
  let h := hv.linearIndepOn_id
  let b := Module.Basis.extend h
  let := Fintype.ofFinite (h.extend (Set.subset_univ (Set.range v)))
  let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  let index : J ↪ h.extend (Set.subset_univ (Set.range v)) :=
    ⟨fun j => ⟨v j, Module.Basis.subset_extend h ⟨j, rfl⟩⟩,
     fun _ _ hj => hv.injective (congrArg Subtype.val hj)⟩
  refine ⟨b.reindex e, ⟨fun j => e (index j), e.injective.comp index.injective⟩, fun j => ?_⟩
  simp [Module.Basis.reindex_apply, b, index]
  rfl

private theorem independentInSplit
    {U W : Type*} [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
    {I J : Type} {u : I → U} {w : J → W} (e : (U × W) ≃ₗ[K] A)
    (hu : LinearIndependent K u) (hw : LinearIndependent K w) :
    LinearIndependent K (Sum.elim (fun i => e (u i, 0)) (fun j => e (0, w j))) := by
  let L := LinearMap.inl K U W
  let R := LinearMap.inr K U W
  have hL := hu.map' L (LinearMap.ker_eq_bot.mpr (show Function.Injective L from LinearMap.inl_injective))
  have hR := hw.map' R (LinearMap.ker_eq_bot.mpr (show Function.Injective R from LinearMap.inr_injective))
  have hdisj : Disjoint (Submodule.span K (Set.range (L ∘ u)))
      (Submodule.span K (Set.range (R ∘ w))) := by
    have hd : IsCompl (LinearMap.range L) (LinearMap.range R) := LinearMap.isCompl_range_inl_inr
    apply hd.disjoint.mono
    · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact ⟨u i, rfl⟩)
    · exact Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact ⟨w j, rfl⟩)
  have hfamily := (hL.sum_type hR hdisj).map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  convert hfamily using 1
  funext j
  cases j <;> rfl

/-- Every commutative bilinear algebra of dimension at least five embeds in an evolution
algebra of dimension at most one less than the triangular bound, with all products in the image. -/
private theorem evolutionEnvelope [FiniteDimensional K A] (μ : A →ₗ[K] A →ₗ[K] A)
    (comm : ∀ x y, μ x y = μ y x) {n : ℕ} (hdim : Module.finrank K A = n) (hn : 5 ≤ n) :
    ∃ (I : Type) (_ : Fintype I)
      (ν : (I → K) →ₗ[K] (I → K) →ₗ[K] (I → K)) (f : A →ₗ[K] (I → K)),
      IsEvolutionAlgebra ν ∧ Function.Injective f ∧
        (∀ x y, f (μ x y) = ν (f x) (f y)) ∧
        Annihilator.square ν ≤ LinearMap.range f ∧
        Module.finrank K (I → K) ≤ n * (n + 1) / 2 - 1 := by
  suffices h : HasEnvelope μ (Module.finrank K A * (Module.finrank K A + 1) / 2 - 1) from
    hdim ▸ h
  have hn : 5 ≤ Module.finrank K A := hdim.symm ▸ hn
  classical
  let n := Module.finrank K A
  let m := n - 2
  let U := Fin 2 → K
  let W := Fin m → K
  have dim : n = 2 + m := by dsimp [m]; change 5 ≤ n at hn; omega
  let b : Module.Basis (Fin 2 ⊕ Fin m) K A :=
    (Module.finBasisOfFinrankEq K A dim).reindex finSumFinEquiv.symm
  let e : (U × W) ≃ₗ[K] A :=
    (b.equivFun.trans (LinearEquiv.sumArrowLequivProdArrow (Fin 2) (Fin m) K K)).symm
  let L := e.toLinearMap.comp (LinearMap.inl K U W)
  let R := e.toLinearMap.comp (LinearMap.inr K U W)
  let u := Pi.basisFun K (Fin 2)
  -- Since dim (W × W) = 2(n - 2) > n, the cross-product map has a nonzero kernel.
  let cross := ((μ (L (u 0))).comp R).coprod ((μ (L (u 1))).comp R)
  have kernel : LinearMap.ker cross ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_prod]
    change n < Module.finrank K (Fin m → K) + Module.finrank K (Fin m → K)
    simp only [Module.finrank_pi, Fintype.card_fin]
    change 5 ≤ n at hn
    omega
  obtain ⟨⟨w₀, w₁⟩, hker, hne⟩ := (LinearMap.ker cross).ne_bot_iff.mp kernel
  have relation : μ (L (u 0)) (R w₀) + μ (L (u 1)) (R w₁) = 0 := hker
  have zeroCase (x : U) (y : W) (hx : x ≠ 0) (hy : y ≠ 0) (hz : μ (L x) (R y) = 0) :
      HasEnvelope μ (n * (n + 1) / 2 - 1) := by
    have hU : LinearIndependent K (fun _ : Unit => x) := linearIndependent_unique_iff.mpr hx
    have hW : LinearIndependent K (fun _ : Unit => y) := linearIndependent_unique_iff.mpr hy
    obtain ⟨B, index, hB⟩ := basisContaining (independentInSplit e hU hW)
    have hindex : index (.inl ()) ≠ index (.inr ()) := fun h => by simpa using index.injective h
    apply envelopeOfZeroPair B μ comm hindex
    rw [hB, hB]
    exact hz
  by_cases hw₀ : w₀ = 0
  · have hw₁ : w₁ ≠ 0 := fun h => hne (by simp [hw₀, h])
    exact zeroCase (u 1) w₁ (u.ne_zero 1) hw₁ (by simpa [hw₀] using relation)
  by_cases indep : LinearIndependent K ![w₀, w₁]
  · obtain ⟨B, index, hB⟩ := basisContaining (independentInSplit e u.linearIndependent indep)
    apply envelopeOfOppositePairs B μ comm index
    rw [hB, hB, hB, hB]
    exact relation
  · obtain ⟨c, hc⟩ : ∃ c : K, c • w₀ = w₁ := by
      simpa only [LinearIndependent.pair_iff' hw₀, not_forall, not_ne_iff] using indep
    have hx : u 0 + c • u 1 ≠ 0 := by
      intro h
      have h₀ := congrArg (fun x : U => x 0) h
      simp [u, Pi.basisFun_apply] at h₀
    apply zeroCase (u 0 + c • u 1) w₀ hx hw₀
    rw [← hc] at relation
    simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] using relation

private theorem envelopeOfIndependentZero [FiniteDimensional K A]
    (μ : A →ₗ[K] A →ₗ[K] A) (comm : ∀ x y, μ x y = μ y x)
    {x y : A} (hxy : LinearIndependent K ![x, y]) (hzero : μ x y = 0) :
    HasEnvelope μ (Module.finrank K A * (Module.finrank K A + 1) / 2 - 1) := by
  obtain ⟨b, index, hb⟩ := basisContaining hxy
  apply envelopeOfZeroPair b μ comm (show index 0 ≠ index 1 from fun h => by
    simpa using index.injective h)
  rw [hb, hb]
  exact hzero

private theorem envelopeOfIndependentOpposite [FiniteDimensional K A]
    (μ : A →ₗ[K] A →ₗ[K] A) (comm : ∀ x y, μ x y = μ y x)
    {u v x y : A} (h : LinearIndependent K (Sum.elim ![u, v] ![x, y]))
    (hop : μ u x + μ v y = 0) :
    HasEnvelope μ (Module.finrank K A * (Module.finrank K A + 1) / 2 - 1) := by
  obtain ⟨b, index, hb⟩ := basisContaining h
  apply envelopeOfOppositePairs b μ comm index
  rw [hb, hb, hb, hb]
  exact hop

private theorem kernel_le_line (μ : A →ₗ[K] A →ₗ[K] A)
    (hproduct : ∀ x y, LinearIndependent K ![x, y] → μ x y ≠ 0)
    {u : A} (hu : u ≠ 0) :
    LinearMap.ker (μ u) ≤ Submodule.span K {u} := by
  intro x hx
  have hdep : ¬ LinearIndependent K ![u, x] := fun h => hproduct u x h hx
  rw [LinearIndependent.pair_iff' hu, not_forall] at hdep
  exact Submodule.mem_span_singleton.mpr (by simpa only [not_ne_iff] using hdep)

private theorem multiplication_rank [FiniteDimensional K A]
    (μ : A →ₗ[K] A →ₗ[K] A) (hdim : Module.finrank K A = 4)
    (hproduct : ∀ x y, LinearIndependent K ![x, y] → μ x y ≠ 0)
    {u : A} (hu : u ≠ 0) :
    3 ≤ Module.finrank K (LinearMap.range (μ u)) := by
  have hker := Submodule.finrank_mono (kernel_le_line μ hproduct hu)
  rw [finrank_span_singleton hu] at hker
  have hrank := (μ u).finrank_range_add_finrank_ker
  omega

/-- Two independent quotient directions force the map to preserve the subspace
whenever every vector and its image are dependent modulo that subspace. -/
private theorem preserves_of_quotient_pairs_dependent (U : Submodule K A)
    (T : A →ₗ[K] A) {p r : A ⧸ U} (hpr : LinearIndependent K ![p, r])
    (hdep : ∀ x, ¬ LinearIndependent K ![U.mkQ x, U.mkQ (T x)]) :
    U ≤ U.comap T := by
  have difference_in_line (w : A) (hw : w ∈ U) (z : A ⧸ U) (hz : z ≠ 0) :
      U.mkQ (T w) ∈ Submodule.span K {z} := by
    obtain ⟨x, hx⟩ := U.mkQ_surjective z
    have hwq : U.mkQ w = 0 := by
      rw [← LinearMap.mem_ker, U.ker_mkQ]
      exact hw
    have hxw : U.mkQ (x + w) = z := by simp only [map_add, hx, hwq, add_zero]
    have image_in_line (y : A) (hy : U.mkQ y = z) :
        U.mkQ (T y) ∈ Submodule.span K {z} := by
      have h := hdep y
      rw [hy, LinearIndependent.pair_iff' hz, not_forall] at h
      exact Submodule.mem_span_singleton.mpr (by simpa only [not_ne_iff] using h)
    have h := (Submodule.span K {z}).sub_mem (image_in_line (x + w) hxw) (image_in_line x hx)
    simpa only [map_add, add_sub_cancel_left] using h
  intro w hw
  have hp : p ≠ 0 := hpr.ne_zero (0 : Fin 2)
  have hr : r ≠ 0 := hpr.ne_zero (1 : Fin 2)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (difference_in_line w hw p hp)
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (difference_in_line w hw r hr)
  have hab : a • p + (-b) • r = 0 := by rw [neg_smul, ha, hb, add_neg_cancel]
  have ha0 := (LinearIndependent.pair_iff.mp hpr a (-b) hab).1
  change T w ∈ U
  rw [← U.ker_mkQ, LinearMap.mem_ker, ← ha, ha0, zero_smul]

private theorem opposite_of_injective_multiplication [FiniteDimensional K A]
    (μ : A →ₗ[K] A →ₗ[K] A)
    (hdim : Module.finrank K A = 4)
    (hproduct : ∀ x y, LinearIndependent K ![x, y] → μ x y ≠ 0)
    {v : A} (hinj : Function.Injective (μ v)) :
    ∃ u v x y : A, LinearIndependent K (Sum.elim ![u, v] ![x, y]) ∧
      μ u x + μ v y = 0 := by
  have hv : v ≠ 0 := by
    intro hv
    let b := Module.finBasisOfFinrankEq K A hdim
    exact b.ne_zero 0 (hinj (show μ v (b 0) = μ v 0 by simp [hv]))
  have hone : 1 < Module.finrank K A := by omega
  obtain ⟨u, hvu⟩ := exists_linearIndependent_pair_of_one_lt_finrank hone hv
  have huv := LinearIndependent.pair_symm_iff.mp hvu
  let U := Submodule.span K (Set.range (![u, v] : Fin 2 → A))
  have hU : Module.finrank K U = 2 := by
    simpa [U] using finrank_span_eq_card huv
  have hquot : Module.finrank K (A ⧸ U) = 2 := by
    have h := U.finrank_quotient_add_finrank
    omega
  let e := LinearEquiv.ofInjectiveEndo (μ v) hinj
  let T := e.symm.toLinearMap.comp (μ u)
  have heT (x : A) : μ v (T x) = μ u x := e.apply_symm_apply (μ u x)
  have hex : ∃ x, LinearIndependent K ![U.mkQ x, U.mkQ (T x)] := by
    by_contra! hdep
    let b := Module.finBasisOfFinrankEq K (A ⧸ U) hquot
    have hbr : (![b 0, b 1] : Fin 2 → A ⧸ U) = b := by
      funext i
      fin_cases i <;> rfl
    have hpres := preserves_of_quotient_pairs_dependent U T
      (hbr ▸ b.linearIndependent : LinearIndependent K ![b 0, b 1]) hdep
    let Tbar := U.mapQ U T hpres
    have hdepbar (z : A ⧸ U) : ¬ LinearIndependent K ![z, Tbar z] := by
      obtain ⟨x, rfl⟩ := U.mkQ_surjective z
      exact hdep x
    obtain ⟨a, ha⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent hdepbar
    have hne : u - a • v ≠ 0 := fun h =>
      (LinearIndependent.pair_iff' hv).mp hvu a (sub_eq_zero.mp h).symm
    have hsub : LinearMap.range (μ (u - a • v)) ≤ U.map (μ v) := by
      rintro _ ⟨x, rfl⟩
      have hx : T x - a • x ∈ U := by
        have hax : U.mkQ (T x) = a • U.mkQ x := by
          have h := LinearMap.congr_fun ha (U.mkQ x)
          simpa only [Tbar, U.mkQ_apply, Submodule.mapQ_apply, LinearMap.smul_apply,
            Module.End.one_apply] using h
        rw [← U.ker_mkQ, LinearMap.mem_ker, map_sub, map_smul, hax, sub_self]
      exact ⟨T x - a • x, hx, by
        simp only [map_sub, map_smul, heT, LinearMap.sub_apply, LinearMap.smul_apply]⟩
    have hle := (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le (μ v) U)
    have hge := multiplication_rank μ hdim hproduct hne
    omega
  obtain ⟨x, hx⟩ := hex
  let family (i : Fin 2) : U := ⟨![u, v] i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hfamily : LinearIndependent K family := huv.of_comp U.subtype
  have hquotient : LinearIndependent K (Submodule.Quotient.mk (p := U) ∘ ![x, -T x]) := by
    have hneg : LinearIndependent K ![U.mkQ x, -(U.mkQ (T x))] := by simpa using hx
    convert hneg using 1
    funext i
    fin_cases i
    · rfl
    · change U.mkQ (-T x) = -(U.mkQ (T x))
      exact map_neg _ _
  have hall : LinearIndependent K (Sum.elim ![u, v] ![x, -T x]) :=
    hfamily.sumElim_of_quotient _ hquotient
  refine ⟨u, v, x, -T x, hall, ?_⟩
  rw [map_neg, heT, add_neg_cancel]

private theorem squares_zero_of_no_injective_multiplication
    (μ : A →ₗ[K] A →ₗ[K] A)
    (hproduct : ∀ x y, LinearIndependent K ![x, y] → μ x y ≠ 0)
    (hno : ¬ ∃ v, Function.Injective (μ v)) (x : A) : μ x x = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  have hker : LinearMap.ker (μ x) ≠ ⊥ := fun h => hno ⟨x, LinearMap.ker_eq_bot.mp h⟩
  obtain ⟨y, hy, hy0⟩ := (LinearMap.ker (μ x)).ne_bot_iff.mp hker
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (kernel_le_line μ hproduct hx hy)
  have ha : a ≠ 0 := fun h => hy0 (by simp [h])
  change μ x (a • x) = 0 at hy
  rw [map_smul] at hy
  exact (smul_eq_zero.mp hy).resolve_left ha

private def pairIndex (i : Fin 6) : Pair (Fin 4) :=
  ![pair (show (0 : Fin 4) ≠ 1 by decide), pair (show (0 : Fin 4) ≠ 2 by decide),
    pair (show (0 : Fin 4) ≠ 3 by decide), pair (show (1 : Fin 4) ≠ 2 by decide),
    pair (show (1 : Fin 4) ≠ 3 by decide), pair (show (2 : Fin 4) ≠ 3 by decide)] i

private theorem pairIndex_bijective : Function.Bijective pairIndex := by
  refine (Fintype.bijective_iff_injective_and_card pairIndex).mpr ⟨?_, ?_⟩
  · decide
  · rw [Sym2.card_subtype_not_diag, Fintype.card_fin, Fintype.card_fin]
    decide

private def permutePair (σ : Equiv.Perm (Fin 4)) : Pair (Fin 4) ≃ Pair (Fin 4) where
  toFun p := ⟨p.val.map σ, fun h => p.prop ((Sym2.isDiag_map σ.injective).mp h)⟩
  invFun p := ⟨p.val.map σ.symm, fun h => p.prop ((Sym2.isDiag_map σ.symm.injective).mp h)⟩
  left_inv p := by
    obtain ⟨⟨i, j⟩, _⟩ := p
    apply Subtype.ext
    change s(σ.symm (σ i), σ.symm (σ j)) = s(i, j)
    simp
  right_inv p := by
    obtain ⟨⟨i, j⟩, _⟩ := p
    apply Subtype.ext
    change s(σ (σ.symm i), σ (σ.symm j)) = s(i, j)
    simp

/-- Relabel the basis so that the coefficient of the first mixed product is nonzero. -/
private theorem mixed_relation [FiniteDimensional K A]
    (μ : A →ₗ[K] A →ₗ[K] A) (comm : ∀ x y, μ x y = μ y x)
    (hdim : Module.finrank K A = 4) :
    ∃ (B : Module.Basis (Fin 4) K A) (a b c d e f : K), a ≠ 0 ∧
      (a • μ (B 0) (B 1) + b • μ (B 0) (B 2) + c • μ (B 0) (B 3)) +
      (d • μ (B 1) (B 2) + e • μ (B 1) (B 3) + f • μ (B 2) (B 3)) = 0 := by
  let B₀ := Module.finBasisOfFinrankEq K A hdim
  have hdep : ¬ LinearIndependent K (pairValue B₀ μ comm) := by
    intro hi
    have h := hi.fintype_card_le_finrank
    rw [Sym2.card_subtype_not_diag, Fintype.card_fin, hdim] at h
    exact (by decide : ¬ Nat.choose 4 2 ≤ 4) h
  obtain ⟨coeff, hsum, ⟨⟨⟨i, j⟩, hij⟩, hne⟩⟩ :=
    Fintype.not_linearIndependent_iff.mp hdep
  have hij' : i ≠ j := Sym2.mk_isDiag_iff.not.mp hij
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (![0, 1] : Fin 2 → Fin 4) ![i, j]
    (Matrix.injective_pair_iff_ne.mpr (by decide)) (Matrix.injective_pair_iff_ne.mpr hij')
  have hi : σ 0 = i := hσ 0
  have hj : σ 1 = j := hσ 1
  let B := B₀.reindex σ.symm
  let E := (Equiv.ofBijective pairIndex pairIndex_bijective).trans (permutePair σ)
  have hvalue (p : Pair (Fin 4)) :
      pairValue B μ comm p = pairValue B₀ μ comm (permutePair σ p) := by
    obtain ⟨⟨l, m⟩, _⟩ := p
    change μ (B l) (B m) = μ (B₀ (σ l)) (B₀ (σ m))
    simp [B, Module.Basis.reindex_apply]
  have hrel : ∑ k : Fin 6, coeff (E k) • pairValue B μ comm (pairIndex k) = 0 := by
    rw [← hsum]
    apply Fintype.sum_equiv E
    intro k
    rw [hvalue]
    rfl
  have hfirst : coeff (E 0) ≠ 0 := by
    have he : E 0 = ⟨s(i, j), hij⟩ := by
      apply Subtype.ext
      change s(σ 0, σ 1) = s(i, j)
      rw [hi, hj]
    rwa [he]
  refine ⟨B, coeff (E 0), coeff (E 1), coeff (E 2), coeff (E 3), coeff (E 4),
    coeff (E 5), hfirst, ?_⟩
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hrel
  change coeff (E 0) • μ (B 0) (B 1) +
    (coeff (E 1) • μ (B 0) (B 2) +
    (coeff (E 2) • μ (B 0) (B 3) +
    (coeff (E 3) • μ (B 1) (B 2) +
    (coeff (E 4) • μ (B 1) (B 3) +
      coeff (E 5) • μ (B 2) (B 3))))) = 0 at hrel
  simpa only [add_assoc] using hrel

private theorem opposite_of_squares_zero [FiniteDimensional K A]
    (μ : A →ₗ[K] A →ₗ[K] A) (comm : ∀ x y, μ x y = μ y x)
    (hdim : Module.finrank K A = 4)
    (hproduct : ∀ x y, LinearIndependent K ![x, y] → μ x y ≠ 0)
    (hsq : ∀ x, μ x x = 0) :
    ∃ u v x y : A, LinearIndependent K (Sum.elim ![u, v] ![x, y]) ∧
      μ u x + μ v y = 0 := by
  obtain ⟨B, a, b, c, d, e, f, ha, hrel⟩ := mixed_relation μ comm hdim
  let x := B 0 + (d / a) • B 2 + (e / a) • B 3
  let y := a • B 1 + b • B 2 + c • B 3
  let g := f - ((d / a) * c + (e / a) * b)
  have hxy : LinearIndependent K ![x, y] := by
    apply LinearIndependent.pair_iff.mpr
    intro s t h
    have hs := congrArg (B.coord 0) h
    have ht := congrArg (B.coord 1) h
    exact ⟨by simpa [x, y, Module.Basis.coord_apply] using hs,
      (mul_eq_zero.mp (by simpa [x, y, Module.Basis.coord_apply, smul_eq_mul] using ht)).resolve_right ha⟩
  have hop : μ x y + g • μ (B 2) (B 3) = 0 := by
    calc
      _ = (a • μ (B 0) (B 1) + b • μ (B 0) (B 2) + c • μ (B 0) (B 3)) +
          (d • μ (B 1) (B 2) + e • μ (B 1) (B 3) + f • μ (B 2) (B 3)) := by
        simp only [x, y, g, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          hsq, smul_zero, add_zero, smul_add, smul_smul,
          mul_comm a (d / a), mul_comm a (e / a), mul_comm b (e / a), mul_comm c (d / a),
          div_mul_cancel₀ _ ha, comm (B 2) (B 1), comm (B 3) (B 1),
          comm (B 3) (B 2), sub_smul, add_smul]
        abel
      _ = 0 := hrel
  have hg : g ≠ 0 := fun hz => hproduct x y hxy (by simpa [hz] using hop)
  refine ⟨x, B 2, y, g • B 3, Fintype.linearIndependent_iff.mpr ?_, by simpa using hop⟩
  intro coeff hzero i
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hzero
  have h₀ : coeff (.inl 0) = 0 := by
    simpa [x, y, Module.Basis.coord_apply] using congrArg (B.coord 0) hzero
  have h₁ : coeff (.inr 0) = 0 := by
    have h : coeff (.inr 0) * a = 0 := by
      simpa [x, y, Module.Basis.coord_apply, smul_eq_mul] using congrArg (B.coord 1) hzero
    exact (mul_eq_zero.mp h).resolve_right ha
  have h₂ : coeff (.inl 1) = 0 := by
    simpa [h₀, h₁, Module.Basis.coord_apply] using congrArg (B.coord 2) hzero
  have h₃ : coeff (.inr 1) = 0 := by
    have h : coeff (.inr 1) * g = 0 := by
      simpa [h₀, h₁, Module.Basis.coord_apply, smul_eq_mul] using congrArg (B.coord 3) hzero
    exact (mul_eq_zero.mp h).resolve_right hg
  rcases i with i | i <;> fin_cases i <;> assumption

/-- A four-dimensional commutative bilinear algebra has an independent zero-product pair
or an independent quadruple whose two disjoint products sum to zero. -/
private theorem zero_or_opposite_products_four [FiniteDimensional K A]
    (μ : A →ₗ[K] A →ₗ[K] A) (comm : ∀ x y, μ x y = μ y x)
    (hdim : Module.finrank K A = 4) :
    (∃ x y : A, LinearIndependent K ![x, y] ∧ μ x y = 0) ∨
    (∃ u v x y : A, LinearIndependent K (Sum.elim ![u, v] ![x, y]) ∧
      μ u x + μ v y = 0) := by
  by_cases hz : ∃ x y : A, LinearIndependent K ![x, y] ∧ μ x y = 0
  · exact Or.inl hz
  have hproduct (x y : A) (h : LinearIndependent K ![x, y]) : μ x y ≠ 0 :=
    fun hzero => hz ⟨x, y, h, hzero⟩
  apply Or.inr
  by_cases hi : ∃ v, Function.Injective (μ v)
  · obtain ⟨v, hv⟩ := hi
    exact opposite_of_injective_multiplication μ hdim hproduct hv
  · exact opposite_of_squares_zero μ comm hdim hproduct
      (squares_zero_of_no_injective_multiplication μ hproduct hi)

/-- In dimension four, the evolution envelope uses at most nine coordinates. -/
private theorem evolutionEnvelopeFour [FiniteDimensional K A] (μ : A →ₗ[K] A →ₗ[K] A)
    (comm : ∀ x y, μ x y = μ y x) (hdim : Module.finrank K A = 4) :
    ∃ (I : Type) (_ : Fintype I)
      (ν : (I → K) →ₗ[K] (I → K) →ₗ[K] (I → K)) (f : A →ₗ[K] (I → K)),
      IsEvolutionAlgebra ν ∧ Function.Injective f ∧
        (∀ x y, f (μ x y) = ν (f x) (f y)) ∧
        Annihilator.square ν ≤ LinearMap.range f ∧ Module.finrank K (I → K) ≤ 9 := by
  have h : HasEnvelope μ (Module.finrank K A * (Module.finrank K A + 1) / 2 - 1) := by
    rcases zero_or_opposite_products_four μ comm hdim with ⟨x, y, hxy, hzero⟩ |
      ⟨u, v, x, y, hall, hop⟩
    · exact envelopeOfIndependentZero μ comm hxy hzero
    · exact envelopeOfIndependentOpposite μ comm hall hop
  rw [hdim] at h
  exact h

/-- Every commutative bilinear algebra of dimension at least four admits an evolution
envelope with dimension at most one below the triangular bound. -/
theorem result [FiniteDimensional K A] (μ : A →ₗ[K] A →ₗ[K] A)
    (comm : ∀ x y, μ x y = μ y x) {n : ℕ} (hdim : Module.finrank K A = n) (hn : 4 ≤ n) :
    ∃ (I : Type) (_ : Fintype I)
      (ν : (I → K) →ₗ[K] (I → K) →ₗ[K] (I → K)) (f : A →ₗ[K] (I → K)),
      IsEvolutionAlgebra ν ∧ Function.Injective f ∧
        (∀ x y, f (μ x y) = ν (f x) (f y)) ∧
        Annihilator.square ν ≤ LinearMap.range f ∧
        Module.finrank K (I → K) ≤ n * (n + 1) / 2 - 1 := by
  by_cases h : n = 4
  · rw [h] at hdim ⊢
    exact evolutionEnvelopeFour μ comm hdim
  · exact evolutionEnvelope μ comm hdim (by omega)

end D5.S3.QuadraticForms.EvolutionAlgebras.EvolutionEnvelopeBound
