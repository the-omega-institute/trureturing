/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/EvolutionEnvelopeBound
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/EvolutionEnvelopeBound
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Evolution envelopes save at least one dimension from the triangular bound in dimension at least five. -/

import D5.S3.QuadraticForms.EvolutionAlgebras.DerivationAnnihilatorObstruction
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import OmegaBuild.Commands

compile_only_with_mathlib

set_option autoImplicit false

open scoped BigOperators
open D5.S3.QuadraticForms.EvolutionAlgebras.DerivationAnnihilatorObstruction

/-!
# Evolution envelopes in dimension at least five

The coordinate construction follows Costoya, Fernández Ouaridi and Viruel, Theorem 3.5
(https://arxiv.org/html/2609.32784v1#S3.Thmtheorem5). A kernel relation among cross products
saves one coordinate and addresses Question 3.7 in dimensions at least five.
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
theorem result [FiniteDimensional K A] (μ : A →ₗ[K] A →ₗ[K] A)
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

end D5.S3.QuadraticForms.EvolutionAlgebras.EvolutionEnvelopeBound
