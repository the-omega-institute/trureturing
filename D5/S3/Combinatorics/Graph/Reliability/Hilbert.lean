/- GID: D5/S3/Combinatorics/Graph/Reliability/Hilbert
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Reliability/Hilbert
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The normalized reliability coefficients are bounded by the cographic quotient dimensions. -/

import D5.S3.Combinatorics.Graph.Reliability.ColumnShelling
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Triangular facet restrictions in the cographic quotient. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.Reliability

section Triangular

open Finset

variable {F K P Q : Type*} [LinearOrder F] [Fintype F] [Field K]
variable [CommRing P] [IsDomain P] [Algebra K P] [CommRing Q] [Algebra K Q]

/-- Facet restriction data for elimination in descending order. -/
structure RestrictionData where
  restrict : F → P →ₐ[K] P
  parameter : Q →ₐ[K] P
  generator : F → P
  earlier_zero : ∀ ⦃i j⦄, i < j → restrict j (generator i) = 0
  diagonal_ne_zero : ∀ i, restrict i (generator i) ≠ 0
  parameter_injective : ∀ i, Function.Injective ((restrict i).comp parameter)
  diagonal_division : ∀ i p, (∀ j, i < j → restrict j p = 0) →
    ∃ q, restrict i p = restrict i (generator i) * restrict i (parameter q)

namespace RestrictionData
variable (D : RestrictionData (F := F) (K := K) (P := P) (Q := Q))

private def IsExpansion (p : P) (c : F → Q) : Prop :=
  ∀ i, D.restrict i p = ∑ j, D.restrict i (D.generator j) * D.restrict i (D.parameter (c j))

omit [IsDomain P] in
private theorem exists_expansion (p : P) : ∃ c, D.IsExpansion p c := by
  classical
  suffices aux : ∀ s : Finset F, (∀ a ∈ s, ∀ b ∉ s, a < b) →
      ∀ p : P, (∀ i ∉ s, D.restrict i p = 0) →
        ∃ c : F → Q, ∀ i, D.restrict i p =
          ∑ j ∈ s, D.restrict i (D.generator j) * D.restrict i (D.parameter (c j)) by
    exact aux univ (by simp) p (by simp)
  intro s
  induction s using Finset.induction_on_max with
  | empty =>
      intro _ p hp
      exact ⟨fun _ => 0, fun i => by simpa using hp i (notMem_empty _)⟩
  | insert a s hmax ih =>
      intro hdown p hp
      have ha : a ∉ s := fun h => (lt_irrefl a) (hmax _ h)
      have hprev : ∀ j, a < j → D.restrict j p = 0 := by
        intro j h
        apply hp
        rw [mem_insert]
        exact fun hj => hj.elim (fun he => (lt_irrefl a) (he ▸ h))
          (fun hmem => (not_lt_of_ge h.le) (hmax j hmem))
      obtain ⟨q, hq⟩ := D.diagonal_division a p hprev
      have hdown' : ∀ b ∈ s, ∀ j ∉ s, b < j := by
        intro b hb j hj
        by_cases hja : j = a
        · exact hja ▸ hmax b hb
        · exact hdown b (mem_insert_of_mem hb) j (by simp [hja, hj])
      let p' := p - D.generator a * D.parameter q
      have hp' : ∀ j ∉ s, D.restrict j p' = 0 := by
        intro j hj
        by_cases hja : j = a
        · subst j
          simp only [p', map_sub, map_mul, hq, sub_self]
        · have hja' : j ∉ insert a s := by simp [hja, hj]
          have halt := hdown a (mem_insert_self ..) j hja'
          simp [p', hp j hja', D.earlier_zero halt]
      obtain ⟨c, hc⟩ := ih hdown' p' hp'
      refine ⟨Function.update c a q, fun i => ?_⟩
      rw [sum_insert ha, Function.update_self]
      have hcongr : (∑ j ∈ s, D.restrict i (D.generator j) *
          D.restrict i (D.parameter (Function.update c a q j))) =
          ∑ j ∈ s, D.restrict i (D.generator j) * D.restrict i (D.parameter (c j)) := by
        apply sum_congr rfl
        intro j hj
        simp [Function.update_of_ne (ne_of_mem_of_not_mem hj ha)]
      rw [hcongr, ← hc]
      simp [p']

private theorem expansion_unique {p : P} {c d : F → Q}
    (hc : D.IsExpansion p c) (hd : D.IsExpansion p d) : c = d := by
  classical
  by_contra h
  have hn : (univ.filter fun i => c i ≠ d i).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact ⟨i, by simp [hi]⟩
  obtain ⟨i, hi, hmax⟩ := (univ.filter fun i => c i ≠ d i).exists_max_image id hn
  have he : (∑ j, (D.restrict i (D.generator j) * D.restrict i (D.parameter (c j)) -
      D.restrict i (D.generator j) * D.restrict i (D.parameter (d j)))) = 0 := by
    rw [sum_sub_distrib, ← hc i, ← hd i, sub_self]
  rw [sum_eq_single i] at he
  · rw [← mul_sub, mul_eq_zero] at he
    have hz := he.resolve_left (D.diagonal_ne_zero i)
    exact (mem_filter.mp hi).2 (D.parameter_injective i (sub_eq_zero.mp hz))
  · intro j _ hji
    by_cases hij : i < j
    · have hj : ¬ c j ≠ d j := fun hne => (not_lt_of_ge
        (hmax j (mem_filter.mpr ⟨mem_univ _, hne⟩))) hij
      simp [not_ne_iff.mp hj]
    · have hji' := lt_of_le_of_ne (le_of_not_gt hij) hji
      simp [D.earlier_zero hji']
  · simp

noncomputable def expansion (p : P) : F → Q := (D.exists_expansion p).choose

omit [IsDomain P] in
private theorem expansion_spec (p : P) : D.IsExpansion p (D.expansion p) :=
  (D.exists_expansion p).choose_spec

private theorem expansion_eq_of_restrict_eq {p : P} {c : F → Q}
    (h : ∀ i, D.restrict i p = ∑ j, D.restrict i (D.generator j) *
      D.restrict i (D.parameter (c j))) : D.expansion p = c :=
  D.expansion_unique (D.expansion_spec p) h

private theorem expansion_zero_of_restrict_zero {p : P}
    (h : ∀ i, D.restrict i p = 0) : D.expansion p = 0 := by
  apply D.expansion_eq_of_restrict_eq
  intro i
  simp [h i]

private theorem expansion_parameter_mul (q : Q) (p : P) :
    D.expansion (D.parameter q * p) = fun j => q * D.expansion p j := by
  apply D.expansion_eq_of_restrict_eq
  intro i
  rw [map_mul, D.expansion_spec p i, mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [map_mul]
  ac_rfl

noncomputable def expansionLinear : P →ₗ[K] (F → Q) where
  toFun := D.expansion
  map_add' p r := by
    apply D.expansion_eq_of_restrict_eq
    intro i
    rw [map_add, D.expansion_spec p i, D.expansion_spec r i, ← sum_add_distrib]
    simp [mul_add]
  map_smul' k p := by
    apply D.expansion_eq_of_restrict_eq
    intro i
    rw [map_smul, D.expansion_spec p i, smul_sum]
    simp

private theorem expansion_generator (j : F) :
    D.expansion (D.generator j) = Pi.single j 1 := by
  classical
  apply D.expansion_eq_of_restrict_eq
  intro i
  rw [sum_eq_single j]
  · simp
  · intro l _ hlj
    simp [Pi.single_eq_of_ne hlj]
  · simp

end RestrictionData

end Triangular

section FacetPolynomials

open Finset Submodule Module MvPolynomial
open Finset.Colex

set_option maxHeartbeats 1000000

section Substitution

variable {K E I J : Type*} [Field K] [Fintype E] [Fintype I] [Fintype J]

private noncomputable def form : (E → K) →ₗ[K] MvPolynomial E K :=
  Fintype.linearCombination K X

private noncomputable def linearSubst (f : (E → K) →ₗ[K] I → K) :
    MvPolynomial E K →ₐ[K] MvPolynomial I K := by
  classical
  exact aeval fun e => form (f (Pi.single e 1))

private theorem linearSubst_form (f : (E → K) →ₗ[K] I → K) (r : E → K) :
    linearSubst f (form r) = form (f r) := by
  classical
  have hr : (∑ e : E, r e • Pi.single e (1 : K)) = r := by
    ext e
    simp [Pi.single_apply]
  conv_rhs => rw [← hr, map_sum, map_sum]
  simp only [form, Fintype.linearCombination_apply, map_sum, map_smul, linearSubst, aeval_X]

private theorem linearSubst_id :
    linearSubst (LinearMap.id : (E → K) →ₗ[K] E → K) = AlgHom.id K (MvPolynomial E K) := by
  classical
  ext e
  simp [linearSubst, form, Fintype.linearCombination_apply_single]

omit [Fintype E] in
private theorem linearSubst_comp (f : (E → K) →ₗ[K] I → K) (g : (I → K) →ₗ[K] J → K) :
    (linearSubst g).comp (linearSubst f) = linearSubst (g.comp f) := by
  classical
  ext1 e
  simp only [AlgHom.comp_apply, linearSubst, aeval_X, LinearMap.comp_apply]
  exact linearSubst_form g (f (Pi.single e 1))

noncomputable def parameterMap (v : E → I → K) : MvPolynomial I K →ₐ[K] MvPolynomial E K :=
  linearSubst (Matrix.vecMulLinear ((fun (i : I) (e : E) => v e i) : Matrix I E K))

private theorem parameterMap_X (v : E → I → K) (i : I) :
    parameterMap v (X i) = ∑ e, v e i • X e := by
  classical
  let M : Matrix I E K := fun j e => v e j
  have hm : M.vecMulLinear (Pi.single i 1) = fun e => v e i := by
    rw [Matrix.vecMulLinear_apply, Matrix.single_one_vecMul]
    rfl
  change linearSubst M.vecMulLinear (X i) = _
  simp only [linearSubst, aeval_X, hm, form, Fintype.linearCombination_apply]

private noncomputable def forgetOutside (B : Finset E) : MvPolynomial E K →ₐ[K] MvPolynomial B K := by
  classical
  exact aeval (fun e => if h : e ∈ B then X (⟨e, h⟩ : B) else 0)

private noncomputable def includeFacet (B : Finset E) : MvPolynomial B K →ₐ[K] MvPolynomial E K :=
  rename Subtype.val

noncomputable def restrictTo (B : Finset E) : MvPolynomial E K →ₐ[K] MvPolynomial E K :=
  (includeFacet B).comp (forgetOutside B)

omit [Fintype E] in
@[simp] private theorem restrictTo_X (B : Finset E) (e : E) :
    restrictTo B (X e : MvPolynomial E K) = (by classical exact if e ∈ B then X e else 0) := by
  classical
  by_cases he : e ∈ B <;> simp [restrictTo, forgetOutside, includeFacet, he]

omit [Fintype E] in
private theorem forget_include (B : Finset E) :
    (forgetOutside B : MvPolynomial E K →ₐ[K] MvPolynomial B K).comp (includeFacet B) =
      AlgHom.id K (MvPolynomial B K) := by
  classical
  ext e
  simp [includeFacet, forgetOutside, e.property]

private theorem forget_parameter (v : E → I → K) (B : Finset E) :
    (forgetOutside B).comp (parameterMap v) =
      linearSubst (Matrix.vecMulLinear ((fun (i : I) (e : B) => v e.1 i) : Matrix I B K)) := by
  classical
  ext1 i
  simp only [AlgHom.comp_apply, parameterMap_X, map_sum, map_smul, forgetOutside, aeval_X]
  have hparam := parameterMap_X (fun e : B => v e.1) i
  change _ = parameterMap (fun e : B => v e.1) (X i)
  rw [hparam]
  rw [← sum_subset (subset_univ B) (fun e _ he => by simp [he])]
  symm
  refine Finset.sum_bij (fun e _ => e.1) (fun e _ => e.2)
    (fun _ _ _ _ he => Subtype.ext he) ?_ (fun e _ => by simp [e.2])
  exact fun e he => ⟨⟨e, he⟩, mem_univ _, rfl⟩

private noncomputable def facetCoordinates (v : E → I → K) (B : Finset E)
    (hB : IsColumnBasis (K := K) v B) : (I → K) ≃ₗ[K] (B → K) := by
  classical
  let M : Matrix I B K := fun i e => v e.1 i
  have hcol : LinearIndependent K M.col := hB.1
  have hsurj : Function.Surjective M.vecMulLinear := hcol.vecMul_surjective
  let basis : Basis B K (I → K) := Basis.mk hB.1
    (by simpa [Set.image_eq_range] using hB.2.ge)
  have hcard : Fintype.card I = Fintype.card B := by
    rw [← finrank_fintype_fun_eq_card K (η := I), finrank_eq_card_basis basis]
  have hdim : finrank K (I → K) = finrank K (B → K) := by
    simpa only [finrank_fintype_fun_eq_card] using hcard
  exact LinearEquiv.ofBijective M.vecMulLinear
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj, hsurj⟩

private theorem forget_parameter_bijective (v : E → I → K) (B : Finset E)
    (hB : IsColumnBasis (K := K) v B) :
    Function.Bijective ((forgetOutside B).comp (parameterMap v)) := by
  rw [forget_parameter]
  let L := facetCoordinates v B hB
  change Function.Bijective (linearSubst L.toLinearMap)
  have hleft : (linearSubst L.symm.toLinearMap).comp (linearSubst L.toLinearMap) =
      AlgHom.id K (MvPolynomial I K) := by
    rw [linearSubst_comp, LinearEquiv.symm_comp, linearSubst_id]
  have hright : (linearSubst L.toLinearMap).comp (linearSubst L.symm.toLinearMap) =
      AlgHom.id K (MvPolynomial B K) := by
    rw [linearSubst_comp, LinearEquiv.comp_symm, linearSubst_id]
  have left : Function.LeftInverse (linearSubst L.symm.toLinearMap)
      (linearSubst L.toLinearMap) := fun x => DFunLike.congr_fun hleft x
  have right : Function.RightInverse (linearSubst L.symm.toLinearMap)
      (linearSubst L.toLinearMap) := fun x => DFunLike.congr_fun hright x
  exact ⟨left.injective, right.surjective⟩

private theorem restrict_parameter_injective (v : E → I → K) (B : Finset E)
    (hB : IsColumnBasis (K := K) v B) :
    Function.Injective ((restrictTo B).comp (parameterMap v)) := by
  intro p q hpq
  apply (forget_parameter_bijective v B hB).1
  have h := congrArg (forgetOutside B : MvPolynomial E K → MvPolynomial B K) hpq
  change ((forgetOutside B).comp (includeFacet B)) (forgetOutside B (parameterMap v p)) =
    ((forgetOutside B).comp (includeFacet B)) (forgetOutside B (parameterMap v q)) at h
  simpa only [forget_include, AlgHom.id_apply, AlgHom.comp_apply] using h

private theorem exists_parameter_of_restrict (v : E → I → K) (B : Finset E)
    (hB : IsColumnBasis (K := K) v B) (p : MvPolynomial E K) :
    ∃ q, restrictTo B (parameterMap v q) = restrictTo B p := by
  obtain ⟨q, hq⟩ := (forget_parameter_bijective v B hB).2 (forgetOutside B p)
  exact ⟨q, congrArg (includeFacet B) hq⟩

end Substitution

end FacetPolynomials

section FacetDivision

open Finset MvPolynomial
open Finset.Colex

variable {E I K : Type*} [LinearOrder E] [Field K] [Fintype E] [Fintype I]

noncomputable def faceMonomial (S : Finset E) : MvPolynomial E K := ∏ e ∈ S, X e

omit [Fintype E] in
private theorem restrict_faceMonomial (S B : Finset E) :
    restrictTo B (faceMonomial S : MvPolynomial E K) =
      if S ⊆ B then faceMonomial S else 0 := by
  classical
  unfold faceMonomial
  rw [map_prod]
  by_cases h : S ⊆ B
  · rw [ite_eq_left h]
    exact prod_congr rfl fun e he => by rw [restrictTo_X, ite_eq_left (h he)]
  · rw [ite_eq_right h]
    obtain ⟨e, he, heB⟩ := not_subset.mp h
    exact prod_eq_zero he (by rw [restrictTo_X, ite_eq_right heB])

omit [Fintype E] in
private theorem restrict_monomial (B : Finset E) (d : E →₀ ℕ) (r : K) :
    restrictTo B (monomial d r) = if d.support ⊆ B then monomial d r else 0 := by
  classical
  have heq : monomial d r = r • ∏ e ∈ d.support, (X e : MvPolynomial E K) ^ d e := by
    rw [prod_X_pow_eq_monomial, smul_monomial, smul_eq_mul, mul_one]
  rw [heq, map_smul, map_prod]
  simp_rw [map_pow, restrictTo_X]
  by_cases h : d.support ⊆ B
  · rw [ite_eq_left h]
    congr 1
    exact prod_congr rfl fun e he => by rw [ite_eq_left (h he)]
  · rw [ite_eq_right h]
    obtain ⟨e, he, heB⟩ := not_subset.mp h
    rw [prod_eq_zero he (by simp [heB, zero_pow (Finsupp.mem_support_iff.mp he)]), smul_zero]

omit [Fintype E] in
private theorem coeff_restrict_of_subset (B : Finset E) (d : E →₀ ℕ) (p : MvPolynomial E K)
    (hd : d.support ⊆ B) : (restrictTo B p).coeff d = p.coeff d := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum, coeff_sum, sum_eq_single d]
  · simp [restrict_monomial, hd, coeff_monomial]
  · intro e _ hed
    by_cases he : e.support ⊆ B <;> simp [restrict_monomial, he, coeff_monomial, hed]
  · intro hp
    rw [notMem_support_iff.mp hp]
    simp

omit [Fintype E] in
private theorem restrict_idempotent (B : Finset E) (p : MvPolynomial E K) :
    restrictTo B (restrictTo B p) = restrictTo B p := by
  have h : (restrictTo B : MvPolynomial E K →ₐ[K] MvPolynomial E K).comp (restrictTo B) =
      restrictTo B := by
    ext1 e
    by_cases he : e ∈ B <;> simp only [AlgHom.comp_apply, restrictTo_X, he, ite_true, ite_false, map_zero]
  exact DFunLike.congr_fun h p

omit [Fintype E] [LinearOrder E] in
private theorem faceMonomial_dvd_monomial {T : Finset E} {d : E →₀ ℕ}
    (hT : T ⊆ d.support) (r : K) : faceMonomial T ∣ monomial d r := by
  have hdiv : faceMonomial T ∣ monomial d (1 : K) := by
    rw [← prod_X_pow_eq_monomial]
    exact (prod_dvd_prod_of_dvd _ _ fun e he => dvd_pow_self _
      (Finsupp.mem_support_iff.mp (hT he))).trans
        (prod_dvd_prod_of_subset _ _ _ hT)
  rw [show monomial d r = C r * monomial d 1 by rw [C_mul_monomial, mul_one]]
  exact dvd_mul_of_dvd_right hdiv _

omit [Fintype E] [Fintype I] in
/-- A polynomial vanishing on all preceding facets restricts to a multiple
of the restriction-face monomial on the current facet. -/
private theorem faceMonomial_dvd_restrict (v : E → I → K) {B : Finset E}
    (hB : IsColumnBasis (K := K) v B) (p : MvPolynomial E K)
    (hp : ∀ A, IsColumnBasis (K := K) v A → toColex B < toColex A →
      restrictTo A p = 0) :
    faceMonomial (restriction (K := K) v B) ∣ restrictTo B p := by
  classical
  conv_rhs => rw [p.as_sum, map_sum]
  apply Finset.dvd_sum
  intro d hd
  rw [restrict_monomial]
  split_ifs with h
  · apply faceMonomial_dvd_monomial _ (p.coeff d)
    apply (first_basis_iff hB h).mpr
    intro A hA hlt hsub
    have hc := coeff_restrict_of_subset A d p hsub
    rw [hp A hA hlt] at hc
    exact (mem_support_iff.mp hd) hc.symm
  · exact dvd_zero _

abbrev ColumnFacet (v : E → I → K) := ↥(columnFacets (K := K) v)

noncomputable instance columnFacetOrder (v : E → I → K) : LinearOrder (ColumnFacet v) :=
  LinearOrder.lift' (fun B => toColex B.1) (fun _ _ h => Subtype.ext (toColex.injective h))

omit [Fintype I] in
private theorem columnFacet_lt_iff {v : E → I → K} {A B : ColumnFacet v} :
    @LT.lt _ (columnFacetOrder v).toLT A B ↔ toColex A.1 < toColex B.1 := Iff.rfl

noncomputable def facetRestrictionData (v : E → I → K) :
    RestrictionData (F := ColumnFacet v) (K := K) (P := MvPolynomial E K)
      (Q := MvPolynomial I K) where
  restrict B := restrictTo B.1
  parameter := parameterMap v
  generator B := faceMonomial (restriction (K := K) v B.1)
  earlier_zero := by
    intro B A hAB
    have hB := mem_columnFacets.mp B.2
    have hA := mem_columnFacets.mp A.2
    have hR := restriction_subset (K := K) v B.1
    have hnot := (first_basis_iff hB hR).mp (subset_refl _) A.1 hA
      (columnFacet_lt_iff.mp hAB)
    change restrictTo A.1 (faceMonomial (restriction (K := K) v B.1) : MvPolynomial E K) = 0
    rw [restrict_faceMonomial, ite_eq_right hnot]
  diagonal_ne_zero := by
    intro B
    change restrictTo B.1 (faceMonomial (restriction (K := K) v B.1) : MvPolynomial E K) ≠ 0
    rw [restrict_faceMonomial, ite_eq_left (restriction_subset (K := K) v B.1)]
    exact prod_ne_zero_iff.mpr fun e _ => X_ne_zero e
  parameter_injective B := restrict_parameter_injective v B.1 (mem_columnFacets.mp B.2)
  diagonal_division := by
    intro B p hp
    have hB := mem_columnFacets.mp B.2
    obtain ⟨g, hg⟩ := faceMonomial_dvd_restrict v hB p (fun A hA hlt =>
      hp ⟨A, mem_columnFacets.mpr hA⟩ (columnFacet_lt_iff.mpr hlt))
    obtain ⟨q, hq⟩ := exists_parameter_of_restrict v B.1 hB g
    refine ⟨q, ?_⟩
    have h := congrArg (restrictTo B.1 : MvPolynomial E K → MvPolynomial E K) hg
    rwa [restrict_idempotent, map_mul, ← hq] at h

end FacetDivision

section HilbertBound

open Finset Submodule Module MvPolynomial

set_option maxHeartbeats 1200000

variable {V E I : Type*} {G : Graph V E}
variable [Fintype (Edges G)] [Fintype I] [LinearOrder (Edges G)]

private noncomputable abbrev expansions (C : I → Finset (Edges G)) :=
  facetRestrictionData (cycleColumn C)

private noncomputable def constantExpansion (C : I → Finset (Edges G)) :
    EdgePolynomials G →ₗ[ZMod 2] ColumnFacet (cycleColumn C) → ZMod 2 where
  toFun p B := constantCoeff ((expansions C).expansion p B)
  map_add' p q := by
    change (fun B => constantCoeff ((expansions C).expansionLinear (p + q) B)) = _
    rw [map_add]
    funext B
    exact map_add _ _ _
  map_smul' k p := by
    change (fun B => constantCoeff ((expansions C).expansionLinear (k • p) B)) = _
    rw [map_smul]
    funext B
    exact constantCoeff_smul k _

private theorem constantExpansion_apply (C : I → Finset (Edges G)) (p : EdgePolynomials G)
    (B : ColumnFacet (cycleColumn C)) :
    constantExpansion C p B = constantCoeff ((expansions C).expansion p B) := rfl

private theorem constantExpansion_generator (C : I → Finset (Edges G))
    (D B : ColumnFacet (cycleColumn C)) :
    constantExpansion C ((expansions C).generator D) B = if B = D then 1 else 0 := by
  classical
  rw [constantExpansion_apply, RestrictionData.expansion_generator]
  by_cases h : B = D <;> simp [h]

private noncomputable def zeroExpansionIdeal (C : I → Finset (Edges G)) :
    Ideal (EdgePolynomials G) where
  carrier := {p | ∀ a : EdgePolynomials G, constantExpansion C (a * p) = 0}
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    intro a
    simp only [mul_add, map_add, hp a, hq a, add_zero]
  smul_mem' a p hp := by
    intro b
    change constantExpansion C (b * (a * p)) = 0
    rw [← mul_assoc]
    exact hp (b * a)

private theorem cutIdeal_le_zeroExpansionIdeal {C : I → Finset (Edges G)}
    (hC : IsBinaryCycleBasis C) (hG : G.toSimpleGraph.Connected) :
    cutIdeal G ≤ zeroExpansionIdeal C := by
  classical
  apply Ideal.span_le.mpr
  rintro p ⟨S, hS, rfl⟩
  intro a
  let D := expansions C
  apply funext
  intro B
  change constantCoeff (D.expansion (a * faceMonomial S) B) = 0
  have hz : D.expansion (a * faceMonomial S) = 0 := by
    apply D.expansion_zero_of_restrict_zero
    intro A
    have hA := (mem_columnFacets.mp A.2).1
    have hn : ¬ S ⊆ A.1 := fun hsub =>
      ((cycleColumns_independent_iff hG C hC.spans S).mp (hA.mono hsub)) hS
    have hR : restrictTo A.1 (faceMonomial S : EdgePolynomials G) = 0 := by
      rw [restrict_faceMonomial, ite_eq_right hn]
    rw [map_mul]
    change restrictTo A.1 a * restrictTo A.1 (faceMonomial S) = 0
    rw [hR, mul_zero]
  rw [hz]
  exact map_zero _

omit [LinearOrder (Edges G)] in
private theorem simpleCycle_lift {C : I → Finset (Edges G)} (hC : IsBinaryCycleBasis C)
    {S : Finset (Edges G)} (hS : IsSimpleCycle G S) :
    ∃ q : MvPolynomial I (ZMod 2), constantCoeff q = 0 ∧
      parameterMap (cycleColumn C) q = ∑ e ∈ S, (X e : EdgePolynomials G) := by
  classical
  have hmem : cycleIndicator S ∈ span (ZMod 2) (Set.range fun j => cycleIndicator (C j)) := by
    rw [hC.spans]
    exact subset_span ⟨S, hS, rfl⟩
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hmem
  refine ⟨∑ i, r i • X i, by simp, ?_⟩
  simp only [map_sum, map_smul, parameterMap_X, Finset.smul_sum]
  rw [sum_comm]
  have hcoeff (e : Edges G) : ∑ i, r i * cycleColumn C e i = cycleIndicator S e := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cycleColumn] using congrFun hr e
  simp only [smul_smul, ← Finset.sum_smul, hcoeff, cycleIndicator,
    ite_smul, one_smul, zero_smul, ← Finset.sum_filter, Finset.filter_mem_eq_inter, univ_inter]

private theorem cycleIdeal_le_zeroExpansionIdeal {C : I → Finset (Edges G)}
    (hC : IsBinaryCycleBasis C) : cycleIdeal G ≤ zeroExpansionIdeal C := by
  classical
  apply Ideal.span_le.mpr
  rintro p ⟨S, hS, rfl⟩
  intro a
  obtain ⟨q, hq, heq⟩ := simpleCycle_lift hC hS
  apply funext
  intro B
  change constantCoeff ((expansions C).expansion (a * _) B) = 0
  rw [← heq, mul_comm a]
  change constantCoeff ((expansions C).expansion ((expansions C).parameter q * a) B) = 0
  rw [RestrictionData.expansion_parameter_mul]
  simp [hq]

private theorem constantExpansion_eq_zero_of_mem {C : I → Finset (Edges G)}
    (hC : IsBinaryCycleBasis C) (hG : G.toSimpleGraph.Connected)
    {p : EdgePolynomials G} (hp : p ∈ cutIdeal G ⊔ cycleIdeal G) :
    constantExpansion C p = 0 := by
  have h : p ∈ zeroExpansionIdeal C :=
    (sup_le (cutIdeal_le_zeroExpansionIdeal hC hG) (cycleIdeal_le_zeroExpansionIdeal hC)) hp
  simpa only [one_mul] using h (1 : EdgePolynomials G)

/-- The restriction-face squarefree monomials stay independent in the actual graph quotient. -/
private theorem restrictionMonomials_independent {C : I → Finset (Edges G)}
    (hC : IsBinaryCycleBasis C) (hG : G.toSimpleGraph.Connected) :
    LinearIndependent (ZMod 2) (fun B : ColumnFacet (cycleColumn C) =>
      ∏ e ∈ restriction (K := ZMod 2) (cycleColumn C) B.1, edgeVariable G e) := by
  classical
  let D := expansions C
  rw [Fintype.linearIndependent_iff]
  intro r hr B
  let p := ∑ A, r A • D.generator A
  have hp : p ∈ cutIdeal G ⊔ cycleIdeal G := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Ideal.Quotient.mkₐ (ZMod 2) (cutIdeal G ⊔ cycleIdeal G) p = 0
    have hg (A : ColumnFacet (cycleColumn C)) :
        Ideal.Quotient.mkₐ (ZMod 2) (cutIdeal G ⊔ cycleIdeal G) (D.generator A) =
          ∏ e ∈ restriction (K := ZMod 2) (cycleColumn C) A.1, edgeVariable G e := by
      change Ideal.Quotient.mkₐ (ZMod 2) (cutIdeal G ⊔ cycleIdeal G)
        (∏ e ∈ restriction (K := ZMod 2) (cycleColumn C) A.1, X e) = _
      rw [map_prod]
      rfl
    simpa only [p, map_sum, map_smul, hg] using hr
  have hz := congrFun (constantExpansion_eq_zero_of_mem hC hG hp) B
  change (constantExpansion C (∑ A, r A • D.generator A)) B = 0 at hz
  rw [map_sum, Finset.sum_apply, sum_eq_single B] at hz
  · rw [map_smul, Pi.smul_apply] at hz
    change r B • constantExpansion C ((expansions C).generator B) B = 0 at hz
    rwa [constantExpansion_generator C B B, ite_eq_left rfl, smul_eq_mul, mul_one] at hz
  · intro A _ hAB
    rw [map_smul, Pi.smul_apply]
    change r A • constantExpansion C ((expansions C).generator A) B = 0
    rw [constantExpansion_generator C A B, ite_eq_right hAB.symm, smul_zero]
  · simp

omit [LinearOrder (Edges G)] in
private theorem finite_degreePiece {C : I → Finset (Edges G)}
    (hC : IsBinaryCycleBasis C) (hG : G.toSimpleGraph.Connected) (n : ℕ) :
    Module.Finite (ZMod 2) (degreePiece G n) := by
  classical
  rw [degreePiece_eq_deletableSquarefreePiece C hC.simple
    (independentDeletableColumns hC hG) n, deletableSquarefreePiece]
  apply Module.Finite.span_of_finite
  have hfinite : (Set.range (fun S : Finset (Edges G) =>
      ∏ e ∈ S, edgeVariable G e)).Finite := Set.finite_range _
  exact hfinite.subset (by rintro _ ⟨S, _, _, rfl⟩; exact ⟨S, rfl⟩)

variable [Fintype (Vertices G)]

/-- The direction of the Hilbert bridge needed for an upper reliability bound. -/
theorem reliabilityH_coeff_le_finrank {C : I → Finset (Edges G)}
    (hC : IsBinaryCycleBasis C) (hG : G.toSimpleGraph.Connected) (n : ℕ) :
    (reliabilityH G).coeff n ≤ (finrank (ZMod 2) (degreePiece G n) : ℤ) := by
  classical
  let F := (columnFacets (K := ZMod 2) (cycleColumn C)).filter
    (fun B => (restriction (K := ZMod 2) (cycleColumn C) B).card = n)
  let embed : F ↪ ColumnFacet (cycleColumn C) :=
    ⟨fun B => ⟨B.1, (mem_filter.mp B.2).1⟩, fun _ _ he => Subtype.ext
      (congrArg (fun A : ColumnFacet (cycleColumn C) => A.1) he)⟩
  let v (B : F) : degreePiece G n := ⟨_, (mem_filter.mp B.2).2 ▸
    prod_edgeVariable_mem_degreePiece G (restriction (K := ZMod 2) (cycleColumn C) B.1)⟩
  have hv : LinearIndependent (ZMod 2) v :=
    ((restrictionMonomials_independent hC hG).comp _ embed.injective).of_comp
      (Submodule.subtype (degreePiece G n))
  have : Module.Finite (ZMod 2) (degreePiece G n) := finite_degreePiece hC hG n
  rw [reliabilityH_coeff_eq_card_restrictions hC hG n]
  exact Int.ofNat_le.mpr (by simpa only [Fintype.card_coe] using hv.fintype_card_le_finrank)

end HilbertBound

end D5.S3.Combinatorics.Graph.Reliability
