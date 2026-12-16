/- GID: D5/S3/Combinatorics/Graph/Polynomials/Mizukai/OpenComparison
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Polynomials/Mizukai/OpenComparison
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Algebra.Algebra.Equiv, mathlib/module/Mathlib.Data.Finset.Image, mathlib/module/Mathlib.LinearAlgebra.Basis.Basic, mathlib/module/Mathlib.LinearAlgebra.Dimension.Finrank, mathlib/module/Mathlib.RingTheory.MvPolynomial.Ideal]
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Graph/Polynomials/Mizukai/OpenComparison.mizukai_open_comparison; instance=D5/S3/Combinatorics/Graph/Polynomials/Mizukai/GraphCertificates.gCertificate
   digest: Mizukai's open comparison problem. -/

import D5.S3.Combinatorics.Graph.Polynomials.Mizukai.GraphCertificates
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! # Mizukai's open comparison problem -/

/-! Unelaborated scratch proof of invariance under an arbitrary bigraded
algebra equivalence. The homogeneous pieces are submodules of the algebra. -/

namespace MizukaiCertificate

private abbrev Degree := ℕ × ℕ

section

variable {K A B : Type*} [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]

private def annihilated (V T : Submodule K A) : Set A :=
  {v | v ∈ V ∧ ∃ w ∈ T, w ≠ 0 ∧ v * w = 0}

private def kernelSpan (P : Degree → Submodule K A) : Submodule K A :=
  Submodule.span K (annihilated (P (1, 1)) (P (2, 3)))

private noncomputable def kernelSpanDim (P : Degree → Submodule K A) : ℕ :=
  Module.finrank K (kernelSpan P)

private def PreservesBigrading (e : A ≃ₐ[K] B)
    (P : Degree → Submodule K A) (Q : Degree → Submodule K B) : Prop :=
  ∀ d, (P d).map e.toLinearEquiv.toLinearMap = Q d

private theorem kernelSpanDim_eq
    (P : Degree → Submodule K A) (Q : Degree → Submodule K B)
    (e : A ≃ₐ[K] B) (he : PreservesBigrading e P Q) :
    kernelSpanDim P = kernelSpanDim Q := by
  let E := e.toLinearEquiv
  have forward (d : Degree) (x : A) : e x ∈ Q d ↔ x ∈ P d := by
    rw [← he d]
    change E x ∈ (P d).map E.toLinearMap ↔ x ∈ P d
    rw [Submodule.mem_map_equiv, E.symm_apply_apply]
  have backward (d : Degree) (y : B) : e.symm y ∈ P d ↔ y ∈ Q d := by
    simpa only [e.apply_symm_apply] using (forward d (e.symm y)).symm
  have himage :
      (fun x => e x) '' annihilated (P (1, 1)) (P (2, 3)) =
        annihilated (Q (1, 1)) (Q (2, 3)) := by
    apply Set.ext
    intro y
    constructor
    · rintro ⟨x, ⟨hx, w, hw, hw0, hmul⟩, rfl⟩
      refine ⟨(forward _ _).2 hx, e w, (forward _ _).2 hw, ?_, ?_⟩
      · intro h
        apply hw0
        exact e.injective (h.trans (map_zero e).symm)
      · rw [← map_mul, hmul, map_zero]
    · rintro ⟨hy, w, hw, hw0, hmul⟩
      refine ⟨e.symm y, ⟨(backward _ _).2 hy, e.symm w, (backward _ _).2 hw, ?_, ?_⟩,
        e.apply_symm_apply y⟩
      · intro h
        apply hw0
        exact e.symm.injective (h.trans (map_zero e.symm).symm)
      · rw [← map_mul, hmul, map_zero]
  have hmap : (kernelSpan P).map E.toLinearMap = kernelSpan Q := by
    unfold kernelSpan
    rw [Submodule.map_span]
    exact congrArg (Submodule.span K) himage
  exact (E.ofSubmodules _ _ hmap).finrank_eq

end

end MizukaiCertificate

open scoped BigOperators

namespace MizukaiCertificate

noncomputable section

/-- Subsets in a given rank/edge-count bidegree. -/
private abbrev SubsetsOfDegree {E : Type*} (rank : Finset E → ℕ) (d : Degree) :=
  {S : Finset E // rank S = d.1 ∧ S.card = d.2}

variable {K A B E F : Type*} [Field K]
variable [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
variable [Ring A] [Algebra K A] [Ring B] [Algebra K B]

/-- Lemma 9.2 on these three pieces, in its subset bases. -/
private structure SubsetPresentation (rank : Finset E → ℕ) (P : Degree → Submodule K A) where
  edges : Module.Basis (SubsetsOfDegree rank (1, 1)) K (P (1, 1))
  triples : Module.Basis (SubsetsOfDegree rank (2, 3)) K (P (2, 3))
  outputs : Module.Basis (SubsetsOfDegree rank (3, 4)) K (P (3, 4))
  mul_basis (S T) :
    (edges S : A) * (triples T : A) =
      if h : Disjoint S.val T.val ∧ rank (S.val ∪ T.val) = 3 then
        (outputs ⟨S.val ∪ T.val, h.2,
          (Finset.card_union_of_disjoint h.1).trans (congrArg₂ (· + ·) S.prop.2 T.prop.2)⟩ : A)
      else 0

/-- The coordinate of the restricted product at a rank-three four-edge subset.
The output index already enforces the union's rank. -/
private def subsetMul (rank : Finset E → ℕ)
    (a : SubsetsOfDegree rank (1, 1) → K) (b : SubsetsOfDegree rank (2, 3) → K) :
    SubsetsOfDegree rank (3, 4) → K :=
  fun U => ∑ S, ∑ T, if Disjoint S.val T.val ∧ S.val ∪ T.val = U.val then a S * b T else 0

/-- The span of the left vectors killed by some nonzero right vector. -/
private def coordinateKernelSpan (K : Type*) [Field K] (rank : Finset E → ℕ) :
    Submodule K (SubsetsOfDegree rank (1, 1) → K) :=
  Submodule.span K {a | ∃ b, b ≠ 0 ∧ subsetMul rank a b = 0}

/-- Restrict the algebra equivalence to a homogeneous piece and express it in the two bases. -/
private def coordinateTransport {r : Finset E → ℕ} {s : Finset F → ℕ}
    {P : Degree → Submodule K A} {Q : Degree → Submodule K B} {d : Degree}
    (e : A ≃ₐ[K] B) (he : PreservesBigrading e P Q)
    (source : Module.Basis (SubsetsOfDegree r d) K (P d))
    (target : Module.Basis (SubsetsOfDegree s d) K (Q d)) :
    (SubsetsOfDegree r d → K) ≃ₗ[K] (SubsetsOfDegree s d → K) :=
  (source.equivFun.symm.trans (e.toLinearEquiv.ofSubmodules _ _ (he d))).trans target.equivFun

variable {r : Finset E → ℕ} {s : Finset F → ℕ}
variable {P : Degree → Submodule K A} {Q : Degree → Submodule K B}

omit [DecidableEq E] [DecidableEq F] in
private theorem decode_transport {d : Degree}
    (e : A ≃ₐ[K] B) (he : PreservesBigrading e P Q)
    (source : Module.Basis (SubsetsOfDegree r d) K (P d))
    (target : Module.Basis (SubsetsOfDegree s d) K (Q d))
    (a : SubsetsOfDegree r d → K) :
    (target.equivFun.symm (coordinateTransport e he source target a) : B) =
      e (source.equivFun.symm a : A) := by
  simp only [coordinateTransport, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.ofSubmodules_apply, AlgEquiv.coe_toLinearEquiv]

private theorem decode_subsetMul (c : SubsetPresentation r P)
    (a : SubsetsOfDegree r (1, 1) → K) (b : SubsetsOfDegree r (2, 3) → K) :
    (c.outputs.equivFun.symm (subsetMul r a b) : A) =
      (c.edges.equivFun.symm a : A) * (c.triples.equivFun.symm b : A) := by
  classical
  let term := fun (S : SubsetsOfDegree r (1, 1)) (T : SubsetsOfDegree r (2, 3)) =>
    if h : Disjoint S.val T.val ∧ r (S.val ∪ T.val) = 3 then
      c.outputs ⟨S.val ∪ T.val, h.2,
        (Finset.card_union_of_disjoint h.1).trans (congrArg₂ (· + ·) S.prop.2 T.prop.2)⟩
    else 0
  have hterm (S T U) :
      c.outputs.equivFun (term S T) U =
        if Disjoint S.val T.val ∧ S.val ∪ T.val = U.val then 1 else 0 := by
    by_cases h : Disjoint S.val T.val ∧ r (S.val ∪ T.val) = 3
    · simp [term, h, Module.Basis.equivFun_self, Subtype.ext_iff]
    · have hmiss : ¬ (Disjoint S.val T.val ∧ S.val ∪ T.val = U.val) :=
        fun hu => h ⟨hu.1, hu.2 ▸ U.prop.1⟩
      simp [term, h, hmiss]
  have hcoords :
      c.outputs.equivFun (∑ S, ∑ T, (a S * b T) • term S T) = subsetMul r a b := by
    funext U
    simp only [subsetMul, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hterm]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
    split <;> simp
  rw [← hcoords, LinearEquiv.symm_apply_apply]
  simp only [Module.Basis.equivFun_symm_apply, Submodule.coe_sum, Submodule.coe_smul]
  simp_rw [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    smul_smul]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
  rw [c.mul_basis]
  congr 1
  unfold term
  split <;> simp_all

private theorem coordinateKernelSpan_finrank (c : SubsetPresentation r P) :
    Module.finrank K (coordinateKernelSpan K r) = kernelSpanDim P := by
  let f := (P (1, 1)).subtype.comp c.edges.equivFun.symm.toLinearMap
  let g := (P (2, 3)).subtype.comp c.triples.equivFun.symm.toLinearMap
  have hf : Function.Injective f := Subtype.val_injective.comp c.edges.equivFun.symm.injective
  have hg : Function.Injective g := Subtype.val_injective.comp c.triples.equivFun.symm.injective
  have zero_iff (a b) : subsetMul r a b = 0 ↔ f a * g b = 0 := by
    change _ ↔ (c.edges.equivFun.symm a : A) * (c.triples.equivFun.symm b : A) = 0
    rw [← decode_subsetMul c]
    change _ ↔ (P (3, 4)).subtype (c.outputs.equivFun.symm (subsetMul r a b)) = 0
    rw [(P (3, 4)).subtype.map_eq_zero_iff Subtype.val_injective,
      c.outputs.equivFun.symm.map_eq_zero_iff]
  have himage :
      f '' {a | ∃ b, b ≠ 0 ∧ subsetMul r a b = 0} = annihilated (P (1, 1)) (P (2, 3)) := by
    ext v
    constructor
    · rintro ⟨a, ⟨b, hb, hab⟩, rfl⟩
      exact ⟨(c.edges.equivFun.symm a).prop, g b,
        (c.triples.equivFun.symm b).prop, fun hz => hb ((g.map_eq_zero_iff hg).mp hz),
        (zero_iff a b).mp hab⟩
    · rintro ⟨hv, w, hw, hw0, hvw⟩
      refine ⟨c.edges.equivFun ⟨v, hv⟩, ⟨c.triples.equivFun ⟨w, hw⟩, ?_, ?_⟩, ?_⟩
      · intro hz
        apply hw0
        have hwg : g (c.triples.equivFun ⟨w, hw⟩) = w := by simp [g]
        rw [hz, map_zero] at hwg
        exact hwg.symm
      · apply (zero_iff _ _).mpr
        simpa [f, g] using hvw
      · simp [f]
  have hmap : (coordinateKernelSpan K r).map f = kernelSpan P := by
    rw [coordinateKernelSpan, Submodule.map_span, himage, kernelSpan]
  unfold kernelSpanDim
  rw [← hmap]
  exact (Submodule.equivMapOfInjective f hf _).finrank_eq

/-- The subset-coordinate product intertwines the three restrictions of any
bigraded algebra equivalence. Its coordinate kernel-span dimensions are the
ambient dimensions used by `kernelSpanDim_eq`. -/
private theorem subsetMultiplication_transport (source : SubsetPresentation r P)
    (target : SubsetPresentation s Q) (e : A ≃ₐ[K] B) (he : PreservesBigrading e P Q) :
    (∀ a b, coordinateTransport e he source.outputs target.outputs (subsetMul r a b) =
      subsetMul s (coordinateTransport e he source.edges target.edges a)
        (coordinateTransport e he source.triples target.triples b)) ∧
    Module.finrank K (coordinateKernelSpan K r) = Module.finrank K (coordinateKernelSpan K s) := by
  constructor
  · intro a b
    apply (Subtype.val_injective.comp target.outputs.equivFun.symm.injective)
    change (target.outputs.equivFun.symm _ : B) = (target.outputs.equivFun.symm _ : B)
    rw [decode_transport, decode_subsetMul source, decode_subsetMul target,
      decode_transport, decode_transport, map_mul]
  · rw [coordinateKernelSpan_finrank source, coordinateKernelSpan_finrank target]
    exact kernelSpanDim_eq P Q e he

end
end MizukaiCertificate

open scoped BigOperators

namespace MizukaiCompose

open MizukaiCertificate (SubsetsOfDegree subsetMul coordinateKernelSpan)

variable {rank : Finset Label → ℕ} {ts : Finset (Finset Label)}

private def edgeIndex (c : TriangleCertificate rank ts) (i : Label) :
    SubsetsOfDegree rank (1, 1) := ⟨{i}, c.singleton i, Finset.card_singleton i⟩

private theorem edgeIndex_injective (c : TriangleCertificate rank ts) :
    Function.Injective (edgeIndex c) := by
  intro i j h
  simpa [edgeIndex] using congrArg Subtype.val h

private theorem edgeIndex_surjective (c : TriangleCertificate rank ts) :
    Function.Surjective (edgeIndex c) := by
  intro S
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp S.prop.2
  exact ⟨i, Subtype.ext hi.symm⟩

private def outputIndex (c : TriangleCertificate rank ts)
    (T : SubsetsOfDegree rank (2, 3)) (i : Label) (hi : i ∉ T.val) :
    SubsetsOfDegree rank (3, 4) :=
  ⟨insert i T.val, c.insert_rank T.val ((c.triples _).mp T.prop) i hi,
    (Finset.card_insert_of_notMem hi).trans (congrArg (· + 1) T.prop.2)⟩

variable {K : Type*} [Field K]

private theorem subsetMul_at_output (c : TriangleCertificate rank ts)
    (a : SubsetsOfDegree rank (1, 1) → K) (b : SubsetsOfDegree rank (2, 3) → K)
    (T : SubsetsOfDegree rank (2, 3)) (i : Label) (hi : i ∉ T.val) :
    subsetMul rank a b (outputIndex c T i hi) = a (edgeIndex c i) * b T := by
  classical
  let U := outputIndex c T i hi
  have unique {S : SubsetsOfDegree rank (1, 1)} {R : SubsetsOfDegree rank (2, 3)}
      (h : Disjoint S.val R.val ∧ S.val ∪ R.val = U.val) :
      S = edgeIndex c i ∧ R = T := by
    obtain ⟨j, rfl⟩ := edgeIndex_surjective c S
    have hj : j ∉ R.val := Finset.disjoint_singleton_left.mp h.1
    have heq : insert j R.val = insert i T.val := by
      simpa only [U, outputIndex, edgeIndex, Finset.singleton_union] using h.2
    obtain ⟨rfl, hR⟩ := c.unique _ ((c.triples _).mp R.prop) _ ((c.triples _).mp T.prop)
      _ _ hj hi heq
    exact ⟨rfl, Subtype.ext hR⟩
  change subsetMul rank a b U = _
  unfold subsetMul
  rw [Finset.sum_eq_single (edgeIndex c i)]
  · rw [Finset.sum_eq_single T]
    · simp [edgeIndex, U, outputIndex, hi]
    · intro R _ hR
      rw [ite_eq_right (fun h => hR (unique h).2)]
    · simp
  · intro S _ hS
    exact Finset.sum_eq_zero fun R _ => ite_eq_right (fun h => hS (unique h).1)
  · simp

private theorem basis_mem_kernel (c : TriangleCertificate rank ts)
    (i : Label) (hi : i ∈ covered ts) :
    Pi.single (edgeIndex c i) (1 : K) ∈ coordinateKernelSpan K rank := by
  classical
  obtain ⟨T, hT, hi⟩ := Finset.mem_biUnion.mp hi
  change i ∈ T at hi
  let t : SubsetsOfDegree rank (2, 3) := ⟨T, (c.triples T).mpr hT⟩
  apply Submodule.subset_span
  refine ⟨Pi.single t 1, ?_, ?_⟩
  · intro h
    have := congrFun h t
    simp at this
  · funext U
    simp only [subsetMul, Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro S _
    apply Finset.sum_eq_zero
    intro R _
    by_cases hS : S = edgeIndex c i
    · subst S
      by_cases hR : R = t
      · subst R
        simp [edgeIndex, t, hi]
      · simp [Pi.single_eq_of_ne hR]
    · simp [Pi.single_eq_of_ne hS]

private theorem vanishes_outside (c : TriangleCertificate rank ts)
    {a : SubsetsOfDegree rank (1, 1) → K}
    (ha : ∃ b, b ≠ 0 ∧ subsetMul rank a b = 0)
    (i : Label) (hi : i ∉ covered ts) : a (edgeIndex c i) = 0 := by
  classical
  obtain ⟨b, hb, hab⟩ := ha
  obtain ⟨T, hT⟩ : ∃ T, b T ≠ 0 := by
    by_contra! hz
    exact hb (funext hz)
  have hn : i ∉ T.val := fun h => hi (Finset.mem_biUnion.mpr
    ⟨T.val, (c.triples _).mp T.prop, h⟩)
  have hz := congrFun hab (outputIndex c T i hn)
  rw [subsetMul_at_output c a b T i hn] at hz
  exact (mul_eq_zero.mp hz).resolve_right hT

private theorem coordinateKernelSpan_finrank (c : TriangleCertificate rank ts) :
    Module.finrank K (coordinateKernelSpan K rank) = (covered ts).card := by
  classical
  let b := Pi.basisFun K (SubsetsOfDegree rank (1, 1))
  let v (i : ↥(covered ts)) : SubsetsOfDegree rank (1, 1) → K := b (edgeIndex c i.val)
  have hv : LinearIndependent K v :=
    b.linearIndependent.comp (fun i : ↥(covered ts) => edgeIndex c i.val)
      ((edgeIndex_injective c).comp Subtype.val_injective)
  have heq : coordinateKernelSpan K rank = Submodule.span K (Set.range v) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro a ha
      rw [← b.sum_repr a]
      apply Submodule.sum_mem
      intro S _
      obtain ⟨i, rfl⟩ := edgeIndex_surjective c S
      by_cases hi : i ∈ covered ts
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      · have hz : b.repr a (edgeIndex c i) = 0 := by
          simpa [b] using vanishes_outside c ha i hi
        simp [hz]
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      simpa [v, b, Pi.basisFun_apply] using (basis_mem_kernel (K := K) c i.val i.prop)
  rw [heq, finrank_span_eq_card hv, Fintype.card_coe]

end MizukaiCompose

namespace MizukaiCompose

open MizukaiCertificate
open MizukaiNegami (graphNegami state)

private abbrev G := state (sym gExtra) Finset.univ
private abbrev H := state (sym hExtra) Finset.univ

private theorem graph_negami_equal : graphNegami G = graphNegami H :=
  MizukaiNegami.graph_negami_eq

private theorem finite_kernel_dimensions (K : Type*) [Field K] :
    Module.finrank K (coordinateKernelSpan K (graphRank gExtra)) = 11 ∧
    Module.finrank K (coordinateKernelSpan K (graphRank hExtra)) = 12 :=
  ⟨(coordinateKernelSpan_finrank gCertificate).trans gCovered,
    (coordinateKernelSpan_finrank hCertificate).trans hCovered⟩

/-- The obstruction in any two realizations of the three pieces of Lemma 9.2. -/
private theorem no_bigraded_equiv_of_presentations
    {K A B : Type*} [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    {P : Degree → Submodule K A} {Q : Degree → Submodule K B}
    (source : SubsetPresentation (graphRank gExtra) P)
    (target : SubsetPresentation (graphRank hExtra) Q) :
    ¬ ∃ e : A ≃ₐ[K] B, PreservesBigrading e P Q := by
  rintro ⟨e, he⟩
  have h := (subsetMultiplication_transport source target e he).2
  rw [(finite_kernel_dimensions K).1, (finite_kernel_dimensions K).2] at h
  omega

end MizukaiCompose

open scoped BigOperators
namespace MizukaiCompose

/-- The subset-basis model of Mizukai's rank-filtered algebra (N(G)). -/
private def NegamiAlgebra (K : Type*) [Field K] (_extra : Endpoints) := Finset Label →₀ K

namespace NegamiAlgebra

variable {K : Type*} [Field K] {extra : Endpoints}

private noncomputable instance : AddCommGroup (NegamiAlgebra K extra) :=
  inferInstanceAs (AddCommGroup (Finset Label →₀ K))

private noncomputable instance : Module K (NegamiAlgebra K extra) :=
  inferInstanceAs (Module K (Finset Label →₀ K))

private noncomputable def basis : Module.Basis (Finset Label) K (NegamiAlgebra K extra) :=
  Finsupp.basisSingleOne

/-- The product of two subset basis vectors in Lemma 9.2. -/
private noncomputable def basisProduct (S T : Finset Label) : NegamiAlgebra K extra := by
  classical
  exact if Disjoint S T ∧ graphRank extra (S ∪ T) = graphRank extra S + graphRank extra T
    then basis (S ∪ T) else 0

private noncomputable def mulLinear :
    NegamiAlgebra K extra →ₗ[K] NegamiAlgebra K extra →ₗ[K] NegamiAlgebra K extra :=
  basis.constr K fun S => basis.constr K (basisProduct S)

@[simp] private theorem mulLinear_basis (S T : Finset Label) :
    mulLinear (basis (K := K) (extra := extra) S) (basis T) = basisProduct S T := by
  simp [mulLinear]

private theorem basis_induction {P : NegamiAlgebra K extra → Prop} (a : NegamiAlgebra K extra)
    (hz : P 0) (ha : ∀ x y, P x → P y → P (x + y))
    (hs : ∀ (c : K) (S : Finset Label), P (c • basis S)) : P a := by
  classical
  rw [← basis.sum_repr a]
  exact Finset.sum_induction _ _ (@ha) hz fun S _ => hs _ S

private theorem mulLinear_comm (a b : NegamiAlgebra K extra) :
    mulLinear a b = mulLinear b a := by
  apply basis_induction a
  · simp
  · intro x y hx hy
    simp only [map_add, LinearMap.add_apply, hx, hy]
  · intro r S
    apply basis_induction b
    · simp
    · intro x y hx hy
      simp only [map_add, LinearMap.add_apply, hx, hy]
    · intro s T
      simp only [map_smul, LinearMap.smul_apply, mulLinear_basis]
      rw [smul_comm r s]
      congr 2
      simp only [basisProduct, Finset.union_comm T S, disjoint_comm (a := T), Nat.add_comm
        (graphRank extra T) (graphRank extra S)]

private theorem mulLinear_one (a : NegamiAlgebra K extra) :
    mulLinear (basis ∅) a = a := by
  apply basis_induction a
  · simp
  · intro x y hx hy
    simp [hx, hy]
  · intro r S
    simp [basisProduct, graphRank_empty]

private theorem tests_assoc (S T U : Finset Label) :
    ((Disjoint S T ∧ graphRank extra (S ∪ T) = graphRank extra S + graphRank extra T) ∧
      (Disjoint (S ∪ T) U ∧ graphRank extra (S ∪ T ∪ U) =
        graphRank extra (S ∪ T) + graphRank extra U)) ↔
    ((Disjoint T U ∧ graphRank extra (T ∪ U) = graphRank extra T + graphRank extra U) ∧
      (Disjoint S (T ∪ U) ∧ graphRank extra (S ∪ (T ∪ U)) =
        graphRank extra S + graphRank extra (T ∪ U))) := by
  simp only [Finset.disjoint_union_left, Finset.disjoint_union_right, ← Finset.union_assoc]
  have hST := graphRank_subadd extra S T
  have hTU := graphRank_subadd extra T U
  have hLeft := graphRank_subadd extra (S ∪ T) U
  have hRight := graphRank_subadd extra S (T ∪ U)
  rw [← Finset.union_assoc] at hRight
  constructor
  · rintro ⟨⟨hST', hr₁⟩, ⟨⟨hSU', hTU'⟩, hr₂⟩⟩
    exact ⟨⟨hTU', by omega⟩, ⟨⟨hST', hSU'⟩, by omega⟩⟩
  · rintro ⟨⟨hTU', hr₁⟩, ⟨⟨hST', hSU'⟩, hr₂⟩⟩
    exact ⟨⟨hST', by omega⟩, ⟨⟨hSU', hTU'⟩, by omega⟩⟩

private theorem mulLinear_assoc_basis (S T U : Finset Label) :
    mulLinear (mulLinear (basis (K := K) (extra := extra) S) (basis T)) (basis U) =
      mulLinear (basis S) (mulLinear (basis T) (basis U)) := by
  classical
  rw [mulLinear_basis, mulLinear_basis]
  have left :
      mulLinear (basisProduct (K := K) (extra := extra) S T) (basis U) =
        if (Disjoint S T ∧ graphRank extra (S ∪ T) = graphRank extra S + graphRank extra T) ∧
           (Disjoint (S ∪ T) U ∧ graphRank extra (S ∪ T ∪ U) =
             graphRank extra (S ∪ T) + graphRank extra U)
        then basis (S ∪ T ∪ U) else 0 := by
    conv_lhs => rw [basisProduct]
    split <;> rename_i h <;> simp [h, basisProduct]
  have right :
      mulLinear (basis (K := K) (extra := extra) S) (basisProduct T U) =
        if (Disjoint T U ∧ graphRank extra (T ∪ U) = graphRank extra T + graphRank extra U) ∧
           (Disjoint S (T ∪ U) ∧ graphRank extra (S ∪ (T ∪ U)) =
             graphRank extra S + graphRank extra (T ∪ U))
        then basis (S ∪ (T ∪ U)) else 0 := by
    conv_lhs => rw [basisProduct]
    split <;> rename_i h <;> simp [h, basisProduct]
  rw [left, right, if_congr (tests_assoc (extra := extra) S T U)]
  · exact congrArg (fun W => basis (K := K) (extra := extra) W) (Finset.union_assoc S T U)
  · rfl

private theorem mulLinear_assoc (a b c : NegamiAlgebra K extra) :
    mulLinear (mulLinear a b) c = mulLinear a (mulLinear b c) := by
  apply basis_induction a
  · simp
  · intro x y hx hy
    simp only [map_add, LinearMap.add_apply, hx, hy]
  · intro r S
    simp only [map_smul, LinearMap.smul_apply]
    congr 1
    apply basis_induction b
    · simp
    · intro x y hx hy
      simp only [map_add, LinearMap.add_apply, hx, hy]
    · intro s T
      simp only [map_smul, LinearMap.smul_apply]
      congr 1
      apply basis_induction c
      · simp
      · intro x y hx hy
        simp only [map_add, hx, hy]
      · intro t U
        simp only [map_smul, mulLinear_assoc_basis]

private noncomputable instance : CommRing (NegamiAlgebra K extra) where
  __ := (inferInstance : AddCommGroup (NegamiAlgebra K extra))
  mul a b := mulLinear a b
  one := basis ∅
  mul_assoc := mulLinear_assoc
  mul_comm := mulLinear_comm
  one_mul := mulLinear_one
  mul_one a := (mulLinear_comm _ _).trans (mulLinear_one a)
  left_distrib a b c := (mulLinear a).map_add b c
  right_distrib a b c := DFunLike.congr_fun (mulLinear.map_add a b) c
  zero_mul a := DFunLike.congr_fun (mulLinear.map_zero) a
  mul_zero a := (mulLinear a).map_zero

private noncomputable instance : Algebra K (NegamiAlgebra K extra) :=
  Algebra.ofModule
    (fun r a b => DFunLike.congr_fun (mulLinear.map_smul r a) b)
    (fun r a b => (mulLinear a).map_smul r b)

private theorem basis_mul_basis (S T : Finset Label) :
    basis (K := K) (extra := extra) S * basis T = basisProduct S T :=
  mulLinear_basis S T

end NegamiAlgebra
end MizukaiCompose

namespace MizukaiCompose

open MizukaiCertificate

namespace NegamiAlgebra

variable {K : Type*} [Field K] {extra : Endpoints}

/-- A homogeneous piece consists of functions supported on subsets of the given bidegree. -/
private noncomputable def piece (d : Degree) : Submodule K (NegamiAlgebra K extra) :=
  Finsupp.supported K K {S | graphRank extra S = d.1 ∧ S.card = d.2}

private noncomputable def pieceBasis (d : Degree) :
    Module.Basis (SubsetsOfDegree (graphRank extra) d) K
      (piece (K := K) (extra := extra) d) :=
  Finsupp.basisSingleOne.map (Finsupp.supportedEquivFinsupp _).symm

@[simp] private theorem coe_pieceBasis {d : Degree} (S : SubsetsOfDegree (graphRank extra) d) :
    (pieceBasis (K := K) d S : NegamiAlgebra K extra) = basis S.val := by
  change ((Finsupp.supportedEquivFinsupp (M := K) (R := K)
    {T | graphRank extra T = d.1 ∧ T.card = d.2}).symm
      (Finsupp.basisSingleOne S)).val = Finsupp.basisSingleOne S.val
  simp

private noncomputable def presentation :
    SubsetPresentation (K := K) (graphRank extra) (piece (extra := extra)) where
  edges := pieceBasis (1, 1)
  triples := pieceBasis (2, 3)
  outputs := pieceBasis (3, 4)
  mul_basis S T := by
    classical
    rw [coe_pieceBasis, coe_pieceBasis, basis_mul_basis]
    have hS : graphRank extra S.val = 1 := S.prop.1
    have hT : graphRank extra T.val = 2 := T.prop.1
    simp only [basisProduct, hS, hT, show 1 + 2 = 3 by rfl]
    split <;> simp_all

end NegamiAlgebra

/-- The finite pair has equal Negami polynomials and distinct rank/edge-bigraded
algebras over every field, in the full subset-basis realization of Lemma 9.2. -/
private theorem mizukai_counterexample (K : Type*) [Field K] :
    MizukaiNegami.graphNegami G = MizukaiNegami.graphNegami H ∧
    (¬ ∃ e : NegamiAlgebra K gExtra ≃ₐ[K] NegamiAlgebra K hExtra,
      PreservesBigrading e NegamiAlgebra.piece NegamiAlgebra.piece) :=
  ⟨graph_negami_equal,
    no_bigraded_equiv_of_presentations NegamiAlgebra.presentation NegamiAlgebra.presentation⟩

end MizukaiCompose

open scoped BigOperators

namespace MizukaiCompose

open MvPolynomial

variable (K : Type*) [Field K] {E : Type*}

/-- The ideal generated by the squares of the individual edge variables. -/
private noncomputable def edgeSquareIdeal (E : Type*) : Ideal (MvPolynomial E K) :=
  Ideal.span (Set.range fun i : E => (X i : MvPolynomial E K) ^ 2)

private theorem mem_edgeSquareIdeal (p : MvPolynomial E K) :
    p ∈ edgeSquareIdeal K E ↔ ∀ d ∈ p.support, ∃ i, 2 ≤ d i := by
  classical
  rw [edgeSquareIdeal, show Set.range (fun i : E => (X i : MvPolynomial E K) ^ 2) =
      (fun d => monomial d (1 : K)) '' Set.range (fun i : E => Finsupp.single i 2) by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, (X_pow_eq_monomial).symm⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, X_pow_eq_monomial⟩]
  rw [mem_ideal_span_monomial_image]
  simp [Finsupp.single_le_iff]

private noncomputable def squareFree (S : Finset E) : E →₀ ℕ :=
  Finsupp.indicator S fun _ _ => 1

private theorem squareFree_apply [DecidableEq E] (S : Finset E) (i : E) :
    squareFree S i = if i ∈ S then 1 else 0 :=
  Finsupp.indicator_apply _ _ _

private theorem squareFree_support (S : Finset E) : (squareFree S).support = S := by
  classical
  ext i
  by_cases hi : i ∈ S <;> simp [Finsupp.mem_support_iff, squareFree_apply, hi]

private theorem squareFree_injective : Function.Injective (squareFree (E := E)) :=
  fun S T h => by simpa only [squareFree_support] using congrArg Finsupp.support h

/-- The product of the distinct edge variables indexed by a subset. -/
private noncomputable def edgeMonomial (S : Finset E) : MvPolynomial E K :=
  ∏ i ∈ S, X i

private theorem edgeMonomial_eq (S : Finset E) :
    edgeMonomial K S = monomial (squareFree S) 1 := by
  simpa only [pow_one, edgeMonomial, squareFree] using (prod_X_pow (R := K) (fun _ : E => 1) S)

private noncomputable def squareFreeCoeffs : MvPolynomial E K →ₗ[K] (Finset E → K) :=
  LinearMap.pi fun S => lcoeff K (squareFree S)

private theorem squareFreeCoeffs_ker :
    LinearMap.ker (squareFreeCoeffs (E := E) K) =
      (edgeSquareIdeal K E).restrictScalars K := by
  classical
  ext p
  rw [LinearMap.mem_ker, funext_iff]
  change (∀ S, p.coeff (squareFree S) = 0) ↔ p ∈ edgeSquareIdeal K E
  rw [mem_edgeSquareIdeal]
  constructor
  · intro h d hd
    by_contra! hn
    have he : squareFree d.support = d := by
      ext i
      have hni := hn i
      by_cases hi : d i = 0
      · simp [squareFree_apply, hi, Finsupp.mem_support_iff]
      · have h1 : d i = 1 := by omega
        simp [squareFree_apply, h1, Finsupp.mem_support_iff]
    exact (mem_support_iff.mp hd) (he ▸ h d.support)
  · intro h S
    by_contra hn
    obtain ⟨i, hi⟩ := h _ (mem_support_iff.mpr hn)
    simp only [squareFree_apply] at hi
    split at hi <;> omega

private theorem squareFreeCoeffs_surjective [Finite E] :
    Function.Surjective (squareFreeCoeffs (E := E) K) := by
  classical
  let : Fintype E := Fintype.ofFinite E
  intro f
  refine ⟨∑ S : Finset E, monomial (squareFree S) (f S), ?_⟩
  funext T
  change (∑ S : Finset E, monomial (squareFree S) (f S)).coeff (squareFree T) = f T
  simp [coeff_monomial, squareFree_injective.eq_iff]

/-- Coordinates on the literal polynomial quotient, indexed by all edge subsets. -/
private noncomputable def squareZeroCoordinates [Finite E] :
    (MvPolynomial E K ⧸ edgeSquareIdeal K E) ≃ₗ[K] (Finset E → K) := by
  let I := (edgeSquareIdeal K E).restrictScalars K
  let map := I.liftQ (squareFreeCoeffs K) (squareFreeCoeffs_ker K).ge
  refine LinearEquiv.ofBijective map ⟨?_, ?_⟩
  · apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective I x
    rw [Submodule.Quotient.mk_eq_zero]
    change p ∈ (edgeSquareIdeal K E).restrictScalars K
    rw [← squareFreeCoeffs_ker K]
    exact hx
  · intro f
    obtain ⟨p, hp⟩ := squareFreeCoeffs_surjective K f
    exact ⟨Submodule.Quotient.mk p, hp⟩

private theorem squareZeroCoordinates_monomial [Finite E] [DecidableEq E] (S T : Finset E) :
    squareZeroCoordinates K (Ideal.Quotient.mk _ (edgeMonomial K S)) T =
      (if S = T then 1 else 0) := by
  change (edgeMonomial K S).coeff (squareFree T) = _
  rw [edgeMonomial_eq]
  simp [coeff_monomial, squareFree_injective.eq_iff]

private theorem edgeMonomial_mul_quotient [DecidableEq E] (S T : Finset E) :
    let q := Ideal.Quotient.mk (edgeSquareIdeal K E)
    q (edgeMonomial K S) * q (edgeMonomial K T) =
      if Disjoint S T then q (edgeMonomial K (S ∪ T)) else 0 := by
  classical
  dsimp only
  rw [← map_mul]
  split
  · rename_i hd
    simp only [edgeMonomial, Finset.prod_union hd]
  · rename_i hd
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [edgeMonomial_eq, edgeMonomial_eq, monomial_mul_monomial, mem_edgeSquareIdeal]
    intro d hd'
    have he : d = squareFree S + squareFree T := by
      simpa [support_monomial, one_ne_zero] using hd'
    subst d
    obtain ⟨i, hS, hT⟩ := Finset.not_disjoint_iff.mp hd
    exact ⟨i, by simp [squareFree_apply, hS, hT]⟩

end MizukaiCompose

open SimpleGraph MizukaiCertificate

namespace MizukaiCompose

/-- The finite graph obtained by taking all labels in the given endpoint list. -/
private abbrev fullGraph (extra : Endpoints) := MizukaiNegami.state (sym extra) Finset.univ

private theorem edge_mem_fullGraph (extra : Endpoints)
    (loopless : ∀ i, ¬ (sym (endpoints extra i)).IsDiag) (a : Sym2 Vertex) :
    a ∈ (fullGraph extra).edgeSet ↔ ∃ i, sym (endpoints extra i) = a := by
  rw [fullGraph, MizukaiNegami.state, edgeSet_fromEdgeSet]
  change ((∃ i ∈ (Finset.univ : Finset Label), MizukaiNegami.edges (sym extra) i = a) ∧
    ¬ a.IsDiag) ↔ _
  simp only [Finset.mem_univ, true_and, ← endpoints_eq]
  constructor
  · exact And.left
  · rintro ⟨i, rfl⟩
    exact ⟨⟨i, rfl⟩, loopless i⟩

/-- The endpoint vector gives a bijection between labels and actual graph edges. -/
private noncomputable def edgeLabelEquiv (extra : Endpoints)
    (inj : Function.Injective (fun i => sym (endpoints extra i)))
    (loopless : ∀ i, ¬ (sym (endpoints extra i)).IsDiag) :
    Label ≃ (fullGraph extra).edgeSet :=
  Equiv.ofBijective
    (fun i => ⟨sym (endpoints extra i), (edge_mem_fullGraph extra loopless _).2 ⟨i, rfl⟩⟩)
    ⟨fun _ _ h => inj (congrArg Subtype.val h), fun ⟨a, ha⟩ => by
      obtain ⟨i, hi⟩ := (edge_mem_fullGraph extra loopless a).1 ha
      exact ⟨i, Subtype.ext hi⟩⟩

private noncomputable def gLabels : Label ≃ G.edgeSet :=
  edgeLabelEquiv gExtra
    (fun i j => (by decide : ∀ i j, sym (endpoints gExtra i) =
      sym (endpoints gExtra j) → i = j) i j)
    (by decide)

private noncomputable def hLabels : Label ≃ H.edgeSet :=
  edgeLabelEquiv hExtra
    (fun i j => (by decide : ∀ i j, sym (endpoints hExtra i) =
      sym (endpoints hExtra j) → i = j) i j)
    (by decide)

private theorem gLabels_endpoints (i : Label) :
    (gLabels i).val = sym (endpoints gExtra i) := rfl

private theorem hLabels_endpoints (i : Label) :
    (hLabels i).val = sym (endpoints hExtra i) := rfl

/-- Spanning subgraph on a subset of actual edges. Its vertex type stays fixed. -/
private def actualState {X : SimpleGraph Vertex} (S : Finset X.edgeSet) : SimpleGraph Vertex :=
  fromEdgeSet (Subtype.val '' (↑S : Set X.edgeSet))

private noncomputable def actualRank {X : SimpleGraph Vertex} (S : Finset X.edgeSet) : ℕ :=
  Nat.card Vertex - Nat.card (actualState S).ConnectedComponent

private theorem actualState_reindex {extra : Endpoints} (e : Label ≃ (fullGraph extra).edgeSet)
    (he : ∀ i, (e i).val = sym (endpoints extra i)) (S : Finset Label) :
    actualState (e.finsetCongr S) = MizukaiNegami.state (sym extra) S := by
  unfold actualState MizukaiNegami.state
  congr 1
  ext a
  change (∃ b ∈ (e.finsetCongr S), b.val = a) ↔
    (∃ i ∈ S, MizukaiNegami.edges (sym extra) i = a)
  simp only [Equiv.finsetCongr_apply, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, (endpoints_eq extra i).symm.trans (he i).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨e i, ⟨i, hi, rfl⟩, (he i).trans (endpoints_eq extra i)⟩

private theorem rank_reindex {extra : Endpoints} (e : Label ≃ (fullGraph extra).edgeSet)
    (he : ∀ i, (e i).val = sym (endpoints extra i)) (S : Finset Label) :
    actualRank (e.finsetCongr S) = graphRank extra S := by
  rw [actualRank, actualState_reindex e he, graphRank]
  simp [Nat.card_eq_fintype_card]

private theorem card_reindex {extra : Endpoints} (e : Label ≃ (fullGraph extra).edgeSet)
    (S : Finset Label) : (e.finsetCongr S).card = S.card :=
  Finset.card_map _

private theorem reindex_union {E F : Type*} [DecidableEq E] [DecidableEq F]
    (e : E ≃ F) (S T : Finset E) :
    e.finsetCongr (S ∪ T) = e.finsetCongr S ∪ e.finsetCongr T :=
  Finset.map_union S T

private theorem actualRank_subadd {extra : Endpoints} (e : Label ≃ (fullGraph extra).edgeSet)
    (he : ∀ i, (e i).val = sym (endpoints extra i))
    (S T : Finset (fullGraph extra).edgeSet) :
    actualRank (S ∪ T) ≤ actualRank S + actualRank T := by
  classical
  obtain ⟨S, rfl⟩ := e.finsetCongr.surjective S
  obtain ⟨T, rfl⟩ := e.finsetCongr.surjective T
  rw [← reindex_union, rank_reindex e he, rank_reindex e he, rank_reindex e he]
  exact graphRank_subadd extra S T

section Basis

variable (K : Type*) [Field K] {extra : Endpoints}
variable (e : Label ≃ (fullGraph extra).edgeSet)

private noncomputable def actualBasis :
    Module.Basis (Finset (fullGraph extra).edgeSet) K (NegamiAlgebra K extra) :=
  NegamiAlgebra.basis.reindex e.finsetCongr

private noncomputable def actualPieceBasis
    (he : ∀ i, (e i).val = sym (endpoints extra i)) (d : Degree) :
    Module.Basis (SubsetsOfDegree (actualRank (X := fullGraph extra)) d) K
      (NegamiAlgebra.piece (K := K) (extra := extra) d) :=
  (NegamiAlgebra.pieceBasis (K := K) d).reindex
    (e.finsetCongr.subtypeEquiv fun S => by
      change (graphRank extra S = d.1 ∧ S.card = d.2) ↔
        (actualRank (e.finsetCongr S) = d.1 ∧ (e.finsetCongr S).card = d.2)
      rw [rank_reindex e he, card_reindex])

private theorem actualPieceBasis_coe
    (he : ∀ i, (e i).val = sym (endpoints extra i)) {d : Degree}
    (S : SubsetsOfDegree (actualRank (X := fullGraph extra)) d) :
    (actualPieceBasis K e he d S : NegamiAlgebra K extra) = actualBasis K e S.val := by
  simp only [actualPieceBasis, actualBasis, Module.Basis.reindex_apply, NegamiAlgebra.coe_pieceBasis]
  rfl

/-- The unfiltered square-zero edge quotient and the associated graded have the
same subset coordinates. This map is a linear equivalence. -/
private noncomputable def quotientToSubset :
    (MvPolynomial (fullGraph extra).edgeSet K ⧸ edgeSquareIdeal K (fullGraph extra).edgeSet)
      ≃ₗ[K] NegamiAlgebra K extra := by
  classical
  exact (squareZeroCoordinates K).trans (actualBasis K e).equivFun.symm

private theorem quotientToSubset_monomial (S : Finset (fullGraph extra).edgeSet) :
    quotientToSubset K e (Ideal.Quotient.mk _ (edgeMonomial K S)) = actualBasis K e S := by
  classical
  apply (actualBasis K e).equivFun.injective
  funext T
  rw [show (actualBasis K e).equivFun
      (quotientToSubset K e (Ideal.Quotient.mk _ (edgeMonomial K S))) =
      squareZeroCoordinates K (Ideal.Quotient.mk _ (edgeMonomial K S)) by
    exact (actualBasis K e).equivFun.apply_symm_apply _]
  rw [squareZeroCoordinates_monomial, Module.Basis.equivFun_apply, Module.Basis.repr_self_apply]

private theorem actualBasis_mul
    (he : ∀ i, (e i).val = sym (endpoints extra i)) (S T : Finset (fullGraph extra).edgeSet) :
    actualBasis K e S * actualBasis K e T =
      if Disjoint S T ∧ actualRank (S ∪ T) = actualRank S + actualRank T
      then actualBasis K e (S ∪ T) else 0 := by
  classical
  obtain ⟨S, rfl⟩ := e.finsetCongr.surjective S
  obtain ⟨T, rfl⟩ := e.finsetCongr.surjective T
  rw [← reindex_union, rank_reindex e he, rank_reindex e he, rank_reindex e he]
  simp only [actualBasis, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
    NegamiAlgebra.basis_mul_basis]
  have hd : Disjoint (e.finsetCongr S) (e.finsetCongr T) ↔ Disjoint S T :=
    Finset.disjoint_map e.toEmbedding
  simp only [hd, NegamiAlgebra.basisProduct]

private theorem actualBasis_empty : actualBasis K e ∅ = 1 := by
  rw [actualBasis, Module.Basis.reindex_apply]
  have h : e.finsetCongr (∅ : Finset Label) = ∅ := Finset.map_empty _
  rw [← h, Equiv.symm_apply_apply]
  rfl

/-- Keep the quotient product at the sum of the input rank degrees, discarding
products of smaller rank. The square ideal handles repeated edges. -/
private theorem quotient_product_in_grade
    (he : ∀ i, (e i).val = sym (endpoints extra i)) (S T : Finset (fullGraph extra).edgeSet) :
    let q := Ideal.Quotient.mk (edgeSquareIdeal K (fullGraph extra).edgeSet)
    actualBasis K e S * actualBasis K e T =
      if actualRank (S ∪ T) = actualRank S + actualRank T then
        quotientToSubset K e (q (edgeMonomial K S) * q (edgeMonomial K T))
      else 0 := by
  classical
  dsimp only
  rw [actualBasis_mul K e he, edgeMonomial_mul_quotient]
  by_cases hRank : actualRank (S ∪ T) = actualRank S + actualRank T
  · by_cases hDisjoint : Disjoint S T <;>
      simp [hRank, hDisjoint, quotientToSubset_monomial]
  · simp [hRank]

/-- The span of the actual square-zero edge monomial coordinates in bidegree `d`. -/
private noncomputable def paperPiece (d : Degree) : Submodule K (NegamiAlgebra K extra) :=
  Submodule.span K (Set.range fun S : SubsetsOfDegree (actualRank (X := fullGraph extra)) d =>
    quotientToSubset K e (Ideal.Quotient.mk _ (edgeMonomial K S.val)))

private theorem paperPiece_eq (he : ∀ i, (e i).val = sym (endpoints extra i)) (d : Degree) :
    paperPiece K e d = NegamiAlgebra.piece (K := K) (extra := extra) d := by
  unfold paperPiece
  simp_rw [quotientToSubset_monomial, ← actualPieceBasis_coe K e he]
  let P := NegamiAlgebra.piece (K := K) (extra := extra) d
  change Submodule.span K (Set.range (P.subtype ∘ actualPieceBasis K e he d)) = P
  rw [Set.range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_subtype_top]

end Basis

universe u

/-- The same two finite simple graphs have equal Negami polynomials and admit no
rank/edge-bigraded algebra equivalence over any field. -/
def claim : Prop :=
  ∀ (K : Type u) [Field K],
    MizukaiNegami.graphNegami G = MizukaiNegami.graphNegami H ∧
      (¬ ∃ e : NegamiAlgebra K gExtra ≃ₐ[K] NegamiAlgebra K hExtra,
        PreservesBigrading e (paperPiece K gLabels) (paperPiece K hLabels))

/-- A counterexample to Mizukai's unnumbered open comparison problem in §10. -/
theorem mizukai_open_comparison : claim.{u} := by
  intro K inst
  have hG : paperPiece K gLabels = NegamiAlgebra.piece := funext (paperPiece_eq K gLabels gLabels_endpoints)
  have hH : paperPiece K hLabels = NegamiAlgebra.piece := funext (paperPiece_eq K hLabels hLabels_endpoints)
  rw [hG, hH]
  exact mizukai_counterexample K

end MizukaiCompose
