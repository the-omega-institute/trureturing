/- GID: D5/S3/Combinatorics/Graph/Polynomials/Mizukai/OpenComparison
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Polynomials/Mizukai/OpenComparison
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Algebra.Algebra.Equiv, mathlib/module/Mathlib.Data.Finset.Image, mathlib/module/Mathlib.LinearAlgebra.Basis.Basic, mathlib/module/Mathlib.LinearAlgebra.Dimension.Finrank]
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Graph/Polynomials/Mizukai/OpenComparison.mizukai_open_comparison; instance=D5/S3/Combinatorics/Graph/Polynomials/Mizukai/GraphCertificates.gCertificate
   digest: Mizukai's open comparison problem. -/

import D5.S3.Combinatorics.Graph.Polynomials.Mizukai.GraphCertificates
import D5.S3.Combinatorics.Graph.Polynomials.Mizukai.RankFiltration
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Span.Basic

/-! # Mizukai's open comparison problem

For the two graphs with equal Negami polynomials, the square-zero quotient gives
genuine rank subquotients and their multiplication. Their readout supplies
the subset presentation used in the obstruction.
The dimension of the kernel span is invariant under every bigraded algebra equivalence.
-/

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

variable {r : Finset E → ℕ} {s : Finset F → ℕ}
variable {P : Degree → Submodule K A} {Q : Degree → Submodule K B}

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

/-- The coordinate kernel-span dimensions agree under a bigraded algebra equivalence. -/
private theorem coordinateKernelSpan_finrank_eq (source : SubsetPresentation r P)
    (target : SubsetPresentation s Q) (e : A ≃ₐ[K] B) (he : PreservesBigrading e P Q) :
    Module.finrank K (coordinateKernelSpan K r) = Module.finrank K (coordinateKernelSpan K s) := by
  rw [coordinateKernelSpan_finrank source, coordinateKernelSpan_finrank target]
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
  have h := coordinateKernelSpan_finrank_eq source target e he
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

open private edgeSquareIdeal edgeMonomial squareZeroCoordinates squareZeroCoordinates_monomial
  RankGrade coordinateSubspace rankGradeEquiv rankGradeEquiv_monomial rankGradeMul
  rankMonomialClass rankGradeEquiv_mul_monomial subspaceBasis subspaceBasis_coe
  from D5.S3.Combinatorics.Graph.Polynomials.Mizukai.RankFiltration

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

local notation "edgeRank" => actualRank (X := fullGraph extra)

/-- Include a rank grade in the existing basis algebra by reading its top-rank coordinates. -/
private noncomputable def rankGradeReadout (d : ℕ) :
    RankGrade K edgeRank d →ₗ[K] NegamiAlgebra K extra :=
  (quotientToSubset K e).toLinearMap.comp
    ((coordinateSubspace K (fun S => edgeRank S = d)).subtype.comp
      (rankGradeEquiv K edgeRank d).toLinearMap)

private theorem rankGradeReadout_monomial {d : ℕ} (S : Finset (fullGraph extra).edgeSet)
    (hS : edgeRank S = d) :
    rankGradeReadout K e d (rankMonomialClass K edgeRank S hS.le) = actualBasis K e S := by
  change quotientToSubset K e (rankGradeEquiv K edgeRank d
    (rankMonomialClass K edgeRank S hS.le)).val = _
  rw [rankGradeEquiv_monomial, ite_eq_left hS]
  exact quotientToSubset_monomial K e S

private theorem rankGradeReadout_mul_monomial
    (he : ∀ i, (e i).val = sym (endpoints extra i)) {d f : ℕ}
    (S T : Finset (fullGraph extra).edgeSet) (hS : edgeRank S = d) (hT : edgeRank T = f) :
    rankGradeReadout K e (d + f) (rankGradeMul K edgeRank (actualRank_subadd e he) d f
      (rankMonomialClass K edgeRank S hS.le) (rankMonomialClass K edgeRank T hT.le)) =
      if Disjoint S T ∧ edgeRank (S ∪ T) = d + f then actualBasis K e (S ∪ T) else 0 := by
  classical
  change quotientToSubset K e (rankGradeEquiv K edgeRank _ _).val = _
  rw [rankGradeEquiv_mul_monomial]
  split
  · exact quotientToSubset_monomial K e (S ∪ T)
  · exact map_zero _

private noncomputable def rankGradeBasis (d : ℕ) :
    Module.Basis {S // edgeRank S = d} K (RankGrade K edgeRank d) :=
  (subspaceBasis K (fun S => edgeRank S = d)).map (rankGradeEquiv K edgeRank d).symm

private theorem rankGradeBasis_eq_class {d : ℕ} (S : {S // edgeRank S = d}) :
    rankGradeBasis K d S = rankMonomialClass K edgeRank S.val S.prop.le := by
  apply (rankGradeEquiv K edgeRank d).injective
  apply Subtype.ext
  simp [rankGradeBasis, Module.Basis.map_apply, subspaceBasis_coe, rankGradeEquiv_monomial, S.prop]

/-- Reading out the genuine class product agrees with multiplication in the basis algebra. -/
private theorem rankGradeReadout_mul
    (he : ∀ i, (e i).val = sym (endpoints extra i)) {d f : ℕ}
    (x : RankGrade K edgeRank d) (y : RankGrade K edgeRank f) :
    rankGradeReadout K e (d + f) (rankGradeMul K edgeRank (actualRank_subadd e he) d f x y) =
      rankGradeReadout K e d x * rankGradeReadout K e f y := by
  let lhs := (rankGradeMul K edgeRank (actualRank_subadd e he) d f).compr₂ₛₗ
    (rankGradeReadout K e (d + f))
  let rhs := ((LinearMap.mul K (NegamiAlgebra K extra)).comp
    (rankGradeReadout K e d)).compl₂ (rankGradeReadout K e f)
  change lhs x y = rhs x y
  suffices h : lhs = rhs by rw [h]
  apply (rankGradeBasis (extra := extra) K d).ext
  intro S
  apply (rankGradeBasis (extra := extra) K f).ext
  intro T
  have hS := S.prop
  have hT := T.prop
  change rankGradeReadout K e (d + f) (rankGradeMul K edgeRank (actualRank_subadd e he) d f
      (rankGradeBasis K d S) (rankGradeBasis K f T)) =
    rankGradeReadout K e d (rankGradeBasis K d S) *
      rankGradeReadout K e f (rankGradeBasis K f T)
  rw [rankGradeBasis_eq_class K S, rankGradeBasis_eq_class K T,
    rankGradeReadout_mul_monomial K e he S.val T.val hS hT,
    rankGradeReadout_monomial K e S.val hS, rankGradeReadout_monomial K e T.val hT,
    actualBasis_mul K e he, hS, hT]

/-- The edge-count subspace of the genuine rank filtration quotient. -/
private noncomputable def rankGradeBidegree (d : Degree) :
    Submodule K (RankGrade K edgeRank d.1) :=
  Submodule.span K (Set.range fun S : SubsetsOfDegree edgeRank d =>
    rankMonomialClass K edgeRank S.val S.prop.1.le)

/-- The span of the actual square-zero edge monomial coordinates in bidegree `d`. -/
private noncomputable def paperPiece (d : Degree) : Submodule K (NegamiAlgebra K extra) :=
  Submodule.span K (Set.range fun S : SubsetsOfDegree (actualRank (X := fullGraph extra)) d =>
    quotientToSubset K e (Ideal.Quotient.mk _ (edgeMonomial K S.val)))

private theorem rankGradeBidegree_map (d : Degree) :
    (rankGradeBidegree (extra := extra) K d).map (rankGradeReadout K e d.1) = paperPiece K e d := by
  unfold rankGradeBidegree paperPiece
  rw [Submodule.map_span, ← Set.range_comp]
  apply congrArg (Submodule.span K)
  apply congrArg Set.range
  funext S
  exact (rankGradeReadout_monomial K e S.val S.prop.1).trans
    (quotientToSubset_monomial K e S.val).symm

/-- The paper's edge-count subspace maps isomorphically onto the piece in the claim. -/
private noncomputable def rankGradeBidegreeEquiv (d : Degree) :
    rankGradeBidegree (extra := extra) K d ≃ₗ[K] paperPiece K e d := by
  have hinj : Function.Injective (rankGradeReadout K e d.1) :=
    (quotientToSubset K e).injective.comp
      (Subtype.val_injective.comp (rankGradeEquiv K edgeRank d.1).injective)
  exact (Submodule.equivMapOfInjective _ hinj _).trans
    (LinearEquiv.ofEq _ _ (rankGradeBidegree_map K e d))

private def bidegreeReindex (he : ∀ i, (e i).val = sym (endpoints extra i)) (d : Degree) :
    SubsetsOfDegree (graphRank extra) d ≃ SubsetsOfDegree edgeRank d :=
  e.finsetCongr.subtypeEquiv fun S => by
    change (graphRank extra S = d.1 ∧ S.card = d.2) ↔
      (edgeRank (e.finsetCongr S) = d.1 ∧ (e.finsetCongr S).card = d.2)
    rw [rank_reindex e he, card_reindex]

private noncomputable def rankGradeBidegreeBasis (d : Degree) :
    Module.Basis (SubsetsOfDegree edgeRank d) K (rankGradeBidegree (extra := extra) K d) := by
  apply Module.Basis.span
  let incl : SubsetsOfDegree edgeRank d → {S // edgeRank S = d.1} :=
    fun S => ⟨S.val, S.prop.1⟩
  have hi : Function.Injective incl := fun _ _ h =>
    Subtype.ext (congrArg (fun T : {S // edgeRank S = d.1} => T.val) h)
  have h := (rankGradeBasis (extra := extra) K d.1).linearIndependent.comp incl hi
  have hvec : (rankGradeBasis (extra := extra) K d.1) ∘ incl =
      (fun S : SubsetsOfDegree edgeRank d => rankMonomialClass K edgeRank S.val S.prop.1.le) :=
    funext fun S => rankGradeBasis_eq_class K (incl S)
  exact hvec ▸ h

private noncomputable def paperPieceBasis
    (he : ∀ i, (e i).val = sym (endpoints extra i)) (d : Degree) :
    Module.Basis (SubsetsOfDegree (graphRank extra) d) K (paperPiece K e d) :=
  ((rankGradeBidegreeBasis (extra := extra) K d).map (rankGradeBidegreeEquiv K e d)).reindex
    (bidegreeReindex e he d).symm

private theorem paperPieceBasis_coe
    (he : ∀ i, (e i).val = sym (endpoints extra i)) {d : Degree}
    (S : SubsetsOfDegree (graphRank extra) d) :
    (paperPieceBasis K e he d S : NegamiAlgebra K extra) = actualBasis K e (e.finsetCongr S.val) := by
  simp only [paperPieceBasis, Module.Basis.reindex_apply, Equiv.symm_symm,
    Module.Basis.map_apply]
  let T := bidegreeReindex e he d S
  change rankGradeReadout K e d.1 ((rankGradeBidegreeBasis K d T).val) = _
  have hT : (rankGradeBidegreeBasis K d T).val =
      rankMonomialClass K edgeRank T.val T.prop.1.le := Module.Basis.coe_span_apply _ _
  rw [hT]
  exact rankGradeReadout_monomial K e T.val T.prop.1

/-- The obstruction uses the product descended to the actual filtration classes. -/
private noncomputable def filtrationPresentation
    (he : ∀ i, (e i).val = sym (endpoints extra i)) :
    SubsetPresentation (graphRank extra) (paperPiece K e) where
  edges := paperPieceBasis K e he (1, 1)
  triples := paperPieceBasis K e he (2, 3)
  outputs := paperPieceBasis K e he (3, 4)
  mul_basis S T := by
    classical
    have hS : edgeRank (e.finsetCongr S.val) = 1 :=
      (rank_reindex e he S.val).trans S.prop.1
    have hT : edgeRank (e.finsetCongr T.val) = 2 :=
      (rank_reindex e he T.val).trans T.prop.1
    have hm := (rankGradeReadout_mul K e he
      (rankMonomialClass K edgeRank _ hS.le) (rankMonomialClass K edgeRank _ hT.le)).symm.trans
      (rankGradeReadout_mul_monomial K e he _ _ hS hT)
    rw [rankGradeReadout_monomial K e _ hS, rankGradeReadout_monomial K e _ hT,
      ← reindex_union, rank_reindex e he] at hm
    have hd : Disjoint (e.finsetCongr S.val) (e.finsetCongr T.val) ↔ Disjoint S.val T.val :=
      Finset.disjoint_map e.toEmbedding
    simp only [hd] at hm
    rw [paperPieceBasis_coe, paperPieceBasis_coe]
    by_cases h : Disjoint S.val T.val ∧ graphRank extra (S.val ∪ T.val) = 3 <;>
      simpa [h, paperPieceBasis_coe] using hm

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
  exact ⟨MizukaiNegami.graph_negami_eq,
    no_bigraded_equiv_of_presentations
      (filtrationPresentation K gLabels gLabels_endpoints)
      (filtrationPresentation K hLabels hLabels_endpoints)⟩

end MizukaiCompose
