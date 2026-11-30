/- GID: D5/S3/Combinatorics/Graph/Reliability/ColumnShelling
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Reliability/ColumnShelling
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Colex intervals of cographic column bases count the normalized reliability coefficients. -/

import D5.S3.Combinatorics.Graph.Reliability.Cographic
import Mathlib.Combinatorics.Colex
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Colex intervals and normalized deletion counts. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.Reliability

section ColumnBases

open Finset Submodule Module
open Finset.Colex

section Columns

variable {E K W : Type*} [Field K] [AddCommGroup W] [Module K W]

def IsColumnBasis (v : E → W) (B : Finset E) : Prop :=
  LinearIndepOn K v (B : Set E) ∧ span K (v '' (B : Set E)) = ⊤

private noncomputable def columnBasis {v : E → W} {B : Finset E}
    (hB : IsColumnBasis (K := K) v B) : Basis B K W :=
  Basis.mk hB.1 (by simpa [Set.image_eq_range] using hB.2.ge)

@[simp] private theorem columnBasis_apply {v : E → W} {B : Finset E}
    (hB : IsColumnBasis (K := K) v B) (b : B) : columnBasis hB b = v b :=
  Basis.mk_apply _ _ _

/-- An edge from an independent set outside a basis can replace a basis edge outside that set. -/
private theorem exchange_column [DecidableEq E] {v : E → W} {A B : Finset E}
    (hA : LinearIndepOn K v (A : Set E)) (hB : IsColumnBasis (K := K) v B)
    {e : E} (heA : e ∈ A) (heB : e ∉ B) :
    ∃ f ∈ B \ A, IsColumnBasis (K := K) v (insert e (B.erase f)) := by
  classical
  let b := columnBasis hB
  have hf : ∃ f : B, f.1 ∉ A ∧ b.repr (v e) f ≠ 0 := by
    by_contra! h
    apply hA.notMem_span (show e ∈ (A : Set E) from heA)
    rw [← b.sum_repr (v e)]
    apply sum_mem
    intro f _
    by_cases hfA : f.1 ∈ A
    · apply smul_mem
      rw [show b f = v f from columnBasis_apply hB f]
      exact subset_span ⟨f.1, ⟨hfA, ne_of_mem_of_not_mem f.property heB⟩, rfl⟩
    · simp [h f hfA]
  obtain ⟨f, hfA, hf⟩ := hf
  let D := B.erase f.1
  have hD : LinearIndepOn K v (D : Set E) := hB.1.mono (erase_subset _ _)
  have hzero (x : W) (hx : x ∈ span K (v '' (D : Set E))) : b.repr x f = 0 := by
    have hle : span K (v '' (D : Set E)) ≤ LinearMap.ker (b.coord f) := by
      apply span_le.mpr
      rintro _ ⟨z, hz, rfl⟩
      have hz' := mem_erase.mp hz
      let j : B := ⟨z, hz'.2⟩
      have hne : j ≠ f := fun h => hz'.1 (congrArg Subtype.val h)
      change b.repr (v z) f = 0
      rw [← show b j = v z from columnBasis_apply hB j, Basis.repr_self]
      simp [hne]
    exact hle hx
  refine ⟨f, mem_sdiff.mpr ⟨f.property, hfA⟩, ?_⟩
  have hnew : LinearIndepOn K v ((insert e D : Finset E) : Set E) := by
    rw [coe_insert]
    exact hD.insert (fun hv => hf (hzero _ hv))
  refine ⟨hnew, ?_⟩
  have : Module.Finite K W := Module.Finite.of_basis b
  apply Submodule.eq_top_of_finrank_eq
  rw [Set.image_eq_range, finrank_span_eq_card hnew, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    card_insert_of_notMem (fun h => heB (erase_subset _ _ h)), show D.card = B.card - 1 from
      card_erase_of_mem f.property, finrank_eq_card_basis b, Fintype.card_coe]
  have := card_pos.mpr ⟨f.1, f.property⟩
  omega

variable [LinearOrder E]

/-- A preceding basis (in descending colex) meets a basis inside a preceding ridge. -/
private theorem preceding_ridge {v : E → W} {A B : Finset E}
    (hA : IsColumnBasis (K := K) v A) (hB : IsColumnBasis (K := K) v B)
    (hAB : toColex B < toColex A) :
    ∃ f ∈ B \ A, ∃ D, IsColumnBasis (K := K) v D ∧ toColex B < toColex D ∧
      B.erase f ⊆ D := by
  obtain ⟨e, heA, heB, hlt⟩ := toColex_lt_toColex_iff_exists_forall_lt.mp hAB
  obtain ⟨f, hf, hD⟩ := exchange_column hA.1 hB heA heB
  refine ⟨f, hf, _, hD, ?_, subset_insert ..⟩
  rw [toColex_lt_toColex_iff_exists_forall_lt]
  refine ⟨e, mem_insert_self .., heB, fun b hb hn => ?_⟩
  have hbf : b = f := by
    by_contra hne
    exact hn (mem_insert_of_mem (mem_erase.mpr ⟨hne, hb⟩))
  simpa [hbf] using hlt f (mem_sdiff.mp hf).1 (mem_sdiff.mp hf).2

/-- The restriction face consists of edges whose removal leaves a ridge in a preceding basis. -/
noncomputable def restriction (v : E → W) (B : Finset E) : Finset E := by
  classical
  exact B.filter fun f => ∃ D, IsColumnBasis (K := K) v D ∧ toColex B < toColex D ∧
    B.erase f ⊆ D

theorem restriction_subset (v : E → W) (B : Finset E) :
    restriction (K := K) v B ⊆ B := by
  classical
  exact filter_subset _ _

/-- A subface of a basis first appears there precisely when it contains its restriction face. -/
theorem first_basis_iff {v : E → W} {B S : Finset E}
    (hB : IsColumnBasis (K := K) v B) (hSB : S ⊆ B) :
    restriction (K := K) v B ⊆ S ↔
      ∀ D, IsColumnBasis (K := K) v D → toColex B < toColex D → ¬ S ⊆ D := by
  classical
  constructor
  · intro hR D hD hlt hSD
    obtain ⟨f, hf, A, hA, hltA, hFA⟩ := preceding_ridge hD hB hlt
    exact (mem_sdiff.mp hf).2 (hSD (hR (mem_filter.mpr ⟨(mem_sdiff.mp hf).1,
      A, hA, hltA, hFA⟩)))
  · intro h f hf
    obtain ⟨_, D, hD, hlt, hsub⟩ := mem_filter.mp hf
    by_contra hfs
    exact h D hD hlt (fun x hx => hsub (mem_erase.mpr
      ⟨fun he => hfs (he ▸ hx), hSB hx⟩))

omit [LinearOrder E] in
private theorem exists_columnBasis_superset [Finite E] {v : E → W} {S : Finset E}
    (hspan : span K (Set.range v) = ⊤)
    (hS : LinearIndepOn K v (S : Set E)) :
    ∃ B : Finset E, IsColumnBasis (K := K) v B ∧ S ⊆ B := by
  classical
  obtain ⟨B, _, hSB, hgen, hB⟩ := exists_linearIndepOn_extension hS (Set.subset_univ _)
  have hfinite : B.Finite := Set.toFinite _
  refine ⟨hfinite.toFinset, ⟨?_, ?_⟩, ?_⟩
  · simpa only [hfinite.coe_toFinset]
  · rw [hfinite.coe_toFinset, ← top_le_iff, ← hspan]
    exact span_le.mpr (by simpa using hgen)
  · simpa only [← coe_subset, hfinite.coe_toFinset]

/-- Over a finite spanning configuration, each independent set lies in exactly one interval. -/
private theorem existsUnique_basis_interval [Fintype E] {v : E → W} {S : Finset E}
    (hspan : span K (Set.range v) = ⊤)
    (hS : LinearIndepOn K v (S : Set E)) :
    ∃! B : Finset E, IsColumnBasis (K := K) v B ∧
      restriction (K := K) v B ⊆ S ∧ S ⊆ B := by
  classical
  let F := (univ : Finset E).powerset.filter (fun B =>
    IsColumnBasis (K := K) v B ∧ S ⊆ B)
  obtain ⟨A, hA, hSA⟩ := exists_columnBasis_superset hspan hS
  obtain ⟨B, hBF, hmax⟩ := F.exists_max_image toColex
    ⟨A, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hA, hSA⟩⟩
  have ⟨hB, hSB⟩ := (mem_filter.mp hBF).2
  have hR := (first_basis_iff hB hSB).mpr fun D hD hBD hSD =>
    (not_lt_of_ge (hmax D (mem_filter.mpr
      ⟨mem_powerset.mpr (subset_univ _), hD, hSD⟩))) hBD
  refine ⟨B, ⟨hB, hR, hSB⟩, fun D ⟨hD, hRD, hSD⟩ => ?_⟩
  apply toColex.injective
  refine le_antisymm (hmax D (mem_filter.mpr
    ⟨mem_powerset.mpr (subset_univ _), hD, hSD⟩)) (le_of_not_gt fun hlt => ?_)
  exact (first_basis_iff hD hSD).mp hRD B hB hlt hSB

end Columns

end ColumnBases

section FaceWeights

open Finset Submodule Module Polynomial
open Finset.Colex

section Weights

variable {E K W : Type*} [LinearOrder E] [Field K] [AddCommGroup W] [Module K W]

/-- Summing the integer deletion weights on a face interval leaves a single monomial. -/
private theorem sum_interval_weight {T B : Finset E} (hTB : T ⊆ B) :
    (∑ S ∈ Finset.Icc T B, (X : Polynomial ℤ) ^ S.card * (1 - X) ^ (B.card - S.card)) =
      X ^ T.card := by
  classical
  rw [Finset.Icc_eq_image_powerset hTB, Finset.sum_image]
  · have hprod := Finset.prod_add (fun _ : E => (X : Polynomial ℤ))
      (fun _ => (1 - X : Polynomial ℤ)) (B \ T)
    simp only [add_sub_cancel, Finset.prod_const, one_pow] at hprod
    conv_rhs => rw [← mul_one (X ^ T.card), hprod, mul_sum]
    apply Finset.sum_congr rfl
    intro U hU
    have hU' := mem_powerset.mp hU
    have hd : Disjoint T U := disjoint_left.mpr fun x hx hxU => (mem_sdiff.mp (hU' hxU)).2 hx
    rw [card_union_of_disjoint hd, pow_add, ← mul_assoc,
      card_sdiff_of_subset hU', card_sdiff_of_subset hTB]
    rw [Nat.sub_sub]
  · intro U hU V hV huv
    have cancel (U : Finset E) (hU : U ∈ (B \ T).powerset) : (T ∪ U) \ T = U := by
      ext e
      have hsub := mem_powerset.mp hU
      constructor
      · intro h
        exact (mem_union.mp (mem_sdiff.mp h).1).resolve_left (mem_sdiff.mp h).2
      · intro h
        exact mem_sdiff.mpr ⟨mem_union_right _ h, (mem_sdiff.mp (hsub h)).2⟩
    simpa only [cancel U hU, cancel V hV] using congrArg (fun S => S \ T) huv

noncomputable def columnFaces [Fintype E] (v : E → W) : Finset (Finset E) := by
  classical
  exact univ.powerset.filter (fun S => LinearIndepOn K v (S : Set E))

noncomputable def columnFacets [Fintype E] (v : E → W) : Finset (Finset E) := by
  classical
  exact univ.powerset.filter (IsColumnBasis (K := K) v)

omit [LinearOrder E] in
@[simp] private theorem mem_columnFaces [Fintype E] {v : E → W} {S : Finset E} :
    S ∈ columnFaces (K := K) v ↔ LinearIndepOn K v (S : Set E) := by
  classical
  simp [columnFaces]

omit [LinearOrder E] in
@[simp] theorem mem_columnFacets [Fintype E] {v : E → W} {B : Finset E} :
    B ∈ columnFacets (K := K) v ↔ IsColumnBasis (K := K) v B := by
  classical
  simp [columnFacets]

/-- The face-size transform of a spanning column configuration counts the restriction faces. -/
private theorem column_face_polynomial [Fintype E] {v : E → W} {d : ℕ}
    (hspan : span K (Set.range v) = ⊤)
    (hcard : ∀ B, IsColumnBasis (K := K) v B → B.card = d) :
    (∑ S ∈ columnFaces (K := K) v, (X : Polynomial ℤ) ^ S.card *
      (1 - X) ^ (d - S.card)) =
      ∑ B ∈ columnFacets (K := K) v, X ^ (restriction (K := K) v B).card := by
  classical
  let F := columnFacets (K := K) v
  let J (B : Finset E) := Finset.Icc (restriction (K := K) v B) B
  let weight (S : Finset E) := (X : Polynomial ℤ) ^ S.card * (1 - X) ^ (d - S.card)
  have hsum :
      (∑ p ∈ F.sigma J, weight p.2) = ∑ S ∈ columnFaces (K := K) v, weight S := by
    refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro ⟨B, S⟩ hp
      obtain ⟨hB, hS⟩ := mem_sigma.mp hp
      exact mem_columnFaces.mpr ((mem_columnFacets.mp hB).1.mono (mem_Icc.mp hS).2)
    · intro ⟨B, S⟩ hp ⟨D, U⟩ hq heq
      change S = U at heq
      subst U
      obtain ⟨hB, hS⟩ := mem_sigma.mp hp
      obtain ⟨hD, hT⟩ := mem_sigma.mp hq
      obtain ⟨A, _, huniq⟩ := existsUnique_basis_interval hspan
        ((mem_columnFacets.mp hB).1.mono (mem_Icc.mp hS).2)
      have hBD : B = D := (huniq B ⟨mem_columnFacets.mp hB, mem_Icc.mp hS⟩).trans
        (huniq D ⟨mem_columnFacets.mp hD, mem_Icc.mp hT⟩).symm
      subst D
      rfl
    · intro S hS
      obtain ⟨B, ⟨hB, hR, hSB⟩, _⟩ := existsUnique_basis_interval hspan (mem_columnFaces.mp hS)
      exact ⟨⟨B, S⟩, mem_sigma.mpr ⟨mem_columnFacets.mpr hB, mem_Icc.mpr ⟨hR, hSB⟩⟩, rfl⟩
  change (∑ S ∈ columnFaces (K := K) v, weight S) = ∑ B ∈ F, _
  rw [← hsum, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro B hB
  simp only [weight, ← hcard B (mem_columnFacets.mp hB), J]
  exact sum_interval_weight (restriction_subset (K := K) v B)

end Weights

end FaceWeights

section GraphFaces

open Finset Submodule Module
open scoped Sym2

variable {V E I : Type*} {G : Graph V E}
variable [Fintype (Edges G)] [Fintype (Vertices G)] [Fintype I]

omit [Fintype (Vertices G)] [Fintype I] in
private theorem cycleColumn_span_top {C : I → Finset (Edges G)} (hC : IsBinaryCycleBasis C) :
    span (ZMod 2) (Set.range (cycleColumn C)) = ⊤ := by
  classical
  let M : Matrix I (Edges G) (ZMod 2) := fun i e => cycleIndicator (C i) e
  change span (ZMod 2) (Set.range M.col) = ⊤
  rw [← Matrix.range_mulVecLin, LinearMap.range_eq_top, Matrix.coe_mulVecLin]
  exact hC.independent.mulVec_surjective (M := M)

omit [Fintype (Edges G)] [Fintype (Vertices G)] in
private theorem card_columnBasis_eq_rank {v : Edges G → I → ZMod 2} {B : Finset (Edges G)}
    (hB : IsColumnBasis (K := ZMod 2) v B) : B.card = Fintype.card I := by
  classical
  have hB' := finrank_span_eq_card hB.1
  rw [← Set.image_eq_range, hB.2, finrank_top, finrank_fintype_fun_eq_card] at hB'
  change _ = Fintype.card (↥B) at hB'
  simpa only [Fintype.card_coe] using hB'.symm

private theorem binaryCycleBasis_card {C : I → Finset (Edges G)} (hC : IsBinaryCycleBasis C)
    (hG : G.toSimpleGraph.Connected) :
    Fintype.card I = Fintype.card (Edges G) + 1 - Fintype.card (Vertices G) := by
  classical
  let v := cycleColumn C
  have hsp := cycleColumn_span_top hC
  obtain ⟨S, hS, hcard⟩ := exists_deletable_of_rank_size hG
  have hli := (cycleColumns_independent_iff hG C hC.spans S).mpr hS
  have hlow : S.card ≤ Fintype.card I := by
    simpa only [Fintype.card_coe, finrank_fintype_fun_eq_card] using hli.fintype_card_le_finrank
  obtain ⟨B, hB, _⟩ := exists_columnBasis_superset hsp (S := S) hli
  have hcardB := card_columnBasis_eq_rank hB
  have hsize := deletable_size_bound B
    ((cycleColumns_independent_iff hG C hC.spans B).mp hB.1)
  have hV := Fintype.card_pos_iff.mpr hG.nonempty
  omega

/-- The actual normalized integer graph polynomial counts restriction faces by cardinality. -/
private theorem reliabilityH_eq_sum_restrictions [LinearOrder (Edges G)]
    {C : I → Finset (Edges G)} (hC : IsBinaryCycleBasis C) (hG : G.toSimpleGraph.Connected) :
    reliabilityH G =
      ∑ B ∈ columnFacets (K := ZMod 2) (cycleColumn C),
        Polynomial.X ^ (restriction (K := ZMod 2) (cycleColumn C) B).card := by
  classical
  unfold reliabilityH
  have hfaces : (univ : Finset (Edges G)).powerset.filter (fun S => ¬ DisconnectedAfter G S) =
      columnFaces (K := ZMod 2) (cycleColumn C) := by
    ext S
    simp only [mem_filter, mem_powerset, subset_univ, true_and, mem_columnFaces]
    exact (cycleColumns_independent_iff hG C hC.spans S).symm
  rw [hfaces]
  exact column_face_polynomial (cycleColumn_span_top hC)
    (fun _ hB => (card_columnBasis_eq_rank hB).trans (binaryCycleBasis_card hC hG))

theorem reliabilityH_coeff_eq_card_restrictions [LinearOrder (Edges G)]
    {C : I → Finset (Edges G)} (hC : IsBinaryCycleBasis C) (hG : G.toSimpleGraph.Connected)
    (n : ℕ) :
    (reliabilityH G).coeff n =
      (((columnFacets (K := ZMod 2) (cycleColumn C)).filter
        (fun B => (restriction (K := ZMod 2) (cycleColumn C) B).card = n)).card : ℤ) := by
  classical
  rw [reliabilityH_eq_sum_restrictions hC hG, Polynomial.finsetSum_coeff, Finset.card_filter]
  simp only [Nat.cast_sum, Polynomial.coeff_X_pow, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact Finset.sum_congr rfl fun B _ => by
    by_cases h : (restriction (K := ZMod 2) (cycleColumn C) B).card = n <;> simp [h, Ne.symm]

end GraphFaces

end D5.S3.Combinatorics.Graph.Reliability
