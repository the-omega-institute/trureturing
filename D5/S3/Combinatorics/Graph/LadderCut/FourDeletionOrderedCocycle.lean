/- GID: D5/S3/Combinatorics/Graph/LadderCut/FourDeletionOrderedCocycle
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/LadderCut/FourDeletionOrderedCocycle
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ordered chain comparison and the integral odd-seam four-deletion cokernel. -/

import D5.S3.Combinatorics.Graph.LadderCut.FourDeletionCocycle
import D5.S3.Combinatorics.Graph.LadderCut.FourDeletionTreeTriangles

/-! The rank signs of the ordered boundary agree with the alternating
coboundary on the ladder faces. -/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits
open D5.S3.Geometry.FiniteSimplicialSingularHomology

namespace BipartiteLadder.FourDeletionCokernel

open FourDeletionCocycle

variable {V : Type} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
variable {A : Type} [AddCommGroup A]

private def orderSign (u v : V) : ℤ :=
  if v < u then -1 else 1

private theorem orderSign_flip {u v : V} (h : u ≠ v) :
    orderSign v u = -orderSign u v := by
  rcases lt_or_gt_of_ne h with hlt | hlt
  · simp [orderSign, hlt, hlt.asymm]
  · simp [orderSign, hlt, hlt.asymm]

private def triangleFaceValue (α : orderedGroup K 2 →ₗ[ℤ] A) (s : Finset V) : A := by
  classical
  exact if h : s ∈ K ∧ s.card = 3 then α (faceGenerator K ⟨s, h⟩) else 0

/-- Evaluate on the increasing generator and multiply by the sign of the
given vertex order. Repeated vertices and nonfaces have value zero. -/
def orderedTriangleEval (α : orderedGroup K 2 →ₗ[ℤ] A) (u v w : V) : A :=
  (orderSign u v * orderSign u w * orderSign v w) • triangleFaceValue α {u, v, w}

private theorem orderedTriangleEval_of_lt (α : orderedGroup K 2 →ₗ[ℤ] A)
    {u v w : V} (huv : u < v) (hvw : v < w) (s : Face K 2)
    (hs : s.val = {u, v, w}) :
    orderedTriangleEval α u v w = α (faceGenerator K s) := by
  have h : ({u, v, w} : Finset V) ∈ K ∧ ({u, v, w} : Finset V).card = 3 :=
    hs ▸ s.property
  rw [orderedTriangleEval, triangleFaceValue, dite_eq_left h]
  have he : (⟨{u, v, w}, h⟩ : Face K 2) = s := Subtype.ext hs.symm
  rw [he]
  simp only [orderSign, huv.asymm, hvw.asymm, (huv.trans hvw).asymm, ite_false, mul_one]
  exact one_smul ℤ _

private theorem triangleFaceValue_pair (α : orderedGroup K 2 →ₗ[ℤ] A)
    (u v : V) : triangleFaceValue α {u, v} = 0 := by
  have hc : ({u, v} : Finset V).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have hn : ¬ ({u, v} : Finset V).card = 3 := by omega
  simp [triangleFaceValue, hn]

private theorem orderedTriangleEval_degenerate (α : orderedGroup K 2 →ₗ[ℤ] A)
    (u v : V) : orderedTriangleEval α u u v = 0 := by
  rw [orderedTriangleEval, Finset.insert_idem, triangleFaceValue_pair, smul_zero]

private theorem orderedTriangleEval_swap (α : orderedGroup K 2 →ₗ[ℤ] A)
    (u v w : V) : orderedTriangleEval α v u w = -orderedTriangleEval α u v w := by
  by_cases huv : u = v
  · subst v
    simp [orderedTriangleEval_degenerate]
  rw [orderedTriangleEval, orderedTriangleEval, Finset.insert_comm v u, orderSign_flip huv,
    neg_mul, neg_mul, neg_smul]
  congr 1
  ac_rfl

private theorem orderedTriangleEval_cycle (α : orderedGroup K 2 →ₗ[ℤ] A)
    (u v w : V) : orderedTriangleEval α v w u = orderedTriangleEval α u v w := by
  have hs : ({v, w, u} : Finset V) = {u, v, w} := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [orderedTriangleEval, orderedTriangleEval, hs]
  by_cases huv : u = v
  · subst v
    rw [Finset.insert_idem, triangleFaceValue_pair, smul_zero, smul_zero]
  by_cases huw : u = w
  · subst w
    rw [Finset.insert_comm u v, Finset.insert_eq_of_mem (Finset.mem_singleton_self u),
      triangleFaceValue_pair, smul_zero, smul_zero]
  simp only [orderSign_flip huv, orderSign_flip huw, mul_neg, neg_mul, neg_neg]
  congr 1
  ac_rfl

/-- Extend the primitive's values on increasing, actual edges linearly. -/
def orderedEdgeCochain (E : V → V → A) : orderedGroup K 1 →ₗ[ℤ] A :=
  (Sigma.desc fun s : Face K 1 => ModuleCat.ofHom
    (LinearMap.toSpanSingleton ℤ A
      (E (s.val.orderEmbOfFin s.property.2 0) (s.val.orderEmbOfFin s.property.2 1)))).hom

private theorem orderedEdgeCochain_generator (E : V → V → A) (s : Face K 1) :
    orderedEdgeCochain E (faceGenerator K s) =
      E (s.val.orderEmbOfFin s.property.2 0) (s.val.orderEmbOfFin s.property.2 1) := by
  change ((faceι K s ≫ _) : Z ⟶ ModuleCat.of ℤ A).hom 1 = _
  simp only [faceι, Sigma.ι_comp_desc, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply]
  exact one_smul ℤ _

private theorem boundary_generator_enumerated {p : ℕ} (s : Face K (p + 1)) :
    (orderedBoundary K p).hom (faceGenerator K s) =
      ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        faceGenerator K (eraseFace K s ((s.val.orderIsoOfFin s.property.2) i)) := by
  classical
  have h :
      (orderedBoundary K p).hom (faceGenerator K s) =
        ∑ v : s.val, ((-1 : ℤ) ^ (s.val.filter (fun w => w < v.val)).card) •
          faceGenerator K (eraseFace K s v) := by
    change ((faceι K s ≫ orderedBoundary K p).hom) 1 = _
    simp [orderedBoundary, faceι, faceGenerator, LinearMap.sum_apply]
  rw [h]
  symm
  apply Fintype.sum_equiv (s.val.orderIsoOfFin s.property.2).toEquiv
  intro i
  change (-1 : ℤ) ^ (i : ℕ) • _ =
    (-1 : ℤ) ^ (s.val.filter (fun w => w < s.val.orderEmbOfFin s.property.2 i)).card • _
  rw [TauCeti.OrderedCover.rank_enumeration]
  rfl

private theorem eraseFace_orderEmb {p : ℕ} (s : Face K (p + 1)) (i : Fin (p + 2))
    (j : Fin (p + 1)) :
    let t := eraseFace K s ((s.val.orderIsoOfFin s.property.2) i)
    t.val.orderEmbOfFin t.property.2 j = s.val.orderEmbOfFin s.property.2 (i.succAbove j) := by
  dsimp only
  let t := eraseFace K s ((s.val.orderIsoOfFin s.property.2) i)
  let f : Fin (p + 1) → V := fun j => s.val.orderEmbOfFin s.property.2 (i.succAbove j)
  have hf : f = t.val.orderEmbOfFin t.property.2 := by
    apply Finset.orderEmbOfFin_unique t.property.2
    · intro j
      change f j ∈ s.val.erase (s.val.orderEmbOfFin s.property.2 i)
      apply Finset.mem_erase.mpr
      exact ⟨fun h => Fin.succAbove_ne _ _ ((s.val.orderEmbOfFin s.property.2).injective h),
        Finset.orderEmbOfFin_mem _ _ _⟩
    · exact (s.val.orderEmbOfFin s.property.2).strictMono.comp (Fin.strictMono_succAbove i)
  exact (congrFun hf j).symm


private theorem face_eq_triple (s : Face K 2) :
    let f := s.val.orderEmbOfFin s.property.2
    s.val = {f 0, f 1, f 2} := by
  dsimp only
  conv_lhs => rw [← Finset.image_orderEmbOfFin_univ s.val s.property.2]
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  rw [Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_succ]
  simp [eq_comm]

private theorem face_eq_quadruple (s : Face K 3) :
    let f := s.val.orderEmbOfFin s.property.2
    s.val = {f 0, f 1, f 2, f 3} := by
  dsimp only
  conv_lhs => rw [← Finset.image_orderEmbOfFin_univ s.val s.property.2]
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  rw [Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_succ]
  simp [eq_comm]

private theorem orderedEdgeCochain_boundary (E : V → V → A) (s : Face K 2) :
    let f := s.val.orderEmbOfFin s.property.2
    orderedEdgeCochain E (d₂ K (faceGenerator K s)) = edgeCoboundary E (f 0) (f 1) (f 2) := by
  let f := s.val.orderEmbOfFin s.property.2
  change orderedEdgeCochain E ((orderedBoundary K 1).hom (faceGenerator K s)) = _
  rw [boundary_generator_enumerated, map_sum, Fin.sum_univ_three]
  simp only [map_zsmul, orderedEdgeCochain_generator, eraseFace_orderEmb]
  change (1 : ℤ) • E (f 1) (f 2) + (-1 : ℤ) • E (f 0) (f 2) +
    (1 : ℤ) • E (f 0) (f 1) = edgeCoboundary E (f 0) (f 1) (f 2)
  simp [edgeCoboundary, sub_eq_add_neg]

private def tetraValue (C : V → V → V → A) (u v w x : V) : A :=
  C v w x - C u w x + C u v x - C u v w

private theorem orderedTriangleEval_boundary (α : orderedGroup K 2 →ₗ[ℤ] A)
    (s : Face K 3) :
    let f := s.val.orderEmbOfFin s.property.2
    α (d₃ K (faceGenerator K s)) = tetraValue (orderedTriangleEval α) (f 0) (f 1) (f 2) (f 3) := by
  let f := s.val.orderEmbOfFin s.property.2
  have h (i : Fin 4) :
      let t := eraseFace K s ((s.val.orderIsoOfFin s.property.2) i)
      α (faceGenerator K t) = orderedTriangleEval α
        (f (i.succAbove 0)) (f (i.succAbove 1)) (f (i.succAbove 2)) := by
    let t := eraseFace K s ((s.val.orderIsoOfFin s.property.2) i)
    have ht := face_eq_triple t
    dsimp only at ht
    dsimp only [t] at ht
    simp only [eraseFace_orderEmb] at ht
    exact (orderedTriangleEval_of_lt α
      (f.strictMono (Fin.strictMono_succAbove i (by decide : (0 : Fin 3) < 1)))
      (f.strictMono (Fin.strictMono_succAbove i (by decide : (1 : Fin 3) < 2))) t ht).symm
  change α ((orderedBoundary K 2).hom (faceGenerator K s)) = _
  rw [boundary_generator_enumerated, map_sum, Fin.sum_univ_four]
  simp only [map_zsmul, h]
  let C := orderedTriangleEval α
  change (1 : ℤ) • C (f 1) (f 2) (f 3) + (-1 : ℤ) • C (f 0) (f 2) (f 3) +
    (1 : ℤ) • C (f 0) (f 1) (f 3) + (-1 : ℤ) • C (f 0) (f 1) (f 2) =
      tetraValue C (f 0) (f 1) (f 2) (f 3)
  simp [tetraValue, sub_eq_add_neg]

end BipartiteLadder.FourDeletionCokernel
