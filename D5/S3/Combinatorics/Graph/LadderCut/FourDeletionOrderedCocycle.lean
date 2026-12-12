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
variable {A : Type} [AddCommGroup A] [Module ℤ A]

/-- The order sign is negative for a decreasing pair and positive otherwise. -/
def orderSign (u v : V) : ℤ :=
  if v < u then -1 else 1

/-- Reversing two distinct vertices negates their order sign. -/
theorem orderSign_flip {u v : V} (h : u ≠ v) :
    orderSign v u = -orderSign u v := by
  rcases lt_or_gt_of_ne h with hlt | hlt
  · simp [orderSign, hlt, hlt.asymm]
  · simp [orderSign, hlt, hlt.asymm]

/-- Evaluate the increasing triangle generator, with value zero on other sets. -/
def triangleFaceValue (α : orderedGroup K 2 →ₗ[ℤ] A) (s : Finset V) : A := by
  classical
  exact if h : s ∈ K ∧ s.card = 3 then α (faceGenerator K ⟨s, h⟩) else 0

/-- Evaluate on the increasing generator and multiply by the sign of the
given vertex order. Repeated vertices and nonfaces have value zero. -/
def orderedTriangleEval (α : orderedGroup K 2 →ₗ[ℤ] A) (u v w : V) : A :=
  (orderSign u v * orderSign u w * orderSign v w) • triangleFaceValue α {u, v, w}

/-- An increasing triangle evaluates on its face generator with positive sign. -/
theorem orderedTriangleEval_of_lt (α : orderedGroup K 2 →ₗ[ℤ] A)
    {u v w : V} (huv : u < v) (hvw : v < w) (s : Face K 2)
    (hs : s.val = {u, v, w}) :
    orderedTriangleEval α u v w = α (faceGenerator K s) := by
  have h : ({u, v, w} : Finset V) ∈ K ∧ ({u, v, w} : Finset V).card = 3 :=
    hs ▸ s.property
  rw [orderedTriangleEval, triangleFaceValue, dite_eq_left h]
  have he : (⟨{u, v, w}, h⟩ : Face K 2) = s := Subtype.ext hs.symm
  rw [he]
  simp only [orderSign, huv.asymm, hvw.asymm, (huv.trans hvw).asymm, ite_false, mul_one]
  exact one_zsmul _

private theorem triangleFaceValue_pair (α : orderedGroup K 2 →ₗ[ℤ] A)
    (u v : V) : triangleFaceValue α {u, v} = 0 := by
  have hc : ({u, v} : Finset V).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have hn : ¬ ({u, v} : Finset V).card = 3 := by omega
  simp [triangleFaceValue, hn]

private theorem orderedTriangleEval_degenerate (α : orderedGroup K 2 →ₗ[ℤ] A)
    (u v : V) : orderedTriangleEval α u u v = 0 := by
  rw [orderedTriangleEval, Finset.insert_idem, triangleFaceValue_pair, zsmul_zero]

/-- Swapping the first two vertices negates the oriented triangle evaluation. -/
theorem orderedTriangleEval_swap (α : orderedGroup K 2 →ₗ[ℤ] A)
    (u v w : V) : orderedTriangleEval α v u w = -orderedTriangleEval α u v w := by
  by_cases huv : u = v
  · subst v
    simp [orderedTriangleEval_degenerate]
  rw [orderedTriangleEval, orderedTriangleEval, Finset.insert_comm v u, orderSign_flip huv,
    neg_mul, neg_mul, neg_zsmul]
  congr 1
  ac_rfl

/-- Cyclically permuting the vertices preserves the oriented triangle evaluation. -/
theorem orderedTriangleEval_cycle (α : orderedGroup K 2 →ₗ[ℤ] A)
    (u v w : V) : orderedTriangleEval α v w u = orderedTriangleEval α u v w := by
  have hs : ({v, w, u} : Finset V) = {u, v, w} := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [orderedTriangleEval, orderedTriangleEval, hs]
  by_cases huv : u = v
  · subst v
    rw [Finset.insert_idem, triangleFaceValue_pair, zsmul_zero, zsmul_zero]
  by_cases huw : u = w
  · subst w
    rw [Finset.insert_comm u v, Finset.insert_eq_of_mem (Finset.mem_singleton_self u),
      triangleFaceValue_pair, zsmul_zero, zsmul_zero]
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
  exact (int_smul_eq_zsmul ‹Module ℤ A› 1 _).trans (one_zsmul _)

/-- The boundary of an increasing face is the alternating sum indexed by vertex position. -/
theorem boundary_generator_enumerated {p : ℕ} (s : Face K (p + 1)) :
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

/-- Enumerate the remaining vertices of a face by skipping the deleted position. -/
theorem eraseFace_orderEmb {p : ℕ} (s : Face K (p + 1)) (i : Fin (p + 2))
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

/-- A four-vertex face consists of the four vertices of its increasing enumeration. -/
theorem face_eq_quadruple (s : Face K 3) :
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


private theorem orderedTriangleEval_swap_last (α : orderedGroup K 2 →ₗ[ℤ] A)
    (u v w : V) : orderedTriangleEval α u w v = -orderedTriangleEval α u v w := by
  rw [← orderedTriangleEval_cycle α u w v, orderedTriangleEval_swap α v w u,
    orderedTriangleEval_cycle α u v w]

private theorem tetraValue_swap₀ (α : orderedGroup K 2 →ₗ[ℤ] A) (u v w x : V) :
    tetraValue (orderedTriangleEval α) v u w x = -tetraValue (orderedTriangleEval α) u v w x := by
  unfold tetraValue
  rw [orderedTriangleEval_swap α u v x, orderedTriangleEval_swap α u v w]
  abel

private theorem tetraValue_swap₁ (α : orderedGroup K 2 →ₗ[ℤ] A) (u v w x : V) :
    tetraValue (orderedTriangleEval α) u w v x = -tetraValue (orderedTriangleEval α) u v w x := by
  unfold tetraValue
  rw [orderedTriangleEval_swap α v w x, orderedTriangleEval_swap_last α u v w]
  abel

private theorem tetraValue_swap₂ (α : orderedGroup K 2 →ₗ[ℤ] A) (u v w x : V) :
    tetraValue (orderedTriangleEval α) u v x w = -tetraValue (orderedTriangleEval α) u v w x := by
  unfold tetraValue
  rw [orderedTriangleEval_swap_last α v w x, orderedTriangleEval_swap_last α u w x]
  abel

private def tetraListValue (α : orderedGroup K 2 →ₗ[ℤ] A) : List V → A
  | [u, v, w, x] => tetraValue (orderedTriangleEval α) u v w x
  | _ => 0

private theorem tetraListValue_of_length_ne (α : orderedGroup K 2 →ₗ[ℤ] A)
    {l : List V} (h : l.length ≠ 4) : tetraListValue α l = 0 := by
  unfold tetraListValue
  split
  · exact (h rfl).elim
  · rfl

private theorem tetraListValue_zero_of_perm (α : orderedGroup K 2 →ₗ[ℤ] A)
    {l r : List V} (h : l.Perm r) (pre : List V) :
    tetraListValue α (pre ++ l) = 0 ↔ tetraListValue α (pre ++ r) = 0 := by
  induction h generalizing pre with
  | nil => rfl
  | cons a _ ih =>
    simpa only [List.append_assoc, List.singleton_append] using ih (pre ++ [a])
  | swap a b l =>
    match pre, l with
    | [], [w, x] =>
      change tetraValue (orderedTriangleEval α) b a w x = 0 ↔
        tetraValue (orderedTriangleEval α) a b w x = 0
      rw [tetraValue_swap₀ α a b w x, neg_eq_zero]
    | [u], [x] =>
      change tetraValue (orderedTriangleEval α) u b a x = 0 ↔
        tetraValue (orderedTriangleEval α) u a b x = 0
      rw [tetraValue_swap₁ α u a b x, neg_eq_zero]
    | [u, v], [] =>
      change tetraValue (orderedTriangleEval α) u v b a = 0 ↔
        tetraValue (orderedTriangleEval α) u v a b = 0
      rw [tetraValue_swap₂ α u v a b, neg_eq_zero]
    | [], [] | [], [_] | [], _ :: _ :: _ :: _ => rfl
    | [_], [] | [_], _ :: _ :: _ => rfl
    | [_, _], _ :: _ => rfl
    | u :: v :: w :: as, bs =>
      rw [tetraListValue_of_length_ne, tetraListValue_of_length_ne]
      all_goals
        simp only [List.length_append, List.length_cons]
        omega
  | trans _ _ ih₁ ih₂ => exact (ih₁ pre).trans (ih₂ pre)

private theorem orderedTriangleEval_closed (α : orderedGroup K 2 →ₗ[ℤ] A)
    (hα : ∀ z, α (d₃ K z) = 0)
    (u v w x : V) (hcard : ({u, v, w, x} : Finset V).card = 4)
    (hface : ({u, v, w, x} : Finset V) ∈ K) :
    tetraValue (orderedTriangleEval α) u v w x = 0 := by
  let s : Face K 3 := ⟨{u, v, w, x}, hface, hcard⟩
  let f := s.val.orderEmbOfFin s.property.2
  have hzero : tetraValue (orderedTriangleEval α) (f 0) (f 1) (f 2) (f 3) = 0 :=
    (orderedTriangleEval_boundary α s).symm.trans (hα (faceGenerator K s))
  have hset : [u, v, w, x].toFinset = [f 0, f 1, f 2, f 3].toFinset := by
    simpa only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty]
      using face_eq_quadruple s
  have hnodup {a b c d : V} (hc : [a, b, c, d].toFinset.card = 4) :
      [a, b, c, d].Nodup := by
    apply List.nodup_iff_length_dedup_eq.mpr
    exact hc
  have hl : [u, v, w, x].Nodup := hnodup (by simpa using hcard)
  have hr : [f 0, f 1, f 2, f 3].Nodup := hnodup (hset ▸ (by simpa using hcard))
  have hp := List.perm_of_nodup_nodup_toFinset_eq hl hr hset
  exact (tetraListValue_zero_of_perm α hp []).mpr hzero

/-- Linear maps out of ordered chains agree if they agree on the face generators. -/
omit [LinearOrder V] in
theorem linearMap_eq_of_faceGenerators {p : ℕ} {α β : orderedGroup K p →ₗ[ℤ] A}
    (h : ∀ s, α (faceGenerator K s) = β (faceGenerator K s)) : α = β := by
  have heq : (ModuleCat.ofHom α : orderedGroup K p ⟶ ModuleCat.of ℤ A) =
      ModuleCat.ofHom β := by
    apply Sigma.hom_ext
    intro s
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    exact h s
  exact congrArg ModuleCat.Hom.hom heq

/-- The ordered edge cochain has the specified coboundary if the evaluations
agree on the increasing triples of the actual triangle faces. -/
theorem orderedEdgeCochain_comp_boundary (α : orderedGroup K 2 →ₗ[ℤ] A) (E : V → V → A)
    (hE : ∀ u v w, ({u, v, w} : Finset V).card = 3 → ({u, v, w} : Finset V) ∈ K →
      orderedTriangleEval α u v w = edgeCoboundary E u v w) :
    α = (orderedEdgeCochain E).comp (d₂ K) := by
  apply linearMap_eq_of_faceGenerators
  intro s
  let f := s.val.orderEmbOfFin s.property.2
  have hs : s.val = {f 0, f 1, f 2} := face_eq_triple s
  have hα := orderedTriangleEval_of_lt α
    (f.strictMono (by decide : (0 : Fin 3) < 1))
    (f.strictMono (by decide : (1 : Fin 3) < 2)) s hs
  change α (faceGenerator K s) = orderedEdgeCochain E (d₂ K (faceGenerator K s))
  rw [← hα, orderedEdgeCochain_boundary]
  exact hE _ _ _ (hs ▸ s.property.2) (hs ▸ s.property.1)

variable {n : ℕ} [NeZero n] [LinearOrder (Vertex n)] {twisted : Bool} {hn : 5 ≤ n}

/-- A linear cochain annihilating the actual tetrahedron boundaries gives
an alternating cocycle on the four-deletion ladder. -/
def orderedTriangleCocycle
    (α : orderedGroup (fourDeletionCutComplex twisted hn) 2 →ₗ[ℤ] A)
    (hα : ∀ z, α (d₃ (fourDeletionCutComplex twisted hn) z) = 0) :
    Cocycle twisted hn A where
  eval := orderedTriangleEval α
  swap := orderedTriangleEval_swap α
  cycle := orderedTriangleEval_cycle α
  degenerate := orderedTriangleEval_degenerate α
  closed u v w x hcard hface := by
    have hd : (@LinearOrder.toDecidableEq (Vertex n) inferInstance) =
        (instDecidableEqProd : DecidableEq (Vertex n)) := Subsingleton.elim _ _
    apply orderedTriangleEval_closed α hα u v w x
    · rwa [hd]
    · rwa [hd]

/-- On the odd seam, every ordered triangle cochain annihilating
tetrahedron boundaries factors through the ordered edge boundary. -/
theorem exists_orderedEdgeCochain_of_odd
    (α : orderedGroup (fourDeletionCutComplex twisted hn) 2 →ₗ[ℤ] A)
    (hα : ∀ z, α (d₃ (fourDeletionCutComplex twisted hn) z) = 0)
    (hOdd : ¬ Allowed n twisted) :
    ∃ β : orderedGroup (fourDeletionCutComplex twisted hn) 1 →ₗ[ℤ] A,
      α = β.comp (d₂ (fourDeletionCutComplex twisted hn)) := by
  obtain ⟨E, _, _, hE⟩ :=
    exists_edge_primitive_on_faces (orderedTriangleCocycle α hα) hOdd
  refine ⟨orderedEdgeCochain E, orderedEdgeCochain_comp_boundary α E ?_⟩
  intro u v w hcard hface
  have hd : (@LinearOrder.toDecidableEq (Vertex n) inferInstance) =
      (instDecidableEqProd : DecidableEq (Vertex n)) := Subsingleton.elim _ _
  have h := hE u v w
  rw [← hd] at h
  exact h hcard hface

/-- The integral four-deletion cokernel is zero on the odd seam for every
spanning tree of the auxiliary graph. -/
def fourDeletionCokernelEquivZero (hOdd : ¬ Allowed n twisted)
    (T : SimpleGraph (Vertex n)) (hT : T.IsTree) (hsub : T ≤ fourDeletionAuxGraph twisted hn) :
    Cokernel (fourDeletionCutComplex twisted hn)
      (faceSpan (fourDeletionCutComplex twisted hn) (fourDeletionTreeTriangleComplex T) 2) ≃ₗ[ℤ]
        PUnit := by
  let K := fourDeletionCutComplex twisted hn
  let B₂ := faceSpan K (fourDeletionTreeTriangleComplex T) 2
  have hq (z : orderedGroup K 3) : q K B₂ (d₃ K z) = 0 :=
    (Submodule.Quotient.mk_eq_zero (relations K B₂)).mpr
      (Submodule.mem_sup_right (LinearMap.mem_range_self _ z))
  have hex := exists_orderedEdgeCochain_of_odd (hn := hn) (A := Cokernel K B₂) (q K B₂) hq hOdd
  exact cokernelEquivZero K B₂ (fourDeletionFilling twisted hn T hT hsub)
    (Classical.choose hex) (Classical.choose_spec hex)

end BipartiteLadder.FourDeletionCokernel
