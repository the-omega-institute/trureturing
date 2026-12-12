/- GID: D5/S3/Combinatorics/Graph/LadderCut/FourDeletionEvenCokernel
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/LadderCut/FourDeletionEvenCokernel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The integral four-deletion cokernel on the even seam. -/

import D5.S3.Combinatorics.Graph.LadderCut.FourDeletionOrderedCocycle
import Batteries.Tactic.OpenPrivate

/-! The signed prism detects the integral cokernel. An edge correction
obtained from the tree collapse makes the majority evaluation descend. -/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits
open D5.S3.Geometry.FiniteSimplicialSingularHomology
open D5.S3.Geometry.FiniteElementaryCollapse (CollapsePair)
open D5.S3.Geometry.FiniteRelativeSimplicialCollapse (Sequence)

namespace BipartiteLadder.FourDeletionCokernel

open FourDeletionCocycle

open private orderSign orderSign_flip triangleFaceValue orderedTriangleEval_of_lt
  orderedTriangleEval_swap orderedTriangleEval_cycle boundary_generator_enumerated
  eraseFace_orderEmb face_eq_triple face_eq_quadruple tetraValue
  linearMap_eq_of_faceGenerators from
    D5.S3.Combinatorics.Graph.LadderCut.FourDeletionOrderedCocycle

open private boundary_generator from D5.S3.Combinatorics.Graph.LadderCut.FourDeletionTreeTriangles
open private normalizingEdge_diag normalizingEdge_anti from
  D5.S3.Combinatorics.Graph.LadderCut.FourDeletionCocycle

variable {V : Type} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
variable {A : Type} [AddCommGroup A] [Module ℤ A]

omit [Module ℤ A] in
private theorem triangle_eq_on_faces (f g : V → V → V → A)
    (sf : ∀ u v w, f v u w = -f u v w) (sg : ∀ u v w, g v u w = -g u v w)
    (cf : ∀ u v w, f v w u = f u v w) (cg : ∀ u v w, g v w u = g u v w)
    (hs : ∀ u v w, u < v → v < w → ({u, v, w} : Finset V) ∈ K → f u v w = g u v w)
    (u v w : V) (hc : ({u, v, w} : Finset V).card = 3)
    (hf : ({u, v, w} : Finset V) ∈ K) : f u v w = g u v w := by
  have hcard : [u, v, w].toFinset.card = 3 := by simpa using hc
  have hd : [u, v, w].Nodup := List.nodup_iff_length_dedup_eq.mpr hcard
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hd
  have perm (a b c : V) (ha : ({a, b, c} : Finset V) = {u, v, w}) :
      ({a, b, c} : Finset V) ∈ K := ha ▸ hf
  have rot (a b c : V) : (f b c a = g b c a) ↔ (f a b c = g a b c) := by
    rw [cf, cg]
  have swap (a b c : V) : (f b a c = g b a c) ↔ (f a b c = g a b c) := by
    rw [sf, sg, neg_inj]
  rcases lt_or_gt_of_ne hd.1.1 with huv | hvu
  · rcases lt_or_gt_of_ne hd.2 with hvw | hwv
    · exact hs u v w huv hvw hf
    · rcases lt_or_gt_of_ne hd.1.2 with huw | hwu
      · apply (rot u v w).mp
        apply (swap w v u).mpr
        apply (rot u w v).mpr
        exact hs u w v huw hwv (perm _ _ _ (by ext x; simp; tauto))
      · exact (rot w u v).mpr (hs w u v hwu huv (perm _ _ _ (by ext x; simp; tauto)))
  · rcases lt_or_gt_of_ne hd.1.2 with huw | hwu
    · exact (swap u v w).mp (hs v u w hvu huw (perm _ _ _ (by ext x; simp; tauto)))
    · rcases lt_or_gt_of_ne hd.2 with hvw | hwv
      · exact (rot u v w).mp (hs v w u hvw hwu (perm _ _ _ (by ext x; simp; tauto)))
      · apply (rot u v w).mp
        apply (swap w v u).mpr
        exact hs w v u hwv hvu (perm _ _ _ (by ext x; simp; tauto))

private theorem orderedTriangleEval_natural (α : orderedGroup K 2 →ₗ[ℤ] A) (u v w : V) :
    α (orderedTriangleEval (LinearMap.id : orderedGroup K 2 →ₗ[ℤ] _) u v w) =
      orderedTriangleEval α u v w := by
  classical
  simp only [orderedTriangleEval, map_zsmul, triangleFaceValue]
  split <;> simp_all

private def edgeFaceGenerator (s : Finset V) : orderedGroup K 1 := by
  classical
  exact if h : s ∈ K ∧ s.card = 2 then faceGenerator K ⟨s, h⟩ else 0

private def orientedEdge (u v : V) : orderedGroup K 1 :=
  orderSign u v • edgeFaceGenerator {u, v}

private theorem orientedEdge_swap (u v : V) :
    (orientedEdge v u : orderedGroup K 1) = -orientedEdge u v := by
  by_cases h : u = v
  · subst v
    simp [orientedEdge, edgeFaceGenerator, zsmul_zero]
  · rw [orientedEdge, orientedEdge, Finset.pair_comm v u, orderSign_flip h, neg_zsmul]

private theorem orientedEdge_of_lt {u v : V} (h : u < v) (e : Face K 1)
    (he : e.val = {u, v}) : orientedEdge u v = faceGenerator K e := by
  have hm : ({u, v} : Finset V) ∈ K ∧ ({u, v} : Finset V).card = 2 := he ▸ e.property
  have he' : (⟨{u, v}, hm⟩ : Face K 1) = e := Subtype.ext he.symm
  simp [orientedEdge, edgeFaceGenerator, hm, he', orderSign, h.asymm]

private theorem face_eq_pair (s : Face K 1) :
    let f := s.val.orderEmbOfFin s.property.2
    s.val = {f 0, f 1} := by
  dsimp only
  conv_lhs => rw [← Finset.image_orderEmbOfFin_univ s.val s.property.2]
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  rw [Fin.exists_fin_succ]
  simp [eq_comm]

private theorem triple_orderEmb (s : Face K 2) {a b c : V}
    (hs : s.val = {a, b, c}) (hab : a < b) (hbc : b < c) :
    (![a, b, c] : Fin 3 → V) = s.val.orderEmbOfFin s.property.2 := by
  apply Finset.orderEmbOfFin_unique s.property.2
  · intro i
    rw [hs]
    fin_cases i <;> simp
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i <;> assumption

private theorem increasing_triple_card {a b c : V} (hab : a < b) (hbc : b < c) :
    ({a, b, c} : Finset V).card = 3 :=
  Finset.card_eq_three.mpr ⟨a, b, c, hab.ne, (hab.trans hbc).ne, hbc.ne, rfl⟩

private theorem orientedTriangle_boundary (u v w : V)
    (hc : ({u, v, w} : Finset V).card = 3) (hf : ({u, v, w} : Finset V) ∈ K) :
    d₂ K (orderedTriangleEval (LinearMap.id : orderedGroup K 2 →ₗ[ℤ] _) u v w) =
      edgeCoboundary orientedEdge u v w := by
  rw [orderedTriangleEval_natural]
  apply triangle_eq_on_faces (K := K) _ _ (orderedTriangleEval_swap _) _
    (orderedTriangleEval_cycle _) _ _ u v w hc hf
  · intro a b c
    unfold edgeCoboundary
    rw [orientedEdge_swap a b]
    abel
  · intro a b c
    unfold edgeCoboundary
    rw [orientedEdge_swap c a, orientedEdge_swap b a]
    abel
  · intro a b c hab hbc hm
    let t : Face K 2 := ⟨{a, b, c}, hm, increasing_triple_card hab hbc⟩
    rw [orderedTriangleEval_of_lt _ hab hbc t rfl]
    let f := t.val.orderEmbOfFin t.property.2
    have hfvec := triple_orderEmb t rfl hab hbc
    have h0 : f 0 = a := (congrFun hfvec 0).symm
    have h1 : f 1 = b := (congrFun hfvec 1).symm
    have h2 : f 2 = c := (congrFun hfvec 2).symm
    have he (i : Fin 3) :
        orientedEdge (f (i.succAbove 0)) (f (i.succAbove 1)) =
          faceGenerator K (eraseFace K t ((t.val.orderIsoOfFin t.property.2) i)) := by
      apply orientedEdge_of_lt (f.strictMono (Fin.strictMono_succAbove i (by decide)))
      have hs := face_eq_pair (eraseFace K t ((t.val.orderIsoOfFin t.property.2) i))
      simpa only [eraseFace_orderEmb, f] using hs
    change (orderedBoundary K 1).hom (faceGenerator K t) = _
    rw [boundary_generator_enumerated, Fin.sum_univ_three]
    simp only [← he]
    change (1 : ℤ) • orientedEdge (f 1) (f 2) + (-1 : ℤ) • orientedEdge (f 0) (f 2) +
      (1 : ℤ) • orientedEdge (f 0) (f 1) = _
    simp [h0, h1, h2, edgeCoboundary, sub_eq_add_neg]

omit [LinearOrder V] in
private def faceCochain {p : ℕ} (f : Face K p → A) : orderedGroup K p →ₗ[ℤ] A :=
  (Sigma.desc fun s => ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ A (f s))).hom

omit [LinearOrder V] in
private theorem faceCochain_generator {p : ℕ} (f : Face K p → A) (s : Face K p) :
    faceCochain f (faceGenerator K s) = f s := by
  change ((faceι K s ≫ _) : Z ⟶ ModuleCat.of ℤ A).hom 1 = _
  simp only [faceι, Sigma.ι_comp_desc, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply]
  exact (int_smul_eq_zsmul ‹Module ℤ A› 1 _).trans (one_zsmul _)

-- Solve the retained triangles first, then correct the free edge of the
-- newly restored triangle by its incidence sign.
private theorem solve_edge_coboundary_of_collapse [Fintype V] (deq : DecidableEq V)
    {J L : PreAbstractSimplicialComplex V} (S : @Sequence V _ deq J L)
    (hJK : J ≤ K) (hL : ∀ s : Face K 2, s.val ∉ L)
    (hc : ∀ P ∈ S.pairs, P.lower.card = 2) (μ : orderedGroup K 2 →ₗ[ℤ] ℤ) :
    ∃ η : orderedGroup K 1 →ₗ[ℤ] ℤ,
      ∀ s : Face K 2, s.val ∈ J → η (d₂ K (faceGenerator K s)) = μ (faceGenerator K s) := by
  classical
  induction S with
  | refl J => exact ⟨0, fun s hs => (hL s hs).elim⟩
  | @step P L tail ih =>
    obtain ⟨η, hη⟩ := ih (P.retained_le.trans hJK) hL
      (fun Q hQ => hc Q (List.mem_cons_of_mem _ hQ))
    have hlower := hc P List.mem_cons_self
    have hupper : P.upper.card = 3 := by
      rw [Finset.card_insert_of_notMem P.apex_notMem, hlower]
    let t : Face K 2 := ⟨P.upper, hJK P.upper_mem, hupper⟩
    let δ : orderedGroup K 1 →ₗ[ℤ] ℤ :=
      faceCochain (fun e => if e.val = P.lower then 1 else 0)
    let a : t.val := ⟨P.apex, Finset.mem_insert_self _ _⟩
    have herase : (eraseFace K t a).val = P.lower := by
      ext x
      change x ∈ @Finset.erase V LinearOrder.toDecidableEq P.upper P.apex ↔ x ∈ P.lower
      simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hne, hx⟩ => hx.resolve_left hne,
        fun hx => ⟨fun h => P.apex_notMem (h ▸ hx), Or.inr hx⟩⟩
    let ε : ℤ := (-1) ^ (t.val.filter (fun w => w < a.val)).card
    have hδ : δ (d₂ K (faceGenerator K t)) = ε := by
      change δ ((orderedBoundary K 1).hom (faceGenerator K t)) = ε
      rw [boundary_generator, map_sum, Finset.sum_eq_single a]
      · simp [δ, herase, faceCochain_generator, ε]
      · intro v _ hv
        have hne : v.val ≠ P.apex := fun h => hv (Subtype.ext h)
        have hvlow : v.val ∈ P.lower := (Finset.mem_insert.mp v.property).resolve_left hne
        have hv' : (eraseFace K t v).val ≠ P.lower := by
          intro h
          have hm : v.val ∈ (eraseFace K t v).val := by
            rw [h]
            exact hvlow
          exact (@Finset.notMem_erase V LinearOrder.toDecidableEq _ _) hm
        simp [δ, faceCochain_generator, hv']
      · simp
    let k : ℤ := ε * (μ (faceGenerator K t) - η (d₂ K (faceGenerator K t)))
    refine ⟨η + k • δ, fun s hs => ?_⟩
    by_cases hfree : P.lower ⊆ s.val
    · have hst : s = t := by
        apply Subtype.ext
        exact P.free _ hs (Finset.ssubset_iff_subset_ne.mpr ⟨hfree, fun h => by
          have hcard := congrArg Finset.card h
          rw [hlower, s.property.2] at hcard
          omega⟩)
      subst s
      rw [LinearMap.add_apply, LinearMap.smul_apply, hδ, smul_eq_mul]
      have hε : ε * ε = 1 := by
        rcases neg_one_pow_eq_or ℤ (t.val.filter (fun w => w < a.val)).card with h | h
        · simp [ε, h]
        · simp [ε, h]
      calc
        _ = η (d₂ K (faceGenerator K t)) +
              (ε * ε) * (μ (faceGenerator K t) - η (d₂ K (faceGenerator K t))) := by ring
        _ = μ (faceGenerator K t) := by rw [hε, one_mul]; abel
    · have hδzero : δ (d₂ K (faceGenerator K s)) = 0 := by
        change δ ((orderedBoundary K 1).hom (faceGenerator K s)) = 0
        rw [boundary_generator, map_sum]
        apply Finset.sum_eq_zero
        intro v _
        have hne : (eraseFace K s v).val ≠ P.lower := by
          intro h
          have hsub : (eraseFace K s v).val ⊆ s.val :=
            @Finset.erase_subset V LinearOrder.toDecidableEq _ _
          rw [h] at hsub
          exact hfree hsub
        simp [δ, faceCochain_generator, hne]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, hδzero, smul_zero, add_zero]
      exact hη s ⟨hs, hfree⟩

variable {n : ℕ} [NeZero n] [LinearOrder (Vertex n)] {twisted : Bool} {hn : 5 ≤ n}

omit [LinearOrder (Vertex n)] in
private theorem map_meetingCycleValue {B : Type} [AddCommGroup B] [Module ℤ B]
    (α : A →ₗ[ℤ] B) (f : Vertex n → Vertex n → Vertex n → A) :
    α (meetingCycleValue twisted f) = meetingCycleValue twisted (fun u v w => α (f u v w)) := by
  unfold meetingCycleValue
  induction meetingCycle twisted n with
  | nil => simp
  | cons t l ih =>
    rcases t with ⟨positive, u, v, w⟩
    cases positive <;> simp [ih]

omit [LinearOrder (Vertex n)] [Module ℤ A] in
private theorem meetingCycleValue_congr
    {f g : Vertex n → Vertex n → Vertex n → A}
    (h : ∀ u v w, ({u, v, w} : Finset (Vertex n)).card = 3 →
      ({u, v, w} : Finset (Vertex n)) ∈ fourDeletionCutComplex twisted hn →
      f u v w = g u v w) :
    meetingCycleValue twisted f = meetingCycleValue twisted g := by
  unfold meetingCycleValue
  congr 1
  apply List.map_congr_left
  intro t ht
  have H := meetingCycle_faces twisted hn t ht
  rcases t with ⟨positive, u, v, w⟩
  simp only [h u v w H.1 H.2]

/-- The signed meeting prism as an actual cycle in the ordered cut chains. -/
def orderedMeetingCycle (twisted : Bool) (hn : 5 ≤ n) :
    LinearMap.ker (d₂ (fourDeletionCutComplex twisted hn)) := by
  let K := fourDeletionCutComplex twisted hn
  refine ⟨meetingCycleValue twisted (orderedTriangleEval (LinearMap.id :
    orderedGroup K 2 →ₗ[ℤ] _)), LinearMap.mem_ker.mpr ?_⟩
  rw [map_meetingCycleValue (twisted := twisted)]
  calc
    _ = meetingCycleValue twisted (edgeCoboundary (orientedEdge (K := K))) := by
      apply meetingCycleValue_congr (hn := hn)
      intro u v w hc hf
      have hd : (@LinearOrder.toDecidableEq (Vertex n) inferInstance) =
          (instDecidableEqProd : DecidableEq (Vertex n)) := Subsingleton.elim _ _
      apply orientedTriangle_boundary
      · rwa [hd]
      · rwa [hd]
    _ = 0 := meetingCycle_boundary_zero twisted _


private theorem orderedMeetingCycle_eval
    (α : orderedGroup (fourDeletionCutComplex twisted hn) 2 →ₗ[ℤ] A) :
    α (orderedMeetingCycle twisted hn) = meetingCycleValue twisted (orderedTriangleEval α) := by
  change α (meetingCycleValue twisted _) = _
  rw [map_meetingCycleValue]
  simp only [orderedTriangleEval_natural]

/-- Integral majority evaluation, extended linearly from the increasing triangles. -/
def orderedMajority (twisted : Bool) (hn : 5 ≤ n) :
    orderedGroup (fourDeletionCutComplex twisted hn) 2 →ₗ[ℤ] ℤ :=
  faceCochain fun s =>
    let f := s.val.orderEmbOfFin s.property.2
    majorityEval (f 0) (f 1) (f 2)

private theorem orderedMajority_agrees (h : Allowed n twisted) (u v w : Vertex n)
    (hc : ({u, v, w} : Finset (Vertex n)).card = 3)
    (hf : ({u, v, w} : Finset (Vertex n)) ∈ fourDeletionCutComplex twisted hn) :
    orderedTriangleEval (orderedMajority twisted hn) u v w =
      (majorityCocycle h hn).eval u v w := by
  have hd : (@LinearOrder.toDecidableEq (Vertex n) inferInstance) =
      (instDecidableEqProd : DecidableEq (Vertex n)) := Subsingleton.elim _ _
  apply triangle_eq_on_faces (K := fourDeletionCutComplex twisted hn) _ _
    (orderedTriangleEval_swap _) (majorityCocycle h hn).swap
    (orderedTriangleEval_cycle _) (majorityCocycle h hn).cycle
  · intro a b c hab hbc hm
    let : DecidableEq (Vertex n) := LinearOrder.toDecidableEq
    let s : Face (fourDeletionCutComplex twisted hn) 2 :=
      ⟨{a, b, c}, hm, increasing_triple_card hab hbc⟩
    have hvec := triple_orderEmb s rfl hab hbc
    rw [orderedTriangleEval_of_lt _ hab hbc s rfl, orderedMajority, faceCochain_generator]
    dsimp only
    rw [← hvec]
    rfl
  · rwa [hd]
  · rwa [hd]

private theorem orderedMajority_cycle (h : Allowed n twisted) :
    orderedMajority twisted hn (orderedMeetingCycle twisted hn) = 1 := by
  rw [orderedMeetingCycle_eval]
  exact (meetingCycleValue_congr (hn := hn) (orderedMajority_agrees h)).trans
    (meetingCycleValue_majorityCocycle h hn)

private theorem orderedMajority_closed (h : Allowed n twisted)
    (x : orderedGroup (fourDeletionCutComplex twisted hn) 3) :
    orderedMajority twisted hn (d₃ (fourDeletionCutComplex twisted hn) x) = 0 := by
  let K := fourDeletionCutComplex twisted hn
  have hzero : (orderedMajority twisted hn).comp (d₃ K) = 0 := by
    apply linearMap_eq_of_faceGenerators
    intro s
    let f := s.val.orderEmbOfFin s.property.2
    have hset := face_eq_quadruple s
    dsimp only at hset
    have hd : (@LinearOrder.toDecidableEq (Vertex n) inferInstance) =
        (instDecidableEqProd : DecidableEq (Vertex n)) := Subsingleton.elim _ _
    rw [hd] at hset
    have hclosed := (majorityCocycle h hn).closed (f 0) (f 1) (f 2) (f 3)
      (hset ▸ s.property.2) (hset ▸ s.property.1)
    have he (i : Fin 4) : orderedMajority twisted hn
        (faceGenerator K (eraseFace K s ((s.val.orderIsoOfFin s.property.2) i))) =
        majorityEval (f (i.succAbove 0)) (f (i.succAbove 1)) (f (i.succAbove 2)) := by
      rw [orderedMajority, faceCochain_generator]
      simp only [eraseFace_orderEmb, f]
    change orderedMajority twisted hn ((orderedBoundary K 2).hom (faceGenerator K s)) = 0
    rw [boundary_generator_enumerated, map_sum, Fin.sum_univ_four]
    simp only [map_zsmul, he]
    let m := (majorityCocycle h hn).eval
    change (1 : ℤ) • m (f 1) (f 2) (f 3) + (-1 : ℤ) • m (f 0) (f 2) (f 3) +
      (1 : ℤ) • m (f 0) (f 1) (f 3) + (-1 : ℤ) • m (f 0) (f 1) (f 2) = 0
    simpa [sub_eq_add_neg, m] using hclosed
  exact LinearMap.congr_fun hzero x

private theorem boundary_boundary
    (x : orderedGroup (fourDeletionCutComplex twisted hn) 3) :
    d₂ (fourDeletionCutComplex twisted hn) (d₃ (fourDeletionCutComplex twisted hn) x) = 0 :=
  congrArg (fun f : orderedGroup (fourDeletionCutComplex twisted hn) 3 ⟶
    orderedGroup (fourDeletionCutComplex twisted hn) 1 => f.hom x)
    (orderedBoundary_squared _ 1)

private theorem exists_majority_correction (T : SimpleGraph (Vertex n)) (hT : T.IsTree)
    (hsub : T ≤ fourDeletionAuxGraph twisted hn) :
    ∃ η : orderedGroup (fourDeletionCutComplex twisted hn) 1 →ₗ[ℤ] ℤ,
      faceSpan (fourDeletionCutComplex twisted hn) (fourDeletionTreeTriangleComplex T) 2 ≤
        LinearMap.ker (orderedMajority twisted hn -
          η.comp (d₂ (fourDeletionCutComplex twisted hn))) := by
  let collapse := fourDeletionTreeTriangleCollapse T hT
  obtain ⟨η, hη⟩ := solve_edge_coboundary_of_collapse
    (instDecidableEqProd : DecidableEq (Vertex n))
    collapse.val (fourDeletionTreeTriangleComplex_le twisted hn T hsub)
    (fun s h => by have hs := h.2.1; rw [s.property.2] at hs; omega)
    (fun P hP => ((collapse.property.2 P.lower).mpr ⟨P, hP, rfl⟩).1)
    (orderedMajority twisted hn)
  refine ⟨η, Submodule.span_le.mpr ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hη s hs).symm)

omit [LinearOrder (Vertex n)] [Module ℤ A] in
private theorem meetingCycleValue_sub (f g : Vertex n → Vertex n → Vertex n → A) :
    meetingCycleValue twisted (fun u v w => f u v w - g u v w) =
      meetingCycleValue twisted f - meetingCycleValue twisted g := by
  unfold meetingCycleValue
  induction meetingCycle twisted n with
  | nil => simp
  | cons t l ih =>
    rcases t with ⟨positive, u, v, w⟩
    cases positive <;> simp only [List.map_cons, List.sum_cons, Bool.false_eq_true, ite_false,
      ite_true, ih]
    all_goals abel

private theorem exists_orderedEdgeCochain_of_cycle_zero
    (α : orderedGroup (fourDeletionCutComplex twisted hn) 2 →ₗ[ℤ] A)
    (hα : ∀ x, α (d₃ (fourDeletionCutComplex twisted hn) x) = 0)
    (hz : α (orderedMeetingCycle twisted hn) = 0) :
    ∃ β : orderedGroup (fourDeletionCutComplex twisted hn) 1 →ₗ[ℤ] A,
      α = β.comp (d₂ (fourDeletionCutComplex twisted hn)) := by
  let c := orderedTriangleCocycle α hα
  let d := subCoboundary c (normalizingEdge c) (normalizingEdge_diag c) (normalizingEdge_anti c)
  have hvalue : meetingCycleValue twisted d.eval = 0 := by
    change meetingCycleValue twisted (fun u v w =>
      c.eval u v w - edgeCoboundary (normalizingEdge c) u v w) = 0
    rw [meetingCycleValue_sub, meetingCycle_boundary_zero, sub_zero]
    exact (orderedMeetingCycle_eval α).symm.trans hz
  obtain ⟨E, _, _, hE⟩ :=
    (meetingCycleValue_eq_zero_iff d (repeatedColumnZero_sub_normalizingEdge c)).mp hvalue
  let F : Vertex n → Vertex n → A := fun u v => E u v + normalizingEdge c u v
  refine ⟨orderedEdgeCochain F, orderedEdgeCochain_comp_boundary α F ?_⟩
  intro u v w hcard hface
  have hd : (@LinearOrder.toDecidableEq (Vertex n) inferInstance) =
      (instDecidableEqProd : DecidableEq (Vertex n)) := Subsingleton.elim _ _
  have h := hE u v w
  rw [← hd] at h
  have hprim := h hcard hface
  change orderedTriangleEval α u v w - edgeCoboundary (normalizingEdge c) u v w =
    edgeCoboundary E u v w at hprim
  rw [sub_eq_iff_eq_add.mp hprim]
  simp only [F, edgeCoboundary, sub_eq_add_neg, neg_add_rev]
  abel

/-- The integral four-deletion cokernel on the even seam is freely generated
by the ordered meeting prism, for every spanning tree of the auxiliary graph. -/
def fourDeletionCokernelEquivInt (hEven : Allowed n twisted)
    (T : SimpleGraph (Vertex n)) (hT : T.IsTree) (hsub : T ≤ fourDeletionAuxGraph twisted hn) :
    Cokernel (fourDeletionCutComplex twisted hn)
      (faceSpan (fourDeletionCutComplex twisted hn) (fourDeletionTreeTriangleComplex T) 2)
      ≃ₗ[ℤ] ℤ := by
  let K := fourDeletionCutComplex twisted hn
  let B₂ := faceSpan K (fourDeletionTreeTriangleComplex T) 2
  let z := orderedMeetingCycle twisted hn
  let η := Classical.choose (exists_majority_correction T hT hsub)
  let μ := orderedMajority twisted hn - η.comp (d₂ K)
  have hμ₃ (x : orderedGroup K 3) : μ (d₃ K x) = 0 := by
    change orderedMajority twisted hn (d₃ K x) - η (d₂ K (d₃ K x)) = 0
    rw [orderedMajority_closed hEven, boundary_boundary, map_zero, sub_zero]
  have hμ : relations K B₂ ≤ LinearMap.ker μ := by
    apply sup_le (Classical.choose_spec (exists_majority_correction T hT hsub))
    rintro _ ⟨x, rfl⟩
    exact LinearMap.mem_ker.mpr (hμ₃ x)
  have hz : μ z = 1 := by
    change orderedMajority twisted hn z - η (d₂ K z) = 1
    rw [LinearMap.mem_ker.mp z.property, map_zero, sub_zero, orderedMajority_cycle hEven]
  let generate := LinearMap.toSpanSingleton ℤ _ (q K B₂ z)
  let α := q K B₂ - generate.comp μ
  have hα (x : orderedGroup K 3) : α (d₃ K x) = 0 := by
    have hq : q K B₂ (d₃ K x) = 0 :=
      (Submodule.Quotient.mk_eq_zero (relations K B₂)).mpr
        (Submodule.mem_sup_right (LinearMap.mem_range_self _ x))
    change q K B₂ (d₃ K x) - generate (μ (d₃ K x)) = 0
    rw [hq, hμ₃ x, map_zero, sub_zero]
  have hαz : α z = 0 := by
    change q K B₂ z - generate (μ z) = 0
    have hgen : generate 1 = q K B₂ z := by
      change LinearMap.toSpanSingleton ℤ (Cokernel K B₂) (q K B₂ z) 1 = _
      rw [LinearMap.toSpanSingleton_apply]
      exact (int_smul_eq_zsmul (inferInstance : Module ℤ (Cokernel K B₂)) 1 _).trans (one_zsmul _)
    rw [hz, hgen, sub_self]
  let hex := exists_orderedEdgeCochain_of_cycle_zero (A := Cokernel K B₂) α hα hαz
  exact cokernelEquivInt K B₂ (fourDeletionFilling twisted hn T hT hsub) μ hμ z hz
    (Classical.choose hex) (Classical.choose_spec hex)

end BipartiteLadder.FourDeletionCokernel
