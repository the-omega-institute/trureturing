/- GID: D5/S3/Combinatorics/Graph/MutualVisibility/TreeLayerCount
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/MutualVisibility/TreeLayerCount
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: A binomial polynomial counts the connected components of each tree visibility layer. -/

import D5.S3.Combinatorics.Graph.MutualVisibility.TreeLayerCoreChoices
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Section 7 of Fresán-Figueroa, Goldfeder and Lozano-Piña, *Reconfiguration graphs
of mutual-visibility sets* (arXiv:2610.24324v1, DOI 10.48550/arXiv.2610.24324), asks
for closed formulas for tree layer-component counts. Section 2 supplies the
visibility and move definitions. Theorem 5.5 describes a given component as a
Cartesian product over its occupied pendant subtrees. Here a bijection
indexes all components by qualifying choices at connected induced cores,
and a polynomial counts the indices together with the small layers.
See <https://arxiv.org/html/2610.24324v1>. -/

set_option autoImplicit false

open SimpleGraph

namespace D5.S3.Combinatorics.Graph.MutualVisibility.TreeLayer

section

/-! ## Layers with at most two tokens -/

open D5.S3.Combinatorics.Graph.MutualVisibility (visible_empty visible_singleton visible_pair)

variable {V : Type*} [DecidableEq V]

private theorem layer_adj_inserts {H : SimpleGraph V} {k : ℕ} {p q : LayerVertex H k}
    {x y : V} {R : Finset V} (hxy : H.Adj x y) (hx : x ∉ R) (hy : y ∉ R)
    (hp : p.val.val = insert x R) (hq : q.val.val = insert y R) : (Layer H k).Adj p q := by
  have hi : p.val.val ∩ q.val.val = R := by
    rw [hp, hq]
    ext t
    simp only [Finset.mem_inter, Finset.mem_insert]
    grind [hxy.ne]
  exact (layer_adj_iff_slide p q).mpr ⟨x, y, hxy, hi.symm ▸ hx, hi.symm ▸ hy,
    hp.trans (congrArg (insert x) hi.symm), hq.trans (congrArg (insert y) hi.symm)⟩

private theorem layer_zero_component_count (H : SimpleGraph V) :
    Nat.card (Layer H 0).ConnectedComponent = 1 := by
  let p : LayerVertex H 0 := ⟨⟨∅, visible_empty H⟩, rfl⟩
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨(Layer H 0).connectedComponentMk p, fun c => ?_⟩
  obtain ⟨q, rfl⟩ := Quot.exists_rep c
  have hq : q = p := Subtype.ext (Subtype.ext (Finset.card_eq_zero.mp q.property))
  exact congrArg (Layer H 0).connectedComponentMk hq

private def singletonVertex (H : SimpleGraph V) (x : V) : LayerVertex H 1 :=
  ⟨⟨{x}, visible_singleton H x⟩, Finset.card_singleton _⟩

private theorem layer_one_component_count {H : SimpleGraph V} (hH : H.Connected) :
    Nat.card (Layer H 1).ConnectedComponent = 1 := by
  let f : H →g Layer H 1 :=
    ⟨singletonVertex H, fun {x y} h => layer_adj_inserts (R := ∅) h (by simp) (by simp) rfl rfl⟩
  obtain ⟨r⟩ := hH.nonempty
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨(Layer H 1).connectedComponentMk (f r), fun c => ?_⟩
  obtain ⟨q, rfl⟩ := Quot.exists_rep c
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp q.property
  have hq : q = f x := Subtype.ext (Subtype.ext hx)
  exact (congrArg (Layer H 1).connectedComponentMk hq).trans
    (ConnectedComponent.sound ((hH x r).map f))

private def pairVertex {H : SimpleGraph V} (hH : H.Connected) (x y : V) (hxy : x ≠ y) :
    LayerVertex H 2 :=
  ⟨⟨{x, y}, visible_pair hH x y⟩, by simp [hxy]⟩

private theorem pairVertex_comm {H : SimpleGraph V} (hH : H.Connected) {x y : V}
    (hxy : x ≠ y) : pairVertex hH x y hxy = pairVertex hH y x hxy.symm := by
  apply Subtype.ext
  apply Subtype.ext
  exact Finset.pair_comm _ _

private theorem pair_slide {H : SimpleGraph V} (hH : H.Connected) {x y z : V}
    (hxy : H.Adj x y) (hx : x ≠ z) (hy : y ≠ z) :
    (Layer H 2).Adj (pairVertex hH x z hx) (pairVertex hH y z hy) :=
  layer_adj_inserts (R := {z}) hxy (by simpa) (by simpa) rfl rfl

private theorem pair_reaches_with_endpoint {H : SimpleGraph V} (hH : H.Connected)
    {x r : V} (w : H.Walk x r) {y : V} (hxy : x ≠ y) :
    ∃ z : V, ∃ hrz : r ≠ z,
      (Layer H 2).Reachable (pairVertex hH x y hxy) (pairVertex hH r z hrz) := by
  induction w generalizing y with
  | nil => exact ⟨y, hxy, Reachable.rfl⟩
  | @cons a b c hab p ih =>
    by_cases hby : b = y
    · subst y
      obtain ⟨z, hcz, hr⟩ := ih hab.ne.symm
      exact ⟨z, hcz, pairVertex_comm hH hxy ▸ hr⟩
    · obtain ⟨z, hcz, hr⟩ := ih hby
      exact ⟨z, hcz, (pair_slide hH hab hxy hby).reachable.trans hr⟩

private theorem layer_two_component_count {H : SimpleGraph V} (hH : H.Connected)
    [Fintype V] :
    Nat.card (Layer H 2).ConnectedComponent = if 2 ≤ Fintype.card V then 1 else 0 := by
  classical
  by_cases hcard : 2 ≤ Fintype.card V
  · rw [ite_eq_left hcard]
    let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨r⟩ := hH.nonempty
    obtain ⟨u, hru⟩ := exists_ne r
    obtain ⟨w⟩ := hH r u
    have hrn := w.adj_snd (Walk.not_nil_of_ne hru.symm)
    let t := w.snd
    let root := pairVertex hH r t hrn.ne
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨(Layer H 2).connectedComponentMk root, fun c => ?_⟩
    obtain ⟨q, rfl⟩ := Quot.exists_rep c
    obtain ⟨a, b, hab, hq⟩ := Finset.card_eq_two.mp q.property
    have hq' : q = pairVertex hH a b hab := Subtype.ext (Subtype.ext hq)
    obtain ⟨p⟩ := hH a r
    obtain ⟨z, hrz, hr⟩ := pair_reaches_with_endpoint hH p hab
    obtain ⟨g, hg⟩ := (hH z r).exists_isPath
    have hn : ¬g.Nil := Walk.not_nil_of_ne hrz.symm
    let s := g.penultimate
    have hsr : H.Adj s r := g.adj_penultimate hn
    have hs : ∀ v ∈ g.dropLast.support, v ≠ r := by
      have hd := hg.support_nodup
      rw [← g.support_dropLast_concat hn, List.nodup_append'] at hd
      intro v hv h
      exact hd.2.2 hv (by simp [h])
    let f : (H.induce {v : V | v ≠ r}) →g Layer H 2 :=
      ⟨fun v => pairVertex hH v.val r v.property,
        fun {v w} h => pair_slide hH h v.property w.property⟩
    have hmove : (Layer H 2).Reachable (pairVertex hH z r hrz.symm) (pairVertex hH s r hsr.ne) := by
      exact ((g.dropLast.induce _ hs).reachable).map f
    have hfinal : (Layer H 2).Reachable (pairVertex hH s r hsr.ne) root := by
      by_cases hst : s = t
      · have he : pairVertex hH s r hsr.ne = root := by
          unfold root
          apply Subtype.ext
          apply Subtype.ext
          change ({s, r} : Finset V) = {r, t}
          rw [hst, Finset.pair_comm]
        exact he ▸ Reachable.rfl
      · have hts : t ≠ s := Ne.symm hst
        have h₁ := (pair_slide hH hrn hsr.ne.symm hts).reachable
        have h₂ := (pair_slide hH hsr hst hrn.ne).reachable
        have hc := (pairVertex_comm hH hts)
        have h₀ := pairVertex_comm hH hsr.ne
        exact h₀ ▸ h₁.trans (hc.symm ▸ h₂)
    have hc := pairVertex_comm hH hrz
    exact ConnectedComponent.sound (hq'.symm ▸ hr.trans ((hc.symm ▸ hmove).trans hfinal))
  · rw [ite_eq_right hcard]
    have hi : IsEmpty (LayerVertex H 2) := ⟨fun q => hcard (q.property ▸ q.val.val.card_le_univ)⟩
    have he : IsEmpty (Layer H 2).ConnectedComponent := ⟨fun c => by
      obtain ⟨q, _⟩ := Quot.exists_rep c
      exact hi.false q⟩
    let : IsEmpty (Layer H 2).ConnectedComponent := he
    exact Nat.card_eq_zero.mpr (Or.inl he)

end

section

/-! ## The component-count polynomial -/

open Polynomial
open scoped BigOperators

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- A nonempty vertex set inducing a connected subgraph. -/
abbrev ConnectedCore (H : SimpleGraph V) :=
  {K : Set V // K.Nonempty ∧ (H.induce K).Preconnected}

/-- The neighbors of a core vertex in the complement of the core. -/
noncomputable def outsideNeighbors (H : SimpleGraph V) {K : Set V} (v : K) : Finset V := by
  classical
  exact Finset.univ.filter fun x => x ∉ K ∧ H.Adj v.val x

/-- The binomial generating polynomial for qualifying choices at a single core vertex. -/
noncomputable def coreFactor (H : SimpleGraph V) {K : Set V} (v : K) : Polynomial ℕ :=
  let m := (outsideNeighbors H v).card
  ∑ j ∈ (Finset.range (m + 1)).filter (fun j => attachmentMinimum (coreDegree H K v) ≤ j),
    C (m.choose j) * X ^ j

/-- The sum over cores of the products of the factors at their vertices. -/
noncomputable def corePolynomial (H : SimpleGraph V) : Polynomial ℕ := by
  classical
  exact ∑ K : ConnectedCore H, ∏ v : K.val, coreFactor H v

/-- The component counts for layers zero, one and two. -/
noncomputable def smallLayerPolynomial (V : Type*) [Fintype V] : Polynomial ℕ :=
  1 + X + C (if 2 ≤ Fintype.card V then 1 else 0) * X ^ 2

private abbrev LocalChoices (H : SimpleGraph V) {K : Set V} (v : K) :=
  {A : Finset V // A ⊆ outsideNeighbors H v ∧ attachmentMinimum (coreDegree H K v) ≤ A.card}

private abbrev CoreFamilies (H : SimpleGraph V) :=
  Σ K : ConnectedCore H, ∀ v : K.val, LocalChoices H v

private noncomputable def familyTokens {H : SimpleGraph V} (F : CoreFamilies H) : Finset V :=
  chosenNeighbors (fun v : F.1.val => (F.2 v).val)

omit [DecidableEq V] in
private theorem familyOutside {H : SimpleGraph V} (F : CoreFamilies H) :
    OutsideNeighborChoices H F.1.val (fun v => (F.2 v).val) := by
  intro v x hx
  have h := (F.2 v).property.1 hx
  simpa [outsideNeighbors] using h

open scoped Classical in
omit [DecidableEq V] in
private theorem coreFactor_sum {H : SimpleGraph V} {K : Set V} (v : K)
    [Fintype (LocalChoices H v)] :
    coreFactor H v = ∑ A : LocalChoices H v, X ^ A.val.card := by
  classical
  let m := (outsideNeighbors H v).card
  let a := attachmentMinimum (coreDegree H K v)
  let t := (Finset.range (m + 1)).filter (a ≤ ·)
  have ht (A : LocalChoices H v) (_ : A ∈ Finset.univ) : A.val.card ∈ t :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.card_le_card A.property.1)), A.property.2⟩
  change (∑ j ∈ t, C (m.choose j) * X ^ j) = _
  rw [← Finset.sum_fiberwise_of_maps_to ht (fun A => (X : Polynomial ℕ) ^ A.val.card)]
  apply Finset.sum_congr rfl
  intro j hj
  have haj := (Finset.mem_filter.mp hj).2
  have hcard : (Finset.univ.filter (fun A : LocalChoices H v => A.val.card = j)).card =
      m.choose j := by
    let F := Finset.univ.filter (fun A : LocalChoices H v => A.val.card = j)
    have he : F.image Subtype.val = (outsideNeighbors H v).powersetCard j := by
      ext B
      simp only [F, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨A, hp⟩, hA, rfl⟩
        exact ⟨hp.1, hA⟩
      · rintro ⟨hB, hBj⟩
        exact ⟨⟨B, hB, hBj.symm ▸ haj⟩, hBj, rfl⟩
    rw [← Finset.card_image_of_injective F Subtype.val_injective, he, Finset.card_powersetCard]
  calc
    C (m.choose j) * X ^ j =
        ∑ _A ∈ Finset.univ.filter (fun A : LocalChoices H v => A.val.card = j),
          (X : Polynomial ℕ) ^ j := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
      rfl
    _ = _ := Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.mp hA).2]

open scoped Classical in
private theorem corePolynomial_sum {H : SimpleGraph V} (hH : H.IsTree) :
    corePolynomial H = ∑ F : CoreFamilies H, X ^ (familyTokens F).card := by
  classical
  unfold corePolynomial
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro K _
  simp_rw [coreFactor_sum]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro A _
  rw [Finset.prod_pow_eq_pow_sum]
  have hc := card_chosenNeighbors_eq_sum hH K.property.1 K.property.2 (familyOutside ⟨K, A⟩)
  congr 1
  convert hc.symm using 1
  · exact congrArg (fun s : Finset K.val => ∑ v ∈ s, (A v).val.card)
      (congrArg (@Finset.univ K.val) (Subsingleton.elim _ _))
  · rfl

private def familyEquiv (H : SimpleGraph V) (k : ℕ) :
    {F : CoreFamilies H // (familyTokens F).card = k} ≃ CoreChoice H k where
  toFun F := ⟨F.val.1.val, F.val.1.property.1, F.val.1.property.2, fun v => (F.val.2 v).val,
    familyOutside F.val, fun v => (F.val.2 v).property.2, F.property⟩
  invFun D := ⟨⟨⟨D.core, D.nonempty, D.preconnected⟩, fun v => ⟨D.choices v,
    fun x hx => by
      simpa [outsideNeighbors] using D.outside v x hx,
    D.minimum v⟩⟩, D.card_eq⟩
  left_inv F := by cases F; rfl
  right_inv D := by cases D; rfl

private theorem corePolynomial_coeff {H : SimpleGraph V} (hH : H.IsTree) (k : ℕ) :
    (corePolynomial H).coeff k = Nat.card (CoreChoice H k) := by
  classical
  rw [corePolynomial_sum hH, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow, eq_comm (a := k)]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    Nat.card_congr (familyEquiv H k)]
  rfl

/-- The coefficient of degree `k` counts the connected components of the actual slide layer. -/
theorem layer_component_count_eq_coeff {H : SimpleGraph V} (hH : H.IsTree) (k : ℕ) :
    Nat.card (Layer H k).ConnectedComponent =
      (smallLayerPolynomial V + corePolynomial H).coeff k := by
  rw [Polynomial.coeff_add, corePolynomial_coeff hH]
  by_cases hk : 3 ≤ k
  · rw [Nat.card_congr (coreChoiceEquivLayerComponents hH hk).symm]
    have hn0 : k ≠ 0 := by omega
    have hn1 : k ≠ 1 := by omega
    have hn2 : k ≠ 2 := by omega
    simp only [smallLayerPolynomial, Polynomial.coeff_add, Polynomial.coeff_one,
      Polynomial.coeff_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [hn0, hn1.symm, hn2]
  · have he : IsEmpty (CoreChoice H k) := ⟨fun D => hk
      (D.card_eq ▸ (realize_outsideNeighborChoices hH D.nonempty D.preconnected
        D.outside D.minimum).2.2.2.2.2.2)⟩
    rw [Nat.card_eq_zero.mpr (Or.inl he), Nat.add_zero]
    interval_cases k
    · rw [layer_zero_component_count]
      simp only [smallLayerPolynomial, Polynomial.coeff_add, Polynomial.coeff_one,
        Polynomial.coeff_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp
    · rw [layer_one_component_count hH.connected]
      simp only [smallLayerPolynomial, Polynomial.coeff_add, Polynomial.coeff_one,
        Polynomial.coeff_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp
    · rw [layer_two_component_count hH.connected]
      simp only [smallLayerPolynomial, Polynomial.coeff_add, Polynomial.coeff_one,
        Polynomial.coeff_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split <;> simp

end

end D5.S3.Combinatorics.Graph.MutualVisibility.TreeLayer
