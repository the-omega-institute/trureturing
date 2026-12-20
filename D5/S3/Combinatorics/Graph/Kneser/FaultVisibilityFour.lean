/- GID: D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityFour
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Kneser/FaultVisibilityFour
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Exact mutual and outer Kneser visibility at order k + 4. -/

import D5.S3.Combinatorics.Graph.Kneser.FaultVisibilitySix

/-! Omega original.

At order `n = k + 4` with `60 ≤ k`, mutual and outer shortest-path
visibility attain maxima of `n.choose 2 - k - 7` and
`n.choose 2 - k - 10`. On each active ground triple, the feasibility
condition counts omitted pairs disjoint from the triple.

For the mutual upper bound, a universal vertex in the omitted graph leaves
three residual edges. A three-leaf cover of those edges has at most one
internal edge and touches at least six omitted edges. The nonuniversal cases
use degree and neighborhood bounds. For the outer upper bound, independent
triples constrain the omitted degrees, and the degree sum rules out the
remaining degree patterns.

For mutual attainment, omit a spanning star and four disjoint edges among
its leaves. For outer attainment, omit three disjoint four-vertex cliques
and a cycle on the remaining vertices.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Kneser.FaultVisibility

open Finset DegreeTriple
open scoped BigOperators

noncomputable section

private theorem budget_four (k : ℕ) (hk : 60 ≤ k) :
    k + 1 + (commonNeighborCount (k + 4) - (k + 1)) = commonNeighborCount (k + 4) := by
  have h := choose_ge_pred (n := k) (by omega)
  rw [commonNeighborCount, show k + 4 - 3 = k + 1 by omega, Nat.choose_succ_succ,
    Nat.choose_one_right]
  apply Nat.add_sub_of_le
  change k + 1 ≤ k + k.choose 2
  omega

open scoped Classical in
theorem omissionFeasible_iff_touching {n t k : ℕ} (Y : Finset (Edge n)) :
    OmissionFeasible Y t k ↔
      ∀ T : Finset (Fin n), T.card = 3 →
        t + (internal (omittedGraph Y) T).card ≤ 3 →
        (touching (omittedGraph Y) T).card + (k + 1) ≤ Y.card := by
  constructor
  · intro h T hT hactive
    rw [omitted_internal] at hactive
    have := h T hT hactive
    have := touching_count Y T
    omega
  · intro h T hT hactive
    change t + (Y ∩ pairs T).card ≤ 3 at hactive
    rw [← omitted_internal] at hactive
    have := h T hT hactive
    have := touching_count Y T
    omega

section ThreeEdges

variable {V : Type*} [DecidableEq V]

private theorem cover_three_of_overlap (S : Finset V) (hS : 5 < S.card)
    (x u v : V) (e : Sym2 V) (hu : ¬s(x, u).IsDiag) (hv : ¬s(x, v).IsDiag)
    (he : ¬e.IsDiag)
    (hx : x ∈ S) (hE : e.toFinset ⊆ S) :
    ∃ T : Finset V, T ⊆ S ∧ T.card = 3 ∧
      (∀ f ∈ ({s(x, u), s(x, v), e} : Finset (Sym2 V)), ¬Disjoint f.toFinset T) ∧
      (({s(x, u), s(x, v), e} : Finset (Sym2 V)).filter (fun f => f.toFinset ⊆ T)).card ≤ 1 := by
  obtain ⟨y, hy, hyx⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x} : Finset V).card < e.toFinset.card by
      rw [Sym2.card_toFinset_of_not_isDiag _ he, card_singleton]; decide)
  have hxy : x ≠ y := by simpa [ne_comm] using hyx
  obtain ⟨z, hz, hzo⟩ := exists_mem_notMem_of_card_lt_card
    (show (({x, u, v} : Finset V) ∪ e.toFinset).card < S.card by
      have h := card_union_le ({x, u, v} : Finset V) e.toFinset
      have h' := card_insert_le x ({u, v} : Finset V)
      have h'' : ({u, v} : Finset V).card ≤ 2 := (card_insert_le _ _).trans (by simp)
      rw [Sym2.card_toFinset_of_not_isDiag _ he] at h
      omega)
  have hz_left : z ∉ ({x, u, v} : Finset V) := fun h => hzo (mem_union_left _ h)
  have hz_e : z ∉ e.toFinset := fun h => hzo (mem_union_right _ h)
  have hxz : x ≠ z := fun h => hz_left (by simp [← h])
  have hyz : y ≠ z := fun h => hz_e (h ▸ hy)
  let T : Finset V := {x, y, z}
  refine ⟨T, by simpa [T, insert_subset_iff] using ⟨hx, hE hy, hz⟩,
    by simp [T, hxy, hxz, hyz], ?_, ?_⟩
  · intro f hf
    simp only [mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact not_disjoint_iff.mpr ⟨x, by simp [Sym2.toFinset_mk_eq], by simp [T]⟩
    · exact not_disjoint_iff.mpr ⟨x, by simp [Sym2.toFinset_mk_eq], by simp [T]⟩
    · exact not_disjoint_iff.mpr ⟨y, hy, by simp [T]⟩
  · calc
      _ ≤ ({s(x, y)} : Finset (Sym2 V)).card := by
        apply card_le_card
        intro f hf
        obtain ⟨hf, hsub⟩ := mem_filter.mp hf
        have hz_f : z ∉ f.toFinset := by
          simp only [mem_insert, mem_singleton] at hf
          rcases hf with rfl | rfl | rfl
          · exact fun h => hz_left (by
              simp only [Sym2.toFinset_mk_eq, mem_insert, mem_singleton] at h
              rcases h with rfl | rfl <;> simp)
          · exact fun h => hz_left (by
              simp only [Sym2.toFinset_mk_eq, mem_insert, mem_singleton] at h
              rcases h with rfl | rfl <;> simp)
          · exact hz_e
        have hsub' : f.toFinset ⊆ ({x, y} : Finset V) := by
          intro w hw
          have ht := hsub hw
          simp only [T, mem_insert, mem_singleton] at ht ⊢
          rcases ht with h | h | rfl
          · exact Or.inl h
          · exact Or.inr h
          · exact (hz_f hw).elim
        have hnd : ¬f.IsDiag := by
          simp only [mem_insert, mem_singleton] at hf
          rcases hf with rfl | rfl | rfl
          · exact hu
          · exact hv
          · exact he
        have heq := eq_of_subset_of_card_le hsub' (by
          rw [card_pair hxy, Sym2.card_toFinset_of_not_isDiag _ hnd])
        have hx_f : x ∈ f := Sym2.mem_toFinset.mp (by simp [heq])
        have hy_f : y ∈ f := Sym2.mem_toFinset.mp (by simp [heq])
        exact mem_singleton.mpr ((Sym2.mem_and_mem_iff hxy).mp ⟨hx_f, hy_f⟩)
      _ = 1 := card_singleton _

/-- Three edges in a set of at least six vertices have a three-vertex cover
with at most one of the edges internal to the cover. -/
theorem three_edges_cover (R : Finset (Sym2 V)) (S : Finset V) (hR : R.card = 3)
    (hS : 5 < S.card) (hedges : ∀ e ∈ R, ¬e.IsDiag ∧ e.toFinset ⊆ S) :
    ∃ T : Finset V, T ⊆ S ∧ T.card = 3 ∧
      (∀ f ∈ R, ¬Disjoint f.toFinset T) ∧
      (R.filter (fun f => f.toFinset ⊆ T)).card ≤ 1 := by
  obtain ⟨e, f, g, hef, heg, hfg, rfl⟩ := card_eq_three.mp hR
  have he := hedges e (by simp)
  have hf := hedges f (by simp)
  have hg := hedges g (by simp)
  have overlap (i j l : Sym2 V) (hd : ¬Disjoint i.toFinset j.toFinset)
      (hi : ¬i.IsDiag) (hj : ¬j.IsDiag) (hl : ¬l.IsDiag)
      (hiS : i.toFinset ⊆ S) (hlS : l.toFinset ⊆ S) :
      ∃ T : Finset V, T ⊆ S ∧ T.card = 3 ∧
        (∀ w ∈ ({i, j, l} : Finset (Sym2 V)), ¬Disjoint w.toFinset T) ∧
        (({i, j, l} : Finset (Sym2 V)).filter (fun w => w.toFinset ⊆ T)).card ≤ 1 := by
    obtain ⟨x, hxi, hxj⟩ := not_disjoint_iff.mp hd
    have hxS := hiS hxi
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp hxi)
    obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp hxj)
    exact cover_three_of_overlap S hS x u v l hi hj hl hxS hlS
  by_cases h₁ : ¬Disjoint e.toFinset f.toFinset
  · exact overlap e f g h₁ he.1 hf.1 hg.1 he.2 hg.2
  by_cases h₂ : ¬Disjoint e.toFinset g.toFinset
  · have hp : ({e, g, f} : Finset (Sym2 V)) = {e, f, g} := by
      ext
      simp [or_comm]
    simpa only [hp] using overlap e g f h₂ he.1 hg.1 hf.1 he.2 hf.2
  by_cases h₃ : ¬Disjoint f.toFinset g.toFinset
  · have hp : ({f, g, e} : Finset (Sym2 V)) = {e, f, g} := by
      ext
      simp [or_comm, or_left_comm]
    simpa only [hp] using overlap f g e h₃ hf.1 hg.1 he.1 hf.2 he.2
  push Not at h₁ h₂ h₃
  induction e using Sym2.inductionOn with
  | _ a a' =>
    induction f using Sym2.inductionOn with
    | _ b b' =>
      induction g using Sym2.inductionOn with
      | _ c c' =>
        simp only [Sym2.toFinset_mk_eq] at h₁ h₂ h₃ he hf hg
        have hsep {p p' q q' : V} (h : Disjoint ({p, p'} : Finset V) {q, q'}) :
            p ≠ q ∧ p ≠ q' ∧ p' ≠ q ∧ p' ≠ q' := by
          simpa [and_assoc, and_left_comm, ne_comm] using h
        obtain ⟨hab, hab', ha'b, ha'b'⟩ := hsep h₁
        obtain ⟨hac, hac', ha'c, ha'c'⟩ := hsep h₂
        obtain ⟨hbc, hbc', hb'c, hb'c'⟩ := hsep h₃
        let T : Finset V := {a, b, c}
        refine ⟨T, by
          rw [show T = {a, b, c} from rfl, insert_subset_iff, insert_subset_iff,
            singleton_subset_iff]
          exact ⟨he.2 (mem_insert_self _ _), hf.2 (mem_insert_self _ _),
            hg.2 (mem_insert_self _ _)⟩,
          by simp [T, hab, hac, hbc], ?_, ?_⟩
        · intro w hw
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact not_disjoint_iff.mpr ⟨a, by simp [Sym2.toFinset_mk_eq], by simp [T]⟩
          · exact not_disjoint_iff.mpr ⟨b, by simp [Sym2.toFinset_mk_eq], by simp [T]⟩
          · exact not_disjoint_iff.mpr ⟨c, by simp [Sym2.toFinset_mk_eq], by simp [T]⟩
        · have haa' : a ≠ a' := by simpa using he.1
          have hbb' : b ≠ b' := by simpa using hf.1
          have hcc' : c ≠ c' := by simpa using hg.1
          have hempty : ({s(a, a'), s(b, b'), s(c, c')} : Finset (Sym2 V)).filter
              (fun w => w.toFinset ⊆ T) = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro w hw
            obtain ⟨hw, hsub⟩ := mem_filter.mp hw
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · have h := hsub (show a' ∈ s(a, a').toFinset by simp [Sym2.toFinset_mk_eq])
              simp [T, haa'.symm, ha'b, ha'c] at h
            · have h := hsub (show b' ∈ s(b, b').toFinset by simp [Sym2.toFinset_mk_eq])
              simp [T, hab'.symm, hbb'.symm, hb'c] at h
            · have h := hsub (show c' ∈ s(c, c').toFinset by simp [Sym2.toFinset_mk_eq])
              simp [T, hac'.symm, hbc'.symm, hcc'.symm] at h
          rw [hempty, card_empty]
          decide

end ThreeEdges

section Incidence

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem degree_le_touching {v : V} {T : Finset V} (hv : v ∈ T) :
    G.degree v ≤ (touching G T).card := by
  rw [← G.card_incidenceFinset_eq_degree]
  exact card_le_card (fun e he => mem_biUnion.mpr ⟨v, hv, he⟩)

theorem card_residual_edges (a : V) :
    (G.edgeFinset.filter (fun e => a ∉ e)).card + G.degree a = G.edgeFinset.card := by
  rw [← G.card_incidenceFinset_eq_degree, G.incidenceFinset_eq_filter, add_comm]
  exact card_filter_add_card_filter_not _

/-- When a universal vertex leaves exactly three edges off its star, some three leaves
contain at most one edge and collectively meet at least six edges. -/
theorem universal_three_residual_obstruction (a : V) (ha : G.IsUniversal a)
    (hV : 6 < Fintype.card V)
    (hE : G.edgeFinset.card = Fintype.card V + 2) :
    ∃ T : Finset V, T.card = 3 ∧ (internal G T).card ≤ 1 ∧ 6 ≤ (touching G T).card := by
  let S := (univ : Finset V).erase a
  let R := G.edgeFinset.filter (fun e => a ∉ e)
  have hS : 5 < S.card := by simp [S, card_erase_of_mem (mem_univ a)]; omega
  have hR : R.card = 3 := by
    have h := card_residual_edges G a
    rw [(G.degree_eq_card_sub_one a).mpr ha, hE] at h
    change R.card + _ = _ at h
    omega
  obtain ⟨T, hTS, hT, hcover, hI⟩ := three_edges_cover R S hR hS (by
    intro e he
    obtain ⟨heG, hea⟩ := mem_filter.mp he
    refine ⟨G.not_isDiag_of_mem_edgeFinset heG, ?_⟩
    intro v hv
    exact mem_erase.mpr ⟨fun h => hea (h ▸ Sym2.mem_toFinset.mp hv), mem_univ _⟩)
  have haT : a ∉ T := fun h => notMem_erase _ _ (hTS h)
  have hi : internal G T = R.filter (fun e => e.toFinset ⊆ T) := by
    ext e
    simp only [internal, R, mem_filter, and_assoc]
    exact ⟨fun ⟨he, hTe⟩ => ⟨he, fun h => haT (hTe (Sym2.mem_toFinset.mpr h)), hTe⟩,
      fun ⟨he, _, hTe⟩ => ⟨he, hTe⟩⟩
  let A := T.image (fun v => s(a, v))
  have hA : A.card = 3 := by
    rw [show A = T.image (fun v => s(a, v)) from rfl, card_image_of_injective, hT]
    intro x y h
    rcases Sym2.eq_iff.mp h with ⟨_, hxy⟩ | ⟨hay, hxa⟩
    · exact hxy
    · exact hxa.trans hay
  have hdis : Disjoint R A := by
    apply disjoint_left.mpr
    intro e he he'
    obtain ⟨v, _, rfl⟩ := mem_image.mp he'
    exact (mem_filter.mp he).2 (by simp)
  have touches {e : Sym2 V} (he : e ∈ G.edgeFinset) {v : V} (hv : v ∈ T)
      (hve : v ∈ e) : e ∈ touching G T := by
    refine mem_biUnion.mpr ⟨v, hv, ?_⟩
    rw [G.incidenceFinset_eq_filter]
    exact mem_filter.mpr ⟨he, hve⟩
  have hsub : R ∪ A ⊆ touching G T := by
    intro e he
    rcases mem_union.mp he with he | he
    · obtain ⟨v, hve, hv⟩ := not_disjoint_iff.mp (hcover e he)
      exact touches (mem_filter.mp he).1 hv (Sym2.mem_toFinset.mp hve)
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp he
      have hav : a ≠ v := fun h => haT (h ▸ hv)
      exact touches (SimpleGraph.mem_edgeFinset.mpr (ha hav)) hv (by simp)
  refine ⟨T, hT, by rwa [hi], ?_⟩
  have h := card_le_card hsub
  rw [card_union_of_disjoint hdis, hR, hA] at h
  exact h

end Incidence

private theorem mutual_four_omissions_forbidden (k : ℕ) (hk : 60 ≤ k)
    (Y : Finset (Edge (k + 4))) (hcard : Y.card = k + 6) :
    ¬ OmissionFeasible Y 2 k := by
  classical
  intro hY
  let G := omittedGraph Y
  have triple_cap {a b c : Fin (k + 4)} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (hi : (internal G {a, b, c}).card ≤ 1) : (touching G {a, b, c}).card ≤ 5 := by
    have hT : ({a, b, c} : Finset (Fin (k + 4))).card = 3 := by simp [hab, hac, hbc]
    have h := (omissionFeasible_iff_touching Y).mp hY _ hT (by
      change 2 + (internal G {a, b, c}).card ≤ 3
      omega)
    change (touching G {a, b, c}).card + (k + 1) ≤ Y.card at h
    omega
  have hGcard : G.edgeFinset.card = k + 6 := (omitted_card Y).trans hcard
  by_cases hd5 : ∀ v, G.degree v ≤ 5
  · let S : Finset (Fin (k + 4)) := {v | 1 < G.degree v}
    have hS : 17 ≤ S.card := by
      have h := degree_sum_le_of_degree_le (low := 1) G hd5
      rw [Fintype.card_fin, Nat.mul_one, hGcard] at h
      change 2 * (k + 6) ≤ k + 4 + 4 * S.card at h
      omega
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨b, hb, hab, _, hnab, _⟩ :=
      exists_outside_neighborhoods G S a a (by have := hd5 a; omega)
    obtain ⟨c, hc, hac, hbc, hnac, hnbc⟩ :=
      exists_outside_neighborhoods G S a b (by have := hd5 a; have := hd5 b; omega)
    have hi : (internal G {a, b, c}).card = 0 := by
      simpa [hnab, hnac, hnbc] using internal_triple_card G hab hac hbc
    have ht := touching_add_internal G hab hac hbc
    have hcap := triple_cap hab hac hbc (by rw [hi]; decide)
    have hda : 1 < G.degree a := (mem_filter.mp ha).2
    have hdb : 1 < G.degree b := (mem_filter.mp hb).2
    have hdc : 1 < G.degree c := (mem_filter.mp hc).2
    omega
  push Not at hd5
  obtain ⟨a, ha⟩ := hd5
  have hda := G.degree_lt_card_verts a
  rw [Fintype.card_fin] at hda
  by_cases hu : G.degree a = k + 3
  · have hau : G.IsUniversal a := (G.degree_eq_card_sub_one a).mp (by simpa using hu)
    obtain ⟨T, hT, hI, hTouch⟩ := universal_three_residual_obstruction G a hau
      (by simp; omega) (by simpa using hGcard)
    have h := (omissionFeasible_iff_touching Y).mp hY _ hT (by
      change 2 + (internal G T).card ≤ 3
      omega)
    change (touching G T).card + (k + 1) ≤ Y.card at h
    omega
  · obtain ⟨b, _, hba⟩ := exists_mem_notMem_of_card_lt_card
      (show (closedNeighbors G a).card < univ.card by
        rw [card_closedNeighbors, card_univ, Fintype.card_fin]
        omega)
    obtain ⟨hab, hnab⟩ := outside_closedNeighbors G hba
    -- Every edge at b avoids a, so the residual edge count bounds the degree of b.
    have hb_res : G.incidenceFinset b ⊆ G.edgeFinset.filter (fun e => a ∉ e) := by
      intro e he
      rw [G.incidenceFinset_eq_filter, mem_filter] at he
      refine mem_filter.mpr ⟨he.1, fun h => hnab ?_⟩
      have heq := (Sym2.mem_and_mem_iff hab).mp ⟨h, he.2⟩
      exact SimpleGraph.mem_edgeFinset.mp (heq ▸ he.1)
    have hdb := card_le_card hb_res
    rw [G.card_incidenceFinset_eq_degree] at hdb
    have hres := card_residual_edges G a
    obtain ⟨c, hc, hout⟩ := exists_mem_notMem_of_card_lt_card
      (show (closedNeighbors G b).card < (univ.erase a).card by
        rw [card_closedNeighbors, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
        omega)
    have hac := Ne.symm (mem_erase.mp hc).1
    obtain ⟨hbc, hnbc⟩ := outside_closedNeighbors G hout
    have hi := internal_triple_card G hab hac hbc
    simp only [ite_eq_right hnab, ite_eq_right hnbc, Nat.add_zero, Nat.zero_add] at hi
    have hI : (internal G {a, b, c}).card ≤ 1 := by rw [hi]; split_ifs <;> decide
    have ht := degree_le_touching G (T := {a, b, c}) (mem_insert_self a _)
    have hcap := triple_cap hab hac hbc hI
    omega

private theorem mutual_four_upper (k : ℕ) (hk : 60 ≤ k) {X : Finset (Edge (k + 4))}
    (hX : MutualShortest X k) : X.card ≤ (k + 4).choose 2 - k - 7 := by
  have hc : k + 6 ≤ (k + 4).choose 2 := by
    have h := choose_ge_pred (n := k + 3) (by omega)
    rw [show k + 4 = (k + 3) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]
    change k + 6 ≤ k + 3 + (k + 3).choose 2
    omega
  by_contra! hlarge
  obtain ⟨Y, hY, hF⟩ := thin_to_omissions_of_budget (m := k + 6)
    (budget_four k hk) hc X ((mutual_shortest_bridge X (budget_four k hk)).mp hX) (by omega)
  exact mutual_four_omissions_forbidden k hk Y hY hF

private theorem card_edges_sum {U W : Type*} [Finite U] [Finite W]
    (G : SimpleGraph U) (H : SimpleGraph W) :
    (G.sum H).edgeSet.ncard = G.edgeSet.ncard + H.edgeSet.ncard := by
  simpa only [Nat.card_sum, Nat.card_coe_set_eq] using
    Nat.card_congr (SimpleGraph.edgeSetSumEquiv (G := G) (H := H))

private def fourMatchingBase : SimpleGraph (Fin 9) :=
  SimpleGraph.fromRel (fun a b => a.val % 2 = 1 ∧ a.val + 1 = b.val)

private instance : DecidableRel fourMatchingBase.Adj := by
  unfold fourMatchingBase
  infer_instance

private def matchingSplit {n : ℕ} (hn : 9 ≤ n) : Fin 9 ⊕ Fin (n - 9) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (show 9 + (n - 9) = n by omega))

private def fourMatchingOn {n : ℕ} (hn : 9 ≤ n) : SimpleGraph (Fin n) :=
  (fourMatchingBase.sum (⊥ : SimpleGraph (Fin (n - 9)))).map (matchingSplit hn)

private def fourMatchingIso {n : ℕ} (hn : 9 ≤ n) :
    (fourMatchingBase.sum (⊥ : SimpleGraph (Fin (n - 9)))) ≃g fourMatchingOn hn :=
  SimpleGraph.Iso.map (matchingSplit hn) _
open scoped Classical in
private theorem fourMatching_properties {n : ℕ} (hn : 9 ≤ n) :
    ∃ (M : SimpleGraph (Fin n)) (a : Fin n), M.edgeFinset.card = 4 ∧
      (∀ v, M.degree v ≤ 1) ∧ M.IsIsolated a := by
  let e := fourMatchingIso hn
  refine ⟨fourMatchingOn hn, e (Sum.inl 0), ?_, ?_, ?_⟩
  · rw [← e.card_edgeFinset_eq]
    rw [← SimpleGraph.card_edgeSet, Set.fintypeCard_eq_ncard, card_edges_sum]
    have hCard : fourMatchingBase.edgeFinset.card = 4 := by decide
    have h : fourMatchingBase.edgeSet.ncard = 4 := by
      rw [← Set.fintypeCard_eq_ncard, SimpleGraph.card_edgeSet, hCard]
    simp [h]
  · intro v
    obtain ⟨v, rfl⟩ := e.surjective v
    rw [e.degree_eq, ← SimpleGraph.ncard_neighborSet]
    rcases v with v | v
    · rw [SimpleGraph.neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective,
        SimpleGraph.ncard_neighborSet]
      have hDegree : ∀ w, fourMatchingBase.degree w ≤ 1 := by decide
      exact hDegree v
    · simp [SimpleGraph.neighborSet_sum_inr]
  · rw [← SimpleGraph.degree_eq_zero, e.degree_eq, ← SimpleGraph.ncard_neighborSet]
    rw [SimpleGraph.neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective,
      SimpleGraph.ncard_neighborSet]
    have hCenter : fourMatchingBase.degree 0 = 0 := by decide
    exact hCenter

/-- A spanning star with a matching on its leaves supplies feasible mutual omissions. -/
theorem mutual_star_matching_omissions {k n : ℕ} (M : SimpleGraph (Fin n))
    [DecidableRel M.Adj] (a : Fin n) (hMc : n - 1 + M.edgeFinset.card = k + 7)
    (hMd : ∀ v, M.degree v ≤ 1) (ha : ∀ v, ¬M.Adj a v) :
    ∃ Y : Finset (Edge n), Y.card = k + 7 ∧ OmissionFeasible Y 2 k := by
  classical
  let S := SimpleGraph.starGraph a
  let G := S ⊔ M
  let _ : DecidableRel G.Adj := Classical.decRel _
  let Y := graphOmissions G
  have hs_eq : S.edgeFinset = S.incidenceFinset a := by
    ext z
    induction z using Sym2.inductionOn with
    | _ x y =>
      rw [S.incidenceFinset_eq_filter, mem_filter, SimpleGraph.mem_edgeFinset]
      change S.Adj x y ↔ S.Adj x y ∧ a ∈ s(x, y)
      simp only [S, SimpleGraph.starGraph_adj, Sym2.mem_iff]
      tauto
  have hs : S.edgeFinset.card = n - 1 := by
    rw [hs_eq, S.card_incidenceFinset_eq_degree, SimpleGraph.degree_starGraph_center,
      Fintype.card_fin]
  have hdis : Disjoint S.edgeFinset M.edgeFinset := by
    rw [hs_eq]
    refine disjoint_left.mpr (fun e heS heM => ?_)
    have hea := (mem_filter.mp (by rwa [S.incidenceFinset_eq_filter] at heS)).2
    obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp hea
    exact ha v (SimpleGraph.mem_edgeFinset.mp heM)
  have hY : Y.card = k + 7 := by
    have hDisjoint : Disjoint S.edgeSet M.edgeSet := by
      simpa only [← Finset.disjoint_coe, SimpleGraph.coe_edgeFinset] using hdis
    have hs' : S.edgeSet.ncard = n - 1 := by
      rw [← SimpleGraph.coe_edgeFinset S, Set.ncard_coe_finset, hs]
    have hm' : M.edgeSet.ncard = M.edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset M, Set.ncard_coe_finset]
    rw [show Y = graphOmissions G from rfl, graphOmissions_card,
      ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    change (S ⊔ M).edgeSet.ncard = _
    rw [SimpleGraph.edgeSet_sup, Set.ncard_union_eq hDisjoint, hs', hm']
    exact hMc
  have hdeg (v : Fin n) (hv : v ≠ a) : G.degree v ≤ 2 := calc
    G.degree v = (S.neighborFinset v ∪ M.neighborFinset v).card := by
      rw [← G.card_neighborFinset_eq_degree]
      change ((S ⊔ M).neighborFinset v).card = _
      rw [SimpleGraph.neighborFinset_sup]
    _ ≤ S.degree v + M.degree v := by
      simpa only [SimpleGraph.card_neighborFinset_eq_degree] using
        card_union_le (S.neighborFinset v) (M.neighborFinset v)
    _ ≤ 2 := by
      rw [SimpleGraph.degree_starGraph_of_ne_center hv]
      exact Nat.add_le_add_left (hMd v) 1
  have hau : G.IsUniversal a :=
    SimpleGraph.starGraph_le_iff.mp (show S ≤ G from le_sup_left)
  refine ⟨Y, hY, (omissionFeasible_iff_touching Y).mpr ?_⟩
  intro T hT hAct
  have hRound : omittedGraph Y = G := graphOmissions_roundtrip G
  rw [hRound] at hAct ⊢
  have hTouch : (touching G T).card ≤ 6 := by
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hT
    have hi := internal_triple_card G hxy hxz hyz
    have hxa : x ≠ a := by
      rintro rfl
      simp only [ite_eq_left (hau hxy), ite_eq_left (hau hxz)] at hi
      split_ifs at hi <;> omega
    have hya : y ≠ a := by
      rintro rfl
      simp only [ite_eq_left ((hau hxy.symm).symm), ite_eq_left (hau hyz)] at hi
      split_ifs at hi <;> omega
    have hza : z ≠ a := by
      rintro rfl
      simp only [ite_eq_left ((hau hxz.symm).symm), ite_eq_left ((hau hyz.symm).symm)] at hi
      split_ifs at hi <;> omega
    have ht := touching_add_internal G hxy hxz hyz
    have := hdeg x hxa
    have := hdeg y hya
    have := hdeg z hza
    omega
  omega

private theorem mutual_four_attains_omissions (k : ℕ) (hk : 60 ≤ k) :
    ∃ Y : Finset (Edge (k + 4)), Y.card = k + 7 ∧ OmissionFeasible Y 2 k := by
  classical
  obtain ⟨M, a, hMc, hMd, ha⟩ := fourMatching_properties (n := k + 4) (by omega)
  exact mutual_star_matching_omissions M a (by rw [hMc]; omega) hMd ha

private theorem mutual_four_attains (k : ℕ) (hk : 60 ≤ k) :
    ∃ X : Finset (Edge (k + 4)), X.card = (k + 4).choose 2 - k - 7 ∧ MutualShortest X k := by
  obtain ⟨Y, hY, hF⟩ := mutual_four_attains_omissions k hk
  refine ⟨univ \ Y, ?_, (mutual_shortest_bridge _ (budget_four k hk)).mpr
    ((tripleFeasible_compl_of_budget (budget_four k hk) Y).mpr hF)⟩
  rw [card_sdiff_of_subset (subset_univ _), card_all_pairs, hY]
  omega

/-- The attained maximum for mutual shortest-path visibility at order `k + 4`. -/
theorem mutual_four_exact (k : ℕ) (hk : 60 ≤ k) :
    IsGreatest {q : ℕ | ∃ X : Finset (Edge (k + 4)), X.card = q ∧ MutualShortest X k}
      ((k + 4).choose 2 - k - 7) :=
  ⟨mutual_four_attains k hk, by rintro _ ⟨X, rfl, hX⟩; exact mutual_four_upper k hk hX⟩

open scoped Classical in
private theorem outer_omission_triple_bound {k n : ℕ} {Y : Finset (Edge n)}
    (hcard : Y.card = k + 9) (hY : OmissionFeasible Y 1 k) :
    let G := omittedGraph Y
    ∀ {a b c : Fin n}, a ≠ b → a ≠ c → b ≠ c → ¬G.Adj a c → ¬G.Adj b c →
      G.degree a + G.degree b + G.degree c ≤ 8 + (if G.Adj a b then 1 else 0) := by
  intro G a b c hab hac hbc hnac hnbc
  have hT : ({a, b, c} : Finset (Fin n)).card = 3 := by simp [hab, hac, hbc]
  have hi := internal_triple_card G hab hac hbc
  simp only [ite_eq_right hnac, ite_eq_right hnbc, Nat.add_zero] at hi
  have ht := touching_add_internal G hab hac hbc
  have h := (omissionFeasible_iff_touching Y).mp hY _ hT (by
    change 1 + (internal G {a, b, c}).card ≤ 3
    rw [hi]
    split_ifs <;> decide)
  change (touching G {a, b, c}).card + (k + 1) ≤ Y.card at h
  omega

open scoped Classical in
/-- Under the outer triple budget, an omission graph of this density has degree at
most four and at most five vertices of degree at least three. Every degree-four
vertex neighbors all other vertices of degree at least three. -/
theorem outer_omission_structure {k n : ℕ} (Y : Finset (Edge n)) :
    let m := Y.card
    m = k + 9 → OmissionFeasible Y 1 k → m < (n - 1).choose 2 → 18 < n →
    n + 64 ≤ 2 * m → n + 5 ≤ m →
    let G := omittedGraph Y
    (∀ v, G.degree v ≤ 4) ∧
      (∀ A : Finset (Fin n), (∀ v ∈ A, 2 < G.degree v) → A.card ≤ 5) ∧
      ∀ (a : Fin n), G.degree a = 4 →
        ∀ {b : Fin n}, 2 < G.degree b → a ≠ b → G.Adj a b := by
  classical
  intro m hcard hY hchoose hn hdensity hsurplus
  let G := omittedGraph Y
  have hE : G.edgeFinset.card = m := omitted_card Y
  have hd8 (v : Fin n) : G.degree v ≤ 8 := by
    have h := incident_bound Y hY (meets_active_outer_next Y hchoose) v
    rw [← omitted_degree] at h
    change G.degree v + (k + 1) ≤ Y.card at h
    omega
  let S : Finset (Fin n) := {v | 1 < G.degree v}
  have hS10 : 10 ≤ S.card := by
    have h := degree_sum_le_of_degree_le (low := 1) G hd8
    rw [Fintype.card_fin] at h
    change 2 * G.edgeFinset.card ≤ n * 1 + (8 - 1) * S.card at h
    omega
  have hd6 (a : Fin n) : G.degree a ≤ 6 := by
    obtain ⟨b, hb, hout⟩ := exists_mem_notMem_of_card_lt_card
      (show (closedNeighbors G a).card < S.card by
        rw [card_closedNeighbors]
        have := hd8 a
        omega)
    obtain ⟨hab, hnab⟩ := outside_closedNeighbors G hout
    obtain ⟨c, _, hac, hbc, hnac, hnbc⟩ :=
      exists_outside_neighborhoods G univ a b (by
        rw [card_univ, Fintype.card_fin]
        have := hd8 a
        have := hd8 b
        omega)
    have h := outer_omission_triple_bound hcard hY hab hac hbc hnac hnbc
    change G.degree a + G.degree b + G.degree c ≤ _ at h
    rw [ite_eq_right hnab] at h
    have hdb := (mem_filter.mp hb).2
    omega
  have hS13 : 13 ≤ S.card := by
    have h := degree_sum_le_of_degree_le (low := 1) G hd6
    rw [Fintype.card_fin] at h
    change 2 * G.edgeFinset.card ≤ n * 1 + (6 - 1) * S.card at h
    omega
  have hd4 (a : Fin n) : G.degree a ≤ 4 := by
    obtain ⟨b, hb, hout⟩ := exists_mem_notMem_of_card_lt_card
      (show (closedNeighbors G a).card < S.card by
        rw [card_closedNeighbors]
        have := hd6 a
        omega)
    obtain ⟨hab, hnab⟩ := outside_closedNeighbors G hout
    obtain ⟨c, _, hac, hbc, hnac, hnbc⟩ :=
      exists_outside_neighborhoods G univ a b (by
        rw [card_univ, Fintype.card_fin]
        have := hd6 a
        have := hd6 b
        omega)
    have habound : G.degree a + G.degree b ≤ 8 := by
      have h := outer_omission_triple_bound hcard hY hab hac hbc hnac hnbc
      change G.degree a + G.degree b + G.degree c ≤ _ at h
      rw [ite_eq_right hnab] at h
      omega
    -- The degree sum bounds the union of the two closed neighborhoods by ten.
    obtain ⟨d, hd, had, hbd, hnad, hnbd⟩ :=
      exists_outside_neighborhoods G S a b (by omega)
    have h := outer_omission_triple_bound hcard hY hab had hbd hnad hnbd
    change G.degree a + G.degree b + G.degree d ≤ _ at h
    rw [ite_eq_right hnab] at h
    have hdb := (mem_filter.mp hb).2
    have hdd := (mem_filter.mp hd).2
    omega
  let A : Finset (Fin n) := {v | 2 < G.degree v}
  by_cases h3 : ∀ v, G.degree v ≤ 3
  · have hA : 10 ≤ A.card := by
      have h := degree_sum_le_of_degree_le (low := 2) G h3
      rw [Fintype.card_fin] at h
      change 2 * G.edgeFinset.card ≤ n * 2 + (3 - 2) * A.card at h
      omega
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨b, hb, hab, _, hnab, _⟩ :=
      exists_outside_neighborhoods G A a a (by have := h3 a; omega)
    obtain ⟨c, hc, hac, hbc, hnac, hnbc⟩ :=
      exists_outside_neighborhoods G A a b (by have := h3 a; have := h3 b; omega)
    have hbnd := outer_omission_triple_bound hcard hY hab hac hbc hnac hnbc
    change G.degree a + G.degree b + G.degree c ≤ _ at hbnd
    rw [ite_eq_right hnab] at hbnd
    have hda : 2 < G.degree a := (mem_filter.mp ha).2
    have hdb : 2 < G.degree b := (mem_filter.mp hb).2
    have hdc : 2 < G.degree c := (mem_filter.mp hc).2
    omega
  push Not at h3
  obtain ⟨a, ha⟩ := h3
  have hda : G.degree a = 4 := le_antisymm (hd4 a) ha
  have clique_neighbor (x : Fin n) (hx : G.degree x = 4)
      {b : Fin n} (hb : 2 < G.degree b) (hxb : x ≠ b) : G.Adj x b := by
    by_contra hnxb
    obtain ⟨c, hc, hxc, hbc, hnxc, hnbc⟩ :=
      exists_outside_neighborhoods G S x b (by have := hd4 b; omega)
    have hbnd := outer_omission_triple_bound hcard hY hxb hxc hbc hnxc hnbc
    change G.degree x + G.degree b + G.degree c ≤ _ at hbnd
    rw [ite_eq_right hnxb] at hbnd
    have hdc : 1 < G.degree c := (mem_filter.mp hc).2
    omega
  refine ⟨hd4, ?_, clique_neighbor⟩
  intro B hB
  have hsub : B ⊆ closedNeighbors G a := by
    intro b hb
    by_contra hout
    obtain ⟨hab, hnab⟩ := outside_closedNeighbors G hout
    exact hnab (clique_neighbor a hda (hB b hb) hab)
  have h := card_le_card hsub
  rw [card_closedNeighbors, hda] at h
  exact h

private theorem outer_four_omissions_forbidden (k : ℕ) (hk : 60 ≤ k)
    (Y : Finset (Edge (k + 4))) (hcard : Y.card = k + 9) : ¬ OmissionFeasible Y 1 k := by
  classical
  intro hY
  have hchoose : Y.card < (k + 4 - 1).choose 2 := by
    have h := choose_ge_pred (n := k + 2) (by omega)
    rw [show k + 4 - 1 = (k + 2) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]
    change Y.card < k + 2 + (k + 2).choose 2
    omega
  let G := omittedGraph Y
  have hE : G.edgeFinset.card = k + 9 := (omitted_card Y).trans hcard
  obtain ⟨hd4, hhigh, clique_neighbor⟩ :=
    outer_omission_structure Y hcard hY hchoose (by omega) (by omega) (by omega)
  let A : Finset (Fin (k + 4)) := {v | 2 < G.degree v}
  change ∀ v, G.degree v ≤ 4 at hd4
  have hA_le : A.card ≤ 5 := hhigh A (fun _ hv => (mem_filter.mp hv).2)
  let S : Finset (Fin (k + 4)) := {v | 1 < G.degree v}
  have hA : 5 ≤ A.card := by
    have h := degree_sum_le_of_degree_le (low := 2) G hd4
    rw [Fintype.card_fin, hE] at h
    change 2 * (k + 9) ≤ (k + 4) * 2 + (4 - 2) * A.card at h
    omega
  -- The degree sum saturates the caps of four on A and two off A.
  have all_high_degree_four (b : Fin (k + 4)) (hb : b ∈ A) : G.degree b = 4 := by
    by_contra! hdb
    let roof (v : Fin (k + 4)) : ℕ := if v ∈ A then 4 else 2
    have hroof (v : Fin (k + 4)) : G.degree v ≤ roof v := by
      by_cases hv : v ∈ A
      · rw [show roof v = 4 from ite_eq_left hv]
        exact hd4 v
      · rw [show roof v = 2 from ite_eq_right hv]
        have h : ¬2 < G.degree v := by simpa [A] using hv
        omega
    have hlt : ∑ v, G.degree v < ∑ v, roof v := by
      apply sum_lt_sum (fun v _ => hroof v)
      refine ⟨b, mem_univ _, ?_⟩
      rw [show roof b = 4 from ite_eq_left hb]
      have := hd4 b
      omega
    rw [G.sum_degrees_eq_twice_card_edges, hE] at hlt
    simp only [roof, sum_ite, filter_mem_eq_inter, univ_inter, sum_const,
      nsmul_eq_mul, Nat.cast_id] at hlt
    have hpart := card_filter_add_card_filter_not (s := (univ : Finset (Fin (k + 4))))
      (· ∈ A)
    rw [filter_mem_eq_inter, univ_inter, card_univ, Fintype.card_fin] at hpart
    omega
  obtain ⟨x, hx, b, hb, hxb⟩ := one_lt_card.mp (show 1 < A.card by omega)
  have hdx := all_high_degree_four x hx
  have hdb := all_high_degree_four b hb
  have hxbAdj := clique_neighbor x hdx (mem_filter.mp hb).2 hxb
  have hS : 25 ≤ S.card := by
    have h := degree_sum_le_of_degree_le (low := 1) G hd4
    rw [Fintype.card_fin, hE] at h
    change 2 * (k + 9) ≤ (k + 4) * 1 + (4 - 1) * S.card at h
    omega
  obtain ⟨c, hc, hxc, hbc, hnxc, hnbc⟩ :=
    exists_outside_neighborhoods G S x b (by omega)
  have hbnd := outer_omission_triple_bound hcard hY hxb hxc hbc hnxc hnbc
  change G.degree x + G.degree b + G.degree c ≤ _ at hbnd
  rw [ite_eq_left hxbAdj] at hbnd
  have hdc : 1 < G.degree c := (mem_filter.mp hc).2
  omega

private theorem outer_four_upper (k : ℕ) (hk : 60 ≤ k) {X : Finset (Edge (k + 4))}
    (hX : OuterShortest X k) : X.card ≤ (k + 4).choose 2 - k - 10 := by
  have hc : k + 9 ≤ (k + 4).choose 2 := by
    have h := choose_ge_pred (n := k + 3) (by omega)
    rw [show k + 4 = (k + 3) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]
    change k + 9 ≤ k + 3 + (k + 3).choose 2
    omega
  by_contra! hlarge
  obtain ⟨Y, hY, hF⟩ := thin_to_omissions_of_budget (m := k + 9)
    (budget_four k hk) hc X ((outer_shortest_bridge X (budget_four k hk)).mp hX) (by omega)
  exact outer_four_omissions_forbidden k hk Y hY hF

private def threeCliquesBase : SimpleGraph (Fin 12) :=
  SimpleGraph.fromRel (fun a b => a.val / 4 = b.val / 4)

private instance : DecidableRel threeCliquesBase.Adj := by
  unfold threeCliquesBase
  infer_instance

private def cliquesCycleSum (m : ℕ) :
    SimpleGraph (Fin 12 ⊕ Fin (m + 3)) :=
  threeCliquesBase.sum (SimpleGraph.cycleGraph (m + 3))

private def cliquesCycleSplit {n : ℕ} (hn : 15 ≤ n) :
    Fin 12 ⊕ Fin (n - 15 + 3) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (show 12 + (n - 15 + 3) = n by omega))

private def cliquesCycle {n : ℕ} (hn : 15 ≤ n) : SimpleGraph (Fin n) :=
  (cliquesCycleSum (n - 15)).map (cliquesCycleSplit hn)

private def cliquesCycleIso {n : ℕ} (hn : 15 ≤ n) :
    cliquesCycleSum (n - 15) ≃g cliquesCycle hn :=
  SimpleGraph.Iso.map (cliquesCycleSplit hn) _

theorem cycle_card (m : ℕ) :
    (SimpleGraph.cycleGraph (m + 3)).edgeFinset.card = m + 3 := by
  have h := (SimpleGraph.cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  simp only [SimpleGraph.cycleGraph_degree_three_le, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul] at h
  omega

open scoped Classical in
private theorem cliquesCycle_card {n : ℕ} (hn : 15 ≤ n) :
    (cliquesCycle hn).edgeFinset.card = n + 6 := by
  rw [← (cliquesCycleIso hn).card_edgeFinset_eq, ← SimpleGraph.card_edgeSet,
    Set.fintypeCard_eq_ncard, cliquesCycleSum, card_edges_sum]
  have hCard : threeCliquesBase.edgeFinset.card = 18 := by decide
  have hK : threeCliquesBase.edgeSet.ncard = 18 := by
    rw [← Set.fintypeCard_eq_ncard, SimpleGraph.card_edgeSet, hCard]
  have hC : (SimpleGraph.cycleGraph (n - 15 + 3)).edgeSet.ncard = n - 15 + 3 := by
    rw [← Set.fintypeCard_eq_ncard, SimpleGraph.card_edgeSet, cycle_card]
  omega

open scoped Classical in
private theorem cliquesCycle_degree_le {n : ℕ} (hn : 15 ≤ n) (v : Fin n) :
    (cliquesCycle hn).degree v ≤ 3 := by
  let e := cliquesCycleIso hn
  obtain ⟨v, rfl⟩ := e.surjective v
  rw [e.degree_eq, ← SimpleGraph.ncard_neighborSet, cliquesCycleSum]
  rcases v with v | v
  · have hDegree : ∀ w, threeCliquesBase.degree w = 3 := by decide
    rw [SimpleGraph.neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective,
      SimpleGraph.ncard_neighborSet, hDegree]
  · rw [SimpleGraph.neighborSet_sum_inr, Set.ncard_image_of_injective _ Sum.inr_injective,
      SimpleGraph.ncard_neighborSet, SimpleGraph.cycleGraph_degree_three_le]
    decide

private theorem outer_four_attains_omissions (k : ℕ) (hk : 60 ≤ k) :
    ∃ Y : Finset (Edge (k + 4)), Y.card = k + 10 ∧ OmissionFeasible Y 1 k := by
  classical
  have hn : 15 ≤ k + 4 := by omega
  let G := cliquesCycle hn
  let _ : DecidableRel G.Adj := Classical.decRel _
  let Y := graphOmissions G
  have hY : Y.card = k + 10 := by rw [graphOmissions_card, cliquesCycle_card]
  refine ⟨Y, hY, (omissionFeasible_iff_touching Y).mpr ?_⟩
  intro T hT _
  rw [show omittedGraph Y = G from graphOmissions_roundtrip G]
  have hTouch : (touching G T).card ≤ 9 := by
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hT
    have ht := touching_add_internal G hab hac hbc
    have hcap (v : Fin (k + 4)) : G.degree v ≤ 3 := by
      have hv := cliquesCycle_degree_le hn v
      simpa only [← SimpleGraph.ncard_neighborSet] using hv
    have := hcap a
    have := hcap b
    have := hcap c
    omega
  omega

private theorem outer_four_attains (k : ℕ) (hk : 60 ≤ k) :
    ∃ X : Finset (Edge (k + 4)), X.card = (k + 4).choose 2 - k - 10 ∧ OuterShortest X k := by
  obtain ⟨Y, hY, hF⟩ := outer_four_attains_omissions k hk
  refine ⟨univ \ Y, ?_, (outer_shortest_bridge _ (budget_four k hk)).mpr
    ((tripleFeasible_compl_of_budget (budget_four k hk) Y).mpr hF)⟩
  rw [card_sdiff_of_subset (subset_univ _), card_all_pairs, hY]
  omega

/-- The attained maximum for outer shortest-path visibility at order `k + 4`. -/
theorem outer_four_exact (k : ℕ) (hk : 60 ≤ k) :
    IsGreatest {q : ℕ | ∃ X : Finset (Edge (k + 4)), X.card = q ∧ OuterShortest X k}
      ((k + 4).choose 2 - k - 10) :=
  ⟨outer_four_attains k hk, by rintro _ ⟨X, rfl, hX⟩; exact outer_four_upper k hk hX⟩

end

end D5.S3.Combinatorics.Graph.Kneser.FaultVisibility
