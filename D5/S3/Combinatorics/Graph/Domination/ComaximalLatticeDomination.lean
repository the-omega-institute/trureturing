/- GID: D5/S3/Combinatorics/Graph/Domination/ComaximalLatticeDomination
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Domination/ComaximalLatticeDomination
   mirror-E: none(waiver:unbounded-constructive-proof)
   anchors: []
   utility: none
   digest: Coatom meets and their downsets determine domination in finite lattice comaximal graphs. -/

import D5.S3.ConceptDynamics.GraphColoring.GraphCoverDomination
import Mathlib.Order.Atoms.Finite
import Mathlib.Order.Ideal

/-! # Domination in finite lattice comaximal graphs

The coatom meet formula answers Mehdi-Nezhad's Problem 7.4 (arXiv:2611.08022v1).
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Domination.ComaximalLatticeDomination

open scoped Classical
open Finset

noncomputable section

variable (L : Type*) [Lattice L] [BoundedOrder L]

/-- The intersection of the maximal proper ideals. -/
def radical : Set L := {x | ∀ I : Order.Ideal L, I.IsMaximal → x ∈ I}

/-- The paper's reduced vertex set. -/
def Vertex : Type _ := {x : L // x ≠ ⊤ ∧ x ∉ radical L}

/-- The join graph on the reduced vertex set. -/
def graph : SimpleGraph (Vertex L) where
  Adj x y := x ≠ y ∧ x.val ⊔ y.val = ⊤
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa only [sup_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable [Finite L]

local instance : Fintype L := Fintype.ofFinite L

local instance : Fintype (Vertex L) :=
  Fintype.ofFinite {x : L // x ≠ ⊤ ∧ x ∉ radical L}

/-- The meet of the coatoms, including the empty meet. -/
noncomputable def coatomMeet : L := (univ.filter IsCoatom).inf id

/-- Vertices in the principal downset of a lattice element. -/
noncomputable def downset (m : L) : Finset (Vertex L) :=
  univ.filter fun v => v.val ≤ m

/-- Nonempty sets of vertices consisting of coatoms. -/
def IsSeed (S : Finset (Vertex L)) : Prop :=
  S.Nonempty ∧ ∀ c ∈ S, IsCoatom c.val

/-- The cardinality of the seed together with the downset below its meet. -/
noncomputable def cost (S : Finset (Vertex L)) : ℕ :=
  S.card + ((downset L (S.inf Subtype.val)) \ S).card

variable {L}

private theorem ideal_principal (I : Order.Ideal L) :
    ∃ a : L, Order.Ideal.principal a = I := by
  let s : Finset L := univ.filter fun x => x ∈ I
  have ha : s.sup id ∈ I :=
    (I.finsetSup_mem_iff).mpr fun x hx => (mem_filter.mp hx).2
  refine ⟨s.sup id, le_antisymm (Order.Ideal.principal_le_iff.mpr ha) ?_⟩
  intro x hx
  have hxs : x ∈ s := mem_filter.mpr ⟨mem_univ _, hx⟩
  exact Order.Ideal.mem_principal.mpr (le_sup (f := id) hxs)

private theorem principal_maximal (c : L) :
    (Order.Ideal.principal c).IsMaximal ↔ IsCoatom c := by
  constructor
  · intro h
    refine ⟨Order.Ideal.isProper_principal_iff.mp h.toIsProper, ?_⟩
    intro x hcx
    have hle : Order.Ideal.principal c ≤ Order.Ideal.principal x :=
      Order.Ideal.principal_le_iff.mpr (Order.Ideal.mem_principal.mpr hcx.le)
    have hne : Order.Ideal.principal c ≠ Order.Ideal.principal x := by
      intro heq
      have hx : x ∈ Order.Ideal.principal c := heq.symm ▸ Order.Ideal.mem_principal_self
      exact hcx.not_ge (Order.Ideal.mem_principal.mp hx)
    have htop := h.isCoatom.2 _ (lt_of_le_of_ne hle hne)
    exact top_unique (Order.Ideal.mem_principal.mp
      (show ⊤ ∈ Order.Ideal.principal x by
        rw [htop]
        exact Order.Ideal.top_mem_iff_eq_top.mpr rfl))
  · intro h
    apply IsCoatom.isMaximal
    refine ⟨(Order.Ideal.isProper_principal_iff.mpr h.1).ne_top, ?_⟩
    intro I hI
    obtain ⟨a, rfl⟩ := ideal_principal I
    have hle := Order.Ideal.mem_principal.mp (Order.Ideal.principal_le_iff.mp hI.le)
    have hne : c ≠ a := fun heq => hI.ne (congrArg Order.Ideal.principal heq)
    rw [h.2 _ (lt_of_le_of_ne hle hne), Order.Ideal.principal_top]

private theorem mem_radical {x : L} : x ∈ radical L ↔ x ≤ coatomMeet L := by
  rw [coatomMeet, Finset.le_inf_iff]
  simp only [mem_filter, mem_univ, true_and, id_eq]
  constructor
  · exact fun h c hc => Order.Ideal.mem_principal.mp (h _ ((principal_maximal c).mpr hc))
  · intro h I hI
    obtain ⟨c, rfl⟩ := ideal_principal I
    exact Order.Ideal.mem_principal.mpr (h c ((principal_maximal c).mp hI))

private theorem exists_coatom_above {x : L} (hx : x ≠ ⊤) :
    ∃ c, IsCoatom c ∧ x ≤ c := by
  let _ := Finite.to_isCoatomic (α := L)
  exact (eq_top_or_exists_le_coatom x).resolve_left hx

omit [Finite L] in
private theorem coatom_eq_of_le {c d : L} (hc : IsCoatom c) (hd : IsCoatom d)
    (hle : c ≤ d) : c = d :=
  (lt_or_eq_of_le hle).resolve_left fun h => hd.1 (hc.2 _ h)

private theorem coatom_vertex (v : Vertex L) {c : L} (hc : IsCoatom c) :
    c ≠ ⊤ ∧ c ∉ radical L := by
  refine ⟨hc.1, ?_⟩
  intro hr
  obtain ⟨d, hd, hvd⟩ := exists_coatom_above v.property.1
  have hcd : c ≤ d := Order.Ideal.mem_principal.mp (hr _ ((principal_maximal d).mpr hd))
  have hvc : v.val ≤ c := (coatom_eq_of_le hc hd hcd).symm ▸ hvd
  apply v.property.2
  intro I hI
  obtain ⟨a, rfl⟩ := ideal_principal I
  have ha := (principal_maximal a).mp hI
  have hca : c ≤ a := Order.Ideal.mem_principal.mp (hr _ hI)
  exact Order.Ideal.mem_principal.mpr (hvc.trans (coatom_eq_of_le hc ha hca).le)

omit [Finite L] in
private theorem adj_iff_sup {x y : Vertex L} :
    (graph L).Adj x y ↔ x.val ⊔ y.val = ⊤ := by
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  exact x.property.1 (by simpa only [sup_idem] using h)

omit [Finite L] in
private theorem adj_of_le_right {x y z : Vertex L}
    (h : (graph L).Adj x y) (hyz : y.val ≤ z.val) : (graph L).Adj x z :=
  adj_iff_sup.mpr (top_unique ((adj_iff_sup.mp h).ge.trans (sup_le_sup_left hyz _)))

omit [Finite L] in
private theorem not_adj_of_common_upper {x y : Vertex L} {c : L}
    (hc : c ≠ ⊤) (hx : x.val ≤ c) (hy : y.val ≤ c) : ¬(graph L).Adj x y :=
  fun h => hc (top_unique ((adj_iff_sup.mp h).ge.trans (sup_le hx hy)))

omit [Finite L] in
private theorem adj_coatom_iff {x c : Vertex L} (hc : IsCoatom c.val) :
    (graph L).Adj x c ↔ ¬x.val ≤ c.val := by
  refine ⟨fun h hx => not_adj_of_common_upper hc.1 hx le_rfl h, ?_⟩
  intro hx
  apply adj_iff_sup.mpr
  apply hc.2 _
  exact lt_of_le_not_ge le_sup_right (fun h => hx (le_sup_left.trans h))

private noncomputable def coatomType (x : Vertex L) : Finset L :=
  univ.filter fun c => IsCoatom c ∧ x.val ≤ c

private theorem adj_iff_disjoint {x y : Vertex L} :
    (graph L).Adj x y ↔ Disjoint (coatomType x) (coatomType y) := by
  rw [disjoint_left]
  constructor
  · intro h c hx hy
    have hx' := (mem_filter.mp hx).2
    exact not_adj_of_common_upper hx'.1.1 hx'.2 (mem_filter.mp hy).2.2 h
  · intro h
    apply adj_iff_sup.mpr
    by_contra hne
    obtain ⟨c, hc, hjoin⟩ := exists_coatom_above hne
    exact h (mem_filter.mpr ⟨mem_univ _, hc, le_sup_left.trans hjoin⟩)
      (mem_filter.mpr ⟨mem_univ _, hc, le_sup_right.trans hjoin⟩)

omit [Finite L] in
private theorem exchange {D R A : Finset (Vertex L)}
    (hD : (graph L).IsDominating D)
    (above : ∀ x ∈ R, ∃ c ∈ A, x.val ≤ c.val)
    (covered : ∀ x ∈ R, ∃ y ∈ (D \ R) ∪ A, (graph L).Adj x y) :
    (graph L).IsDominating (↑((D \ R) ∪ A) : Set (Vertex L)) := by
  intro v
  rcases hD v with hv | ⟨x, hx, hadj⟩
  · by_cases hR : v ∈ R
    · exact Or.inr (covered v hR)
    · exact Or.inl (mem_union_left _ (mem_sdiff.mpr ⟨hv, hR⟩))
  · by_cases hR : x ∈ R
    · obtain ⟨c, hc, hxc⟩ := above x hR
      exact Or.inr ⟨c, mem_union_right _ hc, adj_of_le_right hadj hxc⟩
    · exact Or.inr ⟨x, mem_union_left _ (mem_sdiff.mpr ⟨hx, hR⟩), hadj⟩

private theorem seed_dominates {S : Finset (Vertex L)} (hS : IsSeed L S) :
    (graph L).IsDominating (↑(S ∪ downset L (S.inf Subtype.val)) : Set (Vertex L)) := by
  intro v
  by_cases hv : v.val ≤ S.inf Subtype.val
  · exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hv⟩))
  · right
    by_contra h
    apply hv
    apply Finset.le_inf_iff.mpr
    intro c hc
    by_contra hvc
    exact h ⟨c, mem_union_left _ hc, (adj_coatom_iff (hS.2 c hc)).mpr hvc⟩

private theorem seed_card (S : Finset (Vertex L)) :
    (S ∪ downset L (S.inf Subtype.val)).card = cost L S := by
  unfold cost
  rw [union_comm, ← sdiff_union_self_eq_union, card_union_of_disjoint sdiff_disjoint,
    Nat.add_comm]

private theorem best_seed (v : Vertex L) :
    ∃ S : Finset (Vertex L), IsSeed L S ∧
      (graph L).IsNDominatingSet (graph L).dominationNumber
        (S ∪ downset L (S.inf Subtype.val)) := by
  let G := graph L
  let coatoms (D : Finset (Vertex L)) := D.filter fun c => IsCoatom c.val
  let candidates := (univ : Finset (Vertex L)).powerset.filter
    fun D => G.IsNDominatingSet G.dominationNumber D
  have h_candidates : candidates.Nonempty := by
    obtain ⟨D, hD⟩ := G.exists_isNDominatingSet_dominationNumber
    exact ⟨D, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hD⟩⟩
  obtain ⟨D, hD, hmax⟩ := exists_max_image candidates (fun E => (coatoms E).card) h_candidates
  have hD' := (mem_filter.mp hD).2
  have hbest (E : Finset (Vertex L)) (hE : G.IsDominating E) (hcard : E.card ≤ D.card) :
      (coatoms E).card ≤ (coatoms D).card := by
    have hmin := G.dominationNumber_le_of_isDominating E hE
    have heq := le_antisymm hcard (hD'.card_eq ▸ hmin)
    exact hmax _ (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
      ⟨hE, heq.trans hD'.card_eq⟩⟩)
  have noncoatom_isolated (x : Vertex L) (hx : x ∈ D) (hn : ¬IsCoatom x.val) :
      ∀ y ∈ D, ¬G.Adj x y := by
    intro y hy hxy
    obtain ⟨a, ha, hxa⟩ := exists_coatom_above x.property.1
    let c : Vertex L := ⟨a, coatom_vertex v ha⟩
    have hc : IsCoatom c.val := ha
    have hcx : c ≠ x := fun h => hn (h ▸ hc)
    let E := insert c (D.erase x)
    have he : (D \ {x}) ∪ {c} = E := by
      ext z
      simp [E, or_comm, and_comm]
    have hE : G.IsDominating E := by
      rw [← he]
      refine exchange hD'.isDominating ?_ ?_
      · intro z hz
        obtain rfl := mem_singleton.mp hz
        exact ⟨c, mem_singleton_self _, hxa⟩
      · intro z hz
        obtain rfl := mem_singleton.mp hz
        exact ⟨y, mem_union_left _ (mem_sdiff.mpr
          ⟨hy, by simpa only [mem_singleton] using (G.ne_of_adj hxy).symm⟩), hxy⟩
    have hcard : E.card ≤ D.card := by
      have h := card_insert_le c (D.erase x)
      rw [← card_erase_add_one hx]
      exact h
    by_cases hcD : c ∈ D
    · have hcErase := mem_erase.mpr ⟨hcx, hcD⟩
      have hmin := G.dominationNumber_le_of_isDominating E hE
      rw [← hD'.card_eq, show E = D.erase x from insert_eq_of_mem hcErase,
        ← card_erase_add_one hx] at hmin
      omega
    · have hcoats : coatoms E = insert c (coatoms D) := by
        ext z
        by_cases hz : z = x
        · subst z
          simp [coatoms, E, hcx.symm, hn]
        · by_cases hzc : z = c
          · subst z
            simp [coatoms, E, show IsCoatom c.val from ha]
          · simp [coatoms, E, hz, hzc]
      have h := hbest E hE hcard
      rw [hcoats, card_insert_of_notMem (fun hc => hcD (mem_filter.mp hc).1)] at h
      exact Nat.not_succ_le_self _ h
  have hS : (coatoms D).Nonempty := by
    by_contra hnone
    have hzero : coatoms D = ∅ := not_nonempty_iff_eq_empty.mp hnone
    have hnot {x : Vertex L} (hx : x ∈ D) : ¬IsCoatom x.val := fun h =>
      notMem_empty x (hzero ▸ mem_filter.mpr ⟨hx, h⟩)
    have nested (x y : Vertex L) (hx : x ∈ D) (hy : y ∈ D) :
        coatomType x ⊆ coatomType y ∨ coatomType y ⊆ coatomType x := by
      by_contra hab
      push Not at hab
      obtain ⟨a, ha, hay⟩ := not_subset.mp hab.1
      obtain ⟨b, hb, hbx⟩ := not_subset.mp hab.2
      obtain ⟨hac, hxa⟩ := (mem_filter.mp ha).2
      obtain ⟨hbc, hyb⟩ := (mem_filter.mp hb).2
      let c : Vertex L := ⟨a, coatom_vertex v hac⟩
      let d : Vertex L := ⟨b, coatom_vertex v hbc⟩
      have hxy : x ≠ y := fun h => hay (h ▸ ha)
      have hdc : d ≠ c := by
        intro heq
        exact hbx (by simpa only [show b = a from congrArg Subtype.val heq] using ha)
      let E := (D \ {x, y}) ∪ {c, d}
      have hE : G.IsDominating E := by
        refine exchange hD'.isDominating ?_ ?_
        · intro z hz
          rcases mem_insert.mp hz with rfl | hz
          · exact ⟨c, mem_insert_self _ _, hxa⟩
          · obtain rfl := mem_singleton.mp hz
            exact ⟨d, mem_insert_of_mem (mem_singleton_self _), hyb⟩
        · intro z hz
          rcases mem_insert.mp hz with rfl | hz
          · exact ⟨d, mem_union_right _
              (mem_insert_of_mem (mem_singleton_self _)),
              (adj_coatom_iff hbc).mpr
                (fun h => hbx (mem_filter.mpr ⟨mem_univ _, hbc, h⟩))⟩
          · obtain rfl := mem_singleton.mp hz
            exact ⟨c, mem_union_right _ (mem_insert_self _ _),
              (adj_coatom_iff hac).mpr
                (fun h => hay (mem_filter.mpr ⟨mem_univ _, hac, h⟩))⟩
      have hrest : D \ {x, y} = (D.erase x).erase y := by
        ext z
        simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase]
        tauto
      have hpair : ({c, d} : Finset (Vertex L)).card = 2 := by simp [hdc.symm]
      have hcard := card_union_le (D \ {x, y}) ({c, d} : Finset (Vertex L))
      rw [hpair] at hcard
      have hcount : (D \ {x, y}).card + 2 = D.card := by
        rw [hrest]
        have h₁ := card_erase_add_one (mem_erase.mpr ⟨hxy.symm, hy⟩)
        have h₂ := card_erase_add_one hx
        omega
      have h := hbest E hE (hcard.trans_eq hcount)
      rw [hzero, card_empty] at h
      exact (card_pos.mpr ⟨c, mem_filter.mpr
        ⟨mem_union_right _ (mem_insert_self _ _), hac⟩⟩).not_ge h
    have hDne : D.Nonempty := by
      rcases hD'.isDominating v with hv | ⟨w, hw, _⟩
      · exact ⟨v, hv⟩
      · exact ⟨w, hw⟩
    obtain ⟨x, hx, hsmall⟩ := exists_min_image D (fun x => (coatomType x).card) hDne
    obtain ⟨a, ha, hxa⟩ := exists_coatom_above x.property.1
    let c : Vertex L := ⟨a, coatom_vertex v ha⟩
    rcases hD'.isDominating c with hc | ⟨y, hy, hcy⟩
    · exact hnot hc ha
    · have hsub : coatomType x ⊆ coatomType y := by
        rcases nested x y hx hy with h | h
        · exact h
        · by_contra hxy
          exact (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h, fun heq => hxy heq.ge⟩)).not_ge
            (hsmall y hy)
      have hya : a ∈ coatomType y := hsub (mem_filter.mpr ⟨mem_univ _, ha, hxa⟩)
      exact (disjoint_left.mp (adj_iff_disjoint.mp hcy))
        (mem_filter.mpr ⟨mem_univ _, ha, le_rfl⟩) hya
  let S := coatoms D
  have hseed : IsSeed L S := ⟨hS, fun _ h => (mem_filter.mp h).2⟩
  have hbelow {x : Vertex L} (hx : x ∈ D) (hn : ¬IsCoatom x.val) :
      x.val ≤ S.inf Subtype.val := by
    apply Finset.le_inf_iff.mpr
    intro c hc
    obtain ⟨hcD, hcC⟩ := mem_filter.mp hc
    by_contra hxc
    exact noncoatom_isolated x hx hn c hcD ((adj_coatom_iff hcC).mpr hxc)
  have hEq : S ∪ downset L (S.inf Subtype.val) = D := by
    ext x
    constructor
    · intro hx
      rcases mem_union.mp hx with hxS | hxB
      · exact (mem_filter.mp hxS).1
      · have hx_le := (mem_filter.mp hxB).2
        rcases hD'.isDominating x with hxD | ⟨y, hyD, hxy⟩
        · exact hxD
        · by_cases hyC : IsCoatom y.val
          · have hyS : y ∈ S := mem_filter.mpr ⟨hyD, hyC⟩
            exact False.elim (not_adj_of_common_upper hyC.1
              (hx_le.trans (inf_le hyS)) le_rfl hxy)
          · obtain ⟨c, hc⟩ := hS
            exact False.elim (not_adj_of_common_upper (hseed.2 c hc).1
              (hx_le.trans (inf_le hc)) ((hbelow hyD hyC).trans (inf_le hc)) hxy)
    · intro hx
      by_cases hc : IsCoatom x.val
      · exact mem_union_left _ (mem_filter.mpr ⟨hx, hc⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hbelow hx hc⟩)
  exact ⟨S, hseed, hEq.symm ▸ hD'⟩

/-- The ideal radical, all seed dominating sets, and the attained minimum formula. -/
theorem result :
    let gamma := (graph L).dominationNumber
    radical L = Set.Iic (coatomMeet L) ∧
    (∀ c : L, IsCoatom c → Nonempty (Vertex L) → c ≠ ⊤ ∧ c ∉ radical L) ∧
    (IsEmpty (Vertex L) → gamma = 0) ∧
    (∀ S : Finset (Vertex L), IsSeed L S →
      (graph L).IsNDominatingSet (cost L S) (S ∪ downset L (S.inf Subtype.val))) ∧
    (Nonempty (Vertex L) →
      gamma = sInf {n | ∃ S, IsSeed L S ∧ n = cost L S} ∧
      ∃ S, IsSeed L S ∧
        (graph L).IsNDominatingSet gamma (S ∪ downset L (S.inf Subtype.val))) := by
  dsimp only
  refine ⟨Set.ext (fun _ => mem_radical), fun _ hc ⟨v⟩ => coatom_vertex v hc, ?_, ?_, ?_⟩
  · intro h
    have hempty : (graph L).IsDominating (↑(∅ : Finset (Vertex L)) : Set (Vertex L)) :=
      fun x => (h.false x).elim
    exact Nat.eq_zero_of_le_zero ((graph L).dominationNumber_le_of_isDominating ∅ hempty)
  · exact fun S hS => ⟨seed_dominates hS, seed_card S⟩
  · rintro ⟨v⟩
    obtain ⟨S, hS, hopt⟩ := best_seed v
    have heq : (graph L).dominationNumber = cost L S := hopt.card_eq.symm.trans (seed_card S)
    have hmem : (graph L).dominationNumber ∈ {n | ∃ T, IsSeed L T ∧ n = cost L T} :=
      ⟨S, hS, heq⟩
    refine ⟨le_antisymm ?_ (Nat.sInf_le hmem), ⟨S, hS, hopt⟩⟩
    obtain ⟨T, hT, hval⟩ := Nat.sInf_mem ⟨_, hmem⟩
    rw [hval]
    rw [← seed_card]
    exact (graph L).dominationNumber_le_of_isDominating _ (seed_dominates hT)

end

end D5.S3.Combinatorics.Graph.Domination.ComaximalLatticeDomination
