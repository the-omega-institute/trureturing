/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions
   mirror-E: none(waiver:deficit-six-mathematical-proof)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected]
   utility: none
   digest: Complementation and removal of isolated vertices preserve the involution count, with a component parity criterion. -/

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Fin.Embedding

/-!
# Strictly matched involutions and fixed-point-free actions on edges

The definition of strict matching is from Andres–Režan, arXiv:2611.06703v1, §1.
-/

namespace AndresRezan

open SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The two strict-matching clauses of Andres–Režan, together with involutivity. -/
def StrictlyMatched (σ : G ≃g G) : Prop :=
  Function.Involutive σ ∧
    (∀ v, σ v ≠ v → G.Adj v (σ v)) ∧
    (∀ ⦃v w⦄, v ≠ w → σ v = v → σ w = w → G.Adj v w)

/-- An involutive automorphism whose action on unordered edges has no fixed point. -/
def EdgeFree (σ : G ≃g G) : Prop :=
  Function.Involutive σ ∧ ∀ e ∈ G.edgeSet, e.map σ ≠ e

def HasEdgeFree (G : SimpleGraph V) : Prop := ∃ σ : G ≃g G, EdgeFree σ

theorem edgeFree_iff_endpoints (σ : G ≃g G) :
    EdgeFree σ ↔ Function.Involutive σ ∧
      ∀ ⦃v w⦄, G.Adj v w → ¬ ((σ v = v ∧ σ w = w) ∨ (σ v = w ∧ σ w = v)) := by
  constructor
  · rintro ⟨hi, hf⟩
    refine ⟨hi, fun {v w} hvw h ↦ hf s(v, w) hvw ?_⟩
    exact Sym2.eq_iff.mpr h
  · rintro ⟨hi, hf⟩
    refine ⟨hi, fun e ↦ Sym2.ind (fun v w hvw he ↦ ?_) e⟩
    exact hf hvw (Sym2.eq_iff.mp he)

/-- Complementation preserves a graph isomorphism's underlying vertex equivalence. -/
def complIso (e : G ≃g H) : Gᶜ ≃g Hᶜ :=
  ⟨e.toEquiv, by
    intro v w
    change Hᶜ.Adj (e v) (e w) ↔ Gᶜ.Adj v w
    rw [compl_adj, compl_adj, e.injective.ne_iff, e.map_adj_iff]⟩

/-- Complementation takes the same vertex involution from strict matching to
a fixed-point-free action on unordered edges. -/
theorem strictlyMatched_iff_edgeFree_compl (σ : G ≃g G) :
    StrictlyMatched σ ↔ EdgeFree (complIso σ) := by
  classical
  rw [edgeFree_iff_endpoints]
  change StrictlyMatched σ ↔ Function.Involutive σ ∧
    ∀ ⦃v w⦄, (v ≠ w ∧ ¬ G.Adj v w) →
      ¬ ((σ v = v ∧ σ w = w) ∨ (σ v = w ∧ σ w = v))
  constructor
  · rintro ⟨hi, hm, hc⟩
    refine ⟨hi, fun {v w} ⟨hne, hna⟩ h ↦ ?_⟩
    rcases h with ⟨hv, hw⟩ | ⟨hv, _⟩
    · exact hna (hc hne hv hw)
    · exact hna (hv ▸ hm v (hv.trans_ne hne.symm))
  · rintro ⟨hi, hf⟩
    refine ⟨hi, fun v hne ↦ not_not.mp (fun hna ↦ ?_), fun {_ _} hne hv hw ↦
      not_not.mp (fun hna ↦ hf ⟨hne, hna⟩ (Or.inl ⟨hv, hw⟩))⟩
    exact hf ⟨hne.symm, hna⟩ (Or.inr ⟨rfl, hi v⟩)

theorem hasStrictlyMatched_iff_hasEdgeFree_compl (G : SimpleGraph V) :
    (∃ σ : G ≃g G, StrictlyMatched σ) ↔ HasEdgeFree Gᶜ := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨complIso σ, (strictlyMatched_iff_edgeFree_compl σ).mp hσ⟩
  · rintro ⟨τ, hτ⟩
    let σ : G ≃g G :=
      ⟨τ.toEquiv, by
        intro v w
        have h := τ.map_adj_iff (v := v) (w := w)
        rw [compl_adj, compl_adj] at h
        by_cases hvw : v = w
        · subst w
          simp
        · have ht := τ.injective.ne hvw
          exact not_iff_not.mp (by simpa [ht, hvw] using h)⟩
    exact ⟨σ, (strictlyMatched_iff_edgeFree_compl σ).mpr hτ⟩

/-- Conjugating by a graph isomorphism preserves the existence of a witness. -/
theorem hasEdgeFree_of_iso (e : G ≃g H) (h : HasEdgeFree G) : HasEdgeFree H := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨hi, hf⟩ := (edgeFree_iff_endpoints σ).mp hσ
  let τ := e.symm.trans (σ.trans e)
  refine ⟨τ, (edgeFree_iff_endpoints τ).mpr ⟨fun v ↦ ?_, fun {v w} hvw h ↦ ?_⟩⟩
  · change e (σ (e.symm (e (σ (e.symm v))))) = v
    rw [e.symm_apply_apply, hi, e.apply_symm_apply]
  · have ha : G.Adj (e.symm v) (e.symm w) := e.symm.map_adj_iff.mpr hvw
    apply hf ha
    change (e (σ (e.symm v)) = v ∧ e (σ (e.symm w)) = w) ∨
      (e (σ (e.symm v)) = w ∧ e (σ (e.symm w)) = v) at h
    have pull {a : V} {b : W} (hab : e a = b) : a = e.symm b :=
      (e.toEquiv.eq_symm_apply).mpr hab
    rcases h with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · exact Or.inl ⟨pull hv, pull hw⟩
    · exact Or.inr ⟨pull hv, pull hw⟩

private theorem mem_support_iso_iff (e : G ≃g H) (v : V) :
    e v ∈ H.support ↔ v ∈ G.support := by
  simp only [mem_support]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨e.symm w, e.map_adj_iff.mp (by simpa using hw)⟩
  · rintro ⟨w, hw⟩
    exact ⟨e w, e.map_adj_iff.mpr hw⟩

/-- An isomorphism restricts to an isomorphism of the nonisolated supports. -/
def supportIso (e : G ≃g H) : G.induce G.support ≃g H.induce H.support :=
  e.induce ⟨fun v hv ↦ (mem_support_iso_iff e v).mpr hv,
    fun _ _ _ _ h ↦ e.injective h,
    fun w hw ↦ ⟨e.symm w, (mem_support_iso_iff e.symm w).mpr hw, e.apply_symm_apply w⟩⟩

/-- A graph is the disjoint union of its induced support and its isolated vertices. -/
noncomputable def supportSumIso (G : SimpleGraph V) :
    G.induce G.support ⊕g (⊥ : SimpleGraph (G.supportᶜ : Set V)) ≃g G := by
  classical
  refine ⟨Equiv.Set.sumCompl G.support, ?_⟩
  intro v w
  cases v with
  | inl v =>
    cases w with
    | inl w => rfl
    | inr w =>
      simp only [Equiv.Set.sumCompl_apply_inl, Equiv.Set.sumCompl_apply_inr, sum_adj]
      exact iff_false_intro fun h ↦ w.property h.mem_support_right
  | inr v =>
    cases w with
    | inl w =>
      simp only [Equiv.Set.sumCompl_apply_inl, Equiv.Set.sumCompl_apply_inr, sum_adj]
      exact iff_false_intro fun h ↦ v.property h.mem_support_left
    | inr w => exact ⟨fun h ↦ (v.property h.mem_support_left).elim, False.elim⟩

/-- A witness extends by the identity on any set of added isolated vertices. -/
theorem hasEdgeFree_pad (I : Type*) (h : HasEdgeFree G) :
    HasEdgeFree (G ⊕g (⊥ : SimpleGraph I)) := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨hi, hf⟩ := (edgeFree_iff_endpoints σ).mp hσ
  let τ := Iso.sumCongr σ (Iso.refl : (⊥ : SimpleGraph I) ≃g ⊥)
  refine ⟨τ, (edgeFree_iff_endpoints τ).mpr ⟨?_, ?_⟩⟩
  · rintro (v | i)
    · exact congrArg Sum.inl (hi v)
    · rfl
  · rintro (v | i) (w | j) hvw hx
    · exact hf hvw (by simpa [τ] using hx)
    all_goals simp [sum_adj] at hvw

/-- Restriction to nonisolated vertices preserves and reflects the witness property. -/
theorem hasEdgeFree_support_iff (G : SimpleGraph V) :
    HasEdgeFree (G.induce G.support) ↔ HasEdgeFree G := by
  constructor
  · intro h
    exact hasEdgeFree_of_iso (supportSumIso G) (hasEdgeFree_pad _ h)
  · rintro ⟨σ, hσ⟩
    obtain ⟨hi, hf⟩ := (edgeFree_iff_endpoints σ).mp hσ
    refine ⟨supportIso σ, (edgeFree_iff_endpoints (supportIso σ)).mpr ⟨?_, ?_⟩⟩
    · intro v
      exact Subtype.ext (hi v)
    · intro v w hvw hx
      rcases hx with ⟨hv, hw⟩ | ⟨hv, hw⟩
      · exact hf hvw (Or.inl ⟨congrArg Subtype.val hv, congrArg Subtype.val hw⟩)
      · exact hf hvw (Or.inr ⟨congrArg Subtype.val hv, congrArg Subtype.val hw⟩)

/-- At fixed finite order the support determines the isomorphism class. -/
theorem nonempty_iso_iff_support [Fintype V] [Fintype W]
    (hcard : Fintype.card V = Fintype.card W) :
    Nonempty (G ≃g H) ↔ Nonempty (G.induce G.support ≃g H.induce H.support) := by
  classical
  constructor
  · rintro ⟨e⟩
    exact ⟨supportIso e⟩
  · rintro ⟨e⟩
    have hsum := Fintype.card_congr (Equiv.Set.sumCompl G.support)
    have hsum' := Fintype.card_congr (Equiv.Set.sumCompl H.support)
    rw [Fintype.card_sum] at hsum hsum'
    have hs := Fintype.card_congr e.toEquiv
    have hi : Fintype.card (G.supportᶜ : Set V) = Fintype.card (H.supportᶜ : Set W) := by
      omega
    let f : (⊥ : SimpleGraph (G.supportᶜ : Set V)) ≃g (⊥ : SimpleGraph (H.supportᶜ : Set W)) :=
      ⟨Fintype.equivOfCardEq hi, Iff.rfl⟩
    exact ⟨(supportSumIso G).symm.trans ((Iso.sumCongr e f).trans (supportSumIso H))⟩


theorem support_induce_support_eq_univ (G : SimpleGraph V) :
    (G.induce G.support).support = Set.univ := by
  apply Set.eq_univ_of_forall
  intro v
  obtain ⟨w, hvw⟩ := G.mem_support.mp v.property
  exact (G.induce G.support).mem_support.mpr ⟨⟨w, hvw.mem_support_right⟩, hvw⟩

theorem card_le_twice_edges_of_support_eq_univ [Fintype V] (h : G.support = Set.univ) :
    Fintype.card V ≤ 2 * Nat.card G.edgeSet := by
  classical
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, ← SimpleGraph.edgeFinset,
    ← G.sum_degrees_eq_twice_card_edges]
  calc
    Fintype.card V = ∑ _ : V, (1 : ℕ) := by simp
    _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦
      (G.degree_pos_iff_mem_support v).mpr (h ▸ Set.mem_univ v)

theorem card_edgeSet_induce_support [Fintype V] (G : SimpleGraph V) :
    Nat.card (G.induce G.support).edgeSet = Nat.card G.edgeSet := by
  classical
  simpa only [Nat.card_eq_fintype_card, edgeFinset, Set.toFinset_card] using
    G.card_edgeFinset_induce_support

theorem card_edgeSet_add_compl [Fintype V] (G : SimpleGraph V) :
    Nat.card G.edgeSet + Nat.card Gᶜ.edgeSet = (Fintype.card V).choose 2 := by
  classical
  have hu : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e
    refine Sym2.ind (fun v w ↦ ?_) e
    simp only [Finset.mem_union, mem_edgeFinset, mem_edgeSet, compl_adj, top_adj]
    exact ⟨fun hh ↦ hh.elim Adj.ne And.left, fun h ↦
      by_cases (fun ha : G.Adj v w ↦ Or.inl ha) (fun ha ↦ Or.inr ⟨h, ha⟩)⟩
  have hd : Disjoint G.edgeFinset Gᶜ.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e
    refine Sym2.ind (fun v w ↦ ?_) e
    simp only [mem_edgeFinset, mem_edgeSet, compl_adj]
    exact fun h h' ↦ h'.2 h
  have htop := card_edgeFinset_top_eq_card_choose_two (V := V)
  rw [← hu, Finset.card_union_of_disjoint hd] at htop
  simpa only [Nat.card_eq_fintype_card, edgeFinset, Set.toFinset_card] using htop

/-- Labeled source graphs at the specified order and edge count. -/
def OriginalGraphs (n m : ℕ) :=
  {G : SimpleGraph (Fin n) // Nat.card G.edgeSet = m ∧ ∃ σ : G ≃g G, StrictlyMatched σ}

/-- Labeled nonisolated supports up to order `b` with `d` edges and an edge-free involution. -/
def SupportGraphs (b d : ℕ) :=
  {x : Σ k : Fin (b + 1), SimpleGraph (Fin k.val) //
    x.2.support = Set.univ ∧ Nat.card x.2.edgeSet = d ∧ HasEdgeFree x.2}

def originalIsoSetoid (n m : ℕ) : Setoid (OriginalGraphs n m) where
  r a b := Nonempty (a.val ≃g b.val)
  iseqv := ⟨fun _ ↦ ⟨Iso.refl⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ ↦ ⟨e.trans f⟩⟩

def supportIsoSetoid (b d : ℕ) : Setoid (SupportGraphs b d) where
  r a b := Nonempty (a.val.2 ≃g b.val.2)
  iseqv := ⟨fun _ ↦ ⟨Iso.refl⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ ↦ ⟨e.trans f⟩⟩

abbrev OriginalClasses (n m : ℕ) := Quotient (originalIsoSetoid n m)

abbrev SupportClasses (b d : ℕ) := Quotient (supportIsoSetoid b d)

/-- The paper's count, with vertices labeled prior to quotienting by graph isomorphism. -/
noncomputable def originalCount (n m : ℕ) : ℕ := Nat.card (OriginalClasses n m)

private def padGraph {k n : ℕ} (h : k ≤ n) (G : SimpleGraph (Fin k)) :
    SimpleGraph (Fin n) :=
  G.map (Fin.castLEEmb h)

private noncomputable def padSupportIso {k n : ℕ} (h : k ≤ n) {G : SimpleGraph (Fin k)}
    (hG : G.support = Set.univ) : G ≃g (padGraph h G).induce (padGraph h G).support := by
  have hs : (padGraph h G).support = Set.range (Fin.castLEEmb h) := by
    rw [padGraph, support_map, hG, Set.image_univ]
  exact hs.symm ▸ (Embedding.map (Fin.castLEEmb h) G).isoInduceRange

private noncomputable def padOriginal {b n d : ℕ} (hb : b ≤ n) (hd : d ≤ n.choose 2)
    (a : SupportGraphs b d) : OriginalGraphs n (n.choose 2 - d) := by
  classical
  let h : a.val.1.val ≤ n := (Nat.le_of_lt_succ a.val.1.isLt).trans hb
  let F := padGraph h a.val.2
  have he : Nat.card F.edgeSet = d := by
    calc
      Nat.card F.edgeSet = Nat.card (F.induce F.support).edgeSet :=
        (card_edgeSet_induce_support F).symm
      _ = Nat.card a.val.2.edgeSet :=
        (Nat.card_congr (padSupportIso h a.property.1).mapEdgeSet).symm
      _ = d := a.property.2.1
  refine ⟨Fᶜ, ?_, ?_⟩
  · have hc := card_edgeSet_add_compl F
    rw [Fintype.card_fin, he] at hc
    omega
  · apply (hasStrictlyMatched_iff_hasEdgeFree_compl Fᶜ).mpr
    rw [compl_compl, ← hasEdgeFree_support_iff]
    exact hasEdgeFree_of_iso (padSupportIso h a.property.1) a.property.2.2

private theorem padOriginal_iso_iff {b n d : ℕ} (hb : b ≤ n) (hd : d ≤ n.choose 2)
    (a c : SupportGraphs b d) :
    Nonempty ((padOriginal hb hd a).val ≃g (padOriginal hb hd c).val) ↔
      Nonempty (a.val.2 ≃g c.val.2) := by
  let ha : a.val.1.val ≤ n := (Nat.le_of_lt_succ a.val.1.isLt).trans hb
  let hc : c.val.1.val ≤ n := (Nat.le_of_lt_succ c.val.1.isLt).trans hb
  let ea := padSupportIso ha a.property.1
  let ec := padSupportIso hc c.property.1
  change Nonempty ((padGraph ha a.val.2)ᶜ ≃g (padGraph hc c.val.2)ᶜ) ↔ _
  have h := nonempty_iso_iff_support (G := padGraph ha a.val.2)
    (H := padGraph hc c.val.2) rfl
  constructor
  · rintro ⟨e⟩
    obtain ⟨f⟩ : Nonempty (padGraph ha a.val.2 ≃g padGraph hc c.val.2) := by
      simpa only [compl_compl] using (show Nonempty _ from ⟨complIso e⟩)
    exact (h.mp ⟨f⟩).map (fun g ↦ ea.trans (g.trans ec.symm))
  · rintro ⟨e⟩
    exact (h.mpr ⟨ea.symm.trans (e.trans ec)⟩).map complIso

/-- Padding by isolates and taking complements gives an equivalence on ordinary
isomorphism classes. The support bound simultaneously enforces order and degree sum. -/
noncomputable def deficitClassEquiv (n d : ℕ) (hd : d ≤ n.choose 2) :
    SupportClasses (min n (2 * d)) d ≃ OriginalClasses n (n.choose 2 - d) := by
  classical
  let hb : min n (2 * d) ≤ n := min_le_left ..
  let f : SupportClasses (min n (2 * d)) d → OriginalClasses n (n.choose 2 - d) :=
    Quotient.map (padOriginal hb hd) (fun {a c} h ↦ (padOriginal_iso_iff hb hd a c).mpr h)
  apply Equiv.ofBijective f
  constructor
  · intro a c
    induction a using Quotient.inductionOn
    induction c using Quotient.inductionOn
    intro h
    exact Quotient.sound ((padOriginal_iso_iff hb hd _ _).mp (Quotient.exact h))
  · intro a
    induction a using Quotient.inductionOn with
    | _ a =>
      let G := a.valᶜ
      have he : Nat.card G.edgeSet = d := by
        have hc := card_edgeSet_add_compl a.val
        rw [Fintype.card_fin, a.property.1] at hc
        change n.choose 2 - d + Nat.card G.edgeSet = n.choose 2 at hc
        omega
      let S := G.induce G.support
      let k := Fintype.card G.support
      have hk₁ : k ≤ n := by
        simpa only [Fintype.card_fin, k] using Fintype.card_le_of_injective Subtype.val
          (Subtype.val_injective (p := (· ∈ G.support)))
      have hsc : Nat.card S.edgeSet = d := (card_edgeSet_induce_support G).trans he
      have hk₂ : k ≤ 2 * d := hsc ▸
        card_le_twice_edges_of_support_eq_univ (support_induce_support_eq_univ G)
      let v : G.support ≃ Fin k := Fintype.equivFin _
      let e := Iso.map v S
      have hex : HasEdgeFree G := (hasStrictlyMatched_iff_hasEdgeFree_compl a.val).mp a.property.2
      let b : SupportGraphs (min n (2 * d)) d :=
        ⟨⟨⟨k, Nat.lt_succ_of_le (le_min hk₁ hk₂)⟩, S.map v⟩, by
          change (S.map v.toEmbedding).support = Set.univ
          rw [support_map, support_induce_support_eq_univ G, Set.image_univ]
          exact Set.range_eq_univ.mpr v.surjective,
          (Nat.card_congr e.mapEdgeSet).symm.trans hsc,
          hasEdgeFree_of_iso e ((hasEdgeFree_support_iff G).mpr hex)⟩
      let hbn : b.val.1.val ≤ n := (Nat.le_of_lt_succ b.val.1.isLt).trans hb
      let ep := padSupportIso hbn b.property.1
      have hp := (nonempty_iso_iff_support (G := padGraph hbn b.val.2) (H := G) rfl).mpr
        ⟨ep.symm.trans e.symm⟩
      refine ⟨Quotient.mk _ b, Quotient.sound ?_⟩
      change Nonempty ((padGraph hbn b.val.2)ᶜ ≃g a.val)
      simpa only [G, compl_compl] using hp.map complIso

end AndresRezan
