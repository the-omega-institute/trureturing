/- GID: D5/S3/Combinatorics/Graph/Coloring/TwoListColoring
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/TwoListColoring
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.Hall.Finite, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Clique]
   utility: none
   digest: Equal-list layers and Hall deficiency reduce fixed two-list coloring. -/

import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Function.Iterate

/-!
# Fixed two-list coloring of hypergraphs

A system of distinct representatives reduces a fixed assignment to the subfamilies
on which the list is constant. Allowing a precoloring on a vertex set disjoint from
the representatives gives a second reduction through maximum Hall deficiency.

Santra's triangle case uses all triangles in the ambient graph, with the square,
diamond and five-triangle chain excluded as induced subgraphs.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Coloring.TwoListColoring

open Finset Function

variable {V C : Type*} [DecidableEq C]

/-- Every edge contains two vertices with different colors. -/
def Nonmonochromatic (edges : Finset (Finset V)) (color : V → C) : Prop :=
  ∀ e ∈ edges, ∃ u ∈ e, ∃ v ∈ e, color u ≠ color v

/-- A choice from the supplied lists which makes every edge nonmonochromatic. -/
def ListColorable (edges : Finset (Finset V)) (lists : V → Finset C) : Prop :=
  ∃ color : V → C, (∀ v, color v ∈ lists v) ∧ Nonmonochromatic edges color

/-- The subfamily whose vertices all have the specified list. -/
def listLayer (edges : Finset (Finset V)) (lists : V → Finset C) (P : Finset C) :
    Finset (Finset V) :=
  open Classical in
  edges.filter fun e => ∀ v ∈ e, lists v = P

private noncomputable def palette (P : Finset C) (hP : P.card = 2) : Bool ≃ P :=
  Fintype.equivOfCardEq (by rw [Fintype.card_coe, hP]; decide)

/-- Stop an orbit at a prescribed vertex or at an arc with different lists.
On every remaining arc, both Boolean labels are flipped together. -/
private theorem color_successors (lists : V → Finset C) (hlists : ∀ v, (lists v).card = 2)
    (next : V → V) (base : V → Bool) (S : Finset V) (seed : V → C)
    (hseed : ∀ v, seed v ∈ lists v)
    (hbase : ∀ v, next v ≠ v → lists v = lists (next v) → base v ≠ base (next v)) :
    ∃ color : V → C, (∀ v, color v ∈ lists v) ∧ (∀ v ∈ S, color v = seed v) ∧
      ∀ v, v ∉ S → next v ≠ v → color v ≠ color (next v) := by
  classical
  let paint (v : V) (b : Bool) : C := (palette (lists v) (hlists v) b).val
  have hmem (v b) : paint v b ∈ lists v := (palette (lists v) (hlists v) b).property
  have honto (v c) (hc : c ∈ lists v) : ∃ b, paint v b = c :=
    ⟨(palette (lists v) (hlists v)).symm ⟨c, hc⟩,
      congrArg Subtype.val ((palette (lists v) (hlists v)).apply_symm_apply ⟨c, hc⟩)⟩
  have hsame {u v : V} (h : lists u = lists v) (a b : Bool) :
      paint u a = paint v b ↔ a = b := by
    have hp (P Q : Finset C) (hP : P.card = 2) (hQ : Q.card = 2) (hPQ : P = Q) :
        (palette P hP a).val = (palette Q hQ b).val ↔ a = b := by
      subst Q
      exact Subtype.val_injective.eq_iff.trans (palette P hP).injective.eq_iff
    exact hp _ _ _ _ h
  have hex (v : V) : ∃ b,
      (v ∈ S → paint v b = seed v) ∧
      (v ∉ S → lists v ≠ lists (next v) → paint v b ∉ lists (next v)) := by
    by_cases hv : v ∈ S
    · obtain ⟨b, hb⟩ := honto v (seed v) (hseed v)
      exact ⟨b, fun _ => hb, fun hn => (hn hv).elim⟩
    by_cases he : lists v = lists (next v)
    · exact ⟨base v, fun hs => (hv hs).elim, fun _ hn => (hn he).elim⟩
    have hn : ¬ lists v ⊆ lists (next v) := fun hh =>
      he (Finset.eq_of_subset_of_card_le hh (by rw [hlists, hlists]))
    obtain ⟨c, hc, hn⟩ := Finset.not_subset.mp hn
    obtain ⟨b, hb⟩ := honto v c hc
    exact ⟨b, fun hs => (hv hs).elim, fun _ _ => hb ▸ hn⟩
  choose desired hdesired using hex
  let stops (v : V) : Prop := v ∈ S ∨ lists v ≠ lists (next v)
  let step (v : V) : V := if stops v then v else next v
  let flip (v : V) : Prop := ∃ n : ℕ, stops ((step^[n]) v) ∧
    desired ((step^[n]) v) ≠ base ((step^[n]) v)
  let label (v : V) : Bool := if flip v then !(base v) else base v
  have hstop {v} (hv : stops v) : label v = desired v := by
    have hfix : step v = v := ite_eq_left hv
    have hflip : flip v ↔ desired v ≠ base v := by
      constructor
      · rintro ⟨n, _, hn⟩
        simpa only [Function.iterate_fixed hfix] using hn
      · intro hn
        exact ⟨0, hv, hn⟩
    by_cases he : desired v = base v
    · rw [show label v = _ from ite_eq_right (fun hf => hflip.mp hf he), he]
    · rw [show label v = _ from ite_eq_left (hflip.mpr he)]
      revert he
      cases desired v <;> cases base v <;> decide
  have hfollow {v} (hv : ¬ stops v) : flip v ↔ flip (next v) := by
    have hstep : step v = next v := ite_eq_right hv
    constructor
    · rintro ⟨n, hn⟩
      cases n with
      | zero => exact (hv hn.1).elim
      | succ n => exact ⟨n, by simpa only [iterate_succ_apply, hstep] using hn⟩
    · rintro ⟨n, hn⟩
      exact ⟨n + 1, by simpa only [iterate_succ_apply, hstep] using hn⟩
  refine ⟨fun v => paint v (label v), fun v => hmem _ _, ?_, ?_⟩
  · intro v hv
    change paint v (label v) = seed v
    rw [hstop (Or.inl hv)]
    exact (hdesired v).1 hv
  · intro v hv hn
    change paint v (label v) ≠ paint (next v) (label (next v))
    by_cases he : lists v = lists (next v)
    · have hf := hfollow (v := v) (fun ht => ht.elim hv (fun hh => hh he))
      have hb := hbase v hn he
      apply (hsame he _ _).not.mpr
      by_cases ht : flip v
      · rw [show label v = _ from ite_eq_left ht,
          show label (next v) = _ from ite_eq_left (hf.mp ht)]
        exact fun h => hb (Bool.not_inj h)
      · rw [show label v = _ from ite_eq_right ht,
          show label (next v) = _ from ite_eq_right (fun h => ht (hf.mpr h))]
        exact hb
    · rw [hstop (Or.inr he)]
      intro h
      exact (hdesired v).2 hv he (h ▸ hmem _ _)

/-- Extend a precoloring on `S` when every edge has a distinct representative outside `S`
and each equal-list subfamily is two-colorable. -/
private theorem extend_of_representatives (edges : Finset (Finset V))
    (lists : V → Finset C) (hlists : ∀ v, (lists v).card = 2)
    (S : Finset V) (seed : V → C) (hseed : ∀ v, seed v ∈ lists v)
    (rep : (↥edges) → V) (hrep : Injective rep)
    (hbelongs : ∀ e, rep e ∈ e.val ∧ rep e ∉ S)
    (hlayers : ∀ P, ∃ b : V → Bool, Nonmonochromatic (listLayer edges lists P) b) :
    ∃ color : V → C, (∀ v, color v ∈ lists v) ∧ (∀ v ∈ S, color v = seed v) ∧
      Nonmonochromatic edges color := by
  classical
  choose layer hlayer using hlayers
  let base (v : V) : Bool := layer (lists v) v
  have htarget (e : ↥edges) : ∃ w ∈ e.val,
      lists (rep e) ≠ lists w ∨ base (rep e) ≠ base w := by
    by_cases he : ∀ v ∈ e.val, lists v = lists (rep e)
    · have hm : e.val ∈ listLayer edges lists (lists (rep e)) :=
        mem_filter.mpr ⟨e.property, he⟩
      obtain ⟨u, hu, v, hv, huv⟩ := hlayer _ _ hm
      by_cases h : layer (lists (rep e)) (rep e) = layer (lists (rep e)) u
      · exact ⟨v, hv, Or.inr (by simpa [base, he v hv, h] using huv)⟩
      · exact ⟨u, hu, Or.inr (by simpa [base, he u hu] using h)⟩
    · push Not at he
      obtain ⟨v, hv, hne⟩ := he
      exact ⟨v, hv, Or.inl hne.symm⟩
  choose target htarget_mem htarget_diff using htarget
  let next (v : V) : V := if h : ∃ e, rep e = v then target h.choose else v
  have hnext (e : ↥edges) : next (rep e) = target e := by
    have he : ∃ i, rep i = rep e := ⟨e, rfl⟩
    dsimp only [next]
    rw [dite_eq_left he, hrep he.choose_spec]
  have hbase (v) (hn : next v ≠ v) (he : lists v = lists (next v)) :
      base v ≠ base (next v) := by
    by_cases hv : ∃ e, rep e = v
    · obtain ⟨e, rfl⟩ := hv
      rw [hnext] at he ⊢
      exact (htarget_diff e).resolve_left (not_not_intro he)
    · exact (hn (dite_eq_right hv)).elim
  obtain ⟨color, hmem, hS, hproper⟩ :=
    color_successors lists hlists next base S seed hseed hbase
  refine ⟨color, hmem, hS, fun e he => ?_⟩
  let i : ↥edges := ⟨e, he⟩
  have hne : target i ≠ rep i := by
    intro hh
    simpa [hh] using htarget_diff i
  exact ⟨rep i, (hbelongs i).1, target i, htarget_mem i,
    hnext i ▸ hproper (rep i) (hbelongs i).2 (by rw [hnext]; exact hne)⟩

private theorem layers_of_listColorable (edges : Finset (Finset V))
    (lists : V → Finset C) (hlists : ∀ v, (lists v).card = 2) :
    ListColorable edges lists →
      ∀ P, ∃ b : V → Bool, Nonmonochromatic (listLayer edges lists P) b := by
  classical
  rintro ⟨color, hmem, hproper⟩ P
  let b (v : V) : Bool := (palette (lists v) (hlists v)).symm ⟨color v, hmem v⟩
  have hb (v) : (palette (lists v) (hlists v) (b v)).val = color v :=
    congrArg Subtype.val ((palette (lists v) (hlists v)).apply_symm_apply ⟨_, _⟩)
  refine ⟨b, fun e he => ?_⟩
  have ⟨he, hP⟩ := mem_filter.mp he
  obtain ⟨u, hu, v, hv, huv⟩ := hproper e he
  refine ⟨u, hu, v, hv, fun h => huv ?_⟩
  have hEq (P Q : Finset C) (hP : P.card = 2) (hQ : Q.card = 2)
      (hPQ : P = Q) (a : Bool) : (palette P hP a).val = (palette Q hQ a).val := by
    subst Q
    rfl
  rw [← hb u, ← hb v, h]
  exact hEq _ _ _ _ ((hP u hu).trans (hP v hv).symm) _

/-- With distinct representatives, arbitrary two-element lists are colorable exactly when
every equal-list subfamily has an ordinary two-coloring. -/
theorem listColorable_iff_layers (edges : Finset (Finset V))
    (lists : V → Finset C) (hlists : ∀ v, (lists v).card = 2)
    (rep : (↥edges) → V) (hrep : Injective rep) (hbelongs : ∀ e, rep e ∈ e.val) :
    ListColorable edges lists ↔
      ∀ P, ∃ b : V → Bool, Nonmonochromatic (listLayer edges lists P) b := by
  classical
  constructor
  · exact layers_of_listColorable edges lists hlists
  · intro h
    let seed (v : V) : C := (palette (lists v) (hlists v) false).val
    have hseed (v) : seed v ∈ lists v := (palette (lists v) (hlists v) false).property
    obtain ⟨color, hmem, _, hproper⟩ :=
      extend_of_representatives edges lists hlists ∅ seed hseed rep hrep
        (fun e => ⟨hbelongs e, notMem_empty _⟩) h
    exact ⟨color, hmem, hproper⟩

/-- The union of the selected edges. -/
def support [DecidableEq V] (edges : Finset (Finset V)) : Finset V :=
  edges.biUnion id

/-- Relative to every proper subfamily, there are more new edges than new vertices. -/
def StrictSurplus [DecidableEq V] (edges : Finset (Finset V)) : Prop :=
  ∀ sub ⊂ edges, (support edges \ support sub).card < (edges \ sub).card

private theorem support_mono [DecidableEq V] {A B : Finset (Finset V)} (h : A ⊆ B) :
    support A ⊆ support B := by
  intro v hv
  obtain ⟨e, he, hv⟩ := mem_biUnion.mp hv
  exact mem_biUnion.mpr ⟨e, h he, hv⟩

/-- A subfamily of maximum deficiency leaves Hall's condition on the remaining
edges after deleting its support from the allowed representatives. -/
private theorem representatives_outside [DecidableEq V] (edges D : Finset (Finset V))
    (hD : D ⊆ edges)
    (hmax : ∀ E ⊆ edges, (E.card : ℤ) - (support E).card ≤
      (D.card : ℤ) - (support D).card) :
    ∃ rep : (↥(edges \ D)) → V, Injective rep ∧
      ∀ e, rep e ∈ e.val ∧ rep e ∉ support D := by
  classical
  suffices h : ∀ E : Finset (↥(edges \ D)), E.card ≤
      (E.biUnion fun e => e.val \ support D).card by
    obtain ⟨rep, hr, hm⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective'
        (fun e : ↥(edges \ D) => e.val \ support D)).mp h
    exact ⟨rep, hr, fun e => mem_sdiff.mp (hm e)⟩
  intro E
  let underlying := E.map (Function.Embedding.subtype fun x => x ∈ edges \ D)
  have hmap : ∀ e, e ∈ underlying ↔ ∃ h : e ∈ edges \ D, (⟨e, h⟩ : ↥(edges \ D)) ∈ E := by
    intro e
    simp [underlying, Finset.mem_map]
  have hcompl : underlying ⊆ edges \ D := fun e he => ((hmap e).mp he).choose
  have hu : D ∪ underlying ⊆ edges :=
    union_subset hD (hcompl.trans sdiff_subset)
  have hd : Disjoint D underlying := by
    refine disjoint_left.mpr fun e he hm => ?_
    exact ((mem_sdiff.mp (hcompl hm)).2 he)
  have hcard : (D ∪ underlying).card = D.card + E.card := by
    rw [card_union_of_disjoint hd]
    simp [underlying]
  have hsupport : support (D ∪ underlying) = support D ∪ support underlying :=
    union_biUnion
  have hdiff : support (D ∪ underlying) \ support D =
      E.biUnion fun e => e.val \ support D := by
    rw [hsupport]
    ext v
    simp only [support, mem_sdiff, mem_union, mem_biUnion, id_eq]
    constructor
    · rintro ⟨hv | ⟨e, he, hv⟩, hn⟩
      · exact (hn hv).elim
      · obtain ⟨h, hE⟩ := (hmap e).mp he
        exact ⟨⟨e, h⟩, hE, hv, hn⟩
    · rintro ⟨e, he, hv, hn⟩
      exact ⟨Or.inr ⟨e.val, (hmap _).mpr ⟨e.property, he⟩, hv⟩, hn⟩
  have hsum := card_sdiff_add_card_eq_card (support_mono (subset_union_left (s₁ := D) (s₂ := underlying)))
  rw [hdiff] at hsum
  have hdefect := hmax (D ∪ underlying) hu
  rw [hcard] at hdefect
  omega

private theorem listColorable_of_no_surplus_obstruction [DecidableEq V]
    (edges : Finset (Finset V)) (lists : V → Finset C) (hlists : ∀ v, (lists v).card = 2)
    (hlayers : ∀ P, ∃ b : V → Bool, Nonmonochromatic (listLayer edges lists P) b)
    (hsurplus : ∀ F ⊆ edges, StrictSurplus F → ListColorable F lists) :
    ListColorable edges lists := by
  classical
  by_contra hbad
  let bad := edges.powerset.filter fun F => ¬ ListColorable F lists
  obtain ⟨F, hF, hmin⟩ := bad.exists_min_image card ⟨edges, by simp [bad, hbad]⟩
  have ⟨hFsub, hFbad⟩ : F ⊆ edges ∧ ¬ ListColorable F lists := by simpa [bad] using hF
  have hproper (D : Finset (Finset V)) (hD : D ⊂ F) : ListColorable D lists := by
    by_contra hDnot
    have hDmem : D ∈ bad := by simp [bad, hD.1.trans hFsub, hDnot]
    exact (not_le_of_gt (card_lt_card hD)) (hmin D hDmem)
  have restrictLayers (E : Finset (Finset V)) (hE : E ⊆ edges) :
      ∀ P, ∃ b : V → Bool, Nonmonochromatic (listLayer E lists P) b := by
    intro P
    obtain ⟨b, hb⟩ := hlayers P
    exact ⟨b, fun e he =>
      let ⟨heE, hP⟩ := mem_filter.mp he
      hb e (mem_filter.mpr ⟨hE heE, hP⟩)⟩
  let deficiency (E : Finset (Finset V)) : ℤ := (E.card : ℤ) - (support E).card
  have hmax_full (D : Finset (Finset V)) (hD : D ⊆ F)
      (hmax : ∀ E ⊆ F, deficiency E ≤ deficiency D) : D = F := by
    by_contra hne
    have hDproper : D ⊂ F := ssubset_of_subset_of_ne hD hne
    obtain ⟨rep, hr, hm⟩ := representatives_outside F D hD hmax
    have hFdiff : F \ D ⊆ edges := sdiff_subset.trans hFsub
    by_cases hEmpty : D = ∅
    · subst D
      have hE : F \ (∅ : Finset (Finset V)) = F := sdiff_empty
      have hc := (listColorable_iff_layers (F \ ∅) lists hlists rep hr
        (fun e => (hm e).1)).mpr (restrictLayers _ hFdiff)
      exact hFbad (hE ▸ hc)
    · obtain ⟨seed, hs, hc⟩ := hproper D hDproper
      obtain ⟨color, hm, hS, hC⟩ :=
        extend_of_representatives (F \ D) lists hlists (support D) seed hs rep hr hm
          (restrictLayers _ hFdiff)
      apply hFbad
      refine ⟨color, hm, fun e he => ?_⟩
      by_cases hde : e ∈ D
      · obtain ⟨u, hu, v, hv, huv⟩ := hc e hde
        refine ⟨u, hu, v, hv, ?_⟩
        rw [hS u (mem_biUnion.mpr ⟨e, hde, hu⟩), hS v (mem_biUnion.mpr ⟨e, hde, hv⟩)]
        exact huv
      · exact hC e (mem_sdiff.mpr ⟨he, hde⟩)
  obtain ⟨D, hD, hmax⟩ := F.powerset.exists_max_image deficiency ⟨∅, by simp⟩
  have hD_eq := hmax_full D (mem_powerset.mp hD) (fun E hE => hmax E (mem_powerset.mpr hE))
  subst D
  apply hFbad (hsurplus F hFsub ?_)
  intro E hE
  have hstrict : deficiency E < deficiency F := by
    apply lt_of_not_ge
    intro hge
    apply hE.ne
    exact hmax_full E hE.1 (fun D hD => (hmax D (mem_powerset.mpr hD)).trans hge)
  have hvertices := card_sdiff_add_card_eq_card (support_mono hE.1)
  have hedges := card_sdiff_add_card_eq_card hE.1
  dsimp only [deficiency] at hstrict
  omega

/-- Five triangles on consecutive triples, with one shared endpoint per neighboring pair. -/
def fiveTriangleChain : SimpleGraph (Fin 11) where
  Adj u v := u ≠ v ∧ ∃ i : Fin 5,
    2 * i.val ≤ u.val ∧ u.val ≤ 2 * i.val + 2 ∧
    2 * i.val ≤ v.val ∧ v.val ≤ 2 * i.val + 2
  symm := ⟨by
    intro u v h
    rcases h with ⟨hne, i, hu, hu', hv, hv'⟩
    exact ⟨hne.symm, i, hv, hv', hu, hu'⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The ambient graphs in the clique-number-three case of Santra's question. -/
def SantraTriangleClass (G : SimpleGraph V) : Prop :=
  G.cliqueNum = 3 ∧
    ¬ (SimpleGraph.cycleGraph 4).IsIndContained G ∧
    ¬ ((⊤ : SimpleGraph (Fin 4)) \ SimpleGraph.edge 0 1).IsIndContained G ∧
    ¬ fiveTriangleChain.IsIndContained G

open Classical in
/-- Santra's two-list triangle question reduces to ordinary two-colorings of the equal-list
layers and list-colorability of the selected triangle families with strict surplus. -/
theorem santra_triangle_question_iff [Fintype V] :
    (∀ (G : SimpleGraph V) (lists : V → Finset C), SantraTriangleClass G →
      (∀ v, (lists v).card = 2) → ListColorable (G.cliqueFinset 3) lists) ↔
    (∀ (G : SimpleGraph V) (lists : V → Finset C), SantraTriangleClass G →
      (∀ v, (lists v).card = 2) →
      (∀ P, ∃ b : V → Bool, Nonmonochromatic (listLayer (G.cliqueFinset 3) lists P) b) ∧
        ∀ F ⊆ G.cliqueFinset 3, StrictSurplus F → ListColorable F lists) := by
  classical
  constructor
  · intro h G lists hG hL
    have hc := h G lists hG hL
    refine ⟨?_, ?_⟩
    · exact layers_of_listColorable _ lists hL hc
    · intro F hF _
      obtain ⟨color, hmem, hgood⟩ := hc
      exact ⟨color, hmem, fun e he => hgood e (hF he)⟩
  · intro h G lists hG hL
    obtain ⟨hlayers, hsurplus⟩ := h G lists hG hL
    exact listColorable_of_no_surplus_obstruction (G.cliqueFinset 3) lists hL hlayers hsurplus

end D5.S3.Combinatorics.Graph.Coloring.TwoListColoring
