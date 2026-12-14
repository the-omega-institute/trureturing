/- GID: D5/S3/Combinatorics/Graph/Coloring/TwoListColoring
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/TwoListColoring
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.Hall.Finite, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Clique]
   utility: none
   digest: Equal-list layers and Hall deficiency reduce fixed two-list coloring. -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith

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

private theorem unique_middle [Finite V] {G : SimpleGraph V} (hG : SantraTriangleClass G)
    {a b x y : V} (hab : a ≠ b) (hax : G.Adj a x) (hbx : G.Adj b x)
    (hay : G.Adj a y) (hby : G.Adj b y) : x = y := by
  classical
  by_contra hxy
  have injective_four {p q r s : V} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
      (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
      Function.Injective (![p, q, r, s] : Fin 4 → V) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have diamond {p q r s : V} (hpq : ¬ G.Adj p q) (hrs : G.Adj r s)
      (hpr : G.Adj p r) (hps : G.Adj p s) (hqr : G.Adj q r) (hqs : G.Adj q s)
      (hne : p ≠ q) : False := by
    let f : Fin 4 → V := ![p, q, r, s]
    apply hG.2.2.1
    refine ⟨{ toFun := f
              inj' := injective_four hne hpr.ne hps.ne hqr.ne hqs.ne hrs.ne
              map_rel_iff' := ?_ }⟩
    have hd : ∀ i j : Fin 4,
        ((⊤ : SimpleGraph (Fin 4)) \ SimpleGraph.edge 0 1).Adj i j ↔
        i ≠ j ∧ ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) := by
      simp only [SimpleGraph.sdiff_adj, SimpleGraph.top_adj, SimpleGraph.edge_adj]
      decide
    intro i j
    rw [hd]
    fin_cases i <;> fin_cases j <;>
      simp [f, hpq, show ¬ G.Adj q p from fun h => hpq h.symm, hpr, hpr.symm, hps, hps.symm, hqr, hqr.symm,
        hqs, hqs.symm, hrs, hrs.symm]
  by_cases hdiag : G.Adj a b
  · by_cases hother : G.Adj x y
    · have hc : G.IsClique (↑({a, b, x, y} : Finset V) : Set V) := by
        intro u hu v hv huv
        simp only [mem_coe, mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
          first | assumption | exact (G.adj_symm (by assumption)) | exact (huv rfl).elim
      have h := hc.card_le_cliqueNum
      rw [hG.1] at h
      simp [hab, hax.ne, hay.ne, hbx.ne, hby.ne, hxy] at h
    · exact diamond hother hdiag hax.symm hbx.symm hay.symm hby.symm hxy
  · by_cases hother : G.Adj x y
    · exact diamond hdiag hother hax hay hbx hby hab
    · let f : Fin 4 → V := ![a, x, b, y]
      apply hG.2.1
      refine ⟨{ toFun := f
                inj' := injective_four hax.ne hab hay.ne hbx.ne.symm hxy hby.ne
                map_rel_iff' := ?_ }⟩
      have hs : ∀ i j : Fin 4, (SimpleGraph.cycleGraph 4).Adj i j ↔
          i.val % 2 ≠ j.val % 2 := by decide
      intro i j
      rw [hs]
      fin_cases i <;> fin_cases j <;>
        simp [f, hax, hax.symm, hbx, hbx.symm, hay, hay.symm, hby, hby.symm,
          hdiag, hother, show ¬ G.Adj b a from fun h => hdiag h.symm,
          show ¬ G.Adj y x from fun h => hother h.symm]

private theorem triangle_erase_disjoint [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (hG : SantraTriangleClass G) {F : Finset (Finset V)}
    (adj_of_mem : ∀ {e}, e ∈ F → ∀ {v w}, v ∈ e → w ∈ e → v ≠ w → G.Adj v w)
    (card_three : ∀ {e}, e ∈ F → e.card = 3)
    {v : V} {e f : Finset V} (he : e ∈ F) (hf : f ∈ F)
    (hve : v ∈ e) (hvf : v ∈ f) (hfe : f ≠ e) :
    Disjoint (e.erase v) (f.erase v) := by
  apply disjoint_left.mpr
  intro w hwe hwf
  obtain ⟨hwv, hwe⟩ := mem_erase.mp hwe
  have hwf := (mem_erase.mp hwf).2
  have extend (t : Finset V) (ht : t ∈ F) (hvt : v ∈ t) (hwt : w ∈ t) :
      ∃ z ∈ t, z ≠ v ∧ z ≠ w ∧ t = {v, w, z} := by
    have htwo : ({v, w} : Finset V) ⊆ t := insert_subset hvt (singleton_subset_iff.mpr hwt)
    have hproper : ({v, w} : Finset V) ⊂ t := by
      apply ssubset_of_subset_of_ne htwo
      intro heq
      have := card_three ht
      rw [← heq] at this
      simp [hwv.symm] at this
    obtain ⟨z, hzt, hz⟩ := exists_of_ssubset hproper
    have hz' : z ≠ v ∧ z ≠ w := by simpa using hz
    refine ⟨z, hzt, hz'.1, hz'.2, (eq_of_subset_of_card_le ?_ ?_).symm⟩
    · exact insert_subset hvt (insert_subset hwt (singleton_subset_iff.mpr hzt))
    · simp [card_three ht, hwv.symm, hz'.1.symm, hz'.2.symm]
  obtain ⟨x, hxe, hxv, hxw, heq⟩ := extend e he hve hwe
  obtain ⟨y, hyf, hyv, hyw, hfeq⟩ := extend f hf hvf hwf
  have hxy := unique_middle hG hwv.symm (adj_of_mem he hve hxe hxv.symm)
    (adj_of_mem he hwe hxe hxw.symm) (adj_of_mem hf hvf hyf hyv.symm)
    (adj_of_mem hf hwf hyf hyw.symm)
  exact hfe (by rw [heq, hfeq, hxy])

open Classical in
/-- A nonempty strict-surplus family in the Santra triangle class uses at least 13 vertices. -/
theorem strictSurplus_support_card_ge_thirteen [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : SantraTriangleClass G)
    {F : Finset (Finset V)} (hF : F ⊆ G.cliqueFinset 3) (hne : F.Nonempty)
    (hstrict : StrictSurplus F) : 13 ≤ (support F).card := by
  classical
  let S := support F
  have adj_of_mem {e : Finset V} (he : e ∈ F) {v w : V} (hv : v ∈ e) (hw : w ∈ e)
      (hd : v ≠ w) : G.Adj v w :=
    (SimpleGraph.mem_cliqueFinset_iff.mp (hF he)).1 hv hw hd
  have card_three {e : Finset V} (he : e ∈ F) : e.card = 3 :=
    (SimpleGraph.mem_cliqueFinset_iff.mp (hF he)).2
  let N (v : V) := S.filter (G.Adj v)
  have N_spec {v w : V} : w ∈ N v ↔ w ∈ S ∧ G.Adj v w := mem_filter
  have degree {v : V} (hv : v ∈ S) : 4 ≤ (N v).card := by
    obtain ⟨e, he, hve⟩ := mem_biUnion.mp hv
    change v ∈ e at hve
    have other : ∃ f ∈ F, v ∈ f ∧ f ≠ e := by
      by_contra! hn
      have hsub : F.erase e ⊂ F := erase_ssubset he
      have hout : v ∈ support F \ support (F.erase e) := by
        refine mem_sdiff.mpr ⟨hv, ?_⟩
        intro hm
        obtain ⟨f, hf, hvf⟩ := mem_biUnion.mp hm
        exact (mem_erase.mp hf).1 (hn f (mem_erase.mp hf).2 hvf)
      have hc := hstrict _ hsub
      have hcard : (F \ F.erase e).card = 1 := by
        rw [card_sdiff_of_subset (erase_subset _ _), card_erase_of_mem he]
        have := card_pos.mpr hne
        omega
      rw [hcard] at hc
      have := card_pos.mpr ⟨v, hout⟩
      omega
    obtain ⟨f, hf, hvf, hfe⟩ := other
    have hd := triangle_erase_disjoint hG adj_of_mem card_three he hf hve hvf hfe
    have hsub : e.erase v ∪ f.erase v ⊆ N v := by
      have aux {t : Finset V} (ht : t ∈ F) (hvt : v ∈ t) : t.erase v ⊆ N v := by
        intro w hw
        obtain ⟨hwv, hwt⟩ := mem_erase.mp hw
        exact N_spec.mpr ⟨mem_biUnion.mpr ⟨t, ht, hwt⟩, adj_of_mem ht hvt hwt hwv.symm⟩
      exact union_subset (aux he hve) (aux hf hvf)
    have hbound := card_le_card hsub
    rwa [card_union_of_disjoint hd, card_erase_of_mem hve, card_erase_of_mem hvf,
      card_three he, card_three hf] at hbound
  obtain ⟨e, he⟩ := hne
  have hepos : 0 < e.card := by simp [card_three he]
  obtain ⟨v, hv⟩ := card_pos.mp hepos
  have hvS : v ∈ S := mem_biUnion.mpr ⟨e, he, hv⟩
  let outside := S \ insert v (N v)
  let B (w : V) := N w ∩ outside
  have branch {w : V} (hw : w ∈ N v) : 2 ≤ (B w).card := by
    obtain ⟨hwS, hvw⟩ := N_spec.mp hw
    let M := N w ∩ N v
    have hM : M.card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨hxw, hxv⟩ := mem_inter.mp hx
      obtain ⟨hyw, hyv⟩ := mem_inter.mp hy
      exact unique_middle hG hvw.ne (N_spec.mp hxv).2 (N_spec.mp hxw).2
        (N_spec.mp hyv).2 (N_spec.mp hyw).2
    have hcover : N w ⊆ insert v M ∪ B w := by
      intro x hx
      by_cases hxv : x = v ∨ x ∈ N v
      · exact mem_union_left _ (hxv.elim
          (fun h => h ▸ mem_insert_self _ _) (fun h => mem_insert_of_mem (mem_inter.mpr ⟨hx,h⟩)))
      · exact mem_union_right _ (mem_inter.mpr ⟨hx, mem_sdiff.mpr ⟨(N_spec.mp hx).1,
          fun h => hxv (mem_insert.mp h)⟩⟩)
    have hbound := (card_le_card hcover).trans (card_union_le _ _)
    have hins := card_insert_le v M
    have hdeg := degree hwS
    omega
  have disj : ((N v : Finset V) : Set V).PairwiseDisjoint B := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro x hx hx'
    have hvx : v ≠ x := by
      intro h
      exact (mem_sdiff.mp (mem_inter.mp hx).2).2 (h ▸ mem_insert_self _ _)
    exact hab (unique_middle hG hvx (N_spec.mp ha).2 ((N_spec.mp (mem_inter.mp hx).1).2).symm
      (N_spec.mp hb).2 ((N_spec.mp (mem_inter.mp hx').1).2).symm)
  have hcount : (N v).card * 2 ≤ outside.card := by
    have hsub : (N v).biUnion B ⊆ outside := fun _ hx =>
      (mem_inter.mp ((mem_biUnion.mp hx).choose_spec.2)).2
    have hbound := card_le_card hsub
    rw [card_biUnion disj] at hbound
    calc
      (N v).card * 2 = ∑ _w ∈ N v, 2 := by simp
      _ ≤ ∑ w ∈ N v, (B w).card := Finset.sum_le_sum (fun _ hw => branch hw)
      _ ≤ outside.card := hbound
  have hS : insert v (N v) ⊆ S :=
    insert_subset hvS fun _ hw => (N_spec.mp hw).1
  have htot := card_sdiff_add_card_eq_card hS
  change outside.card + (insert v (N v)).card = S.card at htot
  rw [card_insert_of_notMem (fun h => (N_spec.mp h).2.ne rfl)] at htot
  have hdeg := degree hvS
  change 13 ≤ S.card
  omega

open Classical in
/-- Ordered two-step paths force a nonempty strict-surplus triangle family in the
Santra triangle class to use at least 34 vertices. -/
theorem strictSurplus_support_card_ge_thirtyFour [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : SantraTriangleClass G)
    {F : Finset (Finset V)} (hF : F ⊆ G.cliqueFinset 3) (hne : F.Nonempty)
    (hstrict : StrictSurplus F) : 34 ≤ (support F).card := by
  classical
  let S := support F
  let through (v : V) := F.filter (fun e => v ∈ e)
  let δ (v : V) := (through v).card
  let neighbors (v : V) := (through v).biUnion (fun e => e.erase v)
  have adj_of_mem {e : Finset V} (he : e ∈ F) {v w : V} (hv : v ∈ e) (hw : w ∈ e)
      (hd : v ≠ w) : G.Adj v w :=
    (SimpleGraph.mem_cliqueFinset_iff.mp (hF he)).1 hv hw hd
  have card_three {e : Finset V} (he : e ∈ F) : e.card = 3 :=
    (SimpleGraph.mem_cliqueFinset_iff.mp (hF he)).2
  have neighbor_spec {v w : V} (hw : w ∈ neighbors v) : w ∈ S ∧ G.Adj w v := by
    obtain ⟨e, he, hw⟩ := mem_biUnion.mp hw
    obtain ⟨he, hv⟩ := mem_filter.mp he
    obtain ⟨hne, hw⟩ := mem_erase.mp hw
    exact ⟨mem_biUnion.mpr ⟨e, he, hw⟩, adj_of_mem he hw hv hne⟩
  have neighbor_card (v : V) : (neighbors v).card = 2 * δ v := by
    have hd : ((through v : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint
        (fun e => e.erase v) := by
      intro e he f hf hef
      obtain ⟨he, hve⟩ := mem_filter.mp he
      obtain ⟨hf, hvf⟩ := mem_filter.mp hf
      exact triangle_erase_disjoint hG adj_of_mem card_three he hf hve hvf hef.symm
    change ((through v).biUnion _).card = 2 * (through v).card
    rw [card_biUnion hd, mul_comm]
    apply sum_const_nat
    intro e he
    obtain ⟨he, hv⟩ := mem_filter.mp he
    rw [card_erase_of_mem hv, card_three he]
  have path_bound : (∑ v ∈ S, (neighbors v).offDiag.card) ≤ S.offDiag.card := by
    have hd : (S : Set V).PairwiseDisjoint (fun v => (neighbors v).offDiag) := by
      intro v _ w _ hvw
      apply disjoint_left.mpr
      intro p hv hw
      obtain ⟨ha, hb, hab⟩ := mem_offDiag.mp hv
      obtain ⟨ha', hb', _⟩ := mem_offDiag.mp hw
      exact hvw (unique_middle hG hab (neighbor_spec ha).2 (neighbor_spec hb).2
        (neighbor_spec ha').2 (neighbor_spec hb').2)
    rw [← card_biUnion hd]
    apply card_le_card
    intro p hp
    obtain ⟨v, _, hv⟩ := mem_biUnion.mp hp
    obtain ⟨ha, hb, hab⟩ := mem_offDiag.mp hv
    exact mem_offDiag.mpr ⟨(neighbor_spec ha).1, (neighbor_spec hb).1, hab⟩
  have incidence_count : (∑ v ∈ S, δ v) = F.card * 3 := by
    calc
      (∑ v ∈ S, δ v) = ∑ e ∈ F, (S.filter fun v => v ∈ e).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun v e => v ∈ e)
      _ = F.card * 3 := by
        apply sum_const_nat
        intro e he
        rw [show S.filter (fun v => v ∈ e) = e by
          ext v
          exact mem_filter.trans ⟨And.right, fun hv => ⟨mem_biUnion.mpr ⟨e, he, hv⟩, hv⟩⟩,
          card_three he]
  have surplus : S.card < F.card := by
    have h := hstrict ∅ (empty_ssubset.mpr hne)
    simpa [S, show support (∅ : Finset (Finset V)) = ∅ by simp [support]] using h
  have pointwise (v : V) (hv : v ∈ S) :
      (26 : ℤ) * δ v ≤ (neighbors v).offDiag.card + 48 := by
    obtain ⟨e, he, hve⟩ := mem_biUnion.mp hv
    have hpos : 0 < δ v := card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hve⟩⟩
    rw [offDiag_card, ← Nat.mul_sub_one, neighbor_card, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ 2 * δ v)]
    push_cast
    have hprod : 0 ≤ ((δ v : ℤ) - 3) * ((δ v : ℤ) - 4) := by
      by_cases h : (δ v : ℤ) ≤ 3
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    nlinarith only [hprod]
  have lower := sum_le_sum pointwise
  rw [← mul_sum, sum_add_distrib] at lower
  simp only [← Nat.cast_sum, sum_const, nsmul_eq_mul, incidence_count] at lower
  have hpath : (∑ v ∈ S, (neighbors v).offDiag.card) ≤ S.card * (S.card - 1) := by
    simpa only [offDiag_card, Nat.mul_sub_one] using path_bound
  change 34 ≤ S.card
  by_contra! hsmall
  have hupper := hpath.trans (Nat.mul_le_mul_left S.card (show S.card - 1 ≤ 32 by omega))
  omega

end D5.S3.Combinatorics.Graph.Coloring.TwoListColoring
