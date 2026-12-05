/- GID: D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A rank-compressed interval DAG computes the externally supported independence number. -/

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic
import Mathlib.Data.Finset.Lattice.Fold


namespace IntervalESI

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The paper's externally supported independent sets. -/
def IsESI (G : SimpleGraph V) (B : Finset V) : Prop :=
  G.IsIndepSet (B : Set V) ∧
    ∀ v, (∃ b ∈ B, G.Adj b v) →
      ∃ d, G.Adj v d ∧ d ∉ B ∧ ∀ b ∈ B, ¬ G.Adj b d

/-- Deleting the closed neighborhood of the support set. -/
def residual (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : Finset V :=
  univ.filter fun v => v ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d v

/-- The isolated vertices of the induced graph on the residual set. -/
def isolated (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) : Finset V :=
  J.filter fun v => ∀ w ∈ J, ¬ G.Adj v w

private theorem mem_residual (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) (v : V) :
    v ∈ residual G D ↔ v ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d v := by
  simp [residual]

private theorem mem_isolated (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (v : V) :
    v ∈ isolated G J ↔ v ∈ J ∧ ∀ w ∈ J, ¬ G.Adj v w := by
  simp [isolated]

/-- Every support set provides an ESI set consisting of all residual isolates. -/
theorem isolated_residual_isESI (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) : IsESI G (isolated G (residual G D)) := by
  constructor
  · rw [SimpleGraph.isIndepSet_iff]
    intro v hv w hw _
    exact ((mem_isolated G _ v).mp hv).2 w ((mem_isolated G _ w).mp hw).1
  · intro v hv
    obtain ⟨b, hb, hbv⟩ := hv
    have hvJ : v ∉ residual G D := fun h =>
      ((mem_isolated G _ b).mp hb).2 v h hbv
    by_cases hvD : v ∈ D
    · exact False.elim (((mem_residual G _ b).mp ((mem_isolated G _ b).mp hb).1).2 v hvD hbv.symm)
    · have hd : ∃ d ∈ D, G.Adj d v := by
        by_contra hn
        push Not at hn
        exact hvJ ((mem_residual G _ v).mpr ⟨hvD, hn⟩)
      obtain ⟨d, hdD, hdv⟩ := hd
      refine ⟨d, hdv.symm, ?_, ?_⟩
      · intro h
        exact ((mem_residual G _ d).mp ((mem_isolated G _ d).mp h).1).1 hdD
      · intro b hb h
        exact ((mem_residual G _ b).mp ((mem_isolated G _ b).mp hb).1).2 d hdD h.symm

/-- Taking the complement of the closed neighborhood of an ESI set leaves
every member of the ESI set isolated after deleting the support neighborhood. -/
theorem esi_subset_residual_isolates (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (hB : IsESI G B) :
    B ⊆ isolated G (residual G (residual G B)) := by
  intro b hb
  have hbJ : b ∈ residual G (residual G B) := by
    apply (mem_residual G _ b).mpr
    refine ⟨fun h => ((mem_residual G _ b).mp h).1 hb, ?_⟩
    intro d hd h
    exact ((mem_residual G _ d).mp hd).2 b hb h.symm
  apply (mem_isolated G _ b).mpr
  refine ⟨hbJ, ?_⟩
  intro v hv hbv
  obtain ⟨d, hvd, hdB, hd⟩ := hB.2 v ⟨b, hb, hbv⟩
  have hdD : d ∈ residual G B := (mem_residual G _ d).mpr ⟨hdB, hd⟩
  exact ((mem_residual G _ v).mp hv).2 d hdD hvd.symm

/-- Exact threshold equivalence for every finite simple graph. -/
theorem esi_threshold_iff (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (∃ B : Finset V, IsESI G B ∧ k ≤ B.card) ↔
      ∃ D : Finset V, k ≤ (isolated G (residual G D)).card := by
  constructor
  · rintro ⟨B, hB, hk⟩
    exact ⟨residual G B, hk.trans (card_le_card (esi_subset_residual_isolates G B hB))⟩
  · rintro ⟨D, hk⟩
    exact ⟨_, isolated_residual_isESI G D, hk⟩

#print axioms esi_threshold_iff

end IntervalESI


namespace IntervalESI

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertices retain their labels even when their endpoints coincide. -/
structure Representation (V : Type*) where
  left : V → ℕ
  right : V → ℕ
  ordered : ∀ v, left v ≤ right v

namespace Representation

variable (I : Representation V)

def meets (u v : V) : Prop :=
  I.left u ≤ I.right v ∧ I.left v ≤ I.right u

instance : DecidableRel I.meets := fun u v => inferInstanceAs
  (Decidable (I.left u ≤ I.right v ∧ I.left v ≤ I.right u))

def graph : SimpleGraph V where
  Adj u v := u ≠ v ∧ I.meets u v
  symm := ⟨by
    intro u v h
    exact ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨by intro u h; exact h.1 rfl⟩

instance : DecidableRel I.graph.Adj := fun u v => inferInstanceAs
  (Decidable (u ≠ v ∧ I.meets u v))

/-- The support intervals contained in the proposed component. -/
def contained (a b : ℕ) : Finset V :=
  univ.filter fun v => a ≤ I.left v ∧ I.right v ≤ b

def covers (D : Finset V) (a b : ℕ) : Prop :=
  ∀ x ∈ range (b+1), a ≤ x → ∃ d ∈ D, I.left d ≤ x ∧ x ≤ I.right d

instance (D : Finset V) (a b : ℕ) : Decidable (I.covers D a b) :=
  inferInstanceAs (Decidable (∀ x ∈ range (b+1), a ≤ x →
    ∃ d ∈ D, I.left d ≤ x ∧ x ≤ I.right d))

/-- A feasible component, with a finite point-cover test. The rank embedding
uses even coordinates so that a strict gap between input endpoints contains
an integer witness. -/
def feasible (a b : ℕ) : Prop :=
  a ≤ b ∧ I.covers (I.contained a b) a b

instance (a b : ℕ) : Decidable (I.feasible a b) :=
  inferInstanceAs (Decidable (a ≤ b ∧ I.covers (I.contained a b) a b))

/-- The vertices lying strictly inside the open gap. -/
def gap (p a : ℕ) : Finset V :=
  univ.filter fun v => p < I.left v ∧ I.right v < a

/-- Residual vertices to the right of a preceding component. -/
def after (p : ℕ) (D : Finset V) : Finset V :=
  (residual I.graph D).filter fun v => p < I.left v

def reward (p a : ℕ) : ℕ := (isolated I.graph (I.gap p a)).card

def score (p : ℕ) (D : Finset V) : ℕ := (isolated I.graph (I.after p D)).card

private theorem mem_residual_iff (D : Finset V) (v : V) :
    v ∈ residual I.graph D ↔ ∀ d ∈ D, ¬ I.meets d v := by
  simp only [residual, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hn, h⟩ d hd hm
    exact h d hd ⟨fun e => hn (e ▸ hd), hm⟩
  · intro h
    exact ⟨fun hv => h v hv ⟨I.ordered v, I.ordered v⟩,
      fun d hd ha => h d hd ha.2⟩

private theorem mem_after_iff (p : ℕ) (D : Finset V) (v : V) :
    v ∈ I.after p D ↔ (∀ d ∈ D, ¬ I.meets d v) ∧ p < I.left v := by
  simp [after, mem_residual_iff]

omit [DecidableEq V] in
private theorem mem_gap_iff (p a : ℕ) (v : V) :
    v ∈ I.gap p a ↔ p < I.left v ∧ I.right v < a := by
  simp [gap]

omit [DecidableEq V] in
private theorem mem_contained_iff (a b : ℕ) (v : V) :
    v ∈ I.contained a b ↔ a ≤ I.left v ∧ I.right v ≤ b := by
  simp [contained]

omit [DecidableEq V] in
/-- If the component is covered, every interval avoiding its supporting
vertices is strictly on one side. This also handles point intervals. -/
theorem avoids_cover_iff (D : Finset V) (a b : ℕ)
    (hab : a ≤ b) (hD : D ⊆ I.contained a b) (hc : I.covers D a b) (v : V) :
    (∀ d ∈ D, ¬ I.meets d v) ↔ I.right v < a ∨ b < I.left v := by
  constructor
  · intro hv
    by_contra h
    push Not at h
    let x := max a (I.left v)
    have hx1 : x ≤ b := max_le hab h.2
    have hx2 : x ≤ I.right v := max_le h.1 (I.ordered v)
    obtain ⟨d, hd, hd1, hd2⟩ := hc x (mem_range.mpr (by omega)) (le_max_left _ _)
    exact hv d hd ⟨hd1.trans hx2, (le_max_right _ _).trans hd2⟩
  · intro h d hd hm
    obtain ⟨hl, hr⟩ := (I.mem_contained_iff a b d).mp (hD hd)
    rcases h with h | h
    · exact (not_lt_of_ge (hl.trans hm.1)) h
    · exact (not_lt_of_ge (hm.2.trans hr)) h

omit [DecidableEq V] in
/-- Every feasible grid component has actual input endpoints. -/
theorem feasible_endpoints (a b : ℕ) (h : I.feasible a b) :
    (∃ u, I.left u = a) ∧ (∃ v, I.right v = b) := by
  obtain ⟨ha,hc⟩ := h
  obtain ⟨u,hu,hl,hr⟩ := hc a (mem_range.mpr (by omega)) (le_refl _)
  obtain ⟨v,hv,hl',hr'⟩ := hc b (mem_range.mpr (by omega)) ha
  exact ⟨⟨u, le_antisymm hl ((I.mem_contained_iff a b u).mp hu).1⟩,
    ⟨v,le_antisymm ((I.mem_contained_iff a b v).mp hv).2 hr'⟩⟩

/-- Any nonempty support family has a leftmost feasible component, and all
remaining support intervals start strictly to its right. -/
theorem first_component (D : Finset V) (hne : D.Nonempty) :
    ∃ a b, a ≤ b ∧ I.feasible a b ∧
      (∃ d ∈ D, I.left d = a) ∧ (∃ d ∈ D, I.right d = b) ∧
      I.covers (D ∩ I.contained a b) a b ∧
      (∀ d ∈ D, d ∈ I.contained a b ∨ b < I.left d) := by
  obtain ⟨u, hu, hmin⟩ := exists_min_image D I.left hne
  let a := I.left u
  let C := D.filter fun v => I.covers D a (I.right v)
  have huC : u ∈ C := by
    refine mem_filter.mpr ⟨hu, ?_⟩
    intro x hx ha
    exact ⟨u, hu, ha, by have := mem_range.mp hx; omega⟩
  obtain ⟨w, hw, hmax⟩ := exists_max_image C I.right ⟨u, huC⟩
  let b := I.right w
  have hab : a ≤ b := (I.ordered u).trans (hmax u huC)
  have hwD := (mem_filter.mp hw).1
  have hc : I.covers D a b := (mem_filter.mp hw).2
  have hs : ∀ d ∈ D, d ∈ I.contained a b ∨ b < I.left d := by
    intro d hd
    by_cases hh : b < I.left d
    · exact Or.inr hh
    · left
      apply (I.mem_contained_iff a b d).mpr
      refine ⟨hmin d hd, ?_⟩
      by_contra h
      have hdC : d ∈ C := by
        refine mem_filter.mpr ⟨hd, ?_⟩
        intro x hx hax
        have hx' := mem_range.mp hx
        by_cases hxb : x ≤ b
        · exact hc x (mem_range.mpr (by omega)) hax
        · exact ⟨d, hd, by omega, by omega⟩
      exact h (hmax d hdC)
  have hc' : I.covers (D ∩ I.contained a b) a b := by
    intro x hx hax
    obtain ⟨d, hd, hl, hr⟩ := hc x hx hax
    refine ⟨d, mem_inter.mpr ⟨hd, ?_⟩, hl, hr⟩
    rcases hs d hd with h | h
    · exact h
    · have := mem_range.mp hx
      omega
  refine ⟨a, b, hab, ⟨hab, ?_⟩, ⟨u, hu, rfl⟩, ⟨w, hwD, rfl⟩, hc', hs⟩
  intro x hx hax
  obtain ⟨d, hd, hl, hr⟩ := hc' x hx hax
  exact ⟨d, (mem_inter.mp hd).2, hl, hr⟩

private theorem isolated_union (A B : Finset V)
    (h : ∀ u ∈ A, ∀ v ∈ B, ¬ I.graph.Adj u v) :
    isolated I.graph (A ∪ B) = isolated I.graph A ∪ isolated I.graph B := by
  ext v
  simp only [isolated, mem_filter, mem_union]
  constructor
  · rintro ⟨hv | hv, hh⟩
    · exact Or.inl ⟨hv, fun w hw => hh w (Or.inl hw)⟩
    · exact Or.inr ⟨hv, fun w hw => hh w (Or.inr hw)⟩
  · rintro (⟨hv, hh⟩ | ⟨hv, hh⟩)
    · exact ⟨Or.inl hv, fun w hw => hw.elim (hh w) (h v hv w)⟩
    · exact ⟨Or.inr hv, fun w hw => hw.elim (fun hw ha => h w hw v hv ha.symm) (hh w)⟩

/-- For a support family consisting of one covered component and a tail,
the residual isolates split into the left gap and the tail residual. -/
theorem score_split (p a b : ℕ) (D T : Finset V)
    (hp : p < a) (hab : a ≤ b)
    (hD : D ⊆ I.contained a b) (hc : I.covers D a b)
    (hT : ∀ t ∈ T, b < I.left t) :
    I.score p (D ∪ T) = I.reward p a + I.score b T := by
  have he : I.after p (D ∪ T) = I.gap p a ∪ I.after b T := by
    ext v
    simp only [I.mem_after_iff, I.mem_gap_iff, mem_union]
    constructor
    · rintro ⟨hv, hpv⟩
      have hD' : ∀ d ∈ D, ¬ I.meets d v := fun d hd => hv d (Or.inl hd)
      rcases (I.avoids_cover_iff D a b hab hD hc v).mp hD' with h | h
      · exact Or.inl ⟨hpv, h⟩
      · exact Or.inr ⟨fun t ht => hv t (Or.inr ht), h⟩
    · rintro (⟨hpv, hv⟩ | ⟨htv, hv⟩)
      · refine ⟨?_, hpv⟩
        intro d hd
        rcases hd with hd | hd
        · exact (I.avoids_cover_iff D a b hab hD hc v).mpr (Or.inl hv) d hd
        · intro hm
          have := hT d hd
          exact (not_lt_of_ge hm.1) (by omega)
      · refine ⟨?_, by omega⟩
        intro d hd
        rcases hd with hd | hd
        · exact (I.avoids_cover_iff D a b hab hD hc v).mpr (Or.inr hv) d hd
        · exact htv d hd
  have hd : Disjoint (I.gap p a) (I.after b T) := by
    refine disjoint_left.mpr ?_
    intro v hv hw
    have h1 := ((I.mem_gap_iff p a v).mp hv).2
    have h2 := ((I.mem_after_iff b T v).mp hw).2
    have := I.ordered v
    omega
  have hi : ∀ u ∈ I.gap p a, ∀ v ∈ I.after b T, ¬ I.graph.Adj u v := by
    intro u hu v hv hadj
    have h1 := ((I.mem_gap_iff p a u).mp hu).2
    have h2 := ((I.mem_after_iff b T v).mp hv).2
    have h3 := hadj.2.2
    omega
  unfold score reward
  rw [he, I.isolated_union _ _ hi, card_union_of_disjoint]
  exact hd.mono (filter_subset _ _) (filter_subset _ _)

/-- With empty support only the last gap remains. -/
theorem score_empty (p M : ℕ) (hM : ∀ v, I.right v ≤ M) :
    I.score p ∅ = I.reward p (M+1) := by
  have h : I.after p ∅ = I.gap p (M+1) := by
    ext v
    simp [I.mem_after_iff, I.mem_gap_iff, show I.right v < M+1 from by have := hM v; omega]
  simp [score, reward, h]

end Representation
end IntervalESI


namespace IntervalESI.Representation

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (I : Representation V)

/-- The bounded endpoint-pair candidates. -/
def candidates (M : ℕ) : Finset (ℕ × ℕ) :=
  range (M+1) ×ˢ range (M+1)

/-- Eligible components are sorted by right endpoint in the suffix recurrence.
All later components have strictly larger right endpoints. -/
def transition (p : ℕ) (later : ℕ → ℕ) (c : ℕ × ℕ) : ℕ :=
  if p < c.1 ∧ I.feasible c.1 c.2 then I.reward p c.1 + later c.2 else 0

/-- One row of the DAG computation. -/
def row (M p : ℕ) (later : ℕ → ℕ) : ℕ :=
  max (I.reward p (M+1)) ((candidates M).sup (I.transition p later))

/-- Compute each suffix once, in decreasing order of the previous right
endpoint. The table is stored in increasing order of endpoint. -/
def table (M : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 =>
    let previous := table M k
    let p := M-k
    I.row M p (fun b => previous.getD (b-(p+1)) 0) :: previous

/-- The maximum score starting before the first possible endpoint. -/
def optimum (M : ℕ) : ℕ := (I.table M (M+1)).getD 0 0

private theorem candidate_mem (M a b : ℕ) (ha : a ≤ M) (hb : b ≤ M) :
    (a,b) ∈ candidates M := by
  simp [candidates, mem_range, ha, hb]

private theorem candidate_bounds (M : ℕ) (c : ℕ × ℕ) (h : c ∈ candidates M) :
    c.1 ≤ M ∧ c.2 ≤ M := by
  simpa [candidates, Nat.lt_succ_iff] using h

private theorem row_exact (M p : ℕ) (hM : ∀ v, I.right v ≤ M)
    (later : ℕ → ℕ)
    (hlater : ∀ b, p < b → b ≤ M →
      (∀ T : Finset V, (∀ t ∈ T, b < I.left t) → I.score b T ≤ later b) ∧
      (∃ T : Finset V, (∀ t ∈ T, b < I.left t) ∧ I.score b T = later b)) :
    (∀ D : Finset V, (∀ d ∈ D, p < I.left d) → I.score p D ≤ I.row M p later) ∧
      (∃ D : Finset V, (∀ d ∈ D, p < I.left d) ∧ I.score p D = I.row M p later) := by
  have upper : ∀ D : Finset V, (∀ d ∈ D, p < I.left d) →
      I.score p D ≤ I.row M p later := by
    intro D hD
    by_cases he : D.Nonempty
    · obtain ⟨a,b,hab,hf,⟨u,hu,ha⟩,⟨w,hw,hb⟩,hc,hs⟩ := I.first_component D he
      have hpa : p < a := ha ▸ hD u hu
      have hbM : b ≤ M := hb ▸ hM w
      let C := D ∩ I.contained a b
      let T := D.filter fun t => b < I.left t
      have hT : ∀ t ∈ T, b < I.left t := fun _ ht => (mem_filter.mp ht).2
      have hCD : C ⊆ I.contained a b := fun _ hc => (mem_inter.mp hc).2
      have hsplit : C ∪ T = D := by
        ext d
        simp only [C, T, mem_union, mem_inter, mem_filter]
        exact ⟨fun h => h.elim And.left And.left,
          fun h => (hs d h).elim (fun h' => Or.inl ⟨h,h'⟩) (fun h' => Or.inr ⟨h,h'⟩)⟩
      rw [← hsplit, I.score_split p a b C T hpa hab hCD hc hT]
      have htb := (hlater b (hpa.trans_le hab) hbM).1 T hT
      have hsupp : I.transition p later (a,b) ≤
          (candidates M).sup (I.transition p later) :=
        le_sup (f := I.transition p later) (candidate_mem M a b (hab.trans hbM) hbM)
      have hh : p < a ∧ I.feasible a b := ⟨hpa,hf⟩
      simp [transition, hh] at hsupp
      exact (Nat.add_le_add_left htb _).trans (hsupp.trans (le_max_right _ _))
    · have hd : D = ∅ := not_nonempty_iff_eq_empty.mp he
      rw [hd,I.score_empty p M hM]
      exact le_max_left _ _
  refine ⟨upper, ?_⟩
  have hn : (candidates M).Nonempty := ⟨(0,0), candidate_mem M 0 0 (Nat.zero_le _) (Nat.zero_le _)⟩
  obtain ⟨c,hc,hmax⟩ := exists_max_image (candidates M) (I.transition p later) hn
  have hsup : (candidates M).sup (I.transition p later) = I.transition p later c :=
    le_antisymm (Finset.sup_le fun d hd => hmax d hd) (le_sup hc)
  rw [row,hsup]
  by_cases he : I.transition p later c ≤ I.reward p (M+1)
  · rw [max_eq_left he]
    exact ⟨∅, by simp, I.score_empty p M hM⟩
  · have hok : p < c.1 ∧ I.feasible c.1 c.2 := by
      by_contra hnot
      simp [transition,hnot] at he
    obtain ⟨hp,hf⟩ := hok
    obtain ⟨hab,hcover⟩ := hf
    have hbM := (candidate_bounds M c hc).2
    obtain ⟨T,hT,hscore⟩ := (hlater c.2 (hp.trans_le hab) hbM).2
    let C := I.contained c.1 c.2
    refine ⟨C ∪ T, ?_, ?_⟩
    · intro d hd
      rcases mem_union.mp hd with hd | hd
      · exact hp.trans_le (mem_filter.mp hd).2.1
      · exact (hp.trans_le hab).trans (hT d hd)
    · rw [max_eq_right (le_of_not_ge he), I.score_split p c.1 c.2 C T hp hab (Subset.rfl) hcover hT,
        hscore]
      simp [transition, hp, feasible, hab, hcover]

/-- Every table entry is the exact attained maximum over support families
strictly to the right of its endpoint. -/
theorem table_exact (M : ℕ) (hM : ∀ v, I.right v ≤ M) (k : ℕ) (hk : k ≤ M+1)
    (p : ℕ) (hp : M+1-k ≤ p) (hpM : p ≤ M) :
    let value := (I.table M k).getD (p-(M+1-k)) 0
    (∀ D : Finset V, (∀ d ∈ D, p < I.left d) → I.score p D ≤ value) ∧
      (∃ D : Finset V, (∀ d ∈ D, p < I.left d) ∧ I.score p D = value) := by
  induction k generalizing p with
  | zero => omega
  | succ k ih =>
    have hkM : k ≤ M := by omega
    have hp0 : M-k ≤ p := by omega
    have he : M+1-(k+1) = M-k := by omega
    simp only [he, table]
    by_cases h : p = M-k
    · subst p
      simp only [Nat.sub_self, List.getD_cons_zero]
      apply I.row_exact M (M-k) hM
      intro b hb hbM
      have hbase : M+1-k = (M-k)+1 := by omega
      simpa only [hbase] using ih (by omega) b (by omega) hbM
    · have hi : p-(M-k) = (p-(M+1-k))+1 := by omega
      rw [hi]
      simp only [List.getD_cons_succ]
      exact ih (by omega) p (by omega) hpM

/-- The executable optimum equals the maximum ESI cardinality. -/
theorem optimum_exact (M : ℕ) (hM : ∀ v, I.right v ≤ M) (hpos : ∀ v, 0 < I.left v) :
    (∀ B : Finset V, IsESI I.graph B → B.card ≤ I.optimum M) ∧
    ∃ B : Finset V, IsESI I.graph B ∧ B.card = I.optimum M := by
  have hscore (D : Finset V) : I.score 0 D = (isolated I.graph (residual I.graph D)).card := by
    simp [score, after, hpos]
  have ht := I.table_exact M hM (M+1) (le_refl _) 0 (by omega) (Nat.zero_le _)
  simp only [Nat.sub_self, optimum] at ht ⊢
  constructor
  · intro B hB
    exact (card_le_card (esi_subset_residual_isolates I.graph B hB)).trans
      ((hscore _).symm ▸ ht.1 _ (fun d _ => hpos d))
  · obtain ⟨D,hD,hopt⟩ := ht.2
    exact ⟨_, isolated_residual_isESI I.graph D, (hscore D).symm.trans hopt⟩

theorem optimum_threshold (M : ℕ) (hM : ∀ v, I.right v ≤ M) (hpos : ∀ v, 0 < I.left v)
    (k : ℕ) : k ≤ I.optimum M ↔ ∃ B : Finset V, IsESI I.graph B ∧ k ≤ B.card := by
  obtain ⟨hu,B,hB,he⟩ := I.optimum_exact M hM hpos
  exact ⟨fun h => ⟨B,hB,he ▸ h⟩, fun ⟨B,hB,h⟩ => h.trans (hu B hB)⟩

#print axioms optimum_threshold

end IntervalESI.Representation


namespace IntervalESI

open Finset

variable {V A : Type*} [Fintype V] [DecidableEq V] [LinearOrder A]

/-- The distinct endpoints, with labels retained separately in the representation. -/
def endpoints (l r : V → A) : Finset A :=
  univ.image l ∪ univ.image r

/-- Twice the number of smaller distinct endpoints, plus two. This reserves
coordinate zero for the left sentinel and leaves a grid point between ranks. -/
def endpointRank (l r : V → A) (a : A) : ℕ :=
  2 * ((endpoints l r).filter (· < a)).card + 2

omit [DecidableEq V] in
private theorem endpointRank_mono (l r : V → A) :
    Monotone (endpointRank l r) := by
  intro a b hab
  have h : (endpoints l r).filter (· < a) ⊆ (endpoints l r).filter (· < b) := by
    intro c hc
    exact mem_filter.mpr ⟨(mem_filter.mp hc).1, (mem_filter.mp hc).2.trans_le hab⟩
  have := card_le_card h
  unfold endpointRank
  omega

omit [DecidableEq V] in
private theorem endpointRank_strict (l r : V → A) {a b : A}
    (ha : a ∈ endpoints l r) (hab : a < b) : endpointRank l r a < endpointRank l r b := by
  have h : (endpoints l r).filter (· < a) ⊂ (endpoints l r).filter (· < b) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro c hc
      exact mem_filter.mpr ⟨(mem_filter.mp hc).1, (mem_filter.mp hc).2.trans hab⟩
    · intro h
      have hm : a ∈ (endpoints l r).filter (· < b) := mem_filter.mpr ⟨ha, hab⟩
      rw [← h] at hm
      exact (lt_irrefl a) (mem_filter.mp hm).2
  have := card_lt_card h
  unfold endpointRank
  omega

omit [DecidableEq V] in
private theorem endpointRank_le_iff (l r : V → A) {a b : A}
    (_ha : a ∈ endpoints l r) (hb : b ∈ endpoints l r) :
    endpointRank l r a ≤ endpointRank l r b ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hn
    exact (not_le_of_gt (endpointRank_strict l r hb (lt_of_not_ge hn))) h
  · intro h; exact endpointRank_mono l r h

omit [DecidableEq V] in
private theorem endpointRank_bound (l r : V → A) (a : A) :
    endpointRank l r a ≤ 4 * Fintype.card V + 2 := by
  have h : (endpoints l r).card ≤ 2 * Fintype.card V := by
    unfold endpoints
    calc
      _ ≤ (univ.image l).card + (univ.image r).card := card_union_le _ _
      _ ≤ Fintype.card V + Fintype.card V := by
        exact Nat.add_le_add (card_image_le.trans_eq card_univ) (card_image_le.trans_eq card_univ)
      _ = _ := by omega
  have hf := card_filter_le (s := endpoints l r) (p := (· < a))
  unfold endpointRank
  omega

/-- Executable rank compression for every finite labelled representation over
a linearly ordered endpoint type. -/
def compress (l r : V → A) (h : ∀ v, l v ≤ r v) : Representation V where
  left v := endpointRank l r (l v)
  right v := endpointRank l r (r v)
  ordered v := endpointRank_mono l r (h v)

/-- Ties and all interval intersections are preserved by rank compression. -/
theorem compress_meets (l r : V → A) (h : ∀ v, l v ≤ r v) (u v : V) :
    (compress l r h).meets u v ↔ l u ≤ r v ∧ l v ≤ r u := by
  have hl (u : V) : l u ∈ endpoints l r := by simp [endpoints]
  have hr (u : V) : r u ∈ endpoints l r := by simp [endpoints]
  change (endpointRank l r (l u) ≤ endpointRank l r (r v) ∧
    endpointRank l r (l v) ≤ endpointRank l r (r u)) ↔ _
  rw [endpointRank_le_iff l r (hl u) (hr v), endpointRank_le_iff l r (hl v) (hr u)]

/-- The interval graph associated to the original ordered endpoints. -/
def originalGraph (l r : V → A) : SimpleGraph V where
  Adj u v := u ≠ v ∧ l u ≤ r v ∧ l v ≤ r u
  symm := ⟨by intro u v h; exact ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨by intro u h; exact h.1 rfl⟩

theorem compress_graph (l r : V → A) (h : ∀ v, l v ≤ r v) :
    (compress l r h).graph = originalGraph l r := by
  ext u v
  change (u ≠ v ∧ (compress l r h).meets u v) ↔ _
  rw [compress_meets]
  rfl

/-- The bounded executable algorithm on the original endpoint representation. -/
def solve (l r : V → A) (h : ∀ v, l v ≤ r v) : ℕ :=
  (compress l r h).optimum (4 * Fintype.card V + 2)

/-- The integer returned by the algorithm answers every natural threshold. -/
theorem solve_threshold (l r : V → A) (h : ∀ v, l v ≤ r v) (k : ℕ) :
    k ≤ solve l r h ↔ ∃ B : Finset V, IsESI (originalGraph l r) B ∧ k ≤ B.card := by
  unfold solve
  have hb : ∀ v, (compress l r h).right v ≤ 4 * Fintype.card V + 2 :=
    fun v => endpointRank_bound l r (r v)
  have hp : ∀ v, 0 < (compress l r h).left v := by
    intro v
    change 0 < endpointRank l r (l v)
    unfold endpointRank
    omega
  rw [Representation.optimum_threshold _ _ hb hp, compress_graph]

/-- Exact adjacency-input bridge conditional on a supplied ordered interval
representation. Recognition and construction of that representation are
external to this formal algorithm. -/
theorem solve_graph_threshold (G : SimpleGraph V) (l r : V → A)
    (h : ∀ v, l v ≤ r v)
    (hG : ∀ u v, G.Adj u v ↔ u ≠ v ∧ l u ≤ r v ∧ l v ≤ r u) (k : ℕ) :
    k ≤ solve l r h ↔ ∃ B : Finset V, IsESI G B ∧ k ≤ B.card := by
  have he : G = originalGraph l r := by
    ext u v
    exact hG u v
  rw [he, solve_threshold]

/-- The returned score is attained by an ESI set and bounds every ESI set. -/
theorem solve_exact (l r : V → A) (h : ∀ v, l v ≤ r v) :
    (∀ B : Finset V, IsESI (originalGraph l r) B → B.card ≤ solve l r h) ∧
    ∃ B : Finset V, IsESI (originalGraph l r) B ∧ B.card = solve l r h := by
  constructor
  · intro B hB
    exact (solve_threshold l r h B.card).mpr ⟨B,hB,le_refl _⟩
  · obtain ⟨B,hB,hcard⟩ := (solve_threshold l r h (solve l r h)).mp (le_refl _)
    exact ⟨B,hB,le_antisymm ((solve_threshold l r h B.card).mpr ⟨B,hB,le_refl _⟩) hcard⟩

#print axioms solve_threshold
#print axioms solve_exact
#print axioms solve_graph_threshold

end IntervalESI


namespace IntervalESI.Representation

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (I : Representation V)

/-- Work in the representation-level elementary-operation model. Endpoint
access, comparisons, arithmetic on ranks and counts, and list-cell operations
are charged at unit cost. Each gap scan uses at most a quadratic number of
operations, including the isolation checks. A component test uses at most
(b+1) scans of at most n contained intervals. -/
def gapBudget (n : ℕ) : ℕ := 16 * (n+1)^2

def componentBudget (n b : ℕ) : ℕ := 16 * (n+1)*(b+2)

/-- The transition charge includes feasibility, the possible gap scan,
table lookup, arithmetic, and construction/traversal of the candidate pair. -/
def transitionBudget (n M : ℕ) (c : ℕ × ℕ) : ℕ :=
  componentBudget n c.2 + gapBudget n + 16*(M+2)

/-- Combine partial maxima and accumulate their charged work. -/
def combine (x y : ℕ × ℕ) : ℕ × ℕ :=
  (max x.1 y.1, x.2+y.2)

instance : Std.Commutative combine := ⟨by
  intro x y
  simp [combine, max_comm, Nat.add_comm]⟩

instance : Std.Associative combine := ⟨by
  intro x y z
  simp [combine, max_assoc, Nat.add_assoc]⟩

def rowMetered (M p : ℕ) (later : ℕ → ℕ) : ℕ × ℕ :=
  (candidates M).fold combine (I.reward p (M+1), gapBudget (Fintype.card V) + 16*(M+2))
    (fun c => (I.transition p later c, transitionBudget (Fintype.card V) M c))

private theorem fold_combine (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ × ℕ) (base : ℕ × ℕ) :
    S.fold combine base f =
      (max base.1 (S.sup fun c => (f c).1), base.2 + ∑ c ∈ S, (f c).2) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons c S hc ih =>
    rw [fold_cons hc, ih, sup_cons, sum_cons]
    simp [combine, max_left_comm, Nat.add_left_comm]

private theorem rowMetered_value (M p : ℕ) (later : ℕ → ℕ) :
    (I.rowMetered M p later).1 = I.row M p later := by
  simp [rowMetered, fold_combine, row]

private theorem rowMetered_work (M p : ℕ) (later : ℕ → ℕ) :
    (I.rowMetered M p later).2 ≤
      gapBudget (Fintype.card V) + 16*(M+2) +
      (M+1)^2 * (componentBudget (Fintype.card V) M + gapBudget (Fintype.card V) + 16*(M+2)) := by
  rw [rowMetered, fold_combine]
  simp only
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _c ∈ candidates M, (componentBudget (Fintype.card V) M + gapBudget (Fintype.card V) + 16*(M+2)) := by
      apply sum_le_sum
      intro c hc
      have h : c.2 ≤ M := by
        simpa [candidates, Nat.lt_succ_iff] using (mem_product.mp hc).2
      unfold transitionBudget componentBudget
      gcongr
    _ = _ := by simp [candidates, pow_two]

/-- The executable table traverses the same candidate pairs as the unmetered
algorithm and records a conservative count of all charged operations. -/
def tableMetered (M : ℕ) : ℕ → List ℕ × ℕ
  | 0 => ([],0)
  | k+1 =>
    let previous := tableMetered M k
    let p := M-k
    let current := I.rowMetered M p (fun b => previous.1.getD (b-(p+1)) 0)
    (current.1 :: previous.1, current.2 + previous.2)

theorem tableMetered_value (M k : ℕ) : (I.tableMetered M k).1 = I.table M k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [tableMetered, table, I.rowMetered_value, ih]

private theorem tableMetered_work (M k : ℕ) :
    (I.tableMetered M k).2 ≤ k *
      (gapBudget (Fintype.card V) + 16*(M+2) +
        (M+1)^2 * (componentBudget (Fintype.card V) M + gapBudget (Fintype.card V) + 16*(M+2))) := by
  induction k with
  | zero => simp [tableMetered]
  | succ k ih =>
    simp only [tableMetered]
    rw [Nat.succ_mul, Nat.add_comm (k * _)]
    exact Nat.add_le_add (I.rowMetered_work _ _ _) ih

/-- Every run of the rank-bounded table uses at most a quintic number of
representation-level charged operations in the vertex count. -/
theorem polynomial_work (M : ℕ) (hM : M ≤ 4*Fintype.card V+2) :
    (I.tableMetered M (M+1)).2 ≤ 65536 * (Fintype.card V+1)^5 := by
  let n := Fintype.card V
  have h1 : M+1 ≤ 4*(n+1) := by omega
  have h2 : M+2 ≤ 4*(n+1) := by omega
  have h3 : 1 ≤ n+1 := by omega
  have h4 : (n+1) ≤ (n+1)^2 := by nlinarith
  have hrow : gapBudget n + 16*(M+2) +
      (M+1)^2 * (componentBudget n M + gapBudget n + 16*(M+2)) ≤
        4096*(n+1)^4 := by
    unfold gapBudget componentBudget
    calc
      _ ≤ 16*(n+1)^2 + 16*(4*(n+1)) +
        (4*(n+1))^2 * (16*(n+1)*(4*(n+1)) + 16*(n+1)^2 + 16*(4*(n+1))) := by gcongr
      _ ≤ 16*(n+1)^2 + 16*(4*(n+1)^2) +
        (4*(n+1))^2 * (16*(n+1)*(4*(n+1)) + 16*(n+1)^2 + 16*(4*(n+1)^2)) := by
          gcongr
      _ = 80*(n+1)^2 + 2304*(n+1)^4 := by ring
      _ ≤ 4096*(n+1)^4 := by
        have h : (n+1)^2 ≤ (n+1)^4 := by
          calc
            _ ≤ (n+1)^2 * (n+1)^2 := Nat.le_mul_of_pos_right _ (by positivity)
            _ = _ := by ring
        omega
  calc
    _ ≤ (M+1) * (gapBudget n + 16*(M+2) +
      (M+1)^2 * (componentBudget n M + gapBudget n + 16*(M+2))) := I.tableMetered_work _ _
    _ ≤ (4*(n+1))*(4096*(n+1)^4) := Nat.mul_le_mul h1 hrow
    _ = 16384*(n+1)^5 := by ring
    _ ≤ _ := by gcongr; omega

/-- Metered solver on the rank-compressed representation. The second component
is a charged-operation budget at rank access cost one. -/
def solveMetered {A : Type*} [LinearOrder A] (l r : V → A)
    (h : ∀ v, l v ≤ r v) : ℕ × ℕ :=
  let M := 4 * Fintype.card V + 2
  let result := (compress l r h).tableMetered M (M+1)
  (result.1.getD 0 0, result.2)

/-- Correctness and the polynomial bound for the same executable metered run. -/
theorem solveMetered_exact {A : Type*} [LinearOrder A] (l r : V → A)
    (h : ∀ v, l v ≤ r v) (k : ℕ) :
    (k ≤ (solveMetered l r h).1 ↔
      ∃ B : Finset V, IsESI (originalGraph l r) B ∧ k ≤ B.card) ∧
    (solveMetered l r h).2 ≤ 65536*(Fintype.card V+1)^5 := by
  constructor
  · simpa [solveMetered, tableMetered_value, solve, Representation.optimum] using solve_threshold l r h k
  · exact (compress l r h).polynomial_work _ (le_refl _)

/-- A conservative comparison and rank-arithmetic budget that also charges
the naive recomputation of each rank. Image/dedup and union of the two
endpoint lists have at most quadratic work in the vertex count. -/
def endpointAccessBudget (n : ℕ) : ℕ := 64*(n+1)^2

def comparisonBudget {A : Type*} [LinearOrder A] (l r : V → A)
    (h : ∀ v, l v ≤ r v) : ℕ :=
  endpointAccessBudget (Fintype.card V) * (solveMetered l r h).2

theorem polynomial_comparisons {A : Type*} [LinearOrder A] (l r : V → A)
    (h : ∀ v, l v ≤ r v) :
    comparisonBudget l r h ≤ 4194304*(Fintype.card V+1)^7 := by
  calc
    _ ≤ endpointAccessBudget (Fintype.card V) * (65536*(Fintype.card V+1)^5) :=
      Nat.mul_le_mul_left _ (solveMetered_exact l r h 0).2
    _ = _ := by unfold endpointAccessBudget; ring

#print axioms polynomial_work
#print axioms polynomial_comparisons
#print axioms solveMetered_exact
#print axioms tableMetered_value

end IntervalESI.Representation
