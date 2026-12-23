/- GID: D5/S3/Combinatorics/Graph/EvenCycleDecomposition/ColorParity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/EvenCycleDecomposition/ColorParity
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Group.Finset.Sigma, mathlib/module/Mathlib.Algebra.BigOperators.Ring.Finset, mathlib/module/Mathlib.Algebra.Ring.Parity, mathlib/module/Mathlib.Data.Finset.Card, mathlib/module/Mathlib.Data.Fintype.Basic, mathlib/module/Mathlib.Tactic.Tauto]
   utility: none
   digest: Cut parity, attachment colors, four-color xor labels and the bridge from colored even cycle covers. -/

import D5.S3.Combinatorics.Graph.EvenCycleDecomposition.CycleColoring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Tauto

namespace D5.S3.Combinatorics.Graph.EvenCycleDecomposition

open scoped BigOperators

namespace ColorParity

section Counting

private theorem card_filter_eq_sum {α : Type*} [DecidableEq α]
    (T : Finset α) (p : α → Prop) [DecidablePred p] :
    (T.filter p).card = ∑ x ∈ T, if p x then 1 else 0 := by
  exact Finset.natCast_card_filter p T

private theorem sum_indicator {α : Type*} [DecidableEq α] (T : Finset α) (a : α) :
    (∑ x ∈ T, if x = a then (1 : ℕ) else 0) = if a ∈ T then 1 else 0 := by
  exact Finset.sum_ite_eq' T a (fun _ => (1 : ℕ))

private theorem even_sum {α : Type*} [DecidableEq α] (T : Finset α) (f : α → ℕ)
    (h : ∀ x ∈ T, Even (f x)) : Even (∑ x ∈ T, f x) := by
  revert h
  induction T using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨0, by simp⟩
  | @insert x T hx ih =>
    intro h
    rw [Finset.sum_insert hx]
    obtain ⟨a, ha⟩ := h x (Finset.mem_insert_self x T)
    obtain ⟨b, hb⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    exact ⟨a + b, by omega⟩

end Counting

section EdgeParity

variable {V E C : Type*} [DecidableEq V]
variable (ends : E → V × V)

/-- The edge type can be the subtype of increasing pairs in a finite edge set. -/
def Incident (v : V) (e : E) : Prop := (ends e).1 = v ∨ (ends e).2 = v

def Inside (S : Finset V) (e : E) : Prop := (ends e).1 ∈ S ∧ (ends e).2 ∈ S

def Crosses (S : Finset V) (e : E) : Prop :=
  ((ends e).1 ∈ S ∧ (ends e).2 ∉ S) ∨ ((ends e).2 ∈ S ∧ (ends e).1 ∉ S)

instance (v : V) (e : E) : Decidable (Incident ends v e) := by
  unfold Incident
  infer_instance

instance (S : Finset V) (e : E) : Decidable (Inside ends S e) := by
  unfold Inside
  infer_instance

instance (S : Finset V) (e : E) : Decidable (Crosses ends S e) := by
  unfold Crosses
  infer_instance

def degree (edges : Finset E) (v : V) : ℕ :=
  (edges.filter (Incident ends v)).card

def internal (edges : Finset E) (S : Finset V) : Finset E :=
  edges.filter (Inside ends S)

def crossing (edges : Finset E) (S : Finset V) : Finset E :=
  edges.filter (Crosses ends S)

/-- An internal edge contributes two to the degree sum and a cut edge contributes one. -/
theorem sum_degrees [DecidableEq E] (edges : Finset E) (S : Finset V)
    (loopless : ∀ e ∈ edges, (ends e).1 ≠ (ends e).2) :
    (∑ v ∈ S, degree ends edges v) =
      2 * (internal ends edges S).card + (crossing ends edges S).card := by
  simp only [degree, internal, crossing, card_filter_eq_sum]
  rw [Finset.sum_comm]
  calc
    (∑ e ∈ edges, ∑ v ∈ S, if Incident ends v e then (1 : ℕ) else 0) =
        ∑ e ∈ edges,
          (2 * (if Inside ends S e then 1 else 0) + (if Crosses ends S e then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro e he
      have hIndicator (v : V) :
          (if Incident ends v e then (1 : ℕ) else 0) =
            (if v = (ends e).1 then 1 else 0) + (if v = (ends e).2 then 1 else 0) := by
        by_cases h₁ : v = (ends e).1
        · subst v
          simp [Incident, loopless e he]
        · have h₁' : (ends e).1 ≠ v := Ne.symm h₁
          by_cases h₂ : v = (ends e).2
          · subst v
            simp [Incident, h₁]
          · simp [Incident, h₁, h₁', h₂, Ne.symm h₂]
      simp_rw [hIndicator]
      simp only [Finset.sum_add_distrib, sum_indicator]
      by_cases h₁ : (ends e).1 ∈ S <;> by_cases h₂ : (ends e).2 ∈ S <;>
        simp [Inside, Crosses, h₁, h₂]
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]

theorem even_card_crossing [DecidableEq E] (edges : Finset E) (S : Finset V)
    (loopless : ∀ e ∈ edges, (ends e).1 ≠ (ends e).2)
    (hdegree : ∀ v ∈ S, Even (degree ends edges v)) :
    Even (crossing ends edges S).card := by
  obtain ⟨k, hk⟩ := even_sum S (degree ends edges) hdegree
  rw [sum_degrees ends edges S loopless] at hk
  exact ⟨k - (internal ends edges S).card, by omega⟩

variable [DecidableEq C]

def colorEdges (edges : Finset E) (c : E → C) (d : C) : Finset E :=
  edges.filter (fun e => c e = d)

/-- The two parity properties used of each color class of an even cycle decomposition. -/
structure ColoringParity (edges : Finset E) (c : E → C) : Prop where
  even_degree : ∀ d v, Even (degree ends (colorEdges edges c d) v)
  even_internal : ∀ d S, crossing ends (colorEdges edges c d) S = ∅ →
    Even (internal ends (colorEdges edges c d) S).card

theorem mem_colored_crossing {edges : Finset E} {c : E → C} {d : C} {S : Finset V}
    {e : E} :
    e ∈ crossing ends (colorEdges edges c d) S ↔
      e ∈ crossing ends edges S ∧ c e = d := by
  simp only [crossing, colorEdges, Finset.mem_filter]
  tauto

section Attachments

variable [DecidableEq E]

theorem attachment_colors_eq {edges : Finset E} {c : E → C} {A : Finset V} {a b : E}
    (loopless : ∀ e ∈ edges, (ends e).1 ≠ (ends e).2)
    (hParity : ColoringParity ends edges c) (hCut : crossing ends edges A = {a, b}) :
    c a = c b := by
  by_contra hNe
  have hSingle : crossing ends (colorEdges edges c (c a)) A = {a} := by
    ext e
    rw [mem_colored_crossing, hCut]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hColor⟩
      · rfl
      · exact (hNe hColor.symm).elim
    · rintro rfl
      exact ⟨Or.inl rfl, rfl⟩
  obtain ⟨k, hk⟩ := even_card_crossing ends (colorEdges edges c (c a)) A
    (fun e he => loopless e (Finset.mem_filter.mp he).1)
    (fun v _ => hParity.even_degree (c a) v)
  rw [hSingle, Finset.card_singleton] at hk
  omega

theorem even_internal_other_color {edges : Finset E} {c : E → C} {A : Finset V}
    {a b : E} {d : C} (hParity : ColoringParity ends edges c)
    (hCut : crossing ends edges A = {a, b}) (hSame : c a = c b) (hOther : d ≠ c a) :
    Even (internal ends (colorEdges edges c d) A).card := by
  apply hParity.even_internal d A
  ext e
  rw [mem_colored_crossing, hCut]
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
  rintro ⟨rfl | rfl, hColor⟩
  · exact hOther hColor.symm
  · exact hOther (hColor.symm.trans hSame.symm)

theorem even_internal_attachment_color {edges : Finset E} {c : E → C}
    {A : Finset V} {a b : E} (hParity : ColoringParity ends edges c)
    (hCut : crossing ends edges A = {a, b}) (hSame : c a = c b)
    (hTotal : Even (internal ends edges A).card) :
    Even (internal ends (colorEdges edges c (c a)) A).card := by
  let count (d : C) := (internal ends (colorEdges edges c d) A).card
  let colors := insert (c a) ((internal ends edges A).image c)
  have hPartition : (∑ d ∈ colors, count d) = (internal ends edges A).card := by
    calc
      (∑ d ∈ colors, count d) =
          ∑ d ∈ colors, (colorEdges (internal ends edges A) c d).card := by
        apply Finset.sum_congr rfl
        intro d _
        apply congrArg Finset.card
        ext e
        simp only [internal, colorEdges, Finset.mem_filter]
        tauto
      _ = _ := by
        exact (Finset.card_eq_sum_card_fiberwise
          (f := c) (s := internal ends edges A) (t := colors)
          (fun _ he => Finset.mem_insert_of_mem (Finset.mem_image_of_mem c he))).symm
  have hErase := Finset.sum_erase_add colors count (Finset.mem_insert_self _ _)
  rw [hPartition] at hErase
  obtain ⟨k, hk⟩ := even_sum (colors.erase (c a)) count
    (fun d hd => even_internal_other_color ends hParity hCut hSame (Finset.mem_erase.mp hd).1)
  obtain ⟨m, hm⟩ := hTotal
  change Even (count (c a))
  exact ⟨m - k, by omega⟩

private theorem incident_eq_of_degree_le_two {edges : Finset E} {v : V} {a b e : E}
    (hDegree : degree ends edges v ≤ 2) (hab : a ≠ b)
    (ha : a ∈ edges) (hva : Incident ends v a)
    (hb : b ∈ edges) (hvb : Incident ends v b)
    (he : e ∈ edges) (hve : Incident ends v e) :
    e = a ∨ e = b := by
  have hSubset : ({a, b} : Finset E) ⊆ edges.filter (Incident ends v) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨ha, hva⟩
    · exact Finset.mem_filter.mpr ⟨hb, hvb⟩
  have haNotMem : a ∉ ({b} : Finset E) := by simpa only [Finset.mem_singleton] using hab
  have hTwo : ({a, b} : Finset E).card = 2 := by
    rw [Finset.card_insert_of_notMem haNotMem, Finset.card_singleton]
  have hEq : ({a, b} : Finset E) = edges.filter (Incident ends v) :=
    Finset.eq_of_subset_of_card_le hSubset (by rw [hTwo]; exact hDegree)
  have hMem : e ∈ ({a, b} : Finset E) := by
    rw [hEq]
    exact Finset.mem_filter.mpr ⟨he, hve⟩
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hMem

/-- Within an edge subset containing the attachments and the direct edge, the degree
bound closes the expanded vertex set and makes its internal edge count increase by three. -/
theorem closure_cut_and_internal {edges F : Finset E}
    {A : Finset V} {u v : V} {a b direct : E}
    (hSubset : F ⊆ edges) (hCut : crossing ends edges A = {a, b}) (hab : a ≠ b)
    (hu : u ∉ A) (hv : v ∉ A)
    (hua : Incident ends u a) (hvb : Incident ends v b)
    (hDirect : ends direct = (u, v) ∨ ends direct = (v, u))
    (haF : a ∈ F) (hbF : b ∈ F) (hdF : direct ∈ F)
    (hDegreeU : degree ends F u ≤ 2) (hDegreeV : degree ends F v ≤ 2) :
    crossing ends F (insert u (insert v A)) = ∅ ∧
      (internal ends F (insert u (insert v A))).card = (internal ends F A).card + 3 := by
  let B := insert u (insert v A)
  have haCut : a ∈ crossing ends edges A := by rw [hCut]; simp
  have hbCut : b ∈ crossing ends edges A := by rw [hCut]; simp
  have haCross : Crosses ends A a := (Finset.mem_filter.mp haCut).2
  have hbCross : Crosses ends A b := (Finset.mem_filter.mp hbCut).2
  have hDirectData : Incident ends u direct ∧ Incident ends v direct ∧ Inside ends B direct ∧
      ¬ Crosses ends A direct ∧ ¬ Inside ends A direct := by
    rcases hDirect with h | h <;> simp [Incident, Inside, Crosses, h, B, hu, hv]
  obtain ⟨hud, hvd, hdInside, hdNoCross, hdOutside⟩ := hDirectData
  have had : a ≠ direct := fun h => hdNoCross (h ▸ haCross)
  have hbd : b ≠ direct := fun h => hdNoCross (h ▸ hbCross)
  have hAtoB : A ⊆ B := fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have hAttachInside {e : E} {w : V} (hwA : w ∉ A) (hwB : w ∈ B)
      (hInc : Incident ends w e) (hCross : Crosses ends A e) : Inside ends B e := by
    rcases hCross with ⟨hLeft, hRight⟩ | ⟨hRight, hLeft⟩ <;> rcases hInc with h | h
    · exact (hwA (h ▸ hLeft)).elim
    · exact ⟨hAtoB hLeft, by simpa only [h] using hwB⟩
    · exact ⟨by simpa only [h] using hwB, hAtoB hRight⟩
    · exact (hwA (h ▸ hRight)).elim
  have haInside : Inside ends B a := hAttachInside hu (by simp [B]) hua haCross
  have hbInside : Inside ends B b := hAttachInside hv (by simp [B]) hvb hbCross
  have hClassify {e : E} (he : e ∈ F) (hTouches : (ends e).1 ∈ B ∨ (ends e).2 ∈ B) :
      Inside ends A e ∨ e = a ∨ e = b ∨ e = direct := by
    by_cases hInside : Inside ends A e
    · exact Or.inl hInside
    by_cases hTouchesA : (ends e).1 ∈ A ∨ (ends e).2 ∈ A
    · have hCross : Crosses ends A e := by
        unfold Inside at hInside
        unfold Crosses
        tauto
      have heMem : e ∈ edges := hSubset he
      have heCut : e ∈ crossing ends edges A := Finset.mem_filter.mpr ⟨heMem, hCross⟩
      rw [hCut] at heCut
      simp only [Finset.mem_insert, Finset.mem_singleton] at heCut
      rcases heCut with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · have hInc : Incident ends u e ∨ Incident ends v e := by
        simp only [B, Finset.mem_insert] at hTouches
        unfold Incident
        tauto
      rcases hInc with hAtU | hAtV
      · rcases incident_eq_of_degree_le_two ends hDegreeU had haF hua hdF hud he hAtU
          with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rcases incident_eq_of_degree_le_two ends hDegreeV hbd hbF hvb hdF hvd he hAtV
          with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
  have hIsInside {e : E} (he : e ∈ F) (hTouches : (ends e).1 ∈ B ∨ (ends e).2 ∈ B) :
      Inside ends B e := by
    rcases hClassify he hTouches with hi | rfl | rfl | rfl
    · exact ⟨hAtoB hi.1, hAtoB hi.2⟩
    · exact haInside
    · exact hbInside
    · exact hdInside
  have hClosed : crossing ends F B = ∅ := by
    ext e
    simp only [crossing, Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨he, hLeft | hRight⟩
    · exact hLeft.2 (hIsInside he (Or.inl hLeft.1)).2
    · exact hRight.2 (hIsInside he (Or.inr hRight.1)).1
  have hInternal : internal ends F B = insert a (insert b (insert direct (internal ends F A))) := by
    ext e
    simp only [internal, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨he, hi⟩
      rcases hClassify he (Or.inl hi.1) with h | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr ⟨he, h⟩))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · rintro (rfl | rfl | rfl | ⟨he, hi⟩)
      · exact ⟨haF, haInside⟩
      · exact ⟨hbF, hbInside⟩
      · exact ⟨hdF, hdInside⟩
      · exact ⟨he, ⟨hAtoB hi.1, hAtoB hi.2⟩⟩
  have hCutOutside {e : E} (hc : Crosses ends A e) : e ∉ internal ends F A := by
    intro he
    have hi := (Finset.mem_filter.mp he).2
    rcases hc with hc | hc
    · exact hc.2 hi.2
    · exact hc.2 hi.1
  have haOutside := hCutOutside haCross
  have hbOutside := hCutOutside hbCross
  have hdNotMem : direct ∉ internal ends F A := fun h => hdOutside (Finset.mem_filter.mp h).2
  have hbNotMem : b ∉ insert direct (internal ends F A) := by
    simp [hbd, hbOutside]
  have haNotMem : a ∉ insert b (insert direct (internal ends F A)) := by
    simp [hab, had, haOutside]
  have hCount : (internal ends F B).card = (internal ends F A).card + 3 := by
    rw [hInternal, Finset.card_insert_of_notMem haNotMem, Finset.card_insert_of_notMem hbNotMem,
      Finset.card_insert_of_notMem hdNotMem]
  exact ⟨hClosed, hCount⟩

/-- The direct edge and the attachments must have different colors in an even cycle
decomposition with at most two edges of the attachment color at either base endpoint. -/
theorem direct_color_ne_attachment {edges : Finset E} {c : E → C}
    {A : Finset V} {u v : V} {a b direct : E}
    (loopless : ∀ e ∈ edges, (ends e).1 ≠ (ends e).2)
    (hParity : ColoringParity ends edges c) (hCut : crossing ends edges A = {a, b})
    (hab : a ≠ b) (hTotal : Even (internal ends edges A).card)
    (hu : u ∉ A) (hv : v ∉ A)
    (hua : Incident ends u a) (hvb : Incident ends v b)
    (hDirectMem : direct ∈ edges)
    (hDirect : ends direct = (u, v) ∨ ends direct = (v, u))
    (hDegreeU : degree ends (colorEdges edges c (c a)) u ≤ 2)
    (hDegreeV : degree ends (colorEdges edges c (c a)) v ≤ 2) :
    c direct ≠ c a := by
  intro hColor
  have hSame := attachment_colors_eq ends loopless hParity hCut
  let F := colorEdges edges c (c a)
  have hSubset : F ⊆ edges := fun _ he => (Finset.mem_filter.mp he).1
  have haCut : a ∈ crossing ends edges A := by rw [hCut]; simp
  have hbCut : b ∈ crossing ends edges A := by rw [hCut]; simp
  have haF : a ∈ F := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp haCut).1, rfl⟩
  have hbF : b ∈ F := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hbCut).1, hSame.symm⟩
  have hdF : direct ∈ F := Finset.mem_filter.mpr ⟨hDirectMem, hColor⟩
  obtain ⟨hClosed, hCount⟩ :=
    closure_cut_and_internal ends hSubset hCut hab hu hv hua hvb hDirect haF hbF hdF
      hDegreeU hDegreeV
  obtain ⟨k, hk⟩ := hParity.even_internal (c a) (insert u (insert v A)) hClosed
  obtain ⟨m, hm⟩ := even_internal_attachment_color ends hParity hCut hSame hTotal
  change (internal ends F (insert u (insert v A))).card = k + k at hk
  change (internal ends F A).card = m + m at hm
  omega

end Attachments
end EdgeParity

/-- Addition of the two bits of a color, with each bit added modulo two. -/
def colorXor (a b : Fin 4) : Fin 4 :=
  ⟨(a.val + b.val) % 2 + 2 * ((a.val / 2 + b.val / 2) % 2), by omega⟩

/-- The number of occurrences of `k` among the six incident colors is even. -/
def evenOccurrences (k a₁ b₁ a₂ b₂ a₃ b₃ : Fin 4) : Prop :=
  ((if a₁ = k then 1 else 0) + (if b₁ = k then 1 else 0) +
    (if a₂ = k then 1 else 0) + (if b₂ = k then 1 else 0) +
    (if a₃ = k then 1 else 0) + (if b₃ = k then 1 else 0) : ℕ) % 2 = 0

instance (k a₁ b₁ a₂ b₂ a₃ b₃ : Fin 4) :
    Decidable (evenOccurrences k a₁ b₁ a₂ b₂ a₃ b₃) := by
  unfold evenOccurrences
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Each of the three base edges has two different colors. If each color occurs an
even number of times at the vertex, the three xor labels are distinct and nonzero. -/
theorem cubic_xor :
    ∀ a₁ b₁ a₂ b₂ a₃ b₃ : Fin 4,
      a₁ ≠ b₁ → a₂ ≠ b₂ → a₃ ≠ b₃ →
      (∀ k : Fin 4, evenOccurrences k a₁ b₁ a₂ b₂ a₃ b₃) →
      colorXor a₁ b₁ ≠ 0 ∧ colorXor a₂ b₂ ≠ 0 ∧ colorXor a₃ b₃ ≠ 0 ∧
        colorXor a₁ b₁ ≠ colorXor a₂ b₂ ∧ colorXor a₁ b₁ ≠ colorXor a₃ b₃ ∧
        colorXor a₂ b₂ ≠ colorXor a₃ b₃ := by
  decide

end ColorParity

namespace ColorParity.Bridge

variable {n : ℕ} {G : Finset (CycleColoring.Edge n)}
variable (D : CycleColoring.ColoredCycleFamily n 4) (hD : D.IsDecomposition G)

/-- Give a graph edge the color of its unique cycle, and use zero off the graph. -/
noncomputable def edgeColor (e : CycleColoring.Edge n) : Fin 4 :=
  if he : e ∈ G then
    D.color (Classical.choose ((D.mem_graph_iff_existsUnique_cycle hD e).mp he).exists)
  else 0

theorem colorEdges_eq (d : Fin 4) :
    ColorParity.colorEdges G (edgeColor D hD) d = D.colorEdges d := by
  have color_of_cycle (e : CycleColoring.Edge n) (he : e ∈ G) (i : Fin D.count)
      (hi : e ∈ (D.cycle i).edges) : edgeColor D hD e = D.color i := by
    let owner := (D.mem_graph_iff_existsUnique_cycle hD e).mp he
    let j := Classical.choose owner.exists
    have hj : e ∈ (D.cycle j).edges := Classical.choose_spec owner.exists
    have hji : j = i := by
      obtain ⟨w, _, hw⟩ := (D.mem_graph_iff_existsUnique_cycle hD e).mp he
      exact (hw j hj).trans (hw i hi).symm
    rw [edgeColor, dite_eq_left he]
    exact congrArg D.color hji
  ext e
  rw [ColorParity.colorEdges, Finset.mem_filter, D.mem_colorEdges]
  constructor
  · rintro ⟨he, hc⟩
    obtain ⟨i, hi⟩ := ((D.mem_graph_iff_existsUnique_cycle hD e).mp he).exists
    exact ⟨i, (color_of_cycle e he i hi).symm.trans hc, hi⟩
  · rintro ⟨i, hc, hi⟩
    have he : e ∈ G := by
      rw [← hD.2.1, Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ i, hi⟩
    exact ⟨he, (color_of_cycle e he i hi).trans hc⟩

private theorem degree_eq_colorDegree (d : Fin 4) (v : Fin n) :
    ColorParity.degree id (ColorParity.colorEdges G (edgeColor D hD) d) v =
      D.colorDegree d v := by
  rw [colorEdges_eq D hD d]
  unfold ColorParity.degree CycleColoring.ColoredCycleFamily.colorDegree
  apply congrArg Finset.card
  ext e
  simp only [Finset.mem_filter, ColorParity.Incident, CycleColoring.Incident, id_eq]
  exact and_congr Iff.rfl (or_congr ⟨Eq.symm, Eq.symm⟩ ⟨Eq.symm, Eq.symm⟩)

theorem coloringParity : ColorParity.ColoringParity id G (edgeColor D hD) := by
  constructor
  · intro d v
    rw [degree_eq_colorDegree D hD d v]
    rcases D.colorDegree_eq_zero_or_two hD d v with h | h <;> rw [h] <;> decide
  · intro d S hcross
    rw [colorEdges_eq D hD d] at hcross ⊢
    have hclosed (e : CycleColoring.Edge n) (he : e ∈ D.colorEdges d) :
        e.1 ∈ S ↔ e.2 ∈ S := by
      have hno : ¬ ColorParity.Crosses id S e := by
        intro hc
        have hem : e ∈ ColorParity.crossing id (D.colorEdges d) S :=
          Finset.mem_filter.mpr ⟨he, hc⟩
        rw [hcross] at hem
        exact Finset.notMem_empty e hem
      change ¬ ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.2 ∈ S ∧ e.1 ∉ S)) at hno
      tauto
    exact D.even_internal_colorEdges hD d S hclosed

theorem degree_le_two (d : Fin 4) (v : Fin n) :
    ColorParity.degree id (ColorParity.colorEdges G (edgeColor D hD) d) v ≤ 2 := by
  rw [degree_eq_colorDegree D hD d v]
  rcases D.colorDegree_eq_zero_or_two hD d v with h | h <;> omega

end ColorParity.Bridge

end D5.S3.Combinatorics.Graph.EvenCycleDecomposition
