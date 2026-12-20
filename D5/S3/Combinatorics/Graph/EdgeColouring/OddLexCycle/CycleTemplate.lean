/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/CycleTemplate
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/CycleTemplate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Proper and adjacent-distinguishing four-color templates on odd cycles and the degree lower bound. -/

import D5.S3.Combinatorics.Graph.EdgeColouring.OddLexCycle.Foundations

namespace OddLexCycle

open SimpleGraph Finset
open scoped BigOperators

variable {V W α : Type*}

abbrev N (k : ℕ) := 2*k+3

def vertexColor (i : ℕ) : Fin 4 :=
  if i = 0 then 1 else if i = 1 then 3 else if i % 2 = 0 then 0 else 1

def forwardColor (i : ℕ) : Fin 4 :=
  if i = 0 then 0 else if i = 1 then 1 else if i % 2 = 0 then 2 else 3

def missingColor (i : ℕ) : Fin 4 :=
  if i = 0 ∨ i = 2 then 3 else if i = 1 then 2 else if i % 2 = 0 then 1 else 0

theorem cycleAdj {k : ℕ} {i j : Fin (N k)} :
    (cycleGraph (N k)).Adj i j ↔ j = i+1 ∨ i = j+1 := by
  change (cycleGraph (2*k+1+2)).Adj i j ↔ _
  rw [cycleGraph_adj, sub_eq_iff_eq_add, sub_eq_iff_eq_add, or_comm]
  simp only [add_comm (1 : Fin (N k))]

theorem cyclic_next_val {k : ℕ} (i : Fin (N k)) :
    (i + 1).val = if i.val + 1 < N k then i.val+1 else 0 := by
  rw [Fin.val_add]
  change (i.val+1) % N k = _
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · have := i.isLt
    have hi : i.val + 1 = N k := by omega
    rw [hi, Nat.mod_self]

theorem cyclic_prev_val {k : ℕ} (i : Fin (N k)) :
    (i - 1).val = if i.val = 0 then N k-1 else i.val-1 := by
  have h := cyclic_next_val (i-1)
  rw [sub_add_cancel] at h
  have := (i-1 : Fin (N k)).isLt
  split at h <;> split <;> omega

theorem next_vertexColor {k : ℕ} (i : Fin (N k)) :
    vertexColor i.val ≠ vertexColor (i+1).val := by
  rw [cyclic_next_val]
  have := i.isLt
  by_cases hn : i.val + 1 < N k
  · rw [ite_eq_left hn]
    unfold vertexColor
    split_ifs <;> first | decide | (exfalso; omega)
  · rw [ite_eq_right hn]
    change ¬ i.val + 1 < 2*k+3 at hn
    change i.val < 2*k+3 at this
    have hlast : i.val = 2*k+2 := by omega
    have h0 : i.val ≠ 0 := by omega
    have h1 : i.val ≠ 1 := by omega
    have hpar : i.val % 2 = 0 := by omega
    change vertexColor i.val ≠ 1
    simp [vertexColor, h0, h1, hpar]

theorem next_missingColor {k : ℕ} (hk : 0 < k) (i : Fin (N k)) :
    missingColor i.val ≠ missingColor (i+1).val := by
  rw [cyclic_next_val]
  have := i.isLt
  by_cases hn : i.val + 1 < N k
  · rw [ite_eq_left hn]
    unfold missingColor
    split_ifs <;> first | decide | (exfalso; simp only [false_or] at *; omega)
  · rw [ite_eq_right hn]
    change ¬ i.val + 1 < 2*k+3 at hn
    change i.val < 2*k+3 at this
    have hlast : i.val = 2*k+2 := by omega
    have h0 : i.val ≠ 0 := by omega
    have h1 : i.val ≠ 1 := by omega
    have h2 : i.val ≠ 2 := by omega
    have hpar : i.val % 2 = 0 := by omega
    change missingColor i.val ≠ 3
    simp [missingColor, h0, h1, h2, hpar]

theorem template_colors {k : ℕ} (i : Fin (N k)) :
    let v := vertexColor i.val
    let p := forwardColor (i-1).val
    let e := forwardColor i.val
    let m := missingColor i.val
    v ≠ p ∧ v ≠ e ∧ p ≠ e ∧
    ({v, p, e} : Set (Fin 4)) = {m}ᶜ ∧ ({p, e, m} : Set (Fin 4)) = {v}ᶜ := by
  dsimp only
  rw [cyclic_prev_val]
  have := i.isLt
  split
  all_goals
    unfold vertexColor forwardColor missingColor
    split_ifs <;> first
      | (exfalso; simp only [N] at *; omega)
      | (refine ⟨by decide, by decide, by decide, ?_, ?_⟩ <;>
          ext x <;> fin_cases x <;> decide)

theorem cyclic_prev_ne_next {k : ℕ} (i : Fin (N k)) : i-1 ≠ i+1 := by
  intro h
  have he : (i-1).val = (i+1).val := congrArg Fin.val h
  rw [cyclic_next_val, cyclic_prev_val] at he
  have := i.isLt
  split_ifs at he <;> simp only [N] at * <;> omega

theorem degree_lex [Fintype V] [Fintype W] [DecidableEq V]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (x : V × W) :
    (lex G H).degree x = Fintype.card W * G.degree x.1 + H.degree x.2 := by
  classical
  let external : Finset (V × W) := (G.neighborFinset x.1) ×ˢ univ
  let internal : Finset (V × W) := (H.neighborFinset x.2).map
    ⟨fun w => (x.1, w), fun _ _ h => congrArg Prod.snd h⟩
  have hdis : Disjoint external internal := by
    refine disjoint_left.mpr ?_
    rintro ⟨v, w⟩ he hi
    have h₁ : G.Adj x.1 v := by simpa [external] using he
    obtain ⟨_, _, heq⟩ := mem_map.mp hi
    have h₂ : x.1 = v := congrArg Prod.fst heq
    exact h₁.ne h₂
  have hu : (lex G H).neighborFinset x = external ∪ internal := by
    rcases x with ⟨v,w⟩
    ext ⟨a,b⟩
    rw [mem_neighborFinset]
    change G.Adj v a ∨ v = a ∧ H.Adj w b ↔ (a,b) ∈ external ∪ internal
    simp only [external, internal, mem_union, mem_product, mem_neighborFinset,
      mem_univ, and_true, mem_map]
    constructor
    · rintro (h | ⟨rfl, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨b,h,rfl⟩
    · rintro (h | ⟨w', h, he⟩)
      · exact Or.inl h
      · change (v,w') = (a,b) at he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact Or.inr ⟨rfl,h⟩
  rw [← card_neighborFinset_eq_degree, hu, card_union_of_disjoint hdis]
  simp [external, internal, mul_comm]

theorem avd_adjacent_degree_lower_bound [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (h : G.Adj u v)
    (hd : G.degree u = G.degree v) {q : ℕ} (hc : AVDColorable G q) :
    G.degree u + 2 ≤ q := by
  obtain ⟨c, hc⟩ := hc
  have cardAt (x : V) : Fintype.card (Option (G.neighborSet x)) = G.degree x + 1 := by
    rw [Fintype.card_option, card_neighborSet_eq_degree]
  have hu := Fintype.card_le_of_injective _ (c.atVertex_injective u)
  rw [cardAt, Fintype.card_fin] at hu
  by_contra! hsmall
  have hq : q = G.degree u + 1 := by omega
  have full (x : V) (hx : G.degree x = G.degree u) : c.colors x = Set.univ := by
    apply Set.range_eq_univ.mpr
    exact ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨c.atVertex_injective x, by rw [cardAt, Fintype.card_fin, hx, ← hq]⟩).2
  exact hc h ((full u rfl).trans (full v hd.symm).symm)

theorem lex_cycle_lower_bound [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) {q : ℕ}
    (hc : AVDColorable (lex G (cycleGraph (m+3))) q) :
    (m+3) * G.maxDegree + 4 ≤ q := by
  obtain ⟨x, hx⟩ := G.exists_maximal_degree_vertex
  have h : (lex G (cycleGraph (m+3))).Adj (x, 0) (x, 1) :=
    Or.inr ⟨rfl, cycleGraph_adj.mpr (Or.inr (by simp))⟩
  have d (i : Fin (m+3)) : (lex G (cycleGraph (m+3))).degree (x,i) =
      (m+3) * G.maxDegree + 2 := by
    rw [degree_lex, Fintype.card_fin, cycleGraph_degree_three_le, hx]
  have hb := avd_adjacent_degree_lower_bound h ((d 0).trans (d 1).symm) hc
  rw [d 0] at hb
  omega

def Total.ofNeighbors (G : SimpleGraph V) (vertex : G.Coloring α)
    (f : V → V → α) (hf : ∀ x y, f x y = f y x)
    (hinj : ∀ x, Set.InjOn (f x) (G.neighborSet x))
    (hinc : ∀ {x y : V}, G.Adj x y → vertex x ≠ f x y) : Total G α where
  vertex := vertex
  edge := Coloring.mk (fun e => Sym2.lift ⟨f, hf⟩ e.val) (by
    rintro ⟨e, he⟩ ⟨e', he'⟩ h
    obtain ⟨hne, v, hv, hv'⟩ := lineGraph_adj_iff_exists.mp h
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
    obtain ⟨w', rfl⟩ := Sym2.mem_iff_exists.mp hv'
    intro h'
    have hw : w = w' := hinj v he he' h'
    subst w'
    exact hne rfl)
  incident := hinc

theorem Total.colors_ofNeighbors (G : SimpleGraph V) (vertex : G.Coloring α)
    (f : V → V → α) (hf : ∀ x y, f x y = f y x)
    (hinj : ∀ x, Set.InjOn (f x) (G.neighborSet x))
    (hinc : ∀ {x y : V}, G.Adj x y → vertex x ≠ f x y) (x : V) :
    (Total.ofNeighbors G vertex f hf hinj hinc).colors x =
      insert (vertex x) (f x '' G.neighborSet x) := by
  ext a
  constructor
  · rintro ⟨_ | ⟨y, hy⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨y, hy, rfl⟩
  · rintro (rfl | ⟨y, hy, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some ⟨y, hy⟩, rfl⟩

def cycleEdge {k : ℕ} (i j : Fin (N k)) : Fin 4 :=
  if j = i+1 then forwardColor i.val else if i = j+1 then forwardColor j.val else 0

theorem cycleEdge_next {k : ℕ} (i : Fin (N k)) :
    cycleEdge i (i+1) = forwardColor i.val := by simp [cycleEdge]

theorem cycleEdge_prev {k : ℕ} (i : Fin (N k)) :
    cycleEdge i (i-1) = forwardColor (i-1).val := by
  simp [cycleEdge, cyclic_prev_ne_next]

theorem cycleEdge_symm {k : ℕ} (i j : Fin (N k)) : cycleEdge i j = cycleEdge j i := by
  have h : ¬ (j = i+1 ∧ i = j+1) := by
    rintro ⟨h₁, h₂⟩
    exact cyclic_prev_ne_next i ((sub_eq_iff_eq_add.mpr h₂).trans h₁)
  unfold cycleEdge
  split_ifs <;> tauto

theorem cycleNeighbors {k : ℕ} (i : Fin (N k)) :
    (cycleGraph (N k)).neighborSet i = {i-1, i+1} := by
  exact @cycleGraph_neighborSet (2*k+1) i

def cycleVertices (k : ℕ) : (cycleGraph (N k)).Coloring (Fin 4) :=
  Coloring.mk (fun i => vertexColor i.val) (by
    intro i j h
    rcases cycleAdj.mp h with rfl | rfl
    · exact next_vertexColor _
    · exact (next_vertexColor _).symm)

theorem cycleEdge_inj {k : ℕ} (i : Fin (N k)) :
    Set.InjOn (cycleEdge i) ((cycleGraph (N k)).neighborSet i) := by
    intro j hj l hl h
    rw [cycleNeighbors] at hj hl
    obtain rfl | rfl := hj <;> obtain rfl | rfl := hl
    · rfl
    · rw [cycleEdge_prev, cycleEdge_next] at h
      exact ((template_colors i).2.2.1 h).elim
    · rw [cycleEdge_next, cycleEdge_prev] at h
      exact ((template_colors i).2.2.1 h.symm).elim
    · rfl

theorem cycleEdge_inc {k : ℕ} {i j : Fin (N k)} (h : (cycleGraph (N k)).Adj i j) :
    cycleVertices k i ≠ cycleEdge i j := by
    have h' : j ∈ (cycleGraph (N k)).neighborSet i := h
    rw [cycleNeighbors] at h'
    obtain rfl | rfl := h'
    · exact (cycleEdge_prev i).symm ▸ (template_colors i).1
    · exact (cycleEdge_next i).symm ▸ (template_colors i).2.1

def oddCycleTotal (k : ℕ) : Total (cycleGraph (N k)) (Fin 4) :=
  Total.ofNeighbors _ (cycleVertices k) cycleEdge cycleEdge_symm cycleEdge_inj cycleEdge_inc

theorem oddCycleTotal_colors {k : ℕ} (i : Fin (N k)) :
    (oddCycleTotal k).colors i = ({missingColor i.val} : Set (Fin 4))ᶜ := by
  rw [oddCycleTotal, Total.colors_ofNeighbors, cycleNeighbors, Set.image_pair,
    cycleEdge_prev, cycleEdge_next]
  exact (template_colors i).2.2.2.1

theorem oddCycleTotal_avd {k : ℕ} (hk : 0 < k) : (oddCycleTotal k).AVD := by
  intro i j h he
  rw [oddCycleTotal_colors, oddCycleTotal_colors] at he
  have hm : missingColor i.val = missingColor j.val :=
    Set.singleton_injective (compl_injective he)
  rcases cycleAdj.mp h with rfl | rfl
  · exact next_missingColor hk i hm
  · exact next_missingColor hk j hm.symm

theorem cyclic_double_injective {k : ℕ} :
    Function.Injective (fun i : Fin (N k) => i+i) := by
  intro i j h
  have he : (i+i).val = (j+j).val := congrArg Fin.val h
  rw [Fin.val_add_eq_ite, Fin.val_add_eq_ite] at he
  apply Fin.ext
  have := i.isLt
  have := j.isLt
  split_ifs at he <;> simp only [N] at * <;> omega

theorem cyclic_deleted_row {k : ℕ} (i : Fin (N k)) :
    (fun j => i+j) '' ({i}ᶜ : Set (Fin (N k))) = {i+i}ᶜ := by
  ext j
  constructor
  · rintro ⟨a, ha, rfl⟩
    intro (h : i+a = i+i)
    exact ha (Set.mem_singleton_iff.mpr (add_left_cancel h))
  · intro hj
    refine ⟨j-i, ?_, by abel_nf⟩
    intro ha
    have he := Set.mem_singleton_iff.mp ha
    apply hj
    have : j = i+i := by calc
      j = i + (j-i) := by abel_nf
      _ = i+i := by rw [he]
    exact this

theorem cyclic_deleted_col {k : ℕ} (i : Fin (N k)) :
    (fun j => j+i) '' ({i}ᶜ : Set (Fin (N k))) = {i+i}ᶜ := by
  simpa only [add_comm] using cyclic_deleted_row i

theorem cyclic_full_row {k : ℕ} (i : Fin (N k)) :
    Set.range (fun j => i+j) = Set.univ := by
  apply Set.range_eq_univ.mpr
  intro j
  exact ⟨j-i, by abel_nf⟩

end OddLexCycle
