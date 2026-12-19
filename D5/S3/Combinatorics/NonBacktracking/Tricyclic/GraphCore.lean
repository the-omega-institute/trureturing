/- GID: D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore
   generality: S
   mirror-B: D5/B/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The actual suppressed core of a tricyclic simple graph occurs in the certified table. -/

import D5.S3.Combinatorics.NonBacktracking.ExpandedChain.CoreExpansion
import D5.S3.Combinatorics.NonBacktracking.ExpandedChain.SuppressedMetric
import D5.S3.Combinatorics.NonBacktracking.Tricyclic.Classification
import D5.S3.Combinatorics.NonBacktracking.Tricyclic.DartQuadratic
import D5.S3.Combinatorics.NonBacktracking.Tricyclic.Lengths

/-! Degree-two suppression gives actual core darts and edges. Classifying the endpoint
multiset identifies these edges with row slots, including the possible orientation flip
on each slot. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.NonBacktracking.Tricyclic

open ExpandedChain
open scoped BigOperators

private def flip (b : Bool) (k : Fin 2) : Fin 2 := if b then 1 - k else k

private theorem flip_flip (b : Bool) (k : Fin 2) : flip b (flip b k) = k := by
  cases b <;> fin_cases k <;> decide

private theorem flip_reverse (b : Bool) (k : Fin 2) :
    flip b (1 - k) = 1 - flip b k := by
  cases b <;> fin_cases k <;> decide

private def flipEquiv {E : Type*} (b : E → Bool) : E × Fin 2 ≃ E × Fin 2 where
  toFun p := (p.1, flip (b p.1) p.2)
  invFun p := (p.1, flip (b p.1) p.2)
  left_inv p := Prod.ext rfl (flip_flip (b p.1) p.2)
  right_inv p := Prod.ext rfl (flip_flip (b p.1) p.2)

private theorem dart_coords (c : Core) (e : Edge c) (k : Fin 2) :
    dartEdge c (dart c e k) = e ∧ orientation c (dart c e k) = k := by
  have h := (dartEquiv c).left_inv (e, k)
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

private theorem reverse_dart (c : Core) (e : Edge c) (k : Fin 2) :
    reverse c (dart c e k) = dart c e (1 - k) := by
  simp [reverse, (dart_coords c e k).1, (dart_coords c e k).2]

/-- The tail of a labeled dart is the corresponding endpoint of its edge. -/
theorem tail_dart (c : Core) (e : Edge c) (k : Fin 2) :
    tail c (dart c e k) = if k = 0 then (ends c e).1 else (ends c e).2 := by
  simp [tail, (dart_coords c e k).1, (dart_coords c e k).2]

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (hc : G.Connected) (hd : ∀ v, 2 ≤ G.degree v) (hb : Nonempty (Suppression.Branch G))

/-- A labeling of the actual branch vertices and strands by a certified row. The
orientation flag says which of the original two strand directions is row direction zero. -/
structure CoreLabel (c : Core) where
  vertex : Suppression.Branch G ↪ Fin 4
  edge : Edge c ≃ Suppression.Edge G hc hd hb
  reversed : Edge c → Bool
  tail_eq (e : Edge c) (k : Fin 2) :
    vertex (Suppression.tail G (Suppression.orient G hc hd hb
      (edge e, if reversed e then 1 - k else k))) = tail c (dart c e k)

namespace CoreLabel

variable {G hc hd hb} {c : Core}

/-- The induced permutation from row darts to actual oriented strands. -/
noncomputable def strands (L : CoreLabel G hc hd hb c) : Dart c ≃ Suppression.Start G :=
  (dartEquiv c).symm.trans ((flipEquiv L.reversed).trans
    ((L.edge.prodCongr (Equiv.refl _)).trans (Suppression.orient G hc hd hb)))

/-- A row dart goes to the matched strand with the recorded orientation. -/
theorem strands_dart (L : CoreLabel G hc hd hb c) (e : Edge c) (k : Fin 2) :
    L.strands (dart c e k) =
      Suppression.orient G hc hd hb (L.edge e, if L.reversed e then 1 - k else k) := by
  change L.strands (dartEquiv c (e, k)) = _
  simp [strands, flipEquiv, flip]

theorem tail_strands (L : CoreLabel G hc hd hb c) (a : Dart c) :
    L.vertex (Suppression.tail G (L.strands a)) = tail c a := by
  obtain ⟨⟨e, k⟩, rfl⟩ := (dartEquiv c).surjective a
  exact (congrArg (fun i => L.vertex (Suppression.tail G i)) (L.strands_dart e k)).trans
    (L.tail_eq e k)

theorem reverse_strands (L : CoreLabel G hc hd hb c) (a : Dart c) :
    L.strands (reverse c a) = Suppression.reverse G hc hd hb (L.strands a) := by
  obtain ⟨⟨e, k⟩, rfl⟩ := (dartEquiv c).surjective a
  change L.strands (reverse c (dart c e k)) =
    Suppression.reverse G hc hd hb (L.strands (dart c e k))
  rw [reverse_dart, L.strands_dart, L.strands_dart, Suppression.orient_reverse]
  exact congrArg (fun o => Suppression.orient G hc hd hb (L.edge e, o))
    (flip_reverse (L.reversed e) k)

theorem head_strands (L : CoreLabel G hc hd hb c) (a : Dart c) :
    L.vertex (Suppression.head G hc hd hb (L.strands a)) = head c a := by
  rw [← Suppression.tail_reverse, ← L.reverse_strands]
  exact L.tail_strands _

/-- Lengths of the actual strands in row edge order. -/
noncomputable def lengths (L : CoreLabel G hc hd hb c) : Edge c → ℕ :=
  Suppression.edgeLength G hc hd hb ∘ L.edge

theorem total_lengths (L : CoreLabel G hc hd hb c) :
    total c L.lengths = G.edgeFinset.card := by
  rw [total, Suppression.sum_edgeLength G hc hd hb]
  exact L.edge.sum_comp (Suppression.edgeLength G hc hd hb)

private theorem endpoints_of_strand (L : CoreLabel G hc hd hb c) (e : Edge c) :
    let i := Suppression.orient G hc hd hb (L.edge e, 0)
    let p := (L.vertex (Suppression.tail G i), L.vertex (Suppression.head G hc hd hb i))
    ends c e = p ∨ ends c e = p.swap := by
  have h₀ := L.tail_eq e 0
  have h₁ := L.tail_eq e 1
  rw [tail_dart, ite_eq_left rfl] at h₀
  rw [tail_dart, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)] at h₁
  cases hr : L.reversed e
  · left
    exact Prod.ext (by simpa [hr] using h₀.symm)
      (by simpa [hr] using h₁.symm)
  · right
    exact Prod.ext (by simpa [hr] using h₀.symm)
      (by simpa [hr] using h₁.symm)

/-- Simplicity of the actual graph gives the loop and parallel-edge length restrictions. -/
theorem admissible_lengths (L : CoreLabel G hc hd hb c) : AdmissibleLengths c L.lengths := by
  refine ⟨fun e => Suppression.edgeLength_pos G hc hd hb (L.edge e), ?_, ?_⟩
  · intro e he
    apply Suppression.loop_length_ge_three
    apply L.vertex.injective
    rcases L.endpoints_of_strand e with h | h
    · simpa [h] using he
    · simpa [h, eq_comm] using he
  · intro e f hef he hf
    apply L.edge.injective
    apply Suppression.unit_parallel_eq G hc hd hb he hf
    rcases L.endpoints_of_strand e with he' | he' <;>
      rcases L.endpoints_of_strand f with hf' | hf' <;>
      rw [he', hf'] at hef
    · exact Or.inl ⟨L.vertex.injective (congrArg Prod.fst hef),
        L.vertex.injective (congrArg Prod.snd hef)⟩
    · exact Or.inr ⟨L.vertex.injective (congrArg Prod.fst hef),
        L.vertex.injective (congrArg Prod.snd hef)⟩
    · exact Or.inr ⟨L.vertex.injective (congrArg Prod.snd hef),
        L.vertex.injective (congrArg Prod.fst hef)⟩
    · exact Or.inl ⟨L.vertex.injective (congrArg Prod.snd hef),
        L.vertex.injective (congrArg Prod.fst hef)⟩

end CoreLabel

private def sortedPair (u v : Fin 4) : Fin 4 × Fin 4 := (min u v, max u v)

private theorem sortedPair_eq (u v : Fin 4) :
    sortedPair u v = (u, v) ∨ sortedPair u v = (v, u) := by
  rcases le_total u v with h | h
  · exact Or.inl (by simp [sortedPair, min_eq_left h, max_eq_right h])
  · exact Or.inr (by simp [sortedPair, min_eq_right h, max_eq_left h])

private theorem pair_eq_or_swap {u v x y : Fin 4}
    (h : sortedPair u v = sortedPair x y) :
    (u, v) = (x, y) ∨ (u, v) = (y, x) := by
  rcases sortedPair_eq u v with hu | hu <;>
    rcases sortedPair_eq x y with hx | hx <;> rw [hu, hx] at h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr (congrArg Prod.swap h)
  · exact Or.inl (congrArg Prod.swap h)

private theorem cut_has_two_colors (v : Fin 4) (mask : ℕ)
    (h₀ : 0 < mask) (h₁ : mask < 2 ^ (v.val + 1) - 1) :
    ∃ i j : Fin (v.val + 1), mask.testBit i.val ≠ mask.testBit j.val := by
  have check : ∀ (v : Fin 4) (m : Fin 16), 0 < m.val →
      m.val < 2 ^ (v.val + 1) - 1 →
      ∃ i j : Fin (v.val + 1), m.val.testBit i.val ≠ m.val.testBit j.val := by decide
  have h₂ : 2 ^ (v.val + 1) ≤ 16 := by fin_cases v <;> decide
  exact check v ⟨mask, by omega⟩ h₀ h₁

private theorem filter_ofFn_length {α : Type*} {n : ℕ} (f : Fin n → α) (p : α → Bool) :
    ((List.ofFn f).filter p).length = ∑ i, if p (f i) then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ, List.filter_cons]
    split <;> simp [ih, Nat.add_comm]

private def consEquiv {α : Type*} {l r : List α}
    (e : Fin l.length ≃ Fin r.length) (a : α) :
    Fin (a :: l).length ≃ Fin (a :: r).length :=
  (finSuccEquiv _).trans ((e.optionCongr).trans (finSuccEquiv _).symm)

private theorem perm_index_equiv {α : Type*} {l r : List α} (h : l.Perm r) :
    ∃ e : Fin l.length ≃ Fin r.length, ∀ i, l[i.val] = r[(e i).val] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | cons a h ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨consEquiv e a, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [consEquiv]
    · simpa [consEquiv] using he j
  | swap a b l =>
    refine ⟨Equiv.swap 0 1, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · refine Fin.cases ?_ (fun k => ?_) j
      · simp
      · have h₀ : k.succ.succ ≠ 0 := Fin.succ_ne_zero _
        have h₁ : k.succ.succ ≠ 1 := by
          intro h
          have h' := congrArg Fin.val h
          change k.val + 1 + 1 = 1 at h'
          omega
        simp [Equiv.swap_apply_of_ne_of_ne h₀ h₁]
  | trans h₁ h₂ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁
    obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i => (he₁ i).trans (he₂ (e₁ i))⟩

private theorem card_filter_equiv {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (p : B → Prop) [DecidablePred p] :
    (Finset.univ.filter fun a => p (e a)).card = (Finset.univ.filter p).card := by
  simp only [Finset.card_filter]
  exact e.sum_comp (fun b => if p b then 1 else 0)

section Classification

local notation "O" => Suppression.orient G hc hd hb
local notation "T" => Suppression.tail G
local notation "H" => Suppression.head G hc hd hb

private theorem orient_one (e : Suppression.Edge G hc hd hb) : T (O (e, 1)) = H (O (e, 0)) :=
  rfl

private theorem endpoint_conditions (v : Fin 4) (b : Suppression.Branch G ≃ Fin (v.val + 1))
    (s : Fin (Fintype.card (Suppression.Edge G hc hd hb)) ≃ Suppression.Edge G hc hd hb) :
    let b₄ := fun u => Fin.castLE (Nat.succ_le_of_lt v.isLt) (b u)
    let p := fun j => sortedPair (b₄ (T (O (s j, 0)))) (b₄ (H (O (s j, 0))))
    coreConditions v (List.ofFn p) = true := by
  classical
  intro b₄ p
  have hp (j) :
      p j = (b₄ (T (O (s j, 0))), b₄ (H (O (s j, 0)))) ∨
      p j = (b₄ (H (O (s j, 0))), b₄ (T (O (s j, 0)))) := sortedPair_eq _ _
  unfold coreConditions
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    have bound (w : Fin (v.val + 1)) : Fin.castLE (Nat.succ_le_of_lt v.isLt) w ≤ v :=
      Nat.le_of_lt_succ w.isLt
    rcases hp j with h | h <;> rw [h] <;> exact ⟨bound _, bound _⟩
  · intro k hk
    let w : Fin (v.val + 1) := ⟨k, List.mem_range.mp hk⟩
    let u := b.symm w
    have hlabel (i : Suppression.Start G) : (b (T i)).val = k ↔ T i = u := by
      change (b (T i)).val = w.val ↔ T i = b.symm w
      rw [← Fin.ext_iff]
      exact b.eq_symm_apply.symm
    simp only [filter_ofFn_length, decide_eq_true_eq, ← Finset.sum_add_distrib]
    have heq (j) :
        (if (p j).1.val = k then 1 else 0) + (if (p j).2.val = k then 1 else 0) =
          ∑ o : Fin 2, if T (O (s j, o)) = u then 1 else 0 := by
      rw [Fin.sum_univ_two]
      rcases hp j with h | h <;> rw [h]
      · simp only [b₄, Fin.val_castLE, ← orient_one G hc hd hb (s j), hlabel]
      · simp only [b₄, Fin.val_castLE, ← orient_one G hc hd hb (s j), hlabel]
        exact Nat.add_comm _ _
    simp_rw [heq]
    rw [s.sum_comp (fun e => ∑ o : Fin 2, if T (O (e, o)) = u then (1 : ℕ) else 0),
      ← Fintype.sum_prod_type (fun p : Suppression.Edge G hc hd hb × Fin 2 =>
        if T (O p) = u then (1 : ℕ) else 0),
      Equiv.sum_comp O (fun i => if T i = u then (1 : ℕ) else 0),
      ← Finset.card_filter, Suppression.card_outgoing G u]
    exact u.property
  · intro mask hm
    obtain ⟨j, hj, hj'⟩ := List.mem_range'.mp hm
    obtain ⟨a, a', hne⟩ := cut_has_two_colors v mask (by omega) (by omega)
    obtain ⟨e, he⟩ := Suppression.core_crosses_cut G hc hd hb
      (fun u => mask.testBit (b u).val) (b.symm a) (b.symm a') (by simpa using hne)
    obtain ⟨j', rfl⟩ := s.surjective e
    apply List.any_eq_true.mpr
    refine ⟨p j', List.mem_ofFn.mpr ⟨j', rfl⟩, ?_⟩
    rcases hp j' with h | h <;> rw [h]
    · simpa [b₄] using he
    · simpa [b₄] using he.symm

/-- The actual suppression of a connected simple graph with excess two and minimum
degree two has a representation in the certified core table. -/
theorem exists_coreLabel
    (hm : G.edgeFinset.card = Fintype.card V + 2) :
    ∃ c : Core, Nonempty (CoreLabel G hc hd hb c) := by
  classical
  have hbnd := Suppression.branch_card_bounds G hd (by omega : Fintype.card V < G.edgeFinset.card)
  have hcard := Suppression.core_card_balance G hc hd hb
  let v : Fin 4 := ⟨Fintype.card (Suppression.Branch G) - 1, by omega⟩
  let b : Suppression.Branch G ≃ Fin (v.val + 1) := Fintype.equivFinOfCardEq (by
    change _ = Fintype.card (Suppression.Branch G) - 1 + 1
    omega)
  let bv : Suppression.Branch G ↪ Fin 4 := b.toEmbedding.trans (Fin.castLEEmb (Nat.succ_le_of_lt v.isLt))
  let s := (Fintype.equivFin (Suppression.Edge G hc hd hb)).symm
  let p := fun j => sortedPair (bv (T (O (s j, 0)))) (bv (H (O (s j, 0))))
  obtain ⟨c, σ, hperm⟩ := classified_endpoints v (List.ofFn p)
    (by
      intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact (min_le_left _ _).trans (le_max_left _ _))
    (by
      rw [List.length_ofFn]
      change _ = Fintype.card (Suppression.Branch G) - 1 + 3
      omega)
    (endpoint_conditions G hc hd hb v b s)
  obtain ⟨f, hf⟩ := perm_index_equiv hperm
  let f₁ : Edge c ≃ Fin (((endpoints c).toList.map (relabelEdge σ)).length) :=
    finCongr (by simp)
  let f₂ : Fin (List.ofFn p).length ≃ Fin (Fintype.card (Suppression.Edge G hc hd hb)) :=
    finCongr List.length_ofFn
  let e := ((f₁.trans f).trans f₂).trans s
  have hends (a : Edge c) :
      (σ (ends c a).1, σ (ends c a).2) = (bv (T (O (e a, 0))), bv (H (O (e a, 0)))) ∨
      (σ (ends c a).1, σ (ends c a).2) = (bv (H (O (e a, 0))), bv (T (O (e a, 0)))) := by
    apply pair_eq_or_swap
    have h := hf (f₁ a)
    simp only [List.getElem_map, Array.getElem_toList, List.getElem_ofFn] at h
    exact h
  have aligned (a : Edge c) : ∃ r : Bool,
      (bv (T (O (e a, flip r 0))), bv (T (O (e a, flip r 1)))) =
        (σ (ends c a).1, σ (ends c a).2) := by
    rcases hends a with h | h
    · refine ⟨false, ?_⟩
      change (bv (T (O (e a, 0))), bv (T (O (e a, 1)))) = _
      rw [orient_one]
      exact h.symm
    · refine ⟨true, ?_⟩
      change (bv (T (O (e a, 1))), bv (T (O (e a, 0)))) = _
      rw [orient_one]
      exact h.symm
  let r : Edge c → Bool := fun a => Classical.choose (aligned a)
  refine ⟨c, ⟨⟨bv.trans σ.symm.toEmbedding, e, r, ?_⟩⟩⟩
  intro a k
  have hAlign := Classical.choose_spec (aligned a)
  rw [tail_dart]
  apply σ.injective
  fin_cases k
  · simpa [r, flip] using congrArg Prod.fst hAlign
  · simpa [r, flip] using congrArg Prod.snd hAlign

end Classification

namespace CoreLabel

variable {G hc hd hb}

private def reorder {c : Core} (L : CoreLabel G hc hd hb c)
    (σ : Equiv.Perm (Edge c)) (hσ : ∀ e, ends c (σ e) = ends c e) : CoreLabel G hc hd hb c where
  vertex := L.vertex
  edge := σ.trans L.edge
  reversed := L.reversed ∘ σ
  tail_eq e k := by
    have h := L.tail_eq (σ e) k
    rw [tail_dart, hσ, ← tail_dart] at h
    exact h

end CoreLabel

/-- The certified row can be labeled so the possible unit length in each parallel
class is assigned to its first edge. -/
theorem exists_normalized_coreLabel
    (hm : G.edgeFinset.card = Fintype.card V + 2) :
    ∃ (c : Core) (L : CoreLabel G hc hd hb c), ∀ e, base c e ≤ L.lengths e := by
  obtain ⟨c, ⟨L⟩⟩ := exists_coreLabel G hc hd hb hm
  obtain ⟨σ, hσ, hbase, _, _⟩ := normalize_lengths c L.lengths L.admissible_lengths
  exact ⟨c, L.reorder σ hσ, hbase⟩

namespace CoreLabel

variable {G hc hd hb} {c : Core} [DecidableEq V]

local notation "Q" => Suppression.coreTransition G hc hd hb
local notation "O" => Suppression.orient G hc hd hb
local notation "x" => Suppression.edgeLength G hc hd hb

omit [DecidableEq V] in
private theorem degree_vertex (L : CoreLabel G hc hd hb c) (u : Suppression.Branch G) :
    degree c (L.vertex u) = G.degree u.val := by
  classical
  unfold degree
  simp_rw [← L.tail_strands, L.vertex.injective.eq_iff]
  exact (card_filter_equiv L.strands (fun i => Suppression.tail G i = u)).trans
    (Suppression.card_outgoing G u)

/-- Row and actual core entries agree with rows indexed by incoming darts and columns
by their successors. -/
theorem transition_strands (L : CoreLabel G hc hd hb c) (a b : Dart c) :
    Q (L.strands a) (L.strands b) = (transition c a b : ℝ) := by
  have hadj : Suppression.head G hc hd hb (L.strands a) = Suppression.tail G (L.strands b) ↔
      head c a = tail c b := by
    rw [← L.head_strands, ← L.tail_strands, L.vertex.injective.eq_iff]
  simp only [Suppression.coreTransition, transition, ← L.reverse_strands,
    L.strands.injective.ne_iff, ← L.degree_vertex, L.head_strands, hadj]
  split <;> push_cast <;> rfl

private theorem poisson_matrix_strands (L : CoreLabel G hc hd hb c) :
    (1 - Q + uniform).submatrix L.strands L.strands = (fundamental c).map (Rat.castHom ℝ) := by
  have hcard := Fintype.card_congr L.strands
  rw [fundamental_cast]
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply,
    Matrix.map_apply, L.transition_strands, uniform, ← hcard,
    Matrix.one_apply, L.strands.injective.eq_iff]
  rfl

/-- Relabeling the actual fundamental inverse yields the certified real inverse. -/
theorem fundamental_strands (L : CoreLabel G hc hd hb c) :
    (ExpandedChain.fundamental Q).submatrix L.strands L.strands =
      (inverseWitness c).map (Rat.castHom ℝ) := by
  let A : Matrix (Suppression.Start G) (Suppression.Start G) ℝ := 1 - Q + uniform
  let Z := (inverseWitness c).map (Rat.castHom ℝ)
  have hrow : A.submatrix L.strands L.strands * Z = 1 := by
    rw [L.poisson_matrix_strands, ← Matrix.map_mul, fundamental_mul_inverseWitness, Matrix.map_one]
    all_goals simp
  have hrep : Z = (Z.submatrix L.strands.symm L.strands.symm).submatrix L.strands L.strands := by
    ext a b
    simp
  rw [hrep, Matrix.submatrix_mul_equiv] at hrow
  have hactual : A * Z.submatrix L.strands.symm L.strands.symm = 1 := by
    ext a b
    obtain ⟨i, rfl⟩ := L.strands.surjective a
    obtain ⟨j, rfl⟩ := L.strands.surjective b
    have h := congrFun (congrFun hrow i) j
    simpa only [Matrix.submatrix_apply, Matrix.one_apply, L.strands.injective.eq_iff] using h
  change (A⁻¹).submatrix L.strands L.strands = Z
  rw [Matrix.inv_eq_right_inv hactual]
  exact hrep.symm

private theorem interaction_strands (L : CoreLabel G hc hd hb c) (a b : Dart c) :
    interaction Q (L.strands a) (L.strands b) = ((resistance (inverseWitness c) a b : ℚ) : ℝ) := by
  have entry (i j : Dart c) :
      ExpandedChain.fundamental Q (L.strands i) (L.strands j) = (inverseWitness c i j : ℝ) :=
    congrFun (congrFun L.fundamental_strands i) j
  unfold interaction resistance
  push_cast
  simp only [entry]

private theorem square_strands (L : CoreLabel G hc hd hb c) (e : Edge c) :
    edgeSquare Q O (L.edge e) = (A c e : ℝ) := by
  rw [diagonal_resistance]
  push_cast
  rw [← L.interaction_strands, L.strands_dart, L.strands_dart]
  unfold edgeSquare
  cases L.reversed e
  · rfl
  · change 1 + interaction Q (O (L.edge e, 0)) (O (L.edge e, 1)) =
      1 + interaction Q (O (L.edge e, 1)) (O (L.edge e, 0))
    rw [interaction_symm Q (O (L.edge e, 0)) (O (L.edge e, 1))]

private theorem pair_strands (L : CoreLabel G hc hd hb c) (e f : Edge c) (hef : e ≠ f) :
    edgePair Q O (L.edge e) (L.edge f) = (B c e f : ℝ) := by
  rw [offDiagonal_resistance c e f hef]
  push_cast
  simp_rw [← L.interaction_strands, L.strands_dart]
  unfold edgePair
  let swapDir (i : Edge c) : Equiv.Perm (Fin 2) :=
    Function.Involutive.toPerm (flip (L.reversed i)) (flip_flip (L.reversed i))
  change (∑ o : Fin 2, ∑ p : Fin 2, interaction Q (O (L.edge e, o)) (O (L.edge f, p))) =
    ∑ o : Fin 2, ∑ p : Fin 2, interaction Q (O (L.edge e, swapDir e o))
      (O (L.edge f, swapDir f p))
  rw [← Equiv.sum_comp (swapDir e) (fun o => ∑ p : Fin 2,
    interaction Q (O (L.edge e, o)) (O (L.edge f, p)))]
  exact Finset.sum_congr rfl fun o _ => (Equiv.sum_comp (swapDir f)
    (fun p => interaction Q (O (L.edge e, swapDir e o)) (O (L.edge f, p)))).symm

/-- The real suppressed quadratic is exactly the cast of the certified rational
numerator, with the original graph's strand lengths in row order. -/
theorem edgeQuadratic_strands (L : CoreLabel G hc hd hb c) :
    edgeQuadratic Q O (fun e => x e) = (lengthValue c L.lengths : ℝ) := by
  unfold edgeQuadratic lengthValue W
  push_cast
  let term (e f : Suppression.Edge G hc hd hb) : ℝ :=
    (if e = f then 2 * edgeSquare Q O e else edgePair Q O e f) * x e * x f
  change (∑ e, ∑ f, term e f) / 2 = _
  rw [← L.edge.sum_comp (fun e => ∑ f, term e f)]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← L.edge.sum_comp (term (L.edge e))]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases h : e = f
  · subst f
    simp [term, coefficient, L.square_strands, lengths]
  · simp [term, coefficient, L.edge.injective.ne h, h, L.pair_strands e f h, lengths]

/-- The original simple graph's dart Kemeny metric is the row numerator divided
by twice its edge count, with the first-hit correction of one half. -/
theorem dartKemeny_eq (L : CoreLabel G hc hd hb c) :
    dartKemeny G + 1 / 2 = (lengthValue c L.lengths : ℝ) / (2 * (G.edgeFinset.card : ℝ)) := by
  rw [Suppression.dart_kemeny_suppressed G hc hd hb, L.edgeQuadratic_strands]

end CoreLabel

end D5.S3.Combinatorics.NonBacktracking.Tricyclic
