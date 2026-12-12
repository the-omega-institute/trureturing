/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/EventCuts
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/EventCuts
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Data.Finset.Sort]
   utility: none
   digest: Even entry and exit cuts give a triangular cut profile at any order. -/

/-
admission_basis: escape-witness
Direct frozen dependencies: none.
proof_shape and live content
Coloring.exists_cut_profile ranks tied events and bounds the symmetric difference by injections into intervening ranks.
Coloring.exists_actual_even_cut_profile retains the cut vertices and the number of edges inside each cut.
The mathematical source is Lin, arXiv:2612.05310v1, §§1–3. The Lean proof is repository-derived.
-/

import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.Coloring
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Prod.Lex.Basic

/-! Even event cuts of a coloring give a cut profile with triangular capacity bounds. -/

set_option autoImplicit false

namespace IntervalColoring
open Finset
open scoped BigOperators

private structure Event (n : ℕ) where
  vertex : Vertex n
  isExit : Bool
  deriving DecidableEq

variable {n span : ℕ}

private def eventEquiv : Event n ≃ Vertex n × Bool where
  toFun e := (e.vertex, e.isExit)
  invFun e := ⟨e.1, e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : Fintype (Event n) := Fintype.ofEquiv (Vertex n × Bool) eventEquiv.symm

private lemma event_card : Fintype.card (Event n) = 2 * n := by
  rw [Fintype.card_congr eventEquiv, Fintype.card_prod]
  simp [Vertex, Nat.mul_comm]

variable (G : Coloring n span)

/-- The two events of an empty spectrum are placed after the last color. -/
private def time (e : Event n) : ℕ :=
  if G.first e.vertex < G.stop e.vertex then
    if e.isExit then G.stop e.vertex else G.first e.vertex
  else
    if e.isExit then span + 2 else span + 1

private lemma time_entry_lt_exit (v : Vertex n) : time G ⟨v, false⟩ < time G ⟨v, true⟩ := by
  unfold time
  split <;> simp_all

-- The second component uniquely orders simultaneous events.
private def key (e : Event n) : ℕ ×ₗ ℕ :=
  toLex (time G e, 2 * e.vertex.val + e.isExit.toNat)

private lemma key_injective : Function.Injective (key G) := by
  rintro ⟨u, a⟩ ⟨v, b⟩ h
  have hindex := congrArg (fun k : ℕ ×ₗ ℕ => (ofLex k).2) h
  change 2 * u.val + a.toNat = 2 * v.val + b.toNat at hindex
  have ha : a.toNat ≤ 1 := by cases a <;> decide
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  have huv : u = v := Fin.ext (by omega)
  have hab : a = b := by
    have hh : a.toNat = b.toNat := by omega
    cases a <;> cases b <;> simp_all
  cases huv
  cases hab
  rfl

private noncomputable def rank : Event n ≃ Fin (2 * n) :=
  letI := LinearOrder.lift' (key G) (key_injective G)
  (Fintype.orderIsoFinOfCardEq (Event n) event_card).symm.toEquiv

private lemma time_le_of_rank_le {e f : Event n} (h : rank G e ≤ rank G f) :
    time G e ≤ time G f := by
  let _ := LinearOrder.lift' (key G) (key_injective G)
  have hk : key G e ≤ key G f :=
    (Fintype.orderIsoFinOfCardEq (Event n) event_card).symm.le_iff_le.mp h
  rcases Prod.Lex.toLex_le_toLex.mp hk with hl | ⟨heq, _⟩
  · exact hl.le
  · exact heq.le

private lemma rank_entry_lt_exit (v : Vertex n) :
    (rank G ⟨v, false⟩).val < (rank G ⟨v, true⟩).val := by
  have ht := time_entry_lt_exit G v
  by_contra! hr
  exact (not_le_of_gt ht) (time_le_of_rank_le G (show rank G ⟨v, true⟩ ≤ rank G ⟨v, false⟩ from hr))

private noncomputable def entered (k : ℕ) : Finset (Vertex n) :=
  univ.filter fun v => (rank G ⟨v, false⟩).val < k

private noncomputable def exited (k : ℕ) : Finset (Vertex n) :=
  univ.filter fun v => (rank G ⟨v, true⟩).val < k

private noncomputable def atCut (k : ℕ) : Finset (Vertex n) := entered G k \ exited G k

private lemma mem_atCut (v : Vertex n) (k : ℕ) :
    v ∈ atCut G k ↔ (rank G ⟨v, false⟩).val < k ∧ k ≤ (rank G ⟨v, true⟩).val := by
  simp [atCut, entered, exited]

private lemma exited_subset_entered (k : ℕ) : exited G k ⊆ entered G k := by
  intro v hv
  simp only [exited, mem_filter, mem_univ, true_and] at hv
  simp only [entered, mem_filter, mem_univ, true_and]
  exact (rank_entry_lt_exit G v).trans hv

private lemma prefix_card (k : ℕ) (hk : k ≤ 2 * n) :
    (entered G k).card + (exited G k).card = k := by
  let P : Finset (Event n) := univ.filter fun e => (rank G e).val < k
  have hcard : P.card = k := by
    have hm : P.map (rank G).toEmbedding =
        (univ : Finset (Fin (2 * n))).filter (fun i => i.val < k) := by
      ext i
      constructor
      · intro hi
        obtain ⟨e, he, h⟩ := mem_map.mp hi
        subst i
        apply mem_filter.mpr
        refine ⟨mem_univ _, ?_⟩
        change (rank G e).val < k
        exact (mem_filter.mp he).2
      · intro hi
        refine mem_map.mpr ⟨(rank G).symm i, ?_, (rank G).apply_symm_apply i⟩
        simpa only [P, mem_filter, mem_univ, true_and, Equiv.apply_symm_apply] using hi
    rw [← Finset.card_map (rank G).toEmbedding (s := P), hm, Fin.card_filter_val_lt,
      min_eq_right hk]
  let attach (b : Bool) : Vertex n ↪ Event n :=
    ⟨fun v => ⟨v, b⟩, fun _ _ h => congrArg Event.vertex h⟩
  have attach_apply (b : Bool) (v : Vertex n) : attach b v = ⟨v, b⟩ := rfl
  have hs₁ : P.filter (fun e => e.isExit = false) = (entered G k).map (attach false) := by
    ext e
    rcases e with ⟨v, b⟩
    cases b <;> simp [P, entered, attach_apply, Finset.mem_map]
  have hs₂ : P.filter (fun e => ¬ e.isExit = false) = (exited G k).map (attach true) := by
    ext e
    rcases e with ⟨v, b⟩
    cases b <;> simp [P, exited, attach_apply, Finset.mem_map]
  have hs := Finset.card_filter_add_card_filter_not (s := P) (fun e => e.isExit = false)
  rwa [hs₁, hs₂, Finset.card_map, Finset.card_map, hcard] at hs

private lemma active_cut_card (k : ℕ) (hk : k ≤ 2 * n) :
    (atCut G k).card + 2 * (exited G k).card = k := by
  have h1 := prefix_card G k hk
  have h2 := Finset.card_sdiff_add_card_eq_card (exited_subset_entered G k)
  change (atCut G k).card + (exited G k).card = (entered G k).card at h2
  omega

private noncomputable def beforeColor (t : ℕ) : ℕ :=
  ((univ : Finset (Fin (2 * n))).filter fun i => time G ((rank G).symm i) ≤ t).card

private lemma beforeColor_le (t : ℕ) : beforeColor G t ≤ 2 * n := by
  simpa [beforeColor] using
    (Finset.card_filter_le (univ : Finset (Fin (2 * n))) (fun i => time G ((rank G).symm i) ≤ t))

private lemma rank_lt_beforeColor (t : ℕ) (e : Event n) :
    (rank G e).val < beforeColor G t ↔ time G e ≤ t := by
  have h := Fin.lt_card_filter_univ_iff_apply_of_imp (j := rank G e)
    (fun i => time G ((rank G).symm i) ≤ t) (by
      intro i j hji hi
      apply le_trans (time_le_of_rank_le G (e := (rank G).symm j) (f := (rank G).symm i) ?_) hi
      simpa only [Equiv.apply_symm_apply] using hji)
  simpa only [beforeColor, Equiv.symm_apply_apply] using h

private lemma atCut_beforeColor (t : ℕ) (ht : t ≤ span) :
    atCut G (beforeColor G t) = G.active t := by
  ext v
  rw [mem_atCut, G.mem_active, ← not_lt, rank_lt_beforeColor, rank_lt_beforeColor]
  unfold time
  split
  · simp
  · simp_all
    omega

private noncomputable def coord (t : Fin span) : ℕ := beforeColor G (t.val + 1) / 2

private lemma beforeColor_eq (t : Fin span) : beforeColor G (t.val + 1) = 2 * coord G t := by
  have ht : t.val + 1 ≤ span := t.isLt
  have h := active_cut_card G (beforeColor G (t.val + 1)) (beforeColor_le G _)
  rw [atCut_beforeColor G _ ht, G.active_card] at h
  unfold coord
  omega

private lemma atCut_coord (t : Fin span) : atCut G (2 * coord G t) = G.active (t.val + 1) := by
  rw [← beforeColor_eq, atCut_beforeColor G _ t.isLt]

private lemma active_positive (t : Fin span) : 0 < (G.active (t.val + 1)).card := by
  obtain ⟨e, he, hc⟩ := G.covers (t.val + 1) (by omega) t.isLt
  exact Finset.card_pos.mpr ⟨e.1, mem_biUnion.mpr
    ⟨e, mem_filter.mpr ⟨he, hc⟩, by simp [ends]⟩⟩

private lemma coord_bounds (t : Fin span) : 1 ≤ coord G t ∧ coord G t < n := by
  have hc := beforeColor_le G (t.val + 1)
  rw [beforeColor_eq] at hc
  have hl : atCut G 0 = ∅ := by ext v; simp [mem_atCut]
  have hr : atCut G (2 * n) = ∅ := by
    ext v
    have := (rank G ⟨v, true⟩).isLt
    simp [mem_atCut, show ¬ 2 * n ≤ (rank G ⟨v, true⟩).val by omega]
  have hp := active_positive G t
  rw [← atCut_coord] at hp
  constructor
  · by_contra! h
    rw [show 2 * coord G t = 0 by omega, hl] at hp
    simp at hp
  · by_contra! h
    rw [show 2 * coord G t = 2 * n by omega, hr] at hp
    simp at hp

/-- Every vertex that changes membership uses a distinct event in the intervening ranks. -/
private lemma cut_distance_le (k l : ℕ) (hkl : k ≤ l) :
    (atCut G k \ atCut G l).card + (atCut G l \ atCut G k).card ≤ l - k := by
  let A := atCut G k
  let B := atCut G l
  let changes := (A \ B) ∪ (B \ A)
  let changeEvent (v : Vertex n) : Event n := ⟨v, decide (v ∈ A)⟩
  have hchange : changes.card ≤ (Ico k l).card := by
    apply Finset.card_le_card_of_injOn (fun v => (rank G (changeEvent v)).val)
    · intro v hv
      change v ∈ changes at hv
      rcases mem_union.mp hv with he | he
      · obtain ⟨ha, hb⟩ := mem_sdiff.mp he
        change v ∈ atCut G k at ha
        change v ∉ atCut G l at hb
        rw [mem_atCut] at ha hb
        change (rank G ⟨v, decide (v ∈ A)⟩).val ∈ Ico k l
        rw [decide_eq_true (show v ∈ A from (mem_sdiff.mp he).1), mem_Ico]
        omega
      · obtain ⟨hb, ha⟩ := mem_sdiff.mp he
        change v ∈ atCut G l at hb
        change v ∉ atCut G k at ha
        rw [mem_atCut] at ha hb
        change (rank G ⟨v, decide (v ∈ A)⟩).val ∈ Ico k l
        rw [decide_eq_false (show v ∉ A from (mem_sdiff.mp he).2), mem_Ico]
        omega
    · intro u _ v _ h
      exact congrArg Event.vertex ((rank G).injective (Fin.ext h))
  have hd : Disjoint (A \ B) (B \ A) := by
    simp only [Finset.disjoint_left, mem_sdiff]
    exact fun _ hu hv => hu.2 hv.1
  rwa [Finset.card_union_of_disjoint hd, Nat.card_Ico] at hchange

private lemma cut_shape (x : ℕ) (hx : x ≤ n) :
    ∃ b : ℕ, (atCut G (2*x)).card = 2*b ∧ b ≤ x ∧ x+b ≤ n := by
  have hp := prefix_card G (2*x) (by omega)
  have hi := active_cut_card G (2*x) (by omega)
  have ha : (entered G (2*x)).card ≤ n := by simpa using (card_le_univ (entered G (2*x)))
  refine ⟨x - (exited G (2*x)).card, ?_, ?_, ?_⟩ <;> omega

private lemma even_cut_distance_le (x : ℕ) (t : Fin span) :
    (atCut G (2 * x) \ G.active (t.val + 1)).card +
      (G.active (t.val + 1) \ atCut G (2 * x)).card ≤
      2 * max (x - coord G t) (coord G t - x) := by
  rw [← atCut_coord G t]
  by_cases h : x ≤ coord G t
  · have hd := cut_distance_le G (2 * x) (2 * coord G t) (by omega)
    omega
  · have hd := cut_distance_le G (2 * coord G t) (2 * x) (by omega)
    omega

/-- Every coloring admits an even-cut profile with the active vertices and their internal
edge count at each cut. -/
theorem Coloring.exists_actual_even_cut_profile (G : Coloring n span) :
    ∃ c : Fin span → ℕ, ∃ b : ℕ → ℕ,
      (∀ t, 1 ≤ c t ∧ c t < n) ∧
      ∀ x ≤ n, b x ≤ x ∧ x + b x ≤ n ∧
        (b x = 0 → ∀ t, c t ≠ x) ∧
        ∃ S : Finset (Vertex n), S.card = 2 * b x ∧
          (∑ t, weight x (b x) (c t)) ≤ ((inside S G.edges).card : ℤ) := by
  let width (x : ℕ) := (atCut G (2 * x)).card / 2
  refine ⟨coord G, width, coord_bounds G, ?_⟩
  intro x hx
  obtain ⟨b, hS, hleft, hright⟩ := cut_shape G x hx
  have hwidth : width x = b := by
    dsimp only [width]
    omega
  rw [hwidth]
  refine ⟨hleft, hright, ?_, atCut G (2 * x), hS,
    G.sum_weight_le_inside (coord G) x b (atCut G (2 * x)) hS (even_cut_distance_le G x)⟩
  intro hb t ht
  have hactive := active_positive G t
  rw [← atCut_coord G t, ht, hS, hb] at hactive
  omega

/-- Every coloring induces a cut profile. -/
theorem Coloring.exists_cut_profile (G : Coloring n span) : ∃ y : Fin span → ℕ, IsCutProfile n y := by
  refine ⟨coord G, coord_bounds G, ?_⟩
  intro x hx hx'
  obtain ⟨b, hS, hbl, hbr⟩ := cut_shape G x (by omega)
  by_cases hb : b = 0
  · left
    intro t ht
    rw [hb, Nat.mul_zero] at hS
    have hp := active_positive G t
    rw [← atCut_coord G t, ht, hS] at hp
    omega
  · right
    exact ⟨b, by omega, hbl, hbr,
      G.sum_weight_le_cap (coord G) x b (atCut G (2*x)) hS (even_cut_distance_le G x)⟩


/-- The refined path retains the actual half-cardinality at every even cut, including
empty cuts, and the number of colors in every overlapping window. -/
structure RefinedCutProfile (n : Nat) (coord : Fin span → Nat) (b : Nat → Nat) : Prop where
  coords : ∀ t, 1 ≤ coord t ∧ coord t < n
  widths : ∀ x ≤ n, b x ≤ x ∧ x + b x ≤ n
  zero : ∀ x, 0 < x → x < n → b x = 0 → ∀ t, coord t ≠ x
  capacity : ∀ x, 0 < x → x < n → 0 < b x →
    (∑ t, weight x (b x) (coord t)) ≤ (b x : Int) * (2 * (b x : Int)-1)
  adjacent : ∀ x < n, b x ≤ b (x+1)+1 ∧ b (x+1) ≤ b x+1
  window : ∀ x y, 0 < x → x ≤ y → y < n → y-x < b x+b y →
    (univ.filter (fun t : Fin span => x ≤ coord t ∧ coord t ≤ y)).card ≤
      min (n-1) (y-x+b x+b y-1)

/-- Lin's overlapping-window bound on the actual refined event path. -/
theorem Coloring.exists_refined_cut_profile (G : Coloring n span) :
    ∃ c : Fin span → Nat, ∃ b : Nat → Nat, RefinedCutProfile n c b := by
  classical
  let b (x : Nat) := (atCut G (2*x)).card / 2
  have shape (x : Nat) (hx : x ≤ n) :
      (atCut G (2*x)).card = 2*b x ∧ b x ≤ x ∧ x+b x ≤ n := by
    obtain ⟨w, hw, hl, hr⟩ := cut_shape G x hx
    dsimp [b]
    omega
  have counts (x : Nat) (hx : x ≤ n) :
      (entered G (2*x)).card = x+b x ∧ (exited G (2*x)).card = x-b x := by
    have hp := prefix_card G (2*x) (by omega)
    have ha := active_cut_card G (2*x) (by omega)
    have hs := shape x hx
    omega
  have enteredMono {x y : Nat} (h : x ≤ y) : entered G (2*x) ⊆ entered G (2*y) := by
    intro v hv
    simp only [entered, mem_filter, mem_univ, true_and] at hv ⊢
    omega
  have exitedMono {x y : Nat} (h : x ≤ y) : exited G (2*x) ⊆ exited G (2*y) := by
    intro v hv
    simp only [exited, mem_filter, mem_univ, true_and] at hv ⊢
    omega
  refine ⟨coord G, b, ⟨coord_bounds G, fun x hx => (shape x hx).2, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx hx' hz t ht
    have hp := active_positive G t
    rw [← atCut_coord G t, ht, (shape x (by omega)).1, hz] at hp
    omega
  · intro x hx hx' hb
    exact G.sum_weight_le_cap (coord G) x (b x) (atCut G (2*x)) (shape x (by omega)).1
      (even_cut_distance_le G x)
  · intro x hx
    have h₁ := shape x (by omega)
    have h₂ := shape (x+1) (by omega)
    have hdist := cut_distance_le G (2*x) (2*(x+1)) (by omega)
    have hsub₁ := Finset.card_sdiff_add_card_eq_card
      (show atCut G (2*x) ∩ atCut G (2*(x+1)) ⊆ atCut G (2*x) from inter_subset_left)
    have hsub₂ := Finset.card_sdiff_add_card_eq_card
      (show atCut G (2*x) ∩ atCut G (2*(x+1)) ⊆ atCut G (2*(x+1)) from inter_subset_right)
    rw [show atCut G (2*x) \ (atCut G (2*x) ∩ atCut G (2*(x+1))) =
      atCut G (2*x) \ atCut G (2*(x+1)) by ext v; simp] at hsub₁
    rw [show atCut G (2*(x+1)) \ (atCut G (2*x) ∩ atCut G (2*(x+1))) =
      atCut G (2*(x+1)) \ atCut G (2*x) by ext v; simp] at hsub₂
    omega
  · intro x y hx hxy hy hover
    have hc₁ := counts x (by omega)
    have hc₂ := counts y (by omega)
    have hlt : (exited G (2*y)).card < (entered G (2*x)).card := by omega
    have hnsub : ¬ entered G (2*x) ⊆ exited G (2*y) :=
      fun h => (not_le_of_gt hlt) (card_le_card h)
    obtain ⟨v, hvx, hvy⟩ := not_subset.mp hnsub
    let T : Finset (Fin span) := univ.filter (fun t => x ≤ coord G t ∧ coord G t ≤ y)
    let S := entered G (2*y) \ exited G (2*x)
    have hvS : v ∈ S := by
      apply mem_sdiff.mpr
      exact ⟨enteredMono hxy hvx, fun h => hvy (exitedMono hxy h)⟩
    have hvActive (t : Fin span) (ht : t ∈ T) : v ∈ G.active (t.val+1) := by
      have h := (mem_filter.mp ht).2
      rw [← atCut_coord G t]
      exact mem_sdiff.mpr ⟨enteredMono h.1 hvx, fun h' => hvy (exitedMono h.2 h')⟩
    have edgeExists (t : Fin span) (ht : t ∈ T) :
        ∃ e ∈ G.edges, G.color e = t.val+1 ∧ v ∈ ends e := by
      exact (G.spectrum v (t.val+1)).mpr ((G.mem_active v (t.val+1)).mp (hvActive t ht))
    let edge (t : Fin span) : Pair n :=
      if ht : t ∈ T then (edgeExists t ht).choose else (v,v)
    have he (t : Fin span) (ht : t ∈ T) :
        edge t ∈ G.edges ∧ G.color (edge t) = t.val+1 ∧ v ∈ ends (edge t) := by
      simpa [edge, dite_eq_left ht] using (edgeExists t ht).choose_spec
    let neighbor (t : Fin span) : Vertex n :=
      if (edge t).1 = v then (edge t).2 else (edge t).1
    have hn (t : Fin span) (ht : t ∈ T) :
        neighbor t ∈ ends (edge t) ∧ neighbor t ≠ v := by
      have hev := (he t ht).2.2
      have hord := G.ordered _ (he t ht).1
      simp only [ends, mem_insert, mem_singleton] at hev ⊢
      unfold neighbor
      split <;> simp_all
      · exact ne_of_gt hord
    have hnmem (t : Fin span) (ht : t ∈ T) : neighbor t ∈ S.erase v := by
      have hact : neighbor t ∈ G.active (t.val+1) :=
        mem_biUnion.mpr ⟨edge t, mem_filter.mpr ⟨(he t ht).1, (he t ht).2.1⟩, (hn t ht).1⟩
      rw [← atCut_coord G t] at hact
      have h := (mem_filter.mp ht).2
      obtain ⟨hen, hex⟩ := mem_sdiff.mp hact
      exact mem_erase.mpr ⟨(hn t ht).2, mem_sdiff.mpr
        ⟨enteredMono h.2 hen, fun hh => hex (exitedMono h.1 hh)⟩⟩
    have hinj : Set.InjOn neighbor T := by
      intro t ht u hu heq
      have hte := (he t ht).2.2
      have hue := (he u hu).2.2
      have hto := G.ordered _ (he t ht).1
      have huo := G.ordered _ (he u hu).1
      simp only [ends, mem_insert, mem_singleton] at hte hue
      have hedge : edge t = edge u := by
        unfold neighbor at heq
        by_cases ht₁ : (edge t).1 = v <;> by_cases hu₁ : (edge u).1 = v
        · simp [ht₁, hu₁] at heq
          exact Prod.ext (ht₁.trans hu₁.symm) heq
        · simp [ht₁, hu₁] at heq
          have hu₂ : (edge u).2 = v := hue.resolve_left (fun h => hu₁ h.symm) |>.symm
          exfalso
          rw [ht₁] at hto
          rw [← heq, hu₂] at huo
          exact (not_lt_of_ge huo.le) hto
        · simp [ht₁, hu₁] at heq
          have ht₂ : (edge t).2 = v := hte.resolve_left (fun h => ht₁ h.symm) |>.symm
          exfalso
          rw [hu₁] at huo
          rw [heq, ht₂] at hto
          exact (not_lt_of_ge hto.le) huo
        · simp [ht₁, hu₁] at heq
          have ht₂ : (edge t).2 = v := hte.resolve_left (fun h => ht₁ h.symm) |>.symm
          have hu₂ : (edge u).2 = v := hue.resolve_left (fun h => hu₁ h.symm) |>.symm
          exact Prod.ext heq (ht₂.trans hu₂.symm)
      apply Fin.ext
      have h₁ := (he t ht).2.1
      have h₂ := (he u hu).2.1
      rw [hedge, h₂] at h₁
      omega
    have hwindow : T.card ≤ (S.erase v).card := card_le_card_of_injOn neighbor hnmem hinj
    have hS : S.card + (exited G (2*x)).card = (entered G (2*y)).card :=
      card_sdiff_add_card_eq_card
        ((exited_subset_entered G (2*x)).trans (enteredMono hxy))
    have hcard : (S.erase v).card = S.card-1 := card_erase_of_mem hvS
    have hSn : S.card ≤ n := by simpa using card_le_univ S
    change T.card ≤ _
    omega

end IntervalColoring
