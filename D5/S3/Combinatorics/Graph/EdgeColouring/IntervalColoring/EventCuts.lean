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
    refine ⟨b, by omega, hbl, hbr, G.sum_weight_le_cap (coord G) x b (atCut G (2*x)) hS ?_⟩
    intro t
    rw [← atCut_coord G t]
    by_cases h : x ≤ coord G t
    · have hd := cut_distance_le G (2*x) (2*coord G t) (by omega)
      omega
    · have hd := cut_distance_le G (2*coord G t) (2*x) (by omega)
      omega

end IntervalColoring
