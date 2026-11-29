/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/WeightedCycles
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A nonnegative balanced finite arc field decomposes into positively weighted closed walks. -/
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.StripLayout
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.FrameMatching
import OmegaBuild.Commands
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

compile_only_with_mathlib

namespace KLLChordalGap.WeightedCycles

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

private abbrev Weight (V : Type*) := V × V → ℝ

def Balanced (w : Weight V) : Prop :=
  ∀ v, (∑ u, w (v, u)) = (∑ u, w (u, v))

inductive Walk : V → V → List (V × V) → Prop
  | nil (v) : Walk v v []
  | append {u v x l} : Walk u v l → Walk u x (l ++ [(v, x)])

private theorem Walk.balance {u v : V} {l : List (V × V)} (h : Walk u v l) (x : V) :
    (∑ y, (l.count (x, y) : ℝ)) - (∑ y, (l.count (y, x) : ℝ)) =
      (if x = u then 1 else 0) - (if x = v then 1 else 0) := by
  induction h with
  | nil => simp
  | @append v a l h ih =>
    have hrow : (∑ y : V, (([(v, a)] : List (V × V)).count (x, y) : ℝ)) =
        if x = v then 1 else 0 := by
      by_cases hx : x = v
      · subst x
        simp [List.count_cons, Prod.mk.injEq]
      · simp [Prod.mk.injEq, hx, Ne.symm hx]
    have hcol : (∑ y : V, (([(v, a)] : List (V × V)).count (y, x) : ℝ)) =
        if x = a then 1 else 0 := by
      by_cases hx : x = a
      · subst x
        simp [List.count_cons, Prod.mk.injEq]
      · simp [Prod.mk.injEq, hx, Ne.symm hx]
    simp_rw [List.count_append, Nat.cast_add, Finset.sum_add_distrib]
    rw [hrow, hcol]
    linarith

omit [Fintype V] [DecidableEq V] in
private theorem supported_path_of_reachable (w : Weight V) {u v : V}
    (h : Relation.ReflTransGen (fun x y => 0 < w (x, y)) u v) :
    ∃ l, Walk u v l ∧ ∀ e ∈ l, 0 < w e := by
  induction h with
  | refl => exact ⟨[], .nil _, by simp⟩
  | tail _ ha ih =>
    obtain ⟨l, hw, hl⟩ := ih
    exact ⟨_, .append hw, fun e he => by
      rcases List.mem_append.mp he with he | he
      · exact hl e he
      · simpa using (List.mem_singleton.mp he).symm ▸ ha⟩

omit [DecidableEq V] in
private theorem reachable_reverse_of_pos (w : Weight V) (hn : ∀ e, 0 ≤ w e)
    (hb : Balanced w) {u v : V} (huv : 0 < w (u, v)) :
    Relation.ReflTransGen (fun x y => 0 < w (x, y)) v u := by
  classical
  let reach (x : V) := Relation.ReflTransGen (fun x y => 0 < w (x, y)) v x
  let S := univ.filter reach
  let T := univ.filter fun x => ¬ reach x
  have hv : v ∈ S := mem_filter.mpr ⟨mem_univ _, .refl⟩
  by_contra h
  have hu : u ∈ T := mem_filter.mpr ⟨mem_univ _, h⟩
  have hcross (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ T) : w (x, y) = 0 := by
    have hx : reach x := (mem_filter.mp hx).2
    have hy : ¬ reach y := (mem_filter.mp hy).2
    exact le_antisymm (le_of_not_gt (fun hp => hy (hx.tail hp))) (hn _)
  have hsplit (f : V → ℝ) : (∑ x, f x) = (∑ x ∈ S, f x) + ∑ x ∈ T, f x :=
    (sum_filter_add_sum_filter_not univ reach f).symm
  have hsum : (∑ x ∈ S, ∑ y, w (x,y)) = ∑ x ∈ S, ∑ y, w (y,x) :=
    sum_congr rfl fun x _ => hb x
  simp_rw [hsplit, sum_add_distrib] at hsum
  have hss : ∑ x ∈ S, ∑ y ∈ S, w (x,y) = ∑ x ∈ S, ∑ y ∈ S, w (y,x) := sum_comm
  have hst : ∑ x ∈ S, ∑ y ∈ T, w (x,y) = 0 :=
    sum_eq_zero fun x hx => sum_eq_zero fun y hy => hcross x hx y hy
  rw [hss, hst] at hsum
  have hpos : 0 < ∑ x ∈ S, ∑ y ∈ T, w (y,x) := by
    have hle : w (u,v) ≤ ∑ x ∈ S, ∑ y ∈ T, w (y,x) :=
      (single_le_sum (fun y hy => hn (y,v)) hu).trans
        (single_le_sum (fun x hx => sum_nonneg fun y hy => hn (y,x)) hv)
    exact huv.trans_le hle
  linarith only [hsum, hpos]

omit [DecidableEq V] in
private theorem exists_closed_positive_walk (w : Weight V) (hn : ∀ e, 0 ≤ w e)
    (hb : Balanced w) {u v : V} (huv : 0 < w (u, v)) :
    ∃ l, Walk v v l ∧ (u,v) ∈ l ∧ ∀ e ∈ l, 0 < w e := by
  obtain ⟨l, hw, hl⟩ := supported_path_of_reachable w (reachable_reverse_of_pos w hn hb huv)
  refine ⟨l ++ [(u,v)], .append hw, by simp, fun e he => ?_⟩
  rcases List.mem_append.mp he with he | he
  · exact hl e he
  · simpa only [List.mem_singleton.mp he] using huv


private theorem subtract_closed_walk (w : Weight V) (hn : ∀ e, 0 ≤ w e) (hb : Balanced w)
    {v : V} {l : List (V × V)} (hl : Walk v v l)
    (hne : ∃ e, e ∈ l) (hpos : ∀ e ∈ l, 0 < w e) :
    ∃ (c : ℝ) (r : Weight V), 0 < c ∧ (∀ e, 0 ≤ r e) ∧ Balanced r ∧
      (∀ e, w e = r e + c * (l.count e : ℝ)) ∧
      (univ.filter fun e => 0 < r e) ⊂ (univ.filter fun e => 0 < w e) := by
  classical
  let values := l.toFinset.image (fun e => w e / (l.count e : ℝ))
  have hvals : values.Nonempty := by
    obtain ⟨e, he⟩ := hne
    exact ⟨_, mem_image.mpr ⟨e, List.mem_toFinset.mpr he, rfl⟩⟩
  let c := values.min' hvals
  obtain ⟨a, ha, hc⟩ := mem_image.mp (show c ∈ values from min'_mem values hvals)
  have hcount (e) (he : e ∈ l) : (0 : ℝ) < (l.count e : ℝ) :=
    Nat.cast_pos.mpr (List.count_pos_iff.mpr he)
  have ha' : a ∈ l := List.mem_toFinset.mp ha
  have hcpos : 0 < c := by
    rw [← hc]
    exact div_pos (hpos a ha') (hcount a ha')
  let r (e : V × V) := w e - c * (l.count e : ℝ)
  have hr (e : V × V) : 0 ≤ r e := by
    by_cases he : e ∈ l
    · apply sub_nonneg.mpr
      apply (le_div_iff₀ (hcount e he)).mp
      exact min'_le values _ (mem_image.mpr ⟨e, List.mem_toFinset.mpr he, rfl⟩)
    · simpa [r, List.count_eq_zero_of_not_mem he] using hn e
  have hrbal : Balanced r := by
    intro x
    have hh := hl.balance x
    simp only [sub_self] at hh
    simp only [r, sum_sub_distrib, ← mul_sum, hb x, sub_eq_zero.mp hh]
  refine ⟨c, r, hcpos, hr, hrbal, fun e => by simp [r], ?_⟩
  rw [Finset.ssubset_iff_subset_ne]
  have hs : (univ.filter fun e => 0 < r e) ⊆ (univ.filter fun e => 0 < w e) := by
    intro e he
    have hh := (mem_filter.mp he).2
    have hw : r e ≤ w e := sub_le_self _ (mul_nonneg hcpos.le (Nat.cast_nonneg _))
    exact mem_filter.mpr ⟨mem_univ _, hh.trans_le hw⟩
  refine ⟨hs, fun heq => ?_⟩
  have ha0 : r a = 0 := by
    dsimp [r]
    rw [← hc, div_mul_cancel₀ _ (hcount a ha').ne', sub_self]
  have hma : a ∈ (univ.filter fun e => 0 < r e) := heq ▸ mem_filter.mpr ⟨mem_univ _, hpos a ha'⟩
  exact (ne_of_gt (mem_filter.mp hma).2) ha0

/-- Conservation on a finite nonnegative arc field yields a decomposition that preserves
the mass of every individual directed arc. -/
theorem exists_closed_walk_decomposition (w : Weight V)
    (hn : ∀ e, 0 ≤ w e) (hb : Balanced w) :
    ∃ L : List (ℝ × List (V × V)),
      (∀ a ∈ L, 0 < a.1 ∧ ∃ v, Walk v v a.2 ∧ a.2 ≠ []) ∧
      ∀ e, w e = (L.map fun a => a.1 * (a.2.count e : ℝ)).sum := by
  classical
  induction hncard : (univ.filter fun e => 0 < w e).card using Nat.strong_induction_on
      generalizing w with
  | h n ih =>
    by_cases h0 : ∀ e, w e = 0
    · exact ⟨[], by simp [h0]⟩
    push Not at h0
    obtain ⟨⟨a,b⟩, he⟩ := h0
    have hpos : 0 < w (a,b) := lt_of_le_of_ne (hn _) he.symm
    obtain ⟨l, hl, hem, hlpos⟩ := exists_closed_positive_walk w hn hb hpos
    obtain ⟨c, r, hc, hr, hrb, heq, hsub⟩ :=
      subtract_closed_walk w hn hb hl ⟨_, hem⟩ hlpos
    have hlt : (univ.filter fun e => 0 < r e).card < n := hncard ▸ card_lt_card hsub
    obtain ⟨L, hL, hrepr⟩ := ih _ hlt r hr hrb rfl
    refine ⟨(c,l) :: L, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hc, b, hl, fun h => List.not_mem_nil ((show l = [] from h) ▸ hem)⟩
      · exact hL _ hp
    · intro e
      simp only [List.map_cons, List.sum_cons]
      rw [heq e, hrepr e, add_comm]

section TrackMass

open SimpleGraph

variable {B : Type*} {G : SimpleGraph B} {U P : Type*} [DecidableEq P]

omit [Fintype V] [DecidableEq V] in
private theorem Walk.to_track_walk (z : V → G.Dart × U) {a b : V} {l : List (V × V)}
    (h : Walk a b l) (he : ∀ e ∈ l, (z e.1).1.snd = (z e.2).1.fst) :
    ∃ p : G.Walk (z a).1.fst (z b).1.fst,
      p.darts = l.map (fun e => (z e.1).1) := by
  induction h with
  | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | @append b c l h ih =>
    have hbc := he (b,c) (by simp)
    obtain ⟨p, hp⟩ := ih fun e he' => he e (List.mem_append_left _ he')
    let q : G.Walk (z b).1.fst (z c).1.fst :=
      (SimpleGraph.Walk.cons (z b).1.adj SimpleGraph.Walk.nil).copy rfl hbc
    exact ⟨p.append q, by simp [q, hp, List.map_append]⟩

omit [Fintype V] [DecidableEq V] in
private theorem Walk.jumps_eq (label : V → P) {a b : V} {l : List (V × V)}
    (h : Walk a b l) :
    jumps ((l.map fun e => label e.1) ++ [label b]) =
      (l.map fun e => PairJump (label e.1) (label e.2)).sum := by
  induction h with
  | nil => simp [jumps]
  | @append b c l h ih =>
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, add_zero]
    rw [jumps_append, ih]
    simp [jumps]

omit [Fintype V] [DecidableEq V] in
private theorem Walk.jumps_le (label : V → P) {a b : V} {l : List (V × V)}
    (h : Walk a b l) :
    jumps (l.map fun e => label e.1) ≤
      (l.map fun e => PairJump (label e.1) (label e.2)).sum := by
  rw [← h.jumps_eq label, jumps_append]
  omega

private theorem sum_count_mul {A : Type*} [Fintype A] [DecidableEq A]
    (l : List A) (F : A → ℝ) :
    (∑ a, (l.count a : ℝ) * F a) = (l.map F).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.count_cons, Nat.cast_add, add_mul, sum_add_distrib, ih, List.map_cons,
      List.sum_cons]
    have h : ∑ b, ((if a == b then 1 else 0 : ℕ) : ℝ) * F b = F a := by
      simp
    rw [h, add_comm]

private theorem sum_decomposed_arcs {A : Type*} [Fintype A] [DecidableEq A] {w : A → ℝ}
    {L : List (ℝ × List A)} (hw : ∀ e, w e = (L.map fun a => a.1 * (a.2.count e : ℝ)).sum)
    (F : A → ℝ) :
    (∑ e, w e * F e) = (L.map fun a => a.1 * (a.2.map F).sum).sum := by
  simp_rw [hw]
  clear hw
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib, ih, mul_assoc,
      ← mul_sum, sum_count_mul]

/-- Aggregating the polygon estimate over the weighted transition walks bounds
the entire scalar track mass by transition cost and the three loss budgets. -/
theorem track_mass_le [Finite B] [Nonempty U]
    (hG : G.IsChordal) (label : G.Dart → U → P) (err earErr : G.Dart → U → ℝ)
    (hn : ∀ e u, 0 ≤ err e u) (hn' : ∀ e u, 0 ≤ earErr e u)
    (β γ : ℝ) (hβ : β ≤ 1) (hγ : 0 < γ)
    (hear : ∀ (a b c : B) (hab : G.Adj a b) (hbc : G.Adj b c), G.Adj a c →
      ∀ u v, label ⟨(a,b),hab⟩ u = label ⟨(b,c),hbc⟩ v →
      γ ≤ earErr ⟨(a,b),hab⟩ u + earErr ⟨(b,c),hbc⟩ v)
    (hstrip : ∀ (U₀ : G.Dart → U) (S : StripPiece G), S.colored (fun e => label e (U₀ e)) →
      β * (S.boundary.length : ℝ) ≤ (S.chords : ℝ) +
        (S.boundary.map fun e => err e (U₀ e)).sum)
    (f : G.Dart → ℝ)
    (hskew : ∀ a b (hab : G.Adj a b), f ⟨(a,b),hab⟩ = -f ⟨(b,a),hab.symm⟩)
    (htri : ∀ a b c (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c),
      f ⟨(a,b),hab⟩ + f ⟨(b,c),hbc⟩ - f ⟨(a,c),hac⟩ ≤ 1)
    (z : V → G.Dart × U) (w : V × V → ℝ) (hw : ∀ e, 0 ≤ w e) (hb : Balanced w)
    (hedge : ∀ e, 0 < w e → (z e.1).1.snd = (z e.2).1.fst) :
    β * (∑ e, w e) ≤
      3 * (∑ e, w e * (PairJump (label (z e.1).1 (z e.1).2) (label (z e.2).1 (z e.2).2) : ℝ)) +
      3 * ((∑ e, w e * earErr (z e.1).1 (z e.1).2) / γ) +
      (∑ e, w e * err (z e.1).1 (z e.1).2) +
      (5 / 2 : ℝ) * (∑ e, w e * (1 - f (z e.1).1)) := by
  obtain ⟨L, hL, hrepr⟩ := exists_closed_walk_decomposition w hw hb
  let F (e : V × V) : ℝ := 3 *
      (PairJump (label (z e.1).1 (z e.1).2) (label (z e.2).1 (z e.2).2) : ℝ) +
      (3 / γ) * earErr (z e.1).1 (z e.1).2 + err (z e.1).1 (z e.1).2 +
      (5 / 2) * (1 - f (z e.1).1)
  have hwalk (c : ℝ) (l : List (V × V)) (ha : (c,l) ∈ L) :
      β * (l.length : ℝ) ≤ (l.map F).sum := by
    obtain ⟨hc, a, hl, hne⟩ := hL _ ha
    have hpos (e : V × V) (he : e ∈ l) : 0 < w e := by
      rw [hrepr]
      let terms := L.map fun b => b.1 * (b.2.count e : ℝ)
      have hterms (b : ℝ) (hb : b ∈ terms) : 0 ≤ b := by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
        exact mul_nonneg (hL x hx).1.le (Nat.cast_nonneg _)
      have hm : c * (l.count e : ℝ) ∈ terms :=
        List.mem_map.mpr ⟨(c,l), ha, rfl⟩
      have hdom := List.single_le_sum hterms _ hm
      exact (mul_pos hc (Nat.cast_pos.mpr (List.count_pos_iff.mpr he))).trans_le hdom
    obtain ⟨p, hp⟩ := hl.to_track_walk z fun e he => hedge e (hpos e he)
    let ts := l.map (fun e => z e.1)
    have ht : ts.map Prod.fst = p.darts := by
      dsimp only [ts]
      rw [List.map_map]
      exact hp.symm
    have hts : ts ≠ [] := by
      intro hz
      apply hne
      cases l <;> simp [ts] at hz ⊢
    have hbound := closed_walk_track_length_le hG label err earErr hn hn' β γ hβ hγ
      hear hstrip f hskew htri p ts ht hts
    have hj := (Nat.cast_le (α := ℝ)).mpr (hl.jumps_le fun v => label (z v).1 (z v).2)
    have hF (ls : List (V × V)) :
        (ls.map F).sum =
          3 * (ls.map (fun e => (PairJump (label (z e.1).1 (z e.1).2)
            (label (z e.2).1 (z e.2).2) : ℝ))).sum +
          3 * ((ls.map (fun e => earErr (z e.1).1 (z e.1).2)).sum / γ) +
          (ls.map (fun e => err (z e.1).1 (z e.1).2)).sum +
          (5 / 2) * (ls.map (fun e => 1 - f (z e.1).1)).sum := by
      induction ls with
      | nil => simp
      | cons e l ih =>
        simp only [F, List.map_cons, List.sum_cons]
        rw [ih]
        ring
    rw [hF l]
    simp only [ts, List.length_map, List.map_map] at hbound
    push_cast at hj
    simp only [List.map_map] at hj
    change β * (l.length : ℝ) + 3 ≤ 3 * jumps (l.map fun e => label (z e.1).1 (z e.1).2) +
      3 * ((l.map fun e => earErr (z e.1).1 (z e.1).2).sum / γ) +
      (l.map fun e => err (z e.1).1 (z e.1).2).sum +
      (5 / 2 : ℝ) * (l.map fun e => 1 - f (z e.1).1).sum at hbound
    change _ ≤ (l.map fun e => (PairJump (label (z e.1).1 (z e.1).2)
      (label (z e.2).1 (z e.2).2) : ℝ)).sum at hj
    linarith only [hbound, hj]
  have hsum : (L.map fun a => a.1 * (β * (a.2.length : ℝ))).sum ≤
      (L.map fun a => a.1 * (a.2.map F).sum).sum := by
    apply List.sum_le_sum
    intro a ha
    exact mul_le_mul_of_nonneg_left (hwalk a.1 a.2 ha) (hL _ ha).1.le
  have ht := sum_decomposed_arcs hrepr (fun _ => β)
  have hf := sum_decomposed_arcs hrepr F
  have hlen (l : List (V × V)) : (l.map fun _ => β).sum = β * (l.length : ℝ) := by
    induction l with
    | nil => simp
    | cons e l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
      ring
  simp only [hlen, ← sum_mul] at ht
  rw [← ht, ← hf] at hsum
  apply (show β * (∑ e, w e) = ∑ e, w e * β by rw [← sum_mul, mul_comm]).le.trans
  rw [← sum_mul]
  apply hsum.trans
  simp only [div_eq_mul_inv, mul_sum, sum_mul]
  simp only [F, ← sum_add_distrib]
  exact sum_le_sum fun e _ => by ring_nf; rfl

#print axioms track_mass_le

end TrackMass

end KLLChordalGap.WeightedCycles

namespace KLLChordalGap.WeightedCycles

open Finset SimpleGraph
open scoped BigOperators

variable {I V U P : Type*} [Fintype I] [Fintype V] [DecidableEq V]
variable [Fintype P] [DecidableEq P] [Nonempty U]
variable {G : SimpleGraph V}

/-- The scalar mass bound with the transition weights eliminated by matching
equal labels first at each vertex. -/
theorem endpoint_track_mass_le
    (hG : G.IsChordal) (label : G.Dart → U → P) (err earErr : G.Dart → U → ℝ)
    (hn : ∀ e u, 0 ≤ err e u) (hn' : ∀ e u, 0 ≤ earErr e u)
    (β γ : ℝ) (hβ : β ≤ 1) (hγ : 0 < γ)
    (hear : ∀ (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c), G.Adj a c →
      ∀ u v, label ⟨(a,b),hab⟩ u = label ⟨(b,c),hbc⟩ v →
      γ ≤ earErr ⟨(a,b),hab⟩ u + earErr ⟨(b,c),hbc⟩ v)
    (hstrip : ∀ (U₀ : G.Dart → U) (S : StripPiece G), S.colored (fun e => label e (U₀ e)) →
      β * (S.boundary.length : ℝ) ≤ (S.chords : ℝ) +
        (S.boundary.map fun e => err e (U₀ e)).sum)
    (f : G.Dart → ℝ)
    (hskew : ∀ a b (hab : G.Adj a b), f ⟨(a,b),hab⟩ = -f ⟨(b,a),hab.symm⟩)
    (htri : ∀ a b c (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c),
      f ⟨(a,b),hab⟩ + f ⟨(b,c),hbc⟩ - f ⟨(a,c),hac⟩ ≤ 1)
    (z : I → G.Dart × U) (mass : I → ℝ) (hm : ∀ i, 0 ≤ mass i)
    (hbal : ∀ v, ∑ i : {i : I // (z i).1.snd = v}, mass i =
      ∑ i : {i : I // (z i).1.fst = v}, mass i) :
    let fold := fun i => label (z i).1 (z i).2
    let imbalance := fun v p =>
      fiberMass (fun i : {i : I // (z i).1.snd = v} => fold i) (fun i => mass i) p -
      fiberMass (fun i : {i : I // (z i).1.fst = v} => fold i) (fun i => mass i) p
    β * (∑ i, mass i) ≤
      (3 / 2 : ℝ) * (∑ v, ∑ p, |imbalance v p|) +
      3 * ((∑ i, mass i * earErr (z i).1 (z i).2) / γ) +
      (∑ i, mass i * err (z i).1 (z i).2) +
      (5 / 2 : ℝ) * (∑ i, mass i * (1 - f (z i).1)) := by
  classical
  let fold := fun i => label (z i).1 (z i).2
  obtain ⟨w, hw, hedge, hrow, hcol, hcost⟩ :=
    exists_endpoint_track_matching (fun i => (z i).1.fst) (fun i => (z i).1.snd)
      fold mass hm hbal
  have hb : Balanced w := fun i => (hrow i).trans (hcol i).symm
  have hlocal := track_mass_le hG label err earErr hn hn' β γ hβ hγ hear hstrip f
    hskew htri z w hw hb (fun e he => hedge e.1 e.2 (ne_of_gt he))
  have hweighted (H : I → ℝ) : (∑ e : I × I, w e * H e.1) = ∑ i, mass i * H i := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => by
      change (∑ j, w (i,j) * H i) = mass i * H i
      rw [← sum_mul, hrow]
  have hsum := hweighted (fun _ => 1)
  simp only [mul_one] at hsum
  rw [hsum, hweighted (fun i => earErr (z i).1 (z i).2),
    hweighted (fun i => err (z i).1 (z i).2),
    hweighted (fun i => 1 - f (z i).1)] at hlocal
  have hjump : (∑ e : I × I, w e * (PairJump (fold e.1) (fold e.2) : ℝ)) =
      ∑ i, ∑ j, @ite ℝ (fold i = fold j) (Classical.propDecidable _) 0 (w (i,j)) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : fold i = fold j <;> simp [PairJump, h]
  change _ ≤ 3 * (∑ e : I × I, w e * (PairJump (fold e.1) (fold e.2) : ℝ)) + _ + _ + _ at hlocal
  rw [hjump] at hlocal
  dsimp only
  rw [← sum_div] at hcost
  dsimp [fold] at hlocal hcost
  linarith (config := {transparency := .all}) only [hlocal, hcost]

#print axioms endpoint_track_mass_le

end KLLChordalGap.WeightedCycles

namespace KLLChordalGap.WeightedCycles

noncomputable section

open Finset SimpleGraph
open scoped BigOperators

variable {I V L : Type*} [Fintype I] [DecidableEq V] [DecidableEq L]
variable {G : SimpleGraph V}

def foldedDart (e : G.Dart) (coefficient : ℝ) : G.Dart :=
  if 0 ≤ coefficient then e else e.symm

/-- The signed incidence of one dart at a specified vertex. -/
def signedIncidence (e : G.Dart) (v : V) : ℝ :=
  (if e.snd = v then 1 else 0) - (if e.fst = v then 1 else 0)

private theorem foldedDart_incidence (e : G.Dart) (c : ℝ) (v : V) :
    |c| * signedIncidence (foldedDart e c) v = c * signedIncidence e v := by
  by_cases hc : 0 ≤ c
  · simp [hc, foldedDart, abs_of_nonneg hc]
  · rw [abs_of_neg (lt_of_not_ge hc), foldedDart, ite_eq_right hc]
    unfold signedIncidence
    change -c * ((if e.fst = v then 1 else 0) - (if e.snd = v then 1 else 0)) = _
    ring

private theorem sum_subtype_indicators {A : Type*} [Fintype A] (p : A → Prop)
    [DecidablePred p] (F : A → ℝ) :
    (∑ a : {a // p a}, F a) = ∑ a, if p a then F a else 0 := by
  let H (a : A) := if p a then F a else 0
  have h := Fintype.sum_subtype_add_sum_subtype p H
  have hp : (∑ a : {a // p a}, H a) = ∑ a : {a // p a}, F a := by
    exact sum_congr rfl fun a _ => by simp [H, a.property]
  have hn : (∑ a : {a // ¬ p a}, H a) = 0 := by
    exact sum_eq_zero fun a _ => by simp [H, a.property]
  rw [hp, hn, add_zero] at h
  exact h

/-- When a scalar projection reverses a dart, its nonnegative weight contributes
exactly the corresponding signed coefficient to each vertex and line. -/
theorem folded_track_line_imbalance
    (e : I → G.Dart) (line : I → L) (sgn mass : I → ℝ) (projection : L → ℝ)
    (v : V) (l : L) :
    let dart := fun i => foldedDart (e i) (sgn i * projection (line i))
    let amount := fun i => mass i * |sgn i * projection (line i)|
    fiberMass (fun i : {i // (dart i).snd = v} => line i) (fun i => amount i) l -
      fiberMass (fun i : {i // (dart i).fst = v} => line i) (fun i => amount i) l =
        projection l * (∑ i, if line i = l then
          mass i * sgn i * signedIncidence (e i) v else 0) := by
  dsimp only
  unfold fiberMass
  let F (i : I) : ℝ := @ite ℝ (line i = l) (Classical.propDecidable _)
    (mass i * |sgn i * projection (line i)|) 0
  let dart (i : I) : G.Dart := foldedDart (e i) (sgn i * projection (line i))
  change ((∑ i : {i // (dart i).snd = v}, F i) -
    ∑ i : {i // (dart i).fst = v}, F i) = _
  rw [sum_subtype_indicators (fun i => (dart i).snd = v) F,
    sum_subtype_indicators (fun i => (dart i).fst = v) F, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  dsimp only [F, dart]
  by_cases hl : line i = l
  · simp only [hl, ite_true]
    have hinc := foldedDart_incidence (e i) (sgn i * projection l) v
    let d := foldedDart (e i) (sgn i * projection l)
    unfold signedIncidence at hinc ⊢
    change (if d.snd = v then mass i * |sgn i * projection l| else 0) -
      (if d.fst = v then mass i * |sgn i * projection l| else 0) = _
    change |sgn i * projection l| *
      ((if d.snd = v then 1 else 0) - (if d.fst = v then 1 else 0)) = _ at hinc
    by_cases h₁ : d.snd = v <;> by_cases h₂ : d.fst = v <;> simp only [h₁, h₂, ite_true,
      ite_false, sub_self, sub_zero, zero_sub, mul_one, mul_zero, mul_neg] at hinc ⊢ <;>
      linear_combination mass i * hinc
  · simp [hl]

#print axioms folded_track_line_imbalance

end

end KLLChordalGap.WeightedCycles

namespace KLLChordalGap.WeightedCycles

open Finset SimpleGraph
open scoped BigOperators

variable {I V L : Type*} [Fintype I] [Fintype V] [DecidableEq V]
variable [Fintype L] [DecidableEq L] [Nonempty L]
variable {G : SimpleGraph V}

/-- The scalar-column bound obtained by projecting signed line terms,
orienting each term positively, and matching equal folded lines. -/
theorem folded_column_mass_le
    (hG : G.IsChordal) (err earErr : G.Dart → L → ℝ)
    (hn : ∀ e l, 0 ≤ err e l) (hn' : ∀ e l, 0 ≤ earErr e l)
    (β γ : ℝ) (hβ : β ≤ 1) (hγ : 0 < γ)
    (hear : ∀ (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c), G.Adj a c →
      ∀ l, γ ≤ earErr ⟨(a,b),hab⟩ l + earErr ⟨(b,c),hbc⟩ l)
    (hstrip : ∀ (assign : G.Dart → L) (S : StripPiece G), S.colored assign →
      β * (S.boundary.length : ℝ) ≤ (S.chords : ℝ) +
        (S.boundary.map fun e => err e (assign e)).sum)
    (f : G.Dart → ℝ)
    (hskew : ∀ a b (hab : G.Adj a b), f ⟨(a,b),hab⟩ = -f ⟨(b,a),hab.symm⟩)
    (htri : ∀ a b c (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c),
      f ⟨(a,b),hab⟩ + f ⟨(b,c),hbc⟩ - f ⟨(a,c),hac⟩ ≤ 1)
    (e : I → G.Dart) (line : I → L) (sgn mass : I → ℝ) (projection : L → ℝ)
    (hm : ∀ i, 0 ≤ mass i) :
    let balance := fun v l => ∑ i, if line i = l then
      mass i * sgn i * signedIncidence (e i) v else 0
    (∀ v, ∑ l, projection l * balance v l = 0) →
    let dart := fun i => foldedDart (e i) (sgn i * projection (line i))
    let amount := fun i => mass i * |sgn i * projection (line i)|
    β * (∑ i, amount i) ≤
      (3 / 2 : ℝ) * (∑ v, ∑ l, |projection l| * |balance v l|) +
      3 * ((∑ i, amount i * earErr (dart i) (line i)) / γ) +
      (∑ i, amount i * err (dart i) (line i)) +
      (5 / 2 : ℝ) * (∑ i, amount i * (1 - f (dart i))) := by
  dsimp only
  intro hbalance
  let z (i : I) : G.Dart × L := (foldedDart (e i) (sgn i * projection (line i)), line i)
  let amount (i : I) : ℝ := mass i * |sgn i * projection (line i)|
  let bal (v : V) (l : L) : ℝ := ∑ i, if line i = l then
      mass i * sgn i * signedIncidence (e i) v else 0
  have heq (v : V) (l : L) :
      fiberMass (fun i : {i // (z i).1.snd = v} => line i) (fun i => amount i) l -
        fiberMass (fun i : {i // (z i).1.fst = v} => line i) (fun i => amount i) l =
      projection l * bal v l :=
    folded_track_line_imbalance e line sgn mass projection v l
  have hc (v : V) : (∑ i : {i // (z i).1.snd = v}, amount i) =
      ∑ i : {i // (z i).1.fst = v}, amount i := by
    have hs : (∑ l, projection l * bal v l) = 0 := hbalance v
    rw [← sub_eq_zero]
    rw [← total_fiberMass (fun i : {i // (z i).1.snd = v} => line i)
      (fun i => amount i), ← total_fiberMass (fun i : {i // (z i).1.fst = v} => line i)
      (fun i => amount i), ← sum_sub_distrib]
    simpa only [heq] using hs
  have h := endpoint_track_mass_le hG (fun _ l => l) err earErr hn hn' β γ hβ hγ
    (fun a b c hab hbc hac l k h => by subst k; exact hear a b c hab hbc hac l)
    hstrip f hskew htri z amount (fun i => mul_nonneg (hm i) (abs_nonneg _)) hc
  change _ ≤ (3 / 2 : ℝ) * (∑ v, ∑ l,
    |fiberMass (fun i : {i // (z i).1.snd = v} => line i) (fun i => amount i) l -
      fiberMass (fun i : {i // (z i).1.fst = v} => line i) (fun i => amount i) l|) +
    _ + _ + _ at h
  simp_rw [heq, abs_mul] at h
  exact h

#print axioms folded_column_mass_le

end KLLChordalGap.WeightedCycles

namespace KLLChordalGap.WeightedCycles

open Finset SimpleGraph
open scoped BigOperators

variable {I V L J : Type*} [Fintype I] [Fintype V] [DecidableEq V]
variable [Fintype L] [DecidableEq L] [Nonempty L] [Fintype J]
variable {G : SimpleGraph V}

/-- The total mass of all projected columns is controlled by the shared
signed line imbalances and the losses incurred in the strip estimates. -/
theorem folded_columns_mass_le
    (hG : G.IsChordal) (err earErr : J → G.Dart → L → ℝ)
    (hn : ∀ j e l, 0 ≤ err j e l) (hn' : ∀ j e l, 0 ≤ earErr j e l)
    (β γ : ℝ) (hβ : β ≤ 1) (hγ : 0 < γ)
    (hear : ∀ j (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c), G.Adj a c →
      ∀ l, γ ≤ earErr j ⟨(a,b),hab⟩ l + earErr j ⟨(b,c),hbc⟩ l)
    (hstrip : ∀ j (assign : G.Dart → L) (S : StripPiece G), S.colored assign →
      β * (S.boundary.length : ℝ) ≤ (S.chords : ℝ) +
        (S.boundary.map fun e => err j e (assign e)).sum)
    (f : J → G.Dart → ℝ)
    (hskew : ∀ j a b (hab : G.Adj a b), f j ⟨(a,b),hab⟩ = -f j ⟨(b,a),hab.symm⟩)
    (htri : ∀ j a b c (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c),
      f j ⟨(a,b),hab⟩ + f j ⟨(b,c),hbc⟩ - f j ⟨(a,c),hac⟩ ≤ 1)
    (e : I → G.Dart) (line : I → L) (sgn mass : I → ℝ) (projection : J → L → ℝ)
    (hm : ∀ i, 0 ≤ mass i) (hs : ∀ i, |sgn i| = 1)
    (R : ℝ) (hR : ∀ l, ∑ j, |projection j l| = R) :
    let balance := fun v l => ∑ i, if line i = l then
      mass i * sgn i * signedIncidence (e i) v else 0
    (∀ j v, ∑ l, projection j l * balance v l = 0) →
    let dart := fun j i => foldedDart (e i) (sgn i * projection j (line i))
    let amount := fun j i => mass i * |sgn i * projection j (line i)|
    β * (R * ∑ i, mass i) ≤
      (3 / 2 : ℝ) * (R * ∑ v, ∑ l, |balance v l|) +
      3 * ((∑ j, ∑ i, amount j i * earErr j (dart j i) (line i)) / γ) +
      (∑ j, ∑ i, amount j i * err j (dart j i) (line i)) +
      (5 / 2 : ℝ) * (∑ j, ∑ i, amount j i * (1 - f j (dart j i))) := by
  dsimp only
  intro hbalance
  let balance (v : V) (l : L) : ℝ := ∑ i, if line i = l then
    mass i * sgn i * signedIncidence (e i) v else 0
  let dart (j : J) (i : I) : G.Dart := foldedDart (e i) (sgn i * projection j (line i))
  let amount (j : J) (i : I) : ℝ := mass i * |sgn i * projection j (line i)|
  have hS : (∑ j, ∑ i, amount j i) = R * ∑ i, mass i := by
    rw [sum_comm, mul_sum]
    exact sum_congr rfl fun i _ => by
      simp only [amount, abs_mul, hs, one_mul, ← mul_sum, hR]
      rw [mul_comm]
  have hB (v : V) : (∑ j : J, ∑ l : L, |projection j l| * |balance v l|) =
      R * ∑ l, |balance v l| := by
    rw [sum_comm, mul_sum]
    exact sum_congr rfl fun l _ => by rw [← sum_mul, hR]
  have hBal : (∑ j, ∑ v, ∑ l, |projection j l| * |balance v l|) =
      R * ∑ v, ∑ l, |balance v l| := by
    rw [sum_comm, mul_sum]
    exact sum_congr rfl fun v _ => hB v
  have h := sum_le_sum fun j (_ : j ∈ (univ : Finset J)) =>
    (folded_column_mass_le hG (err j) (earErr j) (hn j) (hn' j) β γ hβ hγ
      (hear j) (hstrip j) (f j) (hskew j) (htri j) e line sgn mass (projection j)
      hm) (hbalance j)
  change (∑ j, β * (∑ i, amount j i)) ≤ (∑ j,
    ((3 / 2 : ℝ) * (∑ v, ∑ l, |projection j l| * |balance v l|) +
    3 * ((∑ i, amount j i * earErr j (dart j i) (line i)) / γ) +
    (∑ i, amount j i * err j (dart j i) (line i)) +
    (5 / 2 : ℝ) * (∑ i, amount j i * (1 - f j (dart j i))))) at h
  simp only [sum_add_distrib, ← mul_sum, ← sum_div, hS, hBal] at h
  exact h

#print axioms folded_columns_mass_le

end KLLChordalGap.WeightedCycles

namespace KLLChordalGap.WeightedCycles

noncomputable section

open Finset SimpleGraph
open scoped BigOperators

variable {I V L J : Type*} [Fintype I] [Fintype J] {G : SimpleGraph V}

def projectionSign (r : ℝ) : ℝ := if 0 ≤ r then 1 else -1

/-- The coordinate loss against a line oriented positively in the chosen
projection column. -/
def foldedProfileLoss (projection : J → L → ℝ) (f : J → G.Dart → ℝ)
    (j : J) (e : G.Dart) (l : L) : ℝ :=
  ∑ k, (1 - projectionSign (projection j l) * projectionSign (projection k l) * f k e)

private theorem projectionSign_sq (r : ℝ) : projectionSign r * projectionSign r = 1 := by
  by_cases h : 0 ≤ r <;> simp [projectionSign, h]

theorem foldedDart_value (f : G.Dart → ℝ) (hskew : ∀ e, f e.symm = -f e)
    (e : G.Dart) {s a : ℝ} (hs : |s| = 1) (ha : a ≠ 0) :
    f (foldedDart e (s * a)) = s * projectionSign a * f e := by
  have hsign : s = 1 ∨ s = -1 := by
    by_cases h : 0 ≤ s
    · exact Or.inl (abs_of_nonneg h ▸ hs)
    · exact Or.inr (by rw [abs_of_neg (lt_of_not_ge h)] at hs; linarith only [hs])
  rcases hsign with hs' | hs' <;> rw [hs'] <;> by_cases h : 0 ≤ a
  · simp [foldedDart, projectionSign, h]
  · simp [foldedDart, projectionSign, h, hskew]
  · have h' : ¬ 0 ≤ -a := by
      have hp := lt_of_le_of_ne h ha.symm
      linarith only [hp]
    simp [foldedDart, projectionSign, h, h', hskew]
  · have h' : 0 ≤ -a := by
      have hp := lt_of_not_ge h
      linarith only [hp]
    simp [foldedDart, projectionSign, h, h']

private theorem foldedProfileLoss_eq (projection : J → L → ℝ) (f : J → G.Dart → ℝ)
    (hskew : ∀ j e, f j e.symm = -f j e) (hprojection : ∀ j l, projection j l ≠ 0)
    (j : J) (e : G.Dart) (l : L) {s : ℝ} (hs : |s| = 1) :
    foldedProfileLoss projection f j (foldedDart e (s * projection j l)) l =
      ∑ k, (1 - f k (foldedDart e (s * projection k l))) := by
  unfold foldedProfileLoss
  apply sum_congr rfl
  intro k _
  rw [foldedDart_value (f k) (hskew k) e hs (hprojection j l),
    foldedDart_value (f k) (hskew k) e hs (hprojection k l)]
  have hsq := projectionSign_sq (projection j l)
  linear_combination -s * projectionSign (projection k l) * f k e * hsq

/-- The weighted sum of all folded profile deficits is at most the row-sum
to minimum-coefficient ratio times the weighted scalar deficit. -/
theorem folded_profile_loss_le (e : I → G.Dart) (line : I → L)
    (sgn mass : I → ℝ) (projection : J → L → ℝ) (f : J → G.Dart → ℝ)
    (hm : ∀ i, 0 ≤ mass i) (hs : ∀ i, |sgn i| = 1)
    (hskew : ∀ j e, f j e.symm = -f j e) (hf : ∀ j e, f j e ≤ 1)
    (R a₀ : ℝ) (ha : 0 < a₀) (hmin : ∀ j l, a₀ ≤ |projection j l|)
    (hR : ∀ l, ∑ j, |projection j l| = R) :
    let dart := fun j i => foldedDart (e i) (sgn i * projection j (line i))
    let amount := fun j i => mass i * |sgn i * projection j (line i)|
    (∑ j, ∑ i, amount j i * foldedProfileLoss projection f j (dart j i) (line i)) ≤
      (R / a₀) * ∑ j, ∑ i, amount j i * (1 - f j (dart j i)) := by
  dsimp only
  let dart (j : J) (i : I) : G.Dart := foldedDart (e i) (sgn i * projection j (line i))
  let amount (j : J) (i : I) : ℝ := mass i * |sgn i * projection j (line i)|
  let d (j : J) (i : I) : ℝ := 1 - f j (dart j i)
  change (∑ j, ∑ i, amount j i * foldedProfileLoss projection f j (dart j i) (line i)) ≤
    (R / a₀) * ∑ j, ∑ i, amount j i * d j i
  have hprojection (j : J) (l : L) : projection j l ≠ 0 := by
    intro hh
    have h := hmin j l
    rw [hh, abs_zero] at h
    exact ha.not_ge h
  have hloss (j : J) (i : I) :
      foldedProfileLoss projection f j (dart j i) (line i) = ∑ k, d k i :=
    foldedProfileLoss_eq projection f hskew hprojection j (e i) (line i) (hs i)
  have hRnonneg (i : I) : 0 ≤ R := by
    rw [← hR (line i)]
    exact sum_nonneg fun _ _ => abs_nonneg _
  simp_rw [hloss]
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun j i => amount j i * d j i),
    mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sum_mul]
  have hsum : ∑ j, amount j i = R * mass i := by
    simp only [amount, abs_mul, hs, one_mul, ← mul_sum, hR, mul_comm (mass i) R]
  rw [hsum, mul_sum, mul_sum]
  apply sum_le_sum
  intro j _
  have hcoef : R * mass i ≤ (R / a₀) * amount j i := by
    have hlower := mul_le_mul_of_nonneg_left (hmin j (line i)) (hm i)
    have hh := mul_le_mul_of_nonneg_left hlower (div_nonneg (hRnonneg i) ha.le)
    have hcancel : (R / a₀) * (mass i * a₀) = R * mass i := by
      field_simp
    rw [hcancel] at hh
    simpa only [amount, abs_mul, hs, one_mul] using hh
  have hd : 0 ≤ d j i := sub_nonneg.mpr (hf _ _)
  have hmul := mul_le_mul_of_nonneg_right hcoef hd
  simpa only [mul_assoc] using hmul

#print axioms folded_profile_loss_le

end

end KLLChordalGap.WeightedCycles

namespace KLLChordalGap.WeightedCycles

open Finset SimpleGraph
open scoped BigOperators

variable {I V L J : Type*} [Fintype I] [Fintype V] [DecidableEq V]
variable [Fintype L] [DecidableEq L] [Nonempty L] [Fintype J]
variable {G : SimpleGraph V}

theorem folded_profile_nonneg (projection : J → L → ℝ) (f : J → G.Dart → ℝ)
    (hf : ∀ j e, |f j e| ≤ 1) :
    ∀ j e l, 0 ≤ foldedProfileLoss projection f j e l := by
  intro j e l
  unfold foldedProfileLoss
  apply sum_nonneg
  intro k _
  apply sub_nonneg.mpr
  calc
    _ ≤ |projectionSign (projection j l) * projectionSign (projection k l) * f k e| :=
      le_abs_self _
    _ ≤ 1 := by
      have h (r : ℝ) : |projectionSign r| = 1 := by
        by_cases hr : 0 ≤ r <;> simp [projectionSign, hr]
      simpa only [abs_mul, h, one_mul] using hf k e

private theorem list_sum_div {A : Type*} (l : List A) (F : A → ℝ) (c : ℝ) :
    (l.map fun a => F a / c).sum = (l.map F).sum / c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, add_div]

/-- The dimension-seven strip and matching constants force a scalar loss
of at least one three-hundredth of the total projected mass. -/
theorem seven_frame_track_deficit_le
    (hG : G.IsChordal) (projection : J → L → ℝ) (f : J → G.Dart → ℝ)
    (hf : ∀ j e, |f j e| ≤ 1)
    (hskew : ∀ j e, f j e.symm = -f j e)
    (htri : ∀ j a b c (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c),
      f j ⟨(a,b),hab⟩ + f j ⟨(b,c),hbc⟩ - f j ⟨(a,c),hac⟩ ≤ 1)
    (hmin : ∀ j l, (1 / 12 : ℝ) ≤ |projection j l|)
    (hR : ∀ l, ∑ j, |projection j l| = (5 / 2 : ℝ))
    (hear : ∀ j (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c), G.Adj a c →
      ∀ l, 18 ≤ foldedProfileLoss projection f j ⟨(a,b),hab⟩ l +
        foldedProfileLoss projection f j ⟨(b,c),hbc⟩ l)
    (hstrip : ∀ j (assign : G.Dart → L) (S : StripPiece G), S.colored assign →
      (1 / 2 : ℝ) * (S.boundary.length : ℝ) ≤ (S.chords : ℝ) +
        (S.boundary.map fun e => foldedProfileLoss projection f j e (assign e)).sum / 4)
    (e : I → G.Dart) (line : I → L) (sgn mass : I → ℝ)
    (hm : ∀ i, 0 ≤ mass i) (hs : ∀ i, |sgn i| = 1) :
    let balance := fun v l => ∑ i, if line i = l then
      mass i * sgn i * signedIncidence (e i) v else 0
    (∀ j v, ∑ l, projection j l * balance v l = 0) →
    let dart := fun j i => foldedDart (e i) (sgn i * projection j (line i))
    let amount := fun j i => mass i * |sgn i * projection j (line i)|
    let D := ∑ j, ∑ i, amount j i * (1 - f j (dart j i))
    (∑ v, ∑ l, |balance v l|) ≤ 36 * D →
    (5 / 2 : ℝ) * (∑ i, mass i) ≤ 300 * D := by
  dsimp only
  intro hbal himb
  let earErr := foldedProfileLoss projection f
  let err (j : J) (d : G.Dart) (l : L) : ℝ := earErr j d l / 4
  have hn' := folded_profile_nonneg projection f hf
  have hn (j : J) (d : G.Dart) (l : L) : 0 ≤ err j d l := by
    exact div_nonneg (hn' j d l) (by norm_num)
  have hstrip' (j : J) (assign : G.Dart → L) (S : StripPiece G) (hS : S.colored assign) :
      (1 / 2 : ℝ) * (S.boundary.length : ℝ) ≤ (S.chords : ℝ) +
        (S.boundary.map fun e => err j e (assign e)).sum := by
    simpa only [err, earErr, list_sum_div] using hstrip j assign S hS
  have hskew' (j : J) (a b : V) (hab : G.Adj a b) :
      f j ⟨(a,b),hab⟩ = -f j ⟨(b,a),hab.symm⟩ := (hskew j ⟨(b,a),hab.symm⟩)
  have h := (folded_columns_mass_le hG err earErr hn hn' (1 / 2) 18 (by norm_num)
    (by norm_num) hear hstrip' f hskew' htri e line sgn mass projection hm hs (5 / 2) hR) hbal
  have hErr := folded_profile_loss_le e line sgn mass projection f hm hs hskew
    (fun j e => (le_abs_self _).trans (hf j e)) (5 / 2) (1 / 12) (by norm_num) hmin hR
  dsimp only at h hErr
  have hp (w : J → I → ℝ) (L : J → I → ℝ) :
      (∑ j, ∑ i, w j i * (L j i / 4)) = (∑ j, ∑ i, w j i * L j i) / 4 := by
    simp only [mul_div_assoc, sum_div]
  dsimp only [err, earErr] at h
  rw [hp] at h
  linarith only [h, hErr, himb]

#print axioms seven_frame_track_deficit_le

end KLLChordalGap.WeightedCycles
