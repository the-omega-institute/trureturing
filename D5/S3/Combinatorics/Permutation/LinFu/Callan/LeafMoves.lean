/- GID: D5/S3/Combinatorics/Permutation/LinFu/Callan/LeafMoves
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/Callan/LeafMoves
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Leaf moves transport legal slot words and their bounds. -/

import D5.S3.Combinatorics.Permutation.LinFu.Callan.Streams

/-! Leaf moves transport legal slot words and their bounds. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu.Callan

def StartsInternal (xs : List Op) : Prop := ∃ a rest, Internal a ∧ xs = a :: rest

def InternalPrefix (p : Nat) (xs : List Op) : Prop :=
  ∀ a ∈ xs.take p, Internal a

/-- Here p = s-1. The zero slack is a rightmost internal expansion at label ≥ s. -/
def A (m p : Nat) (x : Word) : Prop :=
  Legal x ∧ x.ops.length = m ∧ InternalPrefix p x.ops ∧
    0 ∈ slacks (width x.root (x.ops.take p)) (x.ops.drop p)

def Target (m p : Nat) (x : Word) : Prop :=
  Legal x ∧ x.ops.length = m ∧ p < m ∧ InternalPrefix (p + 1) x.ops

def isLeaf (a : Op) : Bool := decide (a = F)

def move (p : Nat) (x : Word) : Word :=
  let xs := x.ops.drop p
  ⟨x.root, x.ops.take p ++ xs.dropWhile isLeaf ++ xs.takeWhile isLeaf⟩

def restore (p : Nat) (x : Word) : Word :=
  let pre := x.ops.take p
  let xs := x.ops.drop p
  let r := ((slacks (width x.root pre) xs).min?.getD 0).toNat
  ⟨x.root, pre ++ List.replicate r F ++ xs.take (xs.length - r)⟩

theorem internal_ne_F {a : Op} (h : Internal a) : a ≠ F := by
  rintro rfl
  exact (Nat.lt_irrefl 0) h

private theorem split_leading_leaves (xs : List Op)
    (hf : ∀ a ∈ xs, WellFormedOp a) :
    ∃ r ys, xs = List.replicate r F ++ ys ∧ (ys = [] ∨ StartsInternal ys) := by
  induction xs with
  | nil => exact ⟨0, [], rfl, Or.inl rfl⟩
  | cons a xs ih =>
    by_cases ha : Internal a
    · exact ⟨0, a :: xs, rfl, Or.inr ⟨a, xs, ha, rfl⟩⟩
    · have hd : a.degree = 0 := by omega
      have hi := (hf a (by simp)).2 hd
      have he : a = F := by cases a; simp_all [F]
      subst a
      obtain ⟨r, ys, hr, hy⟩ := ih (fun b hb => hf b (by simp [hb]))
      exact ⟨r + 1, ys, by simp [List.replicate_succ, ← hr], hy⟩

private theorem split_terminal_leaves (xs : List Op)
    (hf : ∀ a ∈ xs, WellFormedOp a) :
    (∃ t, xs = List.replicate t F) ∨
      (∃ core t, EndsInternal core ∧ xs = core ++ List.replicate t F) := by
  induction xs with
  | nil => exact Or.inl ⟨0, rfl⟩
  | cons a xs ih =>
    rcases ih (fun b hb => hf b (by simp [hb])) with ⟨t, rfl⟩ | ⟨core, t, hc, rfl⟩
    · by_cases ha : Internal a
      · exact Or.inr ⟨[a], t, ⟨[], a, ha, rfl⟩, rfl⟩
      · have hd : a.degree = 0 := by omega
        have hi := (hf a (by simp)).2 hd
        have he : a = F := by cases a; simp_all [F]
        exact Or.inl ⟨t + 1, by simp [List.replicate_succ, he]⟩
    · obtain ⟨init, b, hb, rfl⟩ := hc
      exact Or.inr ⟨(a :: init) ++ [b], t, ⟨a :: init, b, hb, rfl⟩, rfl⟩

private theorem min_slack_move {w : Int} {ys : List Op} {r : Nat}
    (ht : Trace (w - (r : Int)) ys) (hz : 0 ∈ slacks (w - (r : Int)) ys) :
    (slacks w (ys ++ List.replicate r F)).min? = some (r : Int) := by
  rw [slacks_append, slacks_leaves, List.append_nil,
    show w = w - (r : Int) + (r : Int) by omega, slacks_shift, List.min?_eq_some_iff]
  constructor
  · exact List.mem_map.mpr ⟨0, hz, by omega⟩
  · intro q hq
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hq
    have := slacks_nonneg ht z hz
    omega

private theorem widen_append_leaves {w : Int} {ys : List Op} {r : Nat}
    (ht : Trace (w - (r : Int)) ys) (he : width (w - (r : Int)) ys = 0) :
    Trace w (ys ++ List.replicate r F) ∧ width w (ys ++ List.replicate r F) = 0 := by
  have hw : width w ys = (r : Int) := by
    calc
      width w ys = width (w - (r : Int) + (r : Int)) ys := by rw [Int.sub_add_cancel]
      _ = (r : Int) := by rw [width_shift, he]; omega
  have ht' := trace_widen (r := (r : Int)) (by omega) ht
  rw [Int.sub_add_cancel] at ht'
  simp [ht', hw]

/-- The last internal step leaves t slots and has slack at most t-1.
Consequently the inverse always leaves at least one terminal leaf in place. -/
private theorem narrow_at_min {w : Int} {xs : List Op} {q : Int}
    (ht : Trace w xs) (he : width w xs = 0)
    (hm : (slacks w xs).min? = some q) :
    ∃ core t, EndsInternal core ∧ xs = core ++ List.replicate t F ∧
      0 ≤ q ∧ q < (t : Int) ∧
      Trace (w - q) (core ++ List.replicate (t - q.toNat) F) ∧
      width (w - q) (core ++ List.replicate (t - q.toNat) F) = 0 ∧
      0 ∈ slacks (w - q) (core ++ List.replicate (t - q.toNat) F) := by
  have ⟨hmem, hmin⟩ := List.min?_eq_some_iff.mp hm
  have hq := slacks_nonneg ht q hmem
  rcases split_terminal_leaves xs (trace_wellFormed ht) with ⟨t, rfl⟩ | ⟨core, t, hc, rfl⟩
  · simp at hm
  have hqt : q < (t : Int) := by
    obtain ⟨pre, a, ha, rfl⟩ := hc
    have hp := (trace_append _ _ _).mp ((trace_append _ _ _).mp ht).1
    have hpos : 1 ≤ a.slot := hp.2.1.1
    have hm' := hmin (width w pre - (a.slot : Int))
      (by simp [slacks, show a.degree ≠ 0 by omega])
    simp only [width_append, width_leaves, width, next] at he
    omega
  refine ⟨core, t, hc, rfl, hq, hqt, ?_, ?_, ?_⟩
  · have hcTrace := (trace_append _ _ _).mp ht
    have hf := trace_wellFormed hcTrace.1
    have hs : slacks (w - q) core = (slacks w core).map (· + -q) := by
      calc
        slacks (w - q) core = slacks (w + -q) core := by rw [Int.sub_eq_add_neg]
        _ = _ := slacks_shift .. 
    have hcore := (trace_of_slacks_core hc hf (w := w - q) (by
      rw [hs]
      intro z hz
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
      have := hmin b (by simpa using hb)
      omega)).1
    have hw : width w core = (t : Int) := by simp at he; omega
    rw [trace_append]
    refine ⟨hcore, (trace_leaves _ _).mpr (Or.inr ?_)⟩
    rw [Int.sub_eq_add_neg, width_shift, hw]
    omega
  · have hw : width w core = (t : Int) := by simp at he; omega
    have hshift : width (w - q) core = (t : Int) - q := by
      rw [Int.sub_eq_add_neg, width_shift, hw]; omega
    simp only [width_append, width_leaves, hshift]
    omega
  · simp only [slacks_append, slacks_leaves, List.append_nil] at hmem ⊢
    rw [Int.sub_eq_add_neg, slacks_shift]
    exact List.mem_map.mpr ⟨q, hmem, by omega⟩

theorem move_on_split {p k r : Nat} {pre ys : List Op}
    (hp : pre.length = p) (hs : StartsInternal ys) :
    move p ⟨k, pre ++ (List.replicate r F ++ ys)⟩ =
      ⟨k, pre ++ (ys ++ List.replicate r F)⟩ := by
  obtain ⟨a, tail, ha, rfl⟩ := hs
  have hF : isLeaf a = false := by simp [isLeaf, internal_ne_F ha]
  have hf : ∀ a ∈ List.replicate r F, isLeaf a := by
    intro a h
    have := List.eq_of_mem_replicate h
    subst a
    simp [isLeaf]
  simp [move, List.take_left' hp, List.drop_left' hp,
    List.dropWhile_append_of_pos hf, List.takeWhile_append_of_pos hf, hF, List.append_assoc]

private theorem restore_on_split {p k r : Nat} {pre ys : List Op}
    (hp : pre.length = p)
    (hm : (slacks (width k pre) (ys ++ List.replicate r F)).min? = some (r : Int)) :
    restore p ⟨k, pre ++ (ys ++ List.replicate r F)⟩ =
      ⟨k, pre ++ (List.replicate r F ++ ys)⟩ := by
  simp only [restore, List.take_left' hp, List.drop_left' hp, hm]
  simp

private theorem target_split {m p : Nat} {x : Word} (h : Target m p x) :
    StartsInternal (x.ops.drop p) := by
  have hp : p < x.ops.length := h.2.2.1.trans_eq h.2.1.symm
  have hin : Internal x.ops[p] := h.2.2.2 _
    (by simpa only [List.take_succ_eq_append_getElem hp] using
      (List.mem_append_right (x.ops.take p) (List.mem_singleton_self x.ops[p])))
  exact ⟨_, _, hin, List.drop_eq_getElem_cons hp⟩

private theorem target_of_split {m p k : Nat} {pre ys : List Op}
    (hp : pre.length = p) (hpre : ∀ a ∈ pre, Internal a) (hs : StartsInternal ys)
    (hl : Legal ⟨k, pre ++ ys⟩) (hm : (pre ++ ys).length = m) :
    Target m p ⟨k, pre ++ ys⟩ := by
  obtain ⟨a, rest, ha, rfl⟩ := hs
  refine ⟨hl, hm, by simp at hm; omega, ?_⟩
  have ht : (pre ++ a :: rest).take (p + 1) = pre ++ [a] := by
    rw [List.take_append]
    simp [hp, List.take_of_length_le]
  intro b hb
  change b ∈ (pre ++ a :: rest).take (p + 1) at hb
  rw [ht] at hb
  simp only [List.mem_append, List.mem_singleton] at hb
  rcases hb with hb | rfl
  · exact hpre b hb
  · exact ha

theorem source_move_split {m p : Nat} {x : Word} (h : A m p x) :
    ∃ pre r ys,
      pre.length = p ∧ (∀ a ∈ pre, Internal a) ∧ StartsInternal ys ∧
      x.ops = pre ++ (List.replicate r F ++ ys) ∧
      Trace x.root pre ∧ Trace (width x.root pre - (r : Int)) ys ∧
      width (width x.root pre - (r : Int)) ys = 0 ∧
      0 ∈ slacks (width x.root pre - (r : Int)) ys := by
  let pre := x.ops.take p
  let xs := x.ops.drop p
  have hx : pre ++ xs = x.ops := List.take_append_drop ..
  have ht := h.1.1
  rw [← hx, trace_append] at ht
  have he := h.1.2
  rw [← hx, width_append] at he
  have hz : 0 ∈ slacks (width x.root pre) xs := h.2.2.2
  obtain ⟨r, ys, hr, hs⟩ := split_leading_leaves xs (trace_wellFormed ht.2)
  rcases hs with rfl | hs
  · simp [hr] at hz
  refine ⟨pre, r, ys, ?_, h.2.2.1, hs, hx.symm.trans (congrArg (pre ++ ·) hr), ht.1,
    ?_, ?_, ?_⟩
  · have hn : xs ≠ [] := by intro eq; simp [eq, slacks] at hz
    have hlen := List.length_drop (l := x.ops) (i := p)
    change xs.length = x.ops.length - p at hlen
    have hpos : 0 < xs.length := List.length_pos_iff.mpr hn
    simp [pre, List.length_take]; omega
  · have htail := ((trace_append _ _ _).mp (hr ▸ ht.2)).2
    rw [width_leaves] at htail
    exact htail
  · simpa [hr] using he
  · simpa [hr] using hz

theorem move_target {m p : Nat} {x : Word} (h : A m p x) : Target m p (move p x) := by
  obtain ⟨pre, r, ys, hp, hpre, hs, hx, hpTrace, ht, he, _⟩ := source_move_split h
  obtain ⟨hy, hw⟩ := widen_append_leaves ht he
  have xeq : x = ⟨x.root, pre ++ (List.replicate r F ++ ys)⟩ := by cases x; simp_all
  have hmove : move p x = ⟨x.root, pre ++ (ys ++ List.replicate r F)⟩ := by
    conv_lhs => rw [xeq, move_on_split hp hs]
  rw [hmove]
  refine target_of_split hp hpre ?_ ?_ ?_
  · obtain ⟨a, rest, ha, rfl⟩ := hs
    exact ⟨a, rest ++ List.replicate r F, ha, rfl⟩
  · exact ⟨(trace_append _ _ _).mpr ⟨hpTrace, hy⟩, (width_append _ _ _).trans hw⟩
  · have hm := h.2.1
    simp only [hx, List.length_append, List.length_replicate] at hm ⊢
    omega

theorem restore_move {m p : Nat} {x : Word} (h : A m p x) : restore p (move p x) = x := by
  obtain ⟨pre, r, ys, hp, _, hs, hx, _, ht, _, hz⟩ := source_move_split h
  have xeq : x = ⟨x.root, pre ++ (List.replicate r F ++ ys)⟩ := by cases x; simp_all
  conv_lhs => rw [xeq, move_on_split hp hs, restore_on_split hp (min_slack_move ht hz)]
  exact xeq.symm

private theorem restore_split {m p : Nat} {x : Word} (h : Target m p x) :
    ∃ pre r ys, pre.length = p ∧ StartsInternal ys ∧
      x = ⟨x.root, pre ++ (ys ++ List.replicate r F)⟩ ∧
      restore p x = ⟨x.root, pre ++ (List.replicate r F ++ ys)⟩ ∧
      A m p (restore p x) := by
  let pre := x.ops.take p
  let xs := x.ops.drop p
  have hp : pre.length = p := by have := h.2.2.1; simp [pre, h.2.1, Nat.min_eq_left (by omega : p ≤ m)]
  have hx : pre ++ xs = x.ops := List.take_append_drop ..
  have ht := h.1.1
  rw [← hx, trace_append] at ht
  have he := h.1.2
  rw [← hx, width_append] at he
  have hs : StartsInternal xs := target_split h
  have hne : slacks (width x.root pre) xs ≠ [] := by
    obtain ⟨a, rest, ha, hr⟩ := hs
    simp [hr, slacks, show a.degree ≠ 0 by omega]
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (mt List.min?_eq_none_iff.mp hne)
  obtain ⟨core, t, hc, hr, hnonneg, hlt, hn, hf, hz⟩ := narrow_at_min ht.2 he hq
  let r := q.toNat
  let ys := core ++ List.replicate (t - r) F
  have hqt : (r : Int) = q := by dsimp [r]; omega
  have hx' : xs = ys ++ List.replicate r F := by
    rw [hr]
    simp only [ys, List.append_assoc, ← List.replicate_add]
    congr 2
    omega
  have hys : StartsInternal ys := by
    obtain ⟨a, rest, ha, hs⟩ := hs
    cases hy : ys with
    | nil =>
      have hf : a ∈ List.replicate r F := by
        rw [hx', hy] at hs
        rw [List.nil_append] at hs
        rw [hs]
        exact List.mem_cons_self
      exact (internal_ne_F ha (List.eq_of_mem_replicate hf)).elim
    | cons b tail =>
      rw [hx', hy] at hs
      have he := (List.cons.inj hs).1
      exact ⟨b, tail, he.symm ▸ ha, rfl⟩
  have hxeq : x = ⟨x.root, pre ++ (ys ++ List.replicate r F)⟩ := by
    rw [← hx']
    cases x
    simp_all
  have hrestore : restore p x = ⟨x.root, pre ++ (List.replicate r F ++ ys)⟩ := by
    conv_lhs => rw [hxeq]
    apply restore_on_split hp
    simpa only [← hx', hqt] using hq
  refine ⟨pre, r, ys, hp, hys, hxeq, hrestore, ?_⟩
  rw [hrestore]
  have hpre : ∀ a ∈ pre, Internal a := by
    intro a ha
    have hm : p < x.ops.length := h.2.2.1.trans_eq h.2.1.symm
    apply h.2.2.2 a
    rw [List.take_succ_eq_append_getElem hm]
    exact List.mem_append_left _ ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · simp only [trace_append, width_leaves]
      refine ⟨ht.1, ?_, ?_⟩
      · have : 1 ≤ width x.root pre - q := by
          obtain ⟨a, tail, _, hy⟩ := hys
          have hw : Trace (width x.root pre - q) (a :: tail) := hy ▸ hn
          have hslot := hw.1.1
          have hbound := hw.1.2.1
          omega
        exact (trace_leaves _ _).mpr (Or.inr (by omega))
      · rwa [hqt]
    · simpa only [Word.root, Word.ops, width_append, width_leaves, hqt] using (show width (width x.root pre - q) ys = 0 from hf)
  · have hm := h.2.1
    rw [← hx, hx'] at hm
    simp only [List.length_append, List.length_replicate] at hm ⊢
    omega
  · simpa [InternalPrefix, List.take_left' hp] using hpre
  · simpa only [Word.root, Word.ops, List.take_left' hp, List.drop_left' hp,
      slacks_append, slacks_leaves, width_leaves, List.nil_append, hqt] using (show 0 ∈ slacks (width x.root pre - q) ys from hz)

theorem restore_source {m p : Nat} {x : Word} (h : Target m p x) : A m p (restore p x) := by
  obtain ⟨_, _, _, _, _, _, _, ha⟩ := restore_split h
  exact ha

theorem move_restore {m p : Nat} {x : Word} (h : Target m p x) : move p (restore p x) = x := by
  obtain ⟨pre, r, ys, hp, hs, hx, hr, _⟩ := restore_split h
  rw [hr, move_on_split hp hs, ← hx]

end D5.S3.Combinatorics.Permutation.LinFu.Callan
