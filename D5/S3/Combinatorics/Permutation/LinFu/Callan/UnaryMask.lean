/- GID: D5/S3/Combinatorics/Permutation/LinFu/Callan/UnaryMask
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/Callan/UnaryMask
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rotating first-slot unary indicators preserves legality and tracks the threshold statistic. -/

import D5.S3.Combinatorics.Permutation.LinFu.Callan.LeafMoves

/-! Rotating first-slot unary indicators preserves legality and tracks the threshold statistic. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu.Callan

def mark (a : Op) : Bool := decide (a = B)
def unmarked (xs : List Op) := xs.filter (fun a => !mark a)

def place : List Bool → List Op → List Op
  | [], _ => []
  | true :: ms, ys => B :: place ms ys
  | false :: ms, y :: ys => y :: place ms ys
  | false :: _, [] => []

private theorem mask_count_false (xs : List Op) :
    (xs.map mark).count false = (unmarked xs).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases he : mark a <;> simp [he, unmarked] at ih ⊢ <;> omega

private theorem place_mask (xs : List Op) : place (xs.map mark) (unmarked xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : a = B
    · subst a
      have hb : mark B = true := by simp [mark]
      simpa [mark, unmarked, place] using congrArg (B :: ·) ih
    · have hb : mark a = false := by simp [mark, ha]
      simpa [hb, unmarked, place] using congrArg (a :: ·) ih

private theorem place_spec {ms : List Bool} {ys : List Op} (hl : ms.count false = ys.length)
    (hy : ∀ y ∈ ys, mark y = false) :
    (place ms ys).map mark = ms ∧ unmarked (place ms ys) = ys ∧
      (place ms ys).Perm (List.replicate (ms.count true) B ++ ys) := by
  induction ms generalizing ys with
  | nil =>
    have : ys = [] := List.length_eq_zero_iff.mp hl.symm
    subst ys
    exact ⟨rfl, rfl, .nil⟩
  | cons b ms ih =>
    cases b with
    | true =>
      have hb : mark B = true := by simp [mark]
      obtain ⟨h₁, h₂, h₃⟩ := ih (by simpa using hl) hy
      refine ⟨by simp [place, hb, h₁], ?_, ?_⟩
      · simpa [place, unmarked, hb] using h₂
      · simpa [place, List.replicate_succ] using h₃.cons B
    | false =>
      cases ys with
      | nil => simp at hl
      | cons y ys =>
        have hmark := hy y List.mem_cons_self
        obtain ⟨h₁, h₂, h₃⟩ := ih (by simpa using hl)
          (fun a ha => hy a (List.mem_cons_of_mem _ ha))
        refine ⟨by simp [place, hmark, h₁], ?_, ?_⟩
        · simpa [place, unmarked, hmark] using congrArg (y :: ·) h₂
        · simp only [place, List.count_cons]
          change (y :: place ms ys).Perm (List.replicate (ms.count true + 0) B ++ y :: ys)
          exact (h₃.cons y).trans List.perm_middle.symm

def rotateMask (n : Nat) (xs : List Op) : List Op :=
  place ((xs.map mark).rotate n) (unmarked xs)

private theorem rotateMask_spec (n : Nat) (xs : List Op) :
    (rotateMask n xs).map mark = (xs.map mark).rotate n ∧
    unmarked (rotateMask n xs) = unmarked xs ∧ (rotateMask n xs).Perm xs := by
  have hlen : ((xs.map mark).rotate n).count false = (unmarked xs).length :=
    (((xs.map mark).rotate_perm n).count_eq false).trans (mask_count_false xs)
  have hun : ∀ y ∈ unmarked xs, mark y = false := by
    intro y h
    simpa using (List.mem_filter.mp h).2
  obtain ⟨h₁, h₂, h₃⟩ := place_spec hlen hun
  obtain ⟨_, _, h₄⟩ := place_spec (mask_count_false xs) hun
  rw [place_mask] at h₄
  rw [((xs.map mark).rotate_perm n).count_eq true] at h₃
  exact ⟨h₁, h₂, h₃.trans h₄.symm⟩

private theorem rotateMask_comp (n m : Nat) (xs : List Op) (h : n + m = xs.length) :
    rotateMask m (rotateMask n xs) = xs := by
  obtain ⟨hm, hu, _⟩ := rotateMask_spec n xs
  rw [rotateMask, hm, hu, List.rotate_rotate, h, ← List.length_map (f := mark),
    List.rotate_length, place_mask]

@[simp] theorem next_B (w : Int) : next w B = w := by simp [next, B]

private theorem width_unmarked (w : Int) (xs : List Op) :
    width w (unmarked xs) = width w xs := by
  induction xs generalizing w with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : a = B
    · subst a
      simpa [unmarked, mark, width] using ih w
    · simpa [unmarked, mark, ha, width] using ih (next w a)

private theorem trace_unmarked {w : Int} {xs : List Op} (h : Trace w xs) :
    Trace w (unmarked xs) := by
  induction xs generalizing w with
  | nil => trivial
  | cons a xs ih =>
    by_cases ha : a = B
    · subst a
      have ht := ih h.2
      simpa [unmarked, mark] using ht
    · have ht := ih h.2
      simpa [unmarked, mark, ha, Trace] using And.intro h.1 ht

private theorem trace_of_unmarked {w : Int} {xs : List Op} (hw : 1 ≤ w)
    (hi : ∀ a ∈ xs, Internal a) (ht : Trace w (unmarked xs)) : Trace w xs := by
  induction xs generalizing w with
  | nil => trivial
  | cons a xs ih =>
    have hh : ∀ b ∈ xs, Internal b := fun b hb => hi b (List.mem_cons_of_mem _ hb)
    by_cases ha : a = B
    · subst a
      have he : Trace w (unmarked xs) := by simpa [unmarked, mark] using ht
      refine ⟨by simp [Fits, B, hw], ?_⟩
      rw [next_B]
      exact ih hw hh he
    · have he : Trace w (a :: unmarked xs) := by simpa [unmarked, mark, ha] using ht
      have hdeg := hi a List.mem_cons_self
      exact ⟨he.1, ih (by simp [next]; omega) hh he.2⟩

theorem rotateMask_trace {n : Nat} {w : Int} {xs : List Op}
    (hw : 1 ≤ w) (hi : ∀ a ∈ xs, Internal a) (ht : Trace w xs) :
    Trace w (rotateMask n xs) := by
  obtain ⟨_, hu, hp⟩ := rotateMask_spec n xs
  exact trace_of_unmarked hw (fun a ha => hi a (hp.mem_iff.mp ha)) (hu ▸ trace_unmarked ht)

private theorem rotateMask_width (n : Nat) (w : Int) (xs : List Op) :
    width w (rotateMask n xs) = width w xs := by
  rw [← width_unmarked w (rotateMask n xs), (rotateMask_spec n xs).2.1, width_unmarked]

def turn (p n : Nat) (x : Word) : Word :=
  ⟨x.root, rotateMask n (x.ops.take (p + 1)) ++ x.ops.drop (p + 1)⟩

theorem turn_split {p n : Nat} {x : Word} (h : p < x.ops.length) :
    ((turn p n x).ops.take (p + 1) = rotateMask n (x.ops.take (p + 1))) ∧
      (turn p n x).ops.drop (p + 1) = x.ops.drop (p + 1) := by
  have hlen : (rotateMask n (x.ops.take (p + 1))).length = p + 1 := by
    rw [(rotateMask_spec n _).2.2.length_eq, List.length_take, Nat.min_eq_left (by omega)]
  exact ⟨List.take_left' hlen, List.drop_left' hlen⟩

theorem turn_perm (p n : Nat) (x : Word) : (turn p n x).ops.Perm x.ops := by
  simpa only [turn, List.take_append_drop] using
    ((rotateMask_spec n (x.ops.take (p + 1))).2.2.append_right (x.ops.drop (p + 1)))

theorem turn_target {m p : Nat} (n : Nat) {x : Word} (h : Target m p x) :
    Target m p (turn p n x) := by
  let pre := x.ops.take (p + 1)
  let ys := x.ops.drop (p + 1)
  have hx : pre ++ ys = x.ops := List.take_append_drop ..
  have hpos := h.2.2.1
  have hlen : p < x.ops.length := hpos.trans_eq h.2.1.symm
  have hne : x.ops ≠ [] := by intro eq; simp [eq] at hlen
  have hroot := legal_root_pos h.1 hne
  have ht := h.1.1
  have he := h.1.2
  rw [← hx, trace_append] at ht
  rw [← hx, width_append] at he
  have hw := rotateMask_width n (x.root : Int) pre
  refine ⟨⟨?_, ?_⟩, (turn_perm p n x).length_eq.trans h.2.1, hpos, ?_⟩
  · change Trace x.root (rotateMask n pre ++ ys)
    rw [trace_append, hw]
    exact ⟨rotateMask_trace (by omega) h.2.2.2 ht.1, ht.2⟩
  · change width x.root (rotateMask n pre ++ ys) = 0
    rwa [width_append, hw]
  · intro a ha
    rw [(turn_split (n := n) hlen).1] at ha
    exact h.2.2.2 a ((rotateMask_spec n pre).2.2.mem_iff.mp ha)

theorem turn_comp {p n r : Nat} {x : Word} (h : p < x.ops.length)
    (hrot : n + r = p + 1) : turn p r (turn p n x) = x := by
  obtain ⟨hpre, hsuf⟩ := turn_split (n := n) h
  have hlen : n + r = (x.ops.take (p + 1)).length := by
    rw [List.length_take, Nat.min_eq_left (by omega), hrot]
  have hops : (turn p r (turn p n x)).ops = x.ops := by
    change rotateMask r ((turn p n x).ops.take (p + 1)) ++
      (turn p n x).ops.drop (p + 1) = x.ops
    rw [hpre, hsuf, rotateMask_comp n r _ hlen, List.take_append_drop]
  cases x
  simp_all [turn]

def firstB (xs : List Op) : Nat := unary (xs.take 1)

theorem turn_firstB {p : Nat} {x : Word} (h : p < x.ops.length) :
    firstB (turn p p x).ops = if x.ops[p] = B then 1 else 0 := by
  have hlen : (x.ops.take p).length = p := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
  have hm := (rotateMask_spec p (x.ops.take (p + 1))).1
  have hrot : ((x.ops.take (p + 1)).map mark).rotate p =
      mark x.ops[p] :: (x.ops.take p).map mark := by
    rw [List.take_succ_eq_append_getElem h, List.map_append, List.map_singleton]
    simpa only [List.length_map, hlen, List.singleton_append] using
      List.rotate_append_length_eq ((x.ops.take p).map mark) [mark x.ops[p]]
  rw [hrot] at hm
  generalize hr : rotateMask p (x.ops.take (p + 1)) = zs at hm
  cases zs with
  | nil => simp at hm
  | cons b zs =>
    have hb : mark b = mark x.ops[p] := (List.cons.inj hm).1
    have hbool : b = B ↔ x.ops[p] = B := by
      simpa [mark] using hb
    by_cases he : x.ops[p] = B
    · have hbe := hbool.mpr he
      simp [firstB, turn, hr, unary, he, hbe]
    · have hbe : b ≠ B := fun h => he (hbool.mp h)
      simp [firstB, turn, hr, unary, he, hbe]

end D5.S3.Combinatorics.Permutation.LinFu.Callan
