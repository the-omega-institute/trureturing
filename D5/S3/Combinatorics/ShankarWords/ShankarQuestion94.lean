/- GID: D5/S3/Combinatorics/ShankarWords/ShankarQuestion94
   generality: G
   mirror-B: D5/B/S3/Combinatorics/ShankarWords/ShankarQuestion94
   mirror-E: none(waiver:constructive-structural-bijection)
   anchors: []
   utility: none
   digest: Three compatible Dyck paths and a bijection on each cut-parameter fiber. -/

import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Count
import Mathlib.Logic.Equiv.Basic
import D5.S3.Combinatorics.ShankarWords.ActualWordExtremal

/-!
# Shankar's Question 9.4

The 12, 23 and 13 projections give three Dyck paths. The first two
projections locate every 2 at a vertex of the third. The compatibility
test at each such vertex enforces 321 avoidance.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.ShankarWords.ShankarQuestion94

open List DyckStep
open D5.S3.Combinatorics.ShankarWords.ActualWordExtremal

private def Alphabet (a b : ℕ) (w : List ℕ) : Prop :=
  ∀ x ∈ w, x = a ∨ x = b

private def Ternary (w : List ℕ) : Prop :=
  ∀ x ∈ w, x = 1 ∨ x = 2 ∨ x = 3

private def erase (a : ℕ) (w : List ℕ) : List ℕ :=
  w.filter (· != a)

@[local simp] private theorem erase_cons (a x : ℕ) (xs : List ℕ) :
    erase a (x :: xs) = if x ≠ a then x :: erase a xs else erase a xs := by
  by_cases h : x = a <;> simp [erase, h]

/-- Counts of letter a before the successive copies of 2. -/
def offsets (a : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs =>
      if x = 2 then 0 :: offsets a xs
      else if x = a then (offsets a xs).map Nat.succ
      else offsets a xs

/-- The vertex of a 1/3-path after some prefix. -/
def Vertex (c : List ℕ) (g h : ℕ) : Prop :=
  ∃ p q, c = p ++ q ∧ p.count 1 = g ∧ p.count 3 = h

private theorem vertex_cons_one (c : List ℕ) (g h : ℕ) :
    Vertex (1 :: c) (g + 1) h ↔ Vertex c g h := by
  constructor
  · rintro ⟨p, q, he, hg, hh⟩
    cases p with
    | nil => simp at hg
    | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      exact ⟨xs, q, he, by simp at hg; omega, by simpa using hh⟩
  · rintro ⟨p, q, he, hg, hh⟩
    exact ⟨1 :: p, q, by simp [he], by simp [hg], by simp [hh]⟩

private theorem vertex_cons_three (c : List ℕ) (g h : ℕ) :
    Vertex (3 :: c) g (h + 1) ↔ Vertex c g h := by
  constructor
  · rintro ⟨p, q, he, hg, hh⟩
    cases p with
    | nil => simp at hh
    | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      exact ⟨xs, q, he, by simpa using hg, by simp at hh; omega⟩
  · rintro ⟨p, q, he, hg, hh⟩
    exact ⟨3 :: p, q, by simp [he], by simp [hg], by simp [hh]⟩

private theorem vertex_zero_left (c : List ℕ) (h : ℕ) (hv : Vertex (1 :: c) 0 h) :
    h = 0 := by
  obtain ⟨p, q, he, hg, hh⟩ := hv
  cases p with
  | nil => simpa using hh.symm
  | cons x xs =>
    simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, _⟩ := he
    simp at hg

private theorem vertex_zero_right (c : List ℕ) (g : ℕ) (hv : Vertex (3 :: c) g 0) :
    g = 0 := by
  obtain ⟨p, q, he, hg, hh⟩ := hv
  cases p with
  | nil => simpa using hg.symm
  | cons x xs =>
    simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, _⟩ := he
    simp at hh

private theorem vertex_origin (c : List ℕ) : Vertex c 0 0 := ⟨[], c, rfl, rfl, rfl⟩

private theorem vertices_cons_one (c : List ℕ) (gs hs : List ℕ) :
    List.Forall₂ (Vertex (1 :: c)) (gs.map Nat.succ) hs ↔
      List.Forall₂ (Vertex c) gs hs := by
  rw [List.forall₂_map_left_iff]
  exact ⟨fun h => h.imp (fun _ _ h => (vertex_cons_one _ _ _).mp h),
    fun h => h.imp (fun _ _ h => (vertex_cons_one _ _ _).mpr h)⟩

private theorem vertices_cons_three (c : List ℕ) (gs hs : List ℕ) :
    List.Forall₂ (Vertex (3 :: c)) gs (hs.map Nat.succ) ↔
      List.Forall₂ (Vertex c) gs hs := by
  rw [List.forall₂_map_right_iff]
  exact ⟨fun h => h.imp (fun _ _ h => (vertex_cons_three _ _ _).mp h),
    fun h => h.imp (fun _ _ h => (vertex_cons_three _ _ _).mpr h)⟩

/-- Compatibility before imposing the Dyck prefix and 321-avoidance conditions. -/
private structure Compatible (a b c : List ℕ) : Prop where
  lettersA : Alphabet 1 2 a
  lettersB : Alphabet 2 3 b
  lettersC : Alphabet 1 3 c
  ones : a.count 1 = c.count 1
  twos : a.count 2 = b.count 2
  threes : b.count 3 = c.count 3
  vertices : List.Forall₂ (Vertex c) (offsets 1 a) (offsets 3 b)

private theorem alphabet_cons {a b x : ℕ} {xs : List ℕ} :
    Alphabet a b (x :: xs) ↔ (x = a ∨ x = b) ∧ Alphabet a b xs := by
  simp [Alphabet, or_imp, forall_and]

private theorem compat_cons_two (a b c : List ℕ) :
    Compatible (2 :: a) (2 :: b) c ↔ Compatible a b c := by
  constructor
  · intro h
    refine ⟨(alphabet_cons.mp h.lettersA).2, (alphabet_cons.mp h.lettersB).2,
      h.lettersC, ?_, ?_, ?_, ?_⟩
    · simpa using h.ones
    · simpa using h.twos
    · simpa using h.threes
    · exact (by simpa [offsets] using h.vertices : Vertex c 0 0 ∧ _).2
  · intro h
    refine ⟨alphabet_cons.mpr ⟨Or.inr rfl, h.lettersA⟩,
      alphabet_cons.mpr ⟨Or.inl rfl, h.lettersB⟩, h.lettersC, ?_, ?_, ?_, ?_⟩
    · simpa using h.ones
    · simpa using h.twos
    · simpa using h.threes
    · simpa [offsets] using List.Forall₂.cons (vertex_origin c) h.vertices

private theorem compat_cons_one (a b c : List ℕ) :
    Compatible (1 :: a) b (1 :: c) ↔ Compatible a b c := by
  constructor
  · intro h
    refine ⟨(alphabet_cons.mp h.lettersA).2, h.lettersB, (alphabet_cons.mp h.lettersC).2,
      ?_, ?_, ?_, ?_⟩
    · simpa using h.ones
    · simpa using h.twos
    · simpa using h.threes
    · apply (vertices_cons_one c _ _).mp
      simpa [offsets] using h.vertices
  · intro h
    refine ⟨alphabet_cons.mpr ⟨Or.inl rfl, h.lettersA⟩, h.lettersB,
      alphabet_cons.mpr ⟨Or.inl rfl, h.lettersC⟩, ?_, ?_, ?_, ?_⟩
    · simpa using h.ones
    · simpa using h.twos
    · simpa using h.threes
    · simpa [offsets] using (vertices_cons_one c _ _).mpr h.vertices

private theorem compat_cons_three (a b c : List ℕ) :
    Compatible a (3 :: b) (3 :: c) ↔ Compatible a b c := by
  constructor
  · intro h
    refine ⟨h.lettersA, (alphabet_cons.mp h.lettersB).2, (alphabet_cons.mp h.lettersC).2,
      ?_, ?_, ?_, ?_⟩
    · simpa using h.ones
    · simpa using h.twos
    · simpa using h.threes
    · apply (vertices_cons_three c _ _).mp
      simpa [offsets] using h.vertices
  · intro h
    refine ⟨h.lettersA, alphabet_cons.mpr ⟨Or.inr rfl, h.lettersB⟩,
      alphabet_cons.mpr ⟨Or.inr rfl, h.lettersC⟩, ?_, ?_, ?_, ?_⟩
    · simpa using h.ones
    · simpa using h.twos
    · simpa using h.threes
    · simpa [offsets] using (vertices_cons_three c _ _).mpr h.vertices

/-- Insert 2 when both paths reach its vertex; otherwise follow the next 1/3 step. -/
private def insert : List ℕ → List ℕ → List ℕ → List ℕ
  | 2 :: a, 2 :: b, c => 2 :: insert a b c
  | 1 :: a, b, 1 :: c => 1 :: insert a b c
  | a, 3 :: b, 3 :: c => 3 :: insert a b c
  | _, _, _ => []
termination_by a b c => a.length + b.length + c.length
decreasing_by all_goals simp_wf; omega

private theorem projection_compatible (w : List ℕ) (hw : Ternary w) :
    Compatible (erase 3 w) (erase 1 w) (erase 2 w) := by
  induction w with
  | nil =>
    exact ⟨by simp [Alphabet, erase], by simp [Alphabet, erase], by simp [Alphabet, erase],
      rfl, rfl, rfl, .nil⟩
  | cons x xs ih =>
    have htail : Ternary xs := fun y hy => hw y (by simp [hy])
    have hx := hw x (by simp)
    rcases hx with rfl | rfl | rfl
    · simpa [erase] using (compat_cons_one _ _ _).mpr (ih htail)
    · simpa [erase] using (compat_cons_two _ _ _).mpr (ih htail)
    · simpa [erase] using (compat_cons_three _ _ _).mpr (ih htail)

private theorem insert_projection (w : List ℕ) (hw : Ternary w) :
    insert (erase 3 w) (erase 1 w) (erase 2 w) = w := by
  induction w with
  | nil => simp [erase, insert]
  | cons x xs ih =>
    have hh := ih (fun y hy => hw y (by simp [hy]))
    rcases hw x (by simp) with rfl | rfl | rfl
    · simpa [erase, insert] using congrArg (List.cons 1) hh
    · simpa [erase, insert] using congrArg (List.cons 2) hh
    · have : insert (erase 3 xs) (3 :: erase 1 xs) (3 :: erase 2 xs) =
          3 :: insert (erase 3 xs) (erase 1 xs) (erase 2 xs) := by
        cases h : erase 3 xs <;> simp [insert]
      simp [this, hh]

private theorem offsets_zero_head (d : ℕ) (hd : d ≠ 2) (w : List ℕ)
    (hw : Alphabet d 2 w) (hoff : ∃ es, offsets d w = 0 :: es) : ∃ ws, w = 2 :: ws := by
  obtain ⟨es, he⟩ := hoff
  cases w with
  | nil => simp [offsets] at he
  | cons x xs =>
    rcases (alphabet_cons.mp hw).1 with hx | hx
    · subst x
      simp [offsets, hd] at he
      cases hh : offsets d xs <;> simp [hh] at he
    · exact ⟨xs, congrArg (fun n => n :: xs) hx⟩

private theorem compatible_head_one (a b c : List ℕ) (h : Compatible a b (1 :: c)) :
    (∃ as, a = 1 :: as) ∨ (∃ as bs, a = 2 :: as ∧ b = 2 :: bs) := by
  cases a with
  | nil =>
    have ho := h.ones
    simp at ho
  | cons x xs =>
    rcases (alphabet_cons.mp h.lettersA).1 with rfl | rfl
    · exact Or.inl ⟨xs, rfl⟩
    · right
      have hv := h.vertices
      simp only [offsets] at hv
      obtain ⟨y, ys, hvertex, _, hy⟩ := List.forall₂_cons_left_iff.mp hv
      have hy0 := vertex_zero_left c y hvertex
      subst y
      have hb : Alphabet 3 2 b := fun x hx => (h.lettersB x hx).symm
      obtain ⟨bs, hbs⟩ := offsets_zero_head 3 (by decide) b hb ⟨ys, hy⟩
      exact ⟨xs, bs, rfl, hbs⟩

private theorem compatible_head_three (a b c : List ℕ) (h : Compatible a b (3 :: c)) :
    (∃ bs, b = 3 :: bs) ∨ (∃ as bs, a = 2 :: as ∧ b = 2 :: bs) := by
  cases b with
  | nil =>
    have ho := h.threes
    simp at ho
  | cons x xs =>
    rcases (alphabet_cons.mp h.lettersB).1 with rfl | rfl
    · right
      have hv := h.vertices
      simp only [offsets] at hv
      obtain ⟨y, ys, hvertex, _, hy⟩ := List.forall₂_cons_right_iff.mp hv
      have hy0 := vertex_zero_right c y hvertex
      subst y
      obtain ⟨as, has⟩ := offsets_zero_head 1 (by decide) a h.lettersA ⟨ys, hy⟩
      exact ⟨as, xs, has, rfl⟩
    · exact Or.inl ⟨xs, rfl⟩

private theorem compatible_head (a b c : List ℕ) (h : Compatible a b c) :
    (a = [] ∧ b = [] ∧ c = []) ∨
    (∃ as bs, a = 2 :: as ∧ b = 2 :: bs) ∨
    (∃ as cs, a = 1 :: as ∧ c = 1 :: cs) ∨
    (∃ bs cs, b = 3 :: bs ∧ c = 3 :: cs) := by
  cases c with
  | nil =>
    have ha := h.ones
    have hb := h.threes
    have ht := h.twos
    change a.count 1 = 0 at ha
    change b.count 3 = 0 at hb
    cases a with
    | nil =>
      cases b with
      | nil => exact Or.inl ⟨rfl, rfl, rfl⟩
      | cons y ys =>
        rcases (alphabet_cons.mp h.lettersB).1 with rfl | rfl
        · simp at ht
        · simp at hb
    | cons x xs =>
      rcases (alphabet_cons.mp h.lettersA).1 with rfl | rfl
      · simp at ha
      · cases b with
        | nil => simp at ht
        | cons y ys =>
          rcases (alphabet_cons.mp h.lettersB).1 with rfl | rfl
          · exact Or.inr (Or.inl ⟨xs, ys, rfl, rfl⟩)
          · simp at hb
  | cons x xs =>
    rcases (alphabet_cons.mp h.lettersC).1 with rfl | rfl
    · rcases compatible_head_one a b xs h with ⟨as, has⟩ | ⟨as, bs, has, hbs⟩
      · exact Or.inr (Or.inr (Or.inl ⟨as, xs, has, rfl⟩))
      · exact Or.inr (Or.inl ⟨as, bs, has, hbs⟩)
    · rcases compatible_head_three a b xs h with ⟨bs, hbs⟩ | ⟨as, bs, has, hbs⟩
      · exact Or.inr (Or.inr (Or.inr ⟨bs, xs, hbs, rfl⟩))
      · exact Or.inr (Or.inl ⟨as, bs, has, hbs⟩)

private theorem insert_three (a b c : List ℕ) :
    insert a (3 :: b) (3 :: c) = 3 :: insert a b c := by
  cases a <;> simp [insert]

private theorem insert_projects (a b c : List ℕ) (h : Compatible a b c) :
    Ternary (insert a b c) ∧
    erase 3 (insert a b c) = a ∧
    erase 1 (insert a b c) = b ∧
    erase 2 (insert a b c) = c := by
  induction hn : a.length + b.length + c.length using Nat.strong_induction_on
    generalizing a b c with
  | h n ih =>
    rcases compatible_head a b c h with ⟨rfl, rfl, rfl⟩ |
      ⟨as, bs, rfl, rfl⟩ | ⟨as, cs, rfl, rfl⟩ | ⟨bs, cs, rfl, rfl⟩
    · simp [insert, erase, Ternary]
    · obtain ⟨hw, ha, hb, hc⟩ := ih _ (by simp at hn; omega) as bs c
        ((compat_cons_two _ _ _).mp h) rfl
      simpa [insert, ha, hb, hc, Ternary] using hw
    · obtain ⟨hw, ha, hb, hc⟩ := ih _ (by simp at hn; omega) as b cs
        ((compat_cons_one _ _ _).mp h) rfl
      simpa [insert, ha, hb, hc, Ternary] using hw
    · obtain ⟨hw, ha, hb, hc⟩ := ih _ (by simp at hn; omega) a bs cs
        ((compat_cons_three _ _ _).mp h) rfl
      simpa [insert_three, ha, hb, hc, Ternary] using hw

private theorem erase_count (a b : ℕ) (w : List ℕ) (h : b ≠ a) :
    (erase a w).count b = w.count b := by
  apply List.count_filter
  simp [h]

private theorem erase_append (a : ℕ) (p q : List ℕ) :
    erase a (p ++ q) = erase a p ++ erase a q := by
  simp [erase]

private theorem erase_take (a : ℕ) (w : List ℕ) (n : ℕ) :
    ∃ m, (erase a w).take n = erase a (w.take m) := by
  induction w generalizing n with
  | nil => exact ⟨0, by simp [erase]⟩
  | cons x xs ih =>
    cases n with
    | zero => exact ⟨0, rfl⟩
    | succ n =>
      by_cases hx : x = a
      · obtain ⟨m, hm⟩ := ih (n + 1)
        exact ⟨m + 1, by simpa [hx] using hm⟩
      · obtain ⟨m, hm⟩ := ih n
        exact ⟨m + 1, by simp [hx, hm]⟩

private theorem length_counts (w : List ℕ) (hw : Ternary w) :
    w.length = w.count 1 + w.count 2 + w.count 3 := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    have h := ih (fun y hy => hw y (by simp [hy]))
    rcases hw x (by simp) with rfl | rfl | rfl <;> simp <;> omega

private theorem lattice_all (w : List ℕ) (h : IsLattice w) (n : ℕ) :
    (w.take n).count 2 ≤ (w.take n).count 1 ∧
      (w.take n).count 3 ≤ (w.take n).count 2 := by
  by_cases hn : n ≤ w.length
  · exact h ⟨n, by omega⟩
  · have hh := h ⟨w.length, by omega⟩
    simpa [List.take_of_length_le (show w.length ≤ n by omega)] using hh

/-- An ordered two-letter projection, before recoding the letters as DyckStep. -/
private structure RawDyck (a b k : ℕ) (w : List ℕ) : Prop where
  alphabet : Alphabet a b w
  east : w.count a = k
  north : w.count b = k
  ballot : ∀ n, (w.take n).count b ≤ (w.take n).count a

private def encode (a : ℕ) (w : List ℕ) : List DyckStep :=
  w.map (fun x => if x = a then U else D)

def decode (a b : ℕ) (p : List DyckStep) : List ℕ :=
  p.map (fun s => match s with | U => a | D => b)

private theorem encode_counts (a b : ℕ) (hab : a ≠ b) (w : List ℕ) (hw : Alphabet a b w) :
    (encode a w).count U = w.count a ∧ (encode a w).count D = w.count b := by
  induction w with
  | nil => simp [encode]
  | cons x xs ih =>
    obtain ⟨hu, hd⟩ := ih (alphabet_cons.mp hw).2
    simp only [encode] at hu hd
    rcases (alphabet_cons.mp hw).1 with hx | hx <;> subst x <;>
      simp [encode, hab, Ne.symm hab, hu, hd]

private theorem decode_encode (a b : ℕ) (w : List ℕ) (hw : Alphabet a b w) :
    decode a b (encode a w) = w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    have ht := ih (alphabet_cons.mp hw).2
    rcases (alphabet_cons.mp hw).1 with hx | hx
    · subst x
      simpa [decode, encode] using congrArg (List.cons a) ht
    · subst x
      by_cases hab : b = a
      · subst b
        simpa [decode, encode] using congrArg (List.cons a) ht
      · simpa [decode, encode, hab] using congrArg (List.cons b) ht

private theorem decode_alphabet (a b : ℕ) (p : List DyckStep) : Alphabet a b (decode a b p) := by
  intro x hx
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
  cases s <;> simp

private theorem encode_decode (a b : ℕ) (hab : a ≠ b) (p : List DyckStep) :
    encode a (decode a b p) = p := by
  induction p with
  | nil => rfl
  | cons s ss ih =>
    cases s with
    | U => simpa [encode, decode] using congrArg (List.cons U) ih
    | D => simpa [encode, decode, Ne.symm hab] using congrArg (List.cons D) ih

private theorem encode_take (a : ℕ) (w : List ℕ) (n : ℕ) :
    encode a (w.take n) = (encode a w).take n := by simp [encode]
private theorem decode_take (a b : ℕ) (p : List DyckStep) (n : ℕ) :
    decode a b (p.take n) = (decode a b p).take n := by simp [decode]

private def pathOf (a b k : ℕ) (hab : a ≠ b) (w : List ℕ) (hw : RawDyck a b k w) :
    DyckWord where
  toList := encode a w
  count_U_eq_count_D := by
    obtain ⟨hu, hd⟩ := encode_counts a b hab w hw.alphabet
    rw [hu, hd, hw.east, hw.north]
  count_D_le_count_U n := by
    rw [← encode_take]
    have hal : Alphabet a b (w.take n) := fun x hx => hw.alphabet x (List.mem_of_mem_take hx)
    obtain ⟨hu, hd⟩ := encode_counts a b hab _ hal
    rw [hu, hd]
    exact hw.ballot n

private theorem pathOf_semilength (a b k : ℕ) (hab : a ≠ b) (w : List ℕ)
    (hw : RawDyck a b k w) : (pathOf a b k hab w hw).semilength = k := by
  exact (encode_counts a b hab w hw.alphabet).1.trans hw.east

private theorem decode_raw (a b k : ℕ) (hab : a ≠ b) (p : DyckWord)
    (hp : p.semilength = k) : RawDyck a b k (decode a b p.toList) := by
  have hal := decode_alphabet a b p.toList
  obtain ⟨hu, hd⟩ := encode_counts a b hab _ hal
  rw [encode_decode a b hab] at hu hd
  refine ⟨hal, hu.symm.trans hp, hd.symm.trans (p.count_U_eq_count_D.symm.trans hp), ?_⟩
  intro n
  rw [← decode_take]
  obtain ⟨hu, hd⟩ := encode_counts a b hab _ (decode_alphabet a b (p.toList.take n))
  rw [encode_decode a b hab] at hu hd
  rw [← hu, ← hd]
  exact p.count_D_le_count_U n

private theorem raw_projections (k : ℕ) (w : List ℕ) (hw : IsAdmissible k w) :
    RawDyck 1 2 k (erase 3 w) ∧ RawDyck 2 3 k (erase 1 w) ∧
      RawDyck 1 3 k (erase 2 w) := by
  obtain ⟨_, hal, h1, h2, h3, hl, _⟩ := hw
  have ht : Ternary w := by
    intro x hx
    obtain ⟨hlo, hhi⟩ := hal x hx
    omega
  have hc := projection_compatible w ht
  refine ⟨⟨hc.lettersA, (erase_count _ _ _ (by decide)).trans h1,
    (erase_count _ _ _ (by decide)).trans h2, ?_⟩,
    ⟨hc.lettersB, (erase_count _ _ _ (by decide)).trans h2,
    (erase_count _ _ _ (by decide)).trans h3, ?_⟩,
    ⟨hc.lettersC, (erase_count _ _ _ (by decide)).trans h1,
    (erase_count _ _ _ (by decide)).trans h3, ?_⟩⟩
  · intro n
    obtain ⟨m, hm⟩ := erase_take 3 w n
    rw [hm, erase_count _ _ _ (by decide), erase_count _ _ _ (by decide)]
    exact (lattice_all w hl m).1
  · intro n
    obtain ⟨m, hm⟩ := erase_take 1 w n
    rw [hm, erase_count _ _ _ (by decide), erase_count _ _ _ (by decide)]
    exact (lattice_all w hl m).2
  · intro n
    obtain ⟨m, hm⟩ := erase_take 2 w n
    rw [hm, erase_count _ _ _ (by decide), erase_count _ _ _ (by decide)]
    exact (lattice_all w hl m).2.trans (lattice_all w hl m).1

private theorem offsets_erase_one (w : List ℕ) : offsets 3 (erase 1 w) = offsets 3 w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = 1
    · subst x
      simp [offsets, ih]
    · simp [erase_cons, h, offsets, ih]

private theorem offsets_erase_three (w : List ℕ) : offsets 1 (erase 3 w) = offsets 1 w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = 3
    · subst x
      simp [offsets, ih]
    · simp [erase_cons, h, offsets, ih]

/-- Pointwise pair conditions are exactly the conditions at each occurrence of 2. -/
private theorem offsets_split (w : List ℕ) (R : ℕ → ℕ → Prop) :
    List.Forall₂ R (offsets 1 w) (offsets 3 w) ↔
      ∀ p q, w = p ++ 2 :: q → R (p.count 1) (p.count 3) := by
  induction w generalizing R with
  | nil =>
    constructor
    · intro _ p q he
      have h := congrArg List.length he
      simp at h
    · intro _
      exact .nil
  | cons x xs ih =>
    have split :
        (∀ p q, x :: xs = p ++ 2 :: q → R (p.count 1) (p.count 3)) ↔
          (x = 2 → R 0 0) ∧
          ∀ p q, xs = p ++ 2 :: q →
            R ((x :: p).count 1) ((x :: p).count 3) := by
      constructor
      · intro h
        refine ⟨fun hx => h [] xs (by simp [hx]), ?_⟩
        intro p q he
        exact h (x :: p) q (by simp [he])
      · rintro ⟨h0, hs⟩ p q he
        cases p with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at he
          exact h0 he.1
        | cons z zs =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, he⟩ := he
          exact hs zs q he
    rw [split]
    by_cases hx : x = 2
    · subst x
      simp [offsets, ih]
    · by_cases h1 : x = 1
      · subst x
        simp [offsets, List.forall₂_map_left_iff, ih, Nat.succ_eq_add_one]
      · by_cases h3 : x = 3
        · subst x
          simp [offsets, List.forall₂_map_right_iff, ih, Nat.succ_eq_add_one]
        · simp [offsets, hx, h1, h3, ih]

private theorem avoids_split (w : List ℕ) :
    Avoids321 w ↔ ∀ p q, w = p ++ 2 :: q → 3 ∉ p ∨ 1 ∉ q := by
  constructor
  · intro hav p q hw
    subst w
    by_contra hbad
    push Not at hbad
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hbad.1
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hbad.2
    let I : Fin (p ++ 2 :: q).length := ⟨i.val, by simp; omega⟩
    let J : Fin (p ++ 2 :: q).length := ⟨p.length, by simp⟩
    let K : Fin (p ++ 2 :: q).length := ⟨p.length + 1 + j.val, by simp; omega⟩
    apply hav I J K (by exact i.isLt) (by change p.length < p.length + 1 + j.val; omega)
    refine ⟨?_, ?_, ?_⟩
    · change (p ++ 2 :: q)[i.val] = 3
      rw [List.getElem_append_left i.isLt]
      exact hi
    · change (p ++ 2 :: q)[p.length] = 2
      rw [List.getElem_append_right (by omega)]
      simp
    · have hk : p.length + 1 + j.val < (p ++ 2 :: q).length := K.isLt
      change (p ++ 2 :: q)[p.length + 1 + j.val]'hk = 1
      rw [List.getElem_append_right (by omega)]
      have he : p.length + 1 + j.val - p.length = j.val + 1 := by omega
      simp only [he, List.getElem_cons_succ]
      exact hj
  · intro h i j l hij hjl ⟨hi, hj, hl⟩
    have hw : w = w.take j.val ++ 2 :: w.drop (j.val + 1) := by
      have hdrop := List.drop_eq_getElem_cons j.isLt
      change w[j.val] = 2 at hj
      rw [hj] at hdrop
      rw [← hdrop]
      exact (List.take_append_drop _ _).symm
    have hp := h _ _ hw
    rcases hp with hp | hq
    · apply hp
      apply List.mem_iff_getElem.mpr
      exact ⟨i.val, by simp [List.length_take]; omega, by simpa using hi⟩
    · apply hq
      apply List.mem_iff_getElem.mpr
      refine ⟨l.val - (j.val + 1), by simp; omega, ?_⟩
      rw [List.getElem_drop]
      have he : j.val + 1 + (l.val - (j.val + 1)) = l.val := by omega
      simpa [he] using hl

private theorem avoids_offsets (k : ℕ) (w : List ℕ) (hk : w.count 1 = k) :
    Avoids321 w ↔
      List.Forall₂ (fun g h => g = k ∨ h = 0)
        (offsets 1 (erase 3 w)) (offsets 3 (erase 1 w)) := by
  rw [offsets_erase_three, offsets_erase_one, offsets_split, avoids_split]
  constructor <;> intro h p q hw <;> have hcount := hk <;>
    rw [hw] at hcount <;> simp at hcount
  · rcases h p q hw with hp | hq
    · right
      exact List.count_eq_zero.mpr hp
    · left
      have hz := List.count_eq_zero.mpr hq
      omega
  · rcases h p q hw with hp | hq
    · right
      apply List.count_eq_zero.mp
      omega
    · exact Or.inl (List.count_eq_zero.mp hq)

private theorem projection_take (d : ℕ) (w : List ℕ) (n : ℕ) :
    (erase d w).take (erase d (w.take n)).length = erase d (w.take n) := by
  have he : erase d w = erase d (w.take n) ++ erase d (w.drop n) := by
    rw [← erase_append, List.take_append_drop]
  conv_lhs => rw [he]
  simp

private theorem admissible_of_projections (k : ℕ) (w : List ℕ) (hw : Ternary w)
    (ha : RawDyck 1 2 k (erase 3 w)) (hb : RawDyck 2 3 k (erase 1 w))
    (hav : List.Forall₂ (fun g h => g = k ∨ h = 0)
      (offsets 1 (erase 3 w)) (offsets 3 (erase 1 w))) : IsAdmissible k w := by
  have h1 := (erase_count 3 1 w (by decide)).symm.trans ha.east
  have h2 := (erase_count 3 2 w (by decide)).symm.trans ha.north
  have h3 := (erase_count 1 3 w (by decide)).symm.trans hb.north
  refine ⟨by have hl := length_counts w hw; omega, ?_, h1, h2, h3, ?_,
    (avoids_offsets k w h1).mpr hav⟩
  · intro x hx
    rcases hw x hx with rfl | rfl | rfl <;> decide
  · intro i
    have hA := ha.ballot (erase 3 (w.take i.val)).length
    have hB := hb.ballot (erase 1 (w.take i.val)).length
    rw [projection_take, erase_count 3 1 _ (by decide), erase_count 3 2 _ (by decide)] at hA
    rw [projection_take, erase_count 1 2 _ (by decide), erase_count 1 3 _ (by decide)] at hB
    exact ⟨hA, hB⟩

@[local simp] private theorem decode_pathOf (a b k : ℕ) (hab : a ≠ b) (w : List ℕ)
    (hw : RawDyck a b k w) : decode a b (pathOf a b k hab w hw).toList = w :=
  decode_encode a b w hw.alphabet

/-- The three classical Dyck paths and the pointwise vertex and avoidance constraints. -/
structure PathTriple (k : ℕ) where
  A : DyckWord
  B : DyckWord
  C : DyckWord
  sizeA : A.semilength = k
  sizeB : B.semilength = k
  sizeC : C.semilength = k
  vertices : List.Forall₂ (Vertex (decode 1 3 C.toList))
    (offsets 1 (decode 1 2 A.toList)) (offsets 3 (decode 2 3 B.toList))
  avoids : List.Forall₂ (fun g h => g = k ∨ h = 0)
    (offsets 1 (decode 1 2 A.toList)) (offsets 3 (decode 2 3 B.toList))

abbrev Words (k : ℕ) := {w : List ℕ // IsAdmissible k w}

private theorem admissible_ternary (k : ℕ) (w : Words k) : Ternary w.val := by
  intro x hx
  obtain ⟨hl, hr⟩ := w.property.2.1 x hx
  omega

private def project (k : ℕ) (w : Words k) : PathTriple k := by
  let h := raw_projections k w.val w.property
  refine ⟨pathOf 1 2 k (by decide) _ h.1, pathOf 2 3 k (by decide) _ h.2.1,
    pathOf 1 3 k (by decide) _ h.2.2, pathOf_semilength _ _ _ _ _ _,
    pathOf_semilength _ _ _ _ _ _, pathOf_semilength _ _ _ _ _ _, ?_, ?_⟩
  · simpa only [decode_pathOf] using (projection_compatible w.val (admissible_ternary k w)).vertices
  · simpa only [decode_pathOf] using
      (avoids_offsets k w.val w.property.2.2.1).mp w.property.2.2.2.2.2.2

private theorem path_compatible (k : ℕ) (p : PathTriple k) :
    Compatible (decode 1 2 p.A.toList) (decode 2 3 p.B.toList) (decode 1 3 p.C.toList) := by
  have ha := decode_raw 1 2 k (by decide) p.A p.sizeA
  have hb := decode_raw 2 3 k (by decide) p.B p.sizeB
  have hc := decode_raw 1 3 k (by decide) p.C p.sizeC
  exact ⟨ha.alphabet, hb.alphabet, hc.alphabet, ha.east.trans hc.east.symm,
    ha.north.trans hb.east.symm, hb.north.trans hc.north.symm, p.vertices⟩

private def reconstruct (k : ℕ) (p : PathTriple k) : Words k := by
  let w := insert (decode 1 2 p.A.toList) (decode 2 3 p.B.toList) (decode 1 3 p.C.toList)
  have h := insert_projects _ _ _ (path_compatible k p)
  refine ⟨w, admissible_of_projections k w h.1 ?_ ?_ ?_⟩
  · rw [show erase 3 w = decode 1 2 p.A.toList from h.2.1]
    exact decode_raw 1 2 k (by decide) p.A p.sizeA
  · rw [show erase 1 w = decode 2 3 p.B.toList from h.2.2.1]
    exact decode_raw 2 3 k (by decide) p.B p.sizeB
  · rw [show erase 3 w = decode 1 2 p.A.toList from h.2.1,
      show erase 1 w = decode 2 3 p.B.toList from h.2.2.1]
    exact p.avoids

private theorem project_raw (k : ℕ) (w : Words k) :
    decode 1 2 (project k w).A.toList = erase 3 w.val ∧
    decode 2 3 (project k w).B.toList = erase 1 w.val ∧
    decode 1 3 (project k w).C.toList = erase 2 w.val := by
  simp [project]

private theorem reconstruct_raw (k : ℕ) (p : PathTriple k) :
    erase 3 (reconstruct k p).val = decode 1 2 p.A.toList ∧
    erase 1 (reconstruct k p).val = decode 2 3 p.B.toList ∧
    erase 2 (reconstruct k p).val = decode 1 3 p.C.toList :=
  (insert_projects _ _ _ (path_compatible k p)).2

private theorem reconstruct_project (k : ℕ) (w : Words k) :
    reconstruct k (project k w) = w := by
  apply Subtype.ext
  change insert _ _ _ = w.val
  obtain ⟨ha, hb, hc⟩ := project_raw k w
  rw [ha, hb, hc]
  exact insert_projection w.val (admissible_ternary k w)

private theorem pathTriple_ext {k : ℕ} {p q : PathTriple k}
    (hA : p.A = q.A) (hB : p.B = q.B) (hC : p.C = q.C) : p = q := by
  cases p
  cases q
  simp_all

private theorem project_reconstruct (k : ℕ) (p : PathTriple k) :
    project k (reconstruct k p) = p := by
  obtain ⟨ha, hb, hc⟩ := project_raw k (reconstruct k p)
  obtain ⟨ha', hb', hc'⟩ := reconstruct_raw k p
  rw [ha'] at ha
  rw [hb'] at hb
  rw [hc'] at hc
  exact pathTriple_ext
    (DyckWord.ext (by simpa only [encode_decode 1 2 (by decide)] using congrArg (encode 1) ha))
    (DyckWord.ext (by simpa only [encode_decode 2 3 (by decide)] using congrArg (encode 2) hb))
    (DyckWord.ext (by simpa only [encode_decode 1 3 (by decide)] using congrArg (encode 1) hc))

/-- An affirmative answer to Question 9.4, at every semilength including zero. -/
def tripleDyckEquiv (k : ℕ) : Words k ≃ PathTriple k where
  toFun := project k
  invFun := reconstruct k
  left_inv := reconstruct_project k
  right_inv := project_reconstruct k

/-- Prefix strictly before the final occurrence of a letter; empty when absent. -/
private def beforeLast (a : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if a ∈ xs then x :: beforeLast a xs else []

private theorem beforeLast_split (a : ℕ) (p q : List ℕ) (hq : a ∉ q) :
    beforeLast a (p ++ a :: q) = p := by
  induction p with
  | nil => simp [beforeLast, hq]
  | cons x xs ih =>
    simp [beforeLast, ih]

private def wordB (w : List ℕ) : ℕ := (beforeLast 1 w).count 2
private def wordC (w : List ℕ) : ℕ := (beforeLast 1 w).count 3
private def wordR (w : List ℕ) : Option ℕ :=
  if wordB w = 0 then none else some ((beforeLast 2 (beforeLast 1 w)).count 1)

def pathB {k : ℕ} (p : PathTriple k) : ℕ :=
  (beforeLast 1 (decode 1 2 p.A.toList)).count 2
def pathC {k : ℕ} (p : PathTriple k) : ℕ :=
  (beforeLast 1 (decode 1 3 p.C.toList)).count 3
def pathR {k : ℕ} (p : PathTriple k) : Option ℕ :=
  if pathB p = 0 then none
  else some ((beforeLast 2 (beforeLast 1 (decode 1 2 p.A.toList))).count 1)

private theorem beforeLast_none (a : ℕ) (w : List ℕ) (h : a ∉ w) : beforeLast a w = [] := by
  cases w with
  | nil => rfl
  | cons x xs =>
    have hx : a ∉ xs := fun ha => h (by simp [ha])
    simp [beforeLast, hx]

private theorem beforeLast_erase (a d : ℕ) (w : List ℕ) (had : a ≠ d) :
    beforeLast a (erase d w) = erase d (beforeLast a w) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    have hm : a ∈ erase d xs ↔ a ∈ xs := by simp [erase, had]
    by_cases hx : x = d
    · subst x
      by_cases ha : a ∈ xs
      · simpa [beforeLast, ha] using ih
      · simp [beforeLast, ha, beforeLast_none a (erase d xs) (mt hm.mp ha)]
        rfl
    · simp [erase_cons, hx, beforeLast, hm, ih]
      split
      · simp [erase_cons, hx]
      · rfl

private theorem parameters_preserved (k : ℕ) (w : Words k) :
    pathB (project k w) = wordB w.val ∧ pathC (project k w) = wordC w.val ∧
      pathR (project k w) = wordR w.val := by
  obtain ⟨ha, _, hc⟩ := project_raw k w
  have hb : pathB (project k w) = wordB w.val := by
    rw [pathB, ha, beforeLast_erase 1 3 _ (by decide), erase_count 3 2 _ (by decide)]
    rfl
  refine ⟨hb, ?_, ?_⟩
  · rw [pathC, hc, beforeLast_erase 1 2 _ (by decide), erase_count 2 3 _ (by decide)]
    rfl
  · rw [pathR, wordR, hb, ha, beforeLast_erase 1 3 _ (by decide),
      beforeLast_erase 2 3 _ (by decide), erase_count 3 1 _ (by decide)]

/-- Admissible words with the given strict-cut statistics. -/
def WordFiber (k b c : ℕ) (r : Option ℕ) :=
  {w : Words k // wordB w.val = b ∧ wordC w.val = c ∧ wordR w.val = r}

/-- Compatible path triples with the given intrinsic statistics. -/
def PathFiber (k b c : ℕ) (r : Option ℕ) :=
  {p : PathTriple k // pathB p = b ∧ pathC p = c ∧ pathR p = r}

private theorem literal_cut (k : ℕ) (w : Words k) (p q : List ℕ)
    (hw : w.val = p ++ 1 :: q) (hq : 1 ∉ q) :
    pathB (tripleDyckEquiv k w) = p.count 2 ∧
    pathC (tripleDyckEquiv k w) = p.count 3 ∧
    (p.count 2 = 0 → pathR (tripleDyckEquiv k w) = none) ∧
    (∀ u v, p = u ++ 2 :: v → 2 ∉ v →
      pathR (tripleDyckEquiv k w) = some (u.count 1)) := by
  obtain ⟨hb, hc, hr⟩ := parameters_preserved k w
  change pathR (tripleDyckEquiv k w) = wordR w.val at hr
  have he : beforeLast 1 w.val = p := by rw [hw, beforeLast_split 1 p q hq]
  rw [wordB, he] at hb
  rw [wordC, he] at hc
  refine ⟨hb, hc, ?_, ?_⟩
  · intro h
    rw [hr]
    simp [wordR, wordB, he, h]
  · intro u v hp hv
    rw [hr]
    simp [wordR, wordB, he, hp, beforeLast_split 2 u v hv]

/-- Projection and insertion restrict to inverse maps on every parameter fiber.
The path statistics agree with the literal cuts of Theorem 7.1. -/
theorem result (k : ℕ) :
    (∀ (w : Words k) (p q : List ℕ), w.val = p ++ 1 :: q → 1 ∉ q →
      pathB (tripleDyckEquiv k w) = p.count 2 ∧
      pathC (tripleDyckEquiv k w) = p.count 3 ∧
      (p.count 2 = 0 → pathR (tripleDyckEquiv k w) = none) ∧
      (∀ u v, p = u ++ 2 :: v → 2 ∉ v →
        pathR (tripleDyckEquiv k w) = some (u.count 1))) ∧
    (∀ (b c : ℕ) (r : Option ℕ), ∃ e : WordFiber k b c r ≃ PathFiber k b c r,
      (∀ w, (e w).val = tripleDyckEquiv k w.val) ∧
      (∀ p, (e.symm p).val = (tripleDyckEquiv k).symm p.val)) := by
  refine ⟨literal_cut k, ?_⟩
  intro b c r
  let e := tripleDyckEquiv k
  have membership (w : Words k) :
      (wordB w.val = b ∧ wordC w.val = c ∧ wordR w.val = r) ↔
        (pathB (e w) = b ∧ pathC (e w) = c ∧ pathR (e w) = r) := by
    obtain ⟨hb, hc, hr⟩ := parameters_preserved k w
    change pathB (e w) = wordB w.val at hb
    change pathC (e w) = wordC w.val at hc
    change pathR (e w) = wordR w.val at hr
    rw [hb, hc, hr]
  exact ⟨e.subtypeEquiv membership, fun _ => rfl, fun _ => rfl⟩

end D5.S3.Combinatorics.ShankarWords.ShankarQuestion94
