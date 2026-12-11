/- GID: D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Search
   generality: I
   mirror-B: none(waiver:explained-by-seven-coupon-optimum-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Classification.support_type; instance=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Classification.support_type
   digest: Soundness of the support search checker. -/

import Mathlib.Data.Fin.Basic
import Lean.Elab.Tactic.Decide

/-! The finite support reduction for the three-draw case of arXiv:2611.38970v1, §8. -/

namespace SevenCoupon

abbrev Pack := Fin 35

/-- Three-element subsets of seven coupons, ordered by their incidence masks. -/
def tripleMasks : Vector Nat 35 :=
  ⟨#[7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49,
     50, 52, 56, 67, 69, 70, 73, 74, 76, 81, 82, 84, 88, 97, 98, 100, 104, 112], rfl⟩

def mask (a : Pack) : Nat := tripleMasks.get a

def covers (a b c : Pack) : Bool :=
  (mask a ||| mask b ||| mask c) == 127

/-- Both bases exchange coupon `p` for coupon `q`. -/
def rectangle (p q : Fin 7) (a b c d : Pack) : Bool :=
  (p != q) && (mask a).testBit p.val && !((mask a).testBit q.val) &&
  (mask c).testBit p.val && !((mask c).testBit q.val) && (a != c) &&
  (mask b == (mask a ^^^ ((1 <<< p.val) ||| (1 <<< q.val)))) &&
  (mask d == (mask c ^^^ ((1 <<< p.val) ||| (1 <<< q.val))))

structure Admissible (s : Pack → Bool) : Prop where
  rectangleFree : ∀ p q a b c d, rectangle p q a b c d = true →
    s a = false ∨ s b = false ∨ s c = false ∨ s d = false
  pairCovered : ∀ a b, a ≠ b → s a = true → s b = true →
    ∃ c, s c = true ∧ covers a b c = true

abbrev Edge (n : Nat) := Fin n × Fin n × Fin n

structure CoverType where
  order : Nat
  edges : List (Edge order)

def coverType : Fin 9 → CoverType
  | 0 => ⟨3, [(0,1,2)]⟩
  | 1 => ⟨4, [(0,1,2), (0,1,3), (0,2,3)]⟩
  | 2 => ⟨5, [(0,1,2), (0,1,3), (0,1,4), (2,3,4)]⟩
  | 3 => ⟨5, [(0,1,2), (0,1,3), (0,2,4), (1,3,4), (2,3,4)]⟩
  | 4 => ⟨5, [(0,1,2), (0,1,3), (0,1,4), (0,2,3), (0,2,4), (0,3,4)]⟩
  | 5 => ⟨5, [(0,1,2), (0,1,3), (0,1,4), (0,2,3), (1,2,4), (2,3,4)]⟩
  | 6 => ⟨6, [(0,1,2), (0,1,3), (0,1,4), (0,2,3), (0,2,4), (0,3,5),
               (1,4,5), (2,4,5), (3,4,5)]⟩
  | 7 => ⟨7, [(0,1,2), (0,1,3), (0,1,4), (0,2,3), (0,2,5), (0,3,6),
               (1,4,5), (1,4,6), (2,4,5), (2,5,6), (3,4,6), (3,5,6)]⟩
  | 8 => ⟨7, [(0,1,2), (0,1,3), (0,1,4), (0,2,5), (0,2,6), (0,3,5), (1,3,6),
               (1,4,5), (1,4,6), (2,3,6), (2,4,5), (2,4,6), (3,4,5), (3,5,6)]⟩

structure TypeWitness where
  row : Fin 9
  vertices : Vector Pack (coverType row).order

def TypeWitness.sound (w : TypeWitness) (s : Pack → Bool) : Prop :=
  Function.Injective w.vertices.get ∧
  (∀ a, s a = true ↔ ∃ i, w.vertices.get i = a) ∧
  ∀ i j k, i < j → j < k →
    (covers (w.vertices.get i) (w.vertices.get j) (w.vertices.get k) = true ↔
      (i, j, k) ∈ (coverType w.row).edges)

private abbrev Lit := Pack × Bool

/-- A cut is justified either by a forbidden rectangle or by a required completion. -/
inductive Clause where
  | ban (p q : Fin 7) (a b c d : Pack)
  | complete (a b : Pack)

private def Clause.valid : Clause → Bool
  | .ban p q a b c d => rectangle p q a b c d
  | .complete a b => a != b

private def Clause.lits : Clause → List Lit
  | .ban _ _ a b c d => [(a,false), (b,false), (c,false), (d,false)]
  | .complete a b => (a,false) :: (b,false) ::
      ((List.finRange 35).filter (covers a b)).map (·, true)

private theorem Clause.satisfied {s : Pack → Bool} (hs : Admissible s)
    (cl : Clause) (h : cl.valid = true) : ∃ l ∈ cl.lits, s l.1 = l.2 := by
  cases cl with
  | ban p q a b c d =>
    have hr := hs.rectangleFree p q a b c d h
    rcases hr with ha | hb | hc | hd
    · exact ⟨(a,false), by simp [Clause.lits], ha⟩
    · exact ⟨(b,false), by simp [Clause.lits], hb⟩
    · exact ⟨(c,false), by simp [Clause.lits], hc⟩
    · exact ⟨(d,false), by simp [Clause.lits], hd⟩
  | complete a b =>
    have hab : a ≠ b := by simpa [Clause.valid] using h
    cases ha : s a
    · exact ⟨(a,false), by simp [Clause.lits], ha⟩
    cases hb : s b
    · exact ⟨(b,false), by simp [Clause.lits], hb⟩
    obtain ⟨c, hc, hcov⟩ := hs.pairCovered a b hab ha hb
    refine ⟨(c,true), ?_, hc⟩
    simp only [Clause.lits, List.mem_cons, List.mem_map, List.mem_filter]
    exact Or.inr (Or.inr ⟨c, ⟨List.mem_finRange c, hcov⟩, rfl⟩)

abbrev Mask := BitVec 35

structure Cube where
  yes : Mask
  no : Mask

def Cube.agrees (q : Cube) (s : Pack → Bool) : Prop :=
  ∀ a, (q.yes.getLsbD a.val = true → s a = true) ∧
       (q.no.getLsbD a.val = true → s a = false)

private def Cube.refutes (q : Cube) (l : Lit) : Bool :=
  (if l.2 then q.no else q.yes).getLsbD l.1.val

private theorem Cube.ne_of_refutes {q : Cube} {s : Pack → Bool}
    (hq : q.agrees s) {l : Lit} (hl : q.refutes l = true) : s l.1 ≠ l.2 := by
  obtain ⟨a, b⟩ := l
  cases b
  · simp [(hq a).1 hl]
  · simp [(hq a).2 hl]

private def oneAt (a : Pack) : Mask := (1#35) <<< a.val

private theorem oneAt_bit (a b : Pack) :
    (oneAt a).getLsbD b.val = (a == b) := by
  simp only [oneAt, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, b.isLt, decide_true,
    Bool.true_and, Nat.zero_lt_succ]
  by_cases h : a = b
  · subst b
    simp
  · have hn : a.val ≠ b.val := fun e => h (Fin.ext e)
    by_cases hgt : b.val < a.val
    · simp [h, hgt]
    · have hsub : b.val - a.val ≠ 0 := by omega
      simp [h, hsub]

def Cube.bind (q : Cube) (l : Lit) : Cube :=
  if l.2 then ⟨q.yes ||| oneAt l.1, q.no⟩ else ⟨q.yes, q.no ||| oneAt l.1⟩

theorem Cube.agrees_bind {q : Cube} {s : Pack → Bool} {l : Lit}
    (hq : q.agrees s) (hl : s l.1 = l.2) : (q.bind l).agrees s := by
  obtain ⟨a, b⟩ := l
  intro i
  have one : (oneAt a).getLsbD i.val = true → a = i := by
    rw [oneAt_bit]
    exact beq_iff_eq.mp
  cases b
  · refine ⟨(hq i).1, ?_⟩
    simpa only [bind, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_or,
      Bool.or_eq_true] using
      (fun h : q.no.getLsbD i.val = true ∨ _ =>
        h.elim (hq i).2 (fun hi => one hi ▸ hl))
  · refine ⟨?_, (hq i).2⟩
    simpa only [bind, ↓reduceIte, BitVec.getLsbD_or, Bool.or_eq_true] using
      (fun h : q.yes.getLsbD i.val = true ∨ _ =>
        h.elim (hq i).1 (fun hi => one hi ▸ hl))

private def TypeWitness.check (w : TypeWitness) (q : Cube) : Bool :=
  let v := w.vertices.get
  let ids := List.finRange (coverType w.row).order
  ids.all (fun i => ids.all fun j => (v i != v j) || (i == j)) &&
  (List.finRange 35).all (fun a =>
    if ids.any (fun i => v i == a) then q.yes.getLsbD a.val else q.no.getLsbD a.val) &&
  ids.all (fun i => ids.all fun j => ids.all fun k =>
    if i < j ∧ j < k then
      covers (v i) (v j) (v k) == (coverType w.row).edges.contains (i,j,k)
    else true)

private theorem TypeWitness.check_sound {w : TypeWitness} {q : Cube} {s : Pack → Bool}
    (h : w.check q = true) (hqs : q.agrees s) : w.sound s := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hinj, hs⟩, he⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    simpa [hij] using hinj i (List.mem_finRange i) j (List.mem_finRange j)
  · intro a
    specialize hs a (List.mem_finRange a)
    simp only [List.any_eq_true, List.mem_finRange, true_and, beq_iff_eq] at hs
    split at hs
    · simpa [(hqs a).1 hs] using ‹∃ i, w.vertices.get i = a›
    · simp [(hqs a).2 hs, *]
  · intro i j k hij hjk
    specialize he i (List.mem_finRange i) j (List.mem_finRange j) k (List.mem_finRange k)
    simp only [hij, hjk, and_self, ↓reduceIte, beq_iff_eq] at he
    rw [he, List.contains_iff_mem]

inductive SearchTree where
  | cut (cl : Clause)
  | force (cl : Clause) (l : Lit) (next : SearchTree)
  | split (a : Pack) (absent present : SearchTree)
  | found (w : TypeWitness)

def SearchTree.check (q : Cube) : SearchTree → Bool
  | .cut cl => cl.valid && cl.lits.all q.refutes
  | .force cl l next =>
    cl.valid && cl.lits.all (fun m => (m == l) || q.refutes m) && next.check (q.bind l)
  | .split a absent present => absent.check (q.bind (a,false)) && present.check (q.bind (a,true))
  | .found w => w.check q

theorem SearchTree.sound (t : SearchTree) {q : Cube} {s : Pack → Bool}
    (ht : t.check q = true) (hq : q.agrees s) (hs : Admissible s) :
    ∃ w : TypeWitness, w.sound s := by
  induction t generalizing q with
  | cut cl =>
    simp only [check, Bool.and_eq_true, List.all_eq_true] at ht
    obtain ⟨l, hl, hls⟩ := cl.satisfied hs ht.1
    exact (q.ne_of_refutes hq (ht.2 l hl) hls).elim
  | force cl l next ih =>
    simp only [check, Bool.and_eq_true, List.all_eq_true] at ht
    obtain ⟨m, hm, hms⟩ := cl.satisfied hs ht.1.1
    have hor := ht.1.2 m hm
    simp only [Bool.or_eq_true] at hor
    have hml : m = l := by
      rcases hor with he | hf
      · exact beq_iff_eq.mp he
      · exact (q.ne_of_refutes hq hf hms).elim
    subst m
    exact ih ht.2 (Cube.agrees_bind hq hms)
  | split a absent present ia ip =>
    simp only [check, Bool.and_eq_true] at ht
    cases ha : s a
    · exact ia ht.1 (Cube.agrees_bind hq ha)
    · exact ip ht.2 (Cube.agrees_bind hq ha)
  | found w => exact ⟨w, w.check_sound ht hq⟩

end SevenCoupon
