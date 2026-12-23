/- GID: D5/S3/StatisticalMechanics/CellularAutomata/UniformBathRows
   generality: I
   mirror-B: D5/B/S3/StatisticalMechanics/CellularAutomata/UniformBathRows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fresh uniform ring chunks determine each visited lookup-table row in a reversible Boolean learner. -/

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Init.Data.BitVec.Lemmas

/-!
# Uniform-bath row law

The stimulus is a three-bit word advanced by three modulo eight. Three
four-bit gate tables retain their row bits, and a sixteen-chunk ring
retains the outgoing bits. During its first sixteen clock steps a constant
initial bath has not yet circulated back into the incoming slot.
-/

set_option autoImplicit false

namespace UniformBathRows

abbrev Axis := Fin 3
abbrev Gates := Axis → BitVec 4

def bitAt (g : BitVec 4) (s : BitVec 2) : BitVec 1 := (g >>> s).setWidth 1

def flash (s : BitVec 2) (out : BitVec 1) : BitVec 4 := out.setWidth 4 <<< s

def learn (y : BitVec 1) (s : BitVec 2) (g : BitVec 4) (rin : BitVec 1) :
    BitVec 4 × BitVec 1 :=
  let out := rin ^^^ (y ^^^ bitAt g s)
  (g ^^^ flash s out, out)

def unlearn (y : BitVec 1) (s : BitVec 2) (g' : BitVec 4) (out : BitVec 1) :
    BitVec 4 × BitVec 1 :=
  let g := g' ^^^ flash s out
  (g, out ^^^ (y ^^^ bitAt g s))

private theorem learn_roundtrip (y : BitVec 1) (s : BitVec 2) (g : BitVec 4) (r : BitVec 1) :
    unlearn y s (learn y s g r).1 (learn y s g r).2 = (g, r) := by
  simp [learn, unlearn, BitVec.xor_assoc]

private theorem unlearn_roundtrip (y : BitVec 1) (s : BitVec 2) (g : BitVec 4) (r : BitVec 1) :
    learn y s (unlearn y s g r).1 (unlearn y s g r).2 = (g, r) := by
  simp [learn, unlearn, BitVec.xor_assoc]

private theorem read_learned (y : BitVec 1) (s : BitVec 2) (g : BitVec 4) (rin : BitVec 1)
    (j : BitVec 2) :
    bitAt (learn y s g rin).1 j = if s = j then y ^^^ rin else bitAt g j := by
  have all : ∀ (y : BitVec 1) (s : BitVec 2) (g : BitVec 4)
      (rin : BitVec 1) (j : BitVec 2),
      bitAt (learn y s g rin).1 j = if s = j then y ^^^ rin else bitAt g j := by
    decide +kernel
  exact all y s g rin j

def slot (e : BitVec 3) (axis : Axis) : BitVec 2 :=
  if axis = 0 then e.extractLsb' 0 2
  else if axis = 1 then e.extractLsb' 2 1 ++ e.extractLsb' 0 1
  else e.extractLsb' 1 2

def lane (v : BitVec 3) (axis : Axis) : BitVec 1 := v.extractLsb' axis.val 1

def pack3 (f : Axis → BitVec 1) : BitVec 3 := f 2 ++ f 1 ++ f 0

private theorem lane_pack (v : Axis → BitVec 1) (a : Axis) : lane (pack3 v) a = v a := by
  fin_cases a
  · exact BitVec.extractLsb'_append_eq_right
  · change ((v 2 ++ v 1) ++ v 0).extractLsb' 1 1 = v 1
    rw [BitVec.extractLsb'_append_eq_of_le (by decide : 1 ≤ 1)]
    exact BitVec.extractLsb'_append_eq_right
  · change ((v 2 ++ v 1) ++ v 0).extractLsb' 2 1 = v 2
    rw [BitVec.extractLsb'_append_eq_of_le (by decide : 1 ≤ 2)]
    exact BitVec.extractLsb'_append_eq_left

def push (r : BitVec 48) (out : BitVec 3) : BitVec 48 :=
  (r >>> 3) ^^^ (out.setWidth 48 <<< 45)

def pop (r' : BitVec 48) (rin : BitVec 3) : BitVec 48 :=
  (r' <<< 3) ^^^ rin.setWidth 48

def incoming (r : BitVec 48) : BitVec 3 := r.extractLsb' 0 3

def outgoing (r : BitVec 48) : BitVec 3 := r.extractLsb' 45 3

private theorem push_append (r : BitVec 48) (v : BitVec 3) :
    push r v = v ++ r.extractLsb' 3 45 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [push, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb']
  by_cases h : i < 45
  · simp [hi, h]
  · have hb : 48 ≤ 3 + i := by omega
    have hc : i - 45 < 48 := by omega
    simp [hi, h, hc, BitVec.getLsbD_of_ge r _ hb]

private theorem pop_append (r : BitVec 48) (v : BitVec 3) :
    pop r v = r.extractLsb' 0 45 ++ v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pop, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 3
  · simp [hi, h]
  · have hj : i - 3 < 45 := by omega
    simp [hi, h, hj, BitVec.getLsbD_of_ge v _ (by omega : 3 ≤ i)]

private theorem incoming_pop (r : BitVec 48) (v : BitVec 3) : incoming (pop r v) = v := by
  rw [pop_append]
  exact BitVec.extractLsb'_append_eq_right

private theorem outgoing_push (r : BitVec 48) (v : BitVec 3) : outgoing (push r v) = v := by
  rw [push_append]
  exact BitVec.extractLsb'_append_eq_left

private theorem pop_push (r : BitVec 48) (v : BitVec 3) : pop (push r v) (incoming r) = r := by
  rw [pop_append, push_append]
  rw [BitVec.extractLsb'_append_eq_right]
  exact BitVec.extractLsb'_append_extractLsb'

private theorem push_pop (r : BitVec 48) (v : BitVec 3) : push (pop r v) (outgoing r) = r := by
  rw [push_append, pop_append, BitVec.extractLsb'_append_eq_of_le (by decide : 3 ≤ 3)]
  rw [show 3 - 3 = 0 by decide, BitVec.extractLsb'_eq_self]
  exact BitVec.extractLsb'_append_extractLsb'

structure State where
  e : BitVec 3
  p : BitVec 3
  n : BitVec 3
  g : Gates
  ring : BitVec 48

def predictionError (law : Gates) (e : BitVec 3) (g : Gates) : BitVec 3 :=
  pack3 fun a => bitAt (law a) (slot e a) ^^^ bitAt (g a) (slot e a)

def axisLearn (law : Gates) (st : State) (a : Axis) : BitVec 4 × BitVec 1 :=
  learn (bitAt (law a) (slot st.e a)) (slot st.e a) (st.g a) (lane (incoming st.ring) a)

def step (law : Gates) (st : State) : State :=
  ⟨st.e + 3, st.n, st.p ^^^ predictionError law st.e st.g,
    fun a => (axisLearn law st a).1, push st.ring (pack3 fun a => (axisLearn law st a).2)⟩

def undo (law : Gates) (st' : State) : State :=
  let e := st'.e - 3
  let restore := fun a =>
    unlearn (bitAt (law a) (slot e a)) (slot e a) (st'.g a) (lane (outgoing st'.ring) a)
  let g := fun a => (restore a).1
  ⟨e, st'.n ^^^ predictionError law e g, st'.p, g,
    pop st'.ring (pack3 fun a => (restore a).2)⟩

private theorem pack_lanes (v : BitVec 3) : pack3 (lane v) = v := by
  have all : ∀ v : BitVec 3, pack3 (lane v) = v := by decide +kernel
  exact all v

private theorem undo_step (law : Gates) (st : State) : undo law (step law st) = st := by
  have he : (st.e + 3 - 3 : BitVec 3) = st.e := BitVec.add_sub_cancel _ _
  have hr (a : Axis) : unlearn (bitAt (law a) (slot st.e a)) (slot st.e a)
      (axisLearn law st a).1 (axisLearn law st a).2 =
      (st.g a, lane (incoming st.ring) a) :=
    learn_roundtrip _ _ _ _
  have hg : (fun a => (unlearn (bitAt (law a) (slot st.e a)) (slot st.e a)
        (axisLearn law st a).1 (axisLearn law st a).2).1) = st.g :=
    funext fun a => congrArg Prod.fst (hr a)
  have hv : (fun a => (unlearn (bitAt (law a) (slot st.e a)) (slot st.e a)
        (axisLearn law st a).1 (axisLearn law st a).2).2) = lane (incoming st.ring) :=
    funext fun a => congrArg Prod.snd (hr a)
  simp only [undo, step, he, outgoing_push, lane_pack, hg, hv, pack_lanes, pop_push,
    BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem step_undo (law : Gates) (st : State) : step law (undo law st) = st := by
  let e : BitVec 3 := st.e - 3
  let restore := fun a =>
    unlearn (bitAt (law a) (slot e a)) (slot e a) (st.g a) (lane (outgoing st.ring) a)
  let g : Gates := fun a => (restore a).1
  let r : BitVec 3 := pack3 fun a => (restore a).2
  have he : e + 3 = st.e := BitVec.sub_add_cancel _ _
  have ht (a : Axis) : learn (bitAt (law a) (slot e a)) (slot e a) (g a) (lane r a) =
      (st.g a, lane (outgoing st.ring) a) := by
    rw [show lane r a = (restore a).2 from lane_pack _ _]
    exact unlearn_roundtrip _ _ _ _
  have hg : (fun a => (learn (bitAt (law a) (slot e a)) (slot e a) (g a) (lane r a)).1)
      = st.g := funext fun a => congrArg Prod.fst (ht a)
  have hv : (fun a => (learn (bitAt (law a) (slot e a)) (slot e a) (g a) (lane r a)).2)
      = lane (outgoing st.ring) := funext fun a => congrArg Prod.snd (ht a)
  change step law ⟨e, st.n ^^^ predictionError law e g, st.p, g, pop st.ring r⟩ = st
  simp only [step, axisLearn, he, incoming_pop, hg, hv, pack_lanes, push_pop,
    BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

def run (law : Gates) (st : State) : Nat → State
  | 0 => st
  | k + 1 => step law (run law st k)

def chunk (r : BitVec 48) (i : Nat) : BitVec 3 := r.extractLsb' (3 * i) 3

private theorem chunk_push (r : BitVec 48) (v : BitVec 3) (i : Nat) (hi : i < 15) :
    chunk (push r v) i = chunk r (i + 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hl : 3 * i + j < 45 := by omega
  simp only [chunk, push, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and,
    BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  simp [hl, show 3 + (3 * i + j) = 3 * (i + 1) + j by omega]

private theorem fresh_chunks (law : Gates) (st : State) (k i : Nat) (h : i + k < 16) :
    chunk (run law st k).ring i = chunk st.ring (i + k) := by
  induction k generalizing i with
  | zero => simp [run]
  | succ k ih =>
    rw [run]
    change chunk (push _ _) i = _
    rw [chunk_push _ _ i (by omega), ih (i + 1) (by omega)]
    congr 1
    omega

def scan (e : BitVec 3) : Nat → BitVec 3
  | 0 => e
  | n + 1 => scan e n + 3

private theorem run_environment (law : Gates) (st : State) (n : Nat) :
    (run law st n).e = scan st.e n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [run, step, scan, ih]

def Visited (e : BitVec 3) (n : Nat) (a : Axis) (j : BitVec 2) : Prop :=
  ∃ k : Fin n, slot (scan e k.val) a = j

instance (e : BitVec 3) (n : Nat) (a : Axis) (j : BitVec 2) :
    Decidable (Visited e n a j) := by
  unfold Visited
  infer_instance

private theorem visited_succ (e : BitVec 3) (n : Nat) (a : Axis) (j : BitVec 2) :
    Visited e (n + 1) a j ↔ slot (scan e n) a = j ∨ Visited e n a j := by
  constructor
  · rintro ⟨⟨k, hk⟩, he⟩
    by_cases h : k = n
    · exact Or.inl (h ▸ he)
    · exact Or.inr ⟨⟨k, by omega⟩, he⟩
  · rintro (h | ⟨⟨k, hk⟩, h⟩)
    · exact ⟨⟨n, by omega⟩, h⟩
    · exact ⟨⟨k, by omega⟩, h⟩


/-- Both directions preserve the complete cellular state for a fixed law. -/
theorem reversible_step (law : Gates) (st : State) :
    let forward := step law
    undo law (forward st) = st ∧ forward (undo law st) = st :=
  ⟨undo_step law st, step_undo law st⟩

theorem uniformBath_row (law : Gates) (st : State) (bath : BitVec 3)
    (hBath : ∀ i : Fin 16, chunk st.ring i.val = bath)
    (n : Nat) (hn : n ≤ 16) (a : Axis) (j : BitVec 2) :
    bitAt ((run law st n).g a) j =
      if Visited st.e n a j then bitAt (law a) j ^^^ lane bath a
      else bitAt (st.g a) j := by
  induction n with
  | zero => simp [run, Visited]
  | succ n ih =>
    have hc : incoming (run law st n).ring = bath := by
      change chunk (run law st n).ring 0 = bath
      rw [fresh_chunks _ _ _ _ (by omega), Nat.zero_add]
      exact hBath ⟨n, by omega⟩
    change bitAt (axisLearn law (run law st n) a).1 j = _
    rw [axisLearn, hc, read_learned, run_environment]
    simp only [visited_succ]
    by_cases h : slot (scan st.e n) a = j
    · simp [h]
    · simp only [h, false_or, ite_false]
      exact ih (by omega)


end UniformBathRows
