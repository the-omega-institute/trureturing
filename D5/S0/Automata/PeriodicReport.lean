/- GID: D5/S0/Automata/PeriodicReport
   generality: G
   mirror-B: D5/B/S0/Automata/PeriodicReport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The least output period and active residues determine the reporter size. -/

import Mathlib.Data.List.Infix
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find

/-! Binary occurrence reporting with periodic output labels.
Research 477, comment 8145893094. Request 4301.
Use the cyclic table at its least period. An output at phase zero is
allowed. The first consumed bit is at phase one. An empty pattern
matches after every step, with no emission before the first step. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace D5.S0.Automata.PeriodicReport

abbrev Word := List Bool

structure Machine (σ Y : Type) where
  init : σ
  step : σ → Bool → σ
  emit : σ → Bool → Y

variable {σ Y : Type} {q : ℕ} (w : Word) (A : ZMod q → Y) (blank : Y)

def run (M : Machine σ Y) (u : Word) : σ := u.foldl M.step M.init

def traceFrom (M : Machine σ Y) : σ → Word → List Y
  | _, [] => []
  | s, a :: u => M.emit s a :: traceFrom M (M.step s a) u

noncomputable def desired (u : Word) : Y := by
  classical
  exact if w <:+ u then A u.length else blank

/-- One step for every history specifies the complete trace. -/
def Correct (M : Machine σ Y) : Prop :=
  ∀ (u : Word) (b : Bool), M.emit (run M u) b = desired w A blank (u ++ [b])

private def Primitive : Prop :=
  ∀ z : ZMod q, (∀ a, A (a+z) = A a) → z = 0

abbrev Active := {e : ZMod q // A e ≠ blank}

private abbrev Cell := ZMod q ⊕ (Fin (w.length - 1) × Active A blank)

private def phase : Cell w A blank → ZMod q
  | .inl a => a
  | .inr (i,e) => e.val - ((w.length - (i.val+1) : ℕ) : ZMod q)

private def size : Cell w A blank → ℕ
  | .inl _ => 0
  | .inr (i,_) => i.val + 1

private def eligible (u : Word) (a : ZMod q) (j : ℕ) : Prop :=
  0 < j ∧ j < w.length ∧ w.take j <:+ u ∧ A (a + ((w.length-j : ℕ) : ZMod q)) ≠ blank

private noncomputable def best (u : Word) (a : ZMod q) : ℕ := by
  classical
  exact Nat.findGreatest (eligible w A blank u a) (w.length - 1)

private noncomputable def desiredTrace : Word → Word → List Y
  | _, [] => []
  | u, b :: v =>
      desired w A blank (u ++ [b]) ::
        desiredTrace (u ++ [b]) v

private theorem run_append (M : Machine σ Y) (u v : Word) :
    run M (u ++ v) = v.foldl M.step (run M u) := by
  simp only [run, List.foldl_append]

private theorem run_append_singleton (M : Machine σ Y) (u : Word) (b : Bool) :
    run M (u ++ [b]) = M.step (run M u) b := by
  rw [run_append]
  rfl

private theorem Correct.traceFrom_eq {M : Machine σ Y}
    (h : Correct w A blank M) (u v : Word) :
    traceFrom M (run M u) v = desiredTrace w A blank u v := by
  induction v generalizing u with
  | nil => rfl
  | cons b v ih =>
      rw [traceFrom, desiredTrace, h u b, ← run_append_singleton,
        ih (u ++ [b])]

private theorem Correct.trace_eq {M : Machine σ Y}
    (h : Correct w A blank M) (v : Word) :
    traceFrom M M.init v = desiredTrace w A blank [] v := by
  exact Correct.traceFrom_eq w A blank h [] v

private theorem desired_append_eq_of_run_eq
    (M : Machine σ Y) (hM : Correct w A blank M)
    {u v : Word} (h : run M u = run M v)
    (z : Word) (hz : z ≠ []) :
    desired w A blank (u ++ z) = desired w A blank (v ++ z) := by
  induction z generalizing u v with
  | nil => exact (hz rfl).elim
  | cons b zs ih =>
    cases zs with
    | nil =>
      rw [← hM u b, ← hM v b, h]
    | cons c cs =>
      have hs : run M (u ++ [b]) = run M (v ++ [b]) := by
        simpa [run, List.foldl_append] using
          congrArg (fun s => M.step s b) h
      simpa [List.append_assoc] using
        ih (u := u ++ [b]) (v := v ++ [b]) hs (by simp)

private theorem primitive_of_least_period [NeZero q]
    (A0 : ℕ → Y)
    (hA : ∀ n : ℕ, A (n : ZMod q) = A0 n)
    (hleast : ∀ k : ℕ, 0 < k → (∀ n : ℕ, A0 (n + k) = A0 n) → q ≤ k) :
    Primitive A := by
  intro z hz
  by_contra hne
  have hpos : 0 < z.val := by
    apply Nat.pos_of_ne_zero
    intro h
    apply hne
    calc
      z = (z.val : ZMod q) := (ZMod.natCast_zmod_val z).symm
      _ = 0 := by rw [h, Nat.cast_zero]
  have hperiod : ∀ n : ℕ, A0 (n + z.val) = A0 n := by
    intro n
    rw [← hA (n + z.val), ← hA n, Nat.cast_add,
      ZMod.natCast_zmod_val]
    exact hz (n : ZMod q)
  exact (Nat.not_le_of_lt (ZMod.val_lt z)) (hleast z.val hpos hperiod)

open Classical in
private theorem card_cell [NeZero q] :
    Fintype.card (Cell w A blank) =
      q + (w.length - 1) * Fintype.card (Active A blank) := by
  unfold Cell
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card]

private theorem phase_size_injective :
    Function.Injective
      (fun c : Cell w A blank => (phase w A blank c, size w A blank c)) := by
  intro x y h
  have hp := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      have hab : a = b := hp
      subst b
      rfl
    | inr p =>
      obtain ⟨i, e⟩ := p
      simp [size] at hs
  | inr p =>
    obtain ⟨i, e⟩ := p
    cases y with
    | inl b =>
      simp [size] at hs
    | inr p' =>
      obtain ⟨j, f⟩ := p'
      have hij : i.val + 1 = j.val + 1 := hs
      have heq : i = j := Fin.ext (Nat.succ.inj hij)
      subst j
      have hef : e = f := by
        apply Subtype.ext
        change e.val - ((w.length - (i.val + 1) : ℕ) : ZMod q) =
          f.val - ((w.length - (i.val + 1) : ℕ) : ZMod q) at hp
        simpa only [sub_add_cancel] using
          congrArg (fun t => t + ((w.length - (i.val + 1) : ℕ) : ZMod q)) hp
      subst f
      rfl

private lemma best_spec {u : Word} {a : ZMod q}
    (h : 0 < best w A blank u a) :
    eligible w A blank u a (best w A blank u a) := by
  classical
  unfold best at *
  exact Nat.findGreatest_of_ne_zero rfl (Nat.ne_of_gt h)

private lemma best_max {u : Word} {a : ZMod q} {j : ℕ}
    (hj : eligible w A blank u a j) :
    j ≤ best w A blank u a := by
  classical
  unfold best
  exact Nat.le_findGreatest
    (by have := hj.2.1; omega) hj

private lemma best_eq {u v : Word} {a b : ZMod q}
    (h : ∀ j, eligible w A blank u a j ↔ eligible w A blank v b j) :
    best w A blank u a = best w A blank v b := by
  classical
  unfold best
  apply le_antisymm
  · exact Nat.findGreatest_mono_left (fun j => (h j).mp) _
  · exact Nat.findGreatest_mono_left (fun j => (h j).mpr) _

private noncomputable def encode (u : Word) (a : ZMod q) : Cell w A blank := by
  classical
  exact if h : eligible w A blank u a (best w A blank u a) then
    .inr
      (⟨best w A blank u a - 1, by
          have hp := h.1
          have hl := h.2.1
          omega⟩,
       ⟨a + ((w.length - best w A blank u a : ℕ) : ZMod q),
        h.2.2.2⟩)
  else
    .inl a

private theorem phase_encode (u : Word) (a : ZMod q) :
    phase w A blank (encode w A blank u a) = a := by
  classical
  unfold encode
  split
  · rename_i h
    have hp := h.1
    have he : best w A blank u a - 1 + 1 = best w A blank u a := by
      omega
    change a + ((w.length - best w A blank u a : ℕ) : ZMod q) -
      ((w.length - (best w A blank u a - 1 + 1) : ℕ) : ZMod q) = a
    rw [he, add_sub_cancel_right]
  · rfl

private theorem size_encode
    (u : Word) (a : ZMod q) :
    size w A blank (encode w A blank u a) = best w A blank u a := by
  classical
  unfold encode
  split
  · rename_i h
    have hp := h.1
    change best w A blank u a - 1 + 1 = best w A blank u a
    omega
  · rename_i h
    change 0 = best w A blank u a
    by_contra ne
    exact h (best_spec w A blank (by omega))

private theorem suffix_nested {x y u : Word}
    (hx : x <:+ u) (hy : y <:+ u)
    (hlen : x.length ≤ y.length) :
    x <:+ y := by
  obtain ⟨s, hs⟩ := hx
  obtain ⟨t, ht⟩ := hy
  have heq : s ++ x = t ++ y := hs.trans ht.symm
  have hsize := congrArg List.length heq
  simp only [List.length_append] at hsize
  have hst : t.length ≤ s.length := by omega
  have hd := congrArg (List.drop t.length) heq
  rw [List.drop_append_of_le_length hst, List.drop_left] at hd
  exact ⟨s.drop t.length, hd⟩

/-- At every phase the best eligible prefix stores exactly the eligible set. -/
private theorem eligible_recovery (u : Word) (a : ZMod q) (j : ℕ) :
    eligible w A blank u a j ↔
      eligible w A blank (w.take (best w A blank u a)) a j := by
  have hs : w.take (best w A blank u a) <:+ u := by
    by_cases hz : best w A blank u a = 0
    · rw [hz]
      exact ⟨u, by simp⟩
    · exact (best_spec w A blank (Nat.pos_of_ne_zero hz)).2.2.1
  constructor
  · intro hj
    refine ⟨hj.1, hj.2.1, ?_, hj.2.2.2⟩
    apply suffix_nested hj.2.2.1 hs
    simp only [List.length_take]
    exact min_le_min (best_max w A blank hj) le_rfl
  · intro hj
    exact ⟨hj.1, hj.2.1,
      List.IsSuffix.trans hj.2.2.1 hs, hj.2.2.2⟩

private theorem single_bit_extension
    {u v : Word} {a : ZMod q}
    (recover : ∀ i : ℕ,
      eligible w A blank u a i ↔ eligible w A blank v a i)
    (b : Bool) {j : ℕ} (hj : 0 < j) (hd : j ≤ w.length) :
    (w.take j <:+ (u ++ [b]) ∧
      A (a + 1 + ((w.length - j : ℕ) : ZMod q)) ≠ blank) ↔
    (w.take j <:+ (v ++ [b]) ∧
      A (a + 1 + ((w.length - j : ℕ) : ZMod q)) ≠ blank) := by
  cases j with
  | zero => omega
  | succ i =>
    have hi : i < w.length := by omega
    have htake : w.take (i + 1) = w.take i ++ [w[i]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi]
      rfl
    have hphase :
        a + 1 + ((w.length - (i + 1) : ℕ) : ZMod q) =
          a + ((w.length - i : ℕ) : ZMod q) := by
      have hn : w.length - i = 1 + (w.length - (i + 1)) := by
        omega
      rw [hn, Nat.cast_add, Nat.cast_one, add_assoc]
    have hsnoc (x : Word) :
        (w.take i ++ [w[i]]) <:+ (x ++ [b]) ↔
          w.take i <:+ x ∧ w[i] = b := by
      constructor
      · rintro ⟨t, ht⟩
        rw [← List.append_assoc] at ht
        have hr := congrArg List.reverse ht
        simp only [List.reverse_append, List.reverse_cons,
          List.reverse_nil, List.nil_append, List.singleton_append] at hr
        obtain ⟨hb, hx⟩ := List.cons.inj hr
        exact ⟨⟨t, by simpa using congrArg List.reverse hx⟩, hb⟩
      · rintro ⟨⟨t, ht⟩, hb⟩
        exact ⟨t, by rw [← List.append_assoc, ht, hb]⟩
    rw [htake, hphase, hsnoc u, hsnoc v]
    by_cases hpos : 0 < i
    · have hrec := recover i
      simp only [eligible, hpos, hi, true_and] at hrec
      constructor
      · rintro ⟨⟨hs, hb⟩, ha⟩
        exact ⟨⟨(hrec.mp ⟨hs, ha⟩).1, hb⟩, ha⟩
      · rintro ⟨⟨hs, hb⟩, ha⟩
        exact ⟨⟨(hrec.mpr ⟨hs, ha⟩).1, hb⟩, ha⟩
    · have hz : i = 0 := by omega
      subst i
      have hempty (x : Word) : w.take 0 <:+ x :=
        ⟨x, by simp⟩
      simp only [hempty, true_and]

private theorem eligible_append_bit_iff
    {u v : Word} {a : ZMod q}
    (recover : ∀ i : ℕ,
      eligible w A blank u a i ↔ eligible w A blank v a i)
    (b : Bool) (j : ℕ) :
    eligible w A blank (u ++ [b]) (a + 1) j ↔
      eligible w A blank (v ++ [b]) (a + 1) j := by
  constructor
  · rintro ⟨hj, hd, hs, ha⟩
    exact ⟨hj, hd,
      (single_bit_extension w A blank recover b hj hd.le).mp
        ⟨hs, ha⟩⟩
  · rintro ⟨hj, hd, hs, ha⟩
    exact ⟨hj, hd,
      (single_bit_extension w A blank recover b hj hd.le).mpr
        ⟨hs, ha⟩⟩

private theorem desired_append_bit_eq
    {u v : Word} {a : ZMod q}
    (hu : (u.length : ZMod q) = a)
    (hv : (v.length : ZMod q) = a)
    (recover : ∀ i : ℕ,
      eligible w A blank u a i ↔ eligible w A blank v a i)
    (b : Bool) :
    desired w A blank (u ++ [b]) =
      desired w A blank (v ++ [b]) := by
  classical
  by_cases hw0 : w = []
  · subst w
    simp [desired, hu, hv]
  have hw : 0 < w.length := List.length_pos_iff.mpr hw0
  have hfull :
      (w <:+ (u ++ [b]) ∧ A (a + 1) ≠ blank) ↔
      (w <:+ (v ++ [b]) ∧ A (a + 1) ≠ blank) := by
    simpa using
      (single_bit_extension w A blank recover b hw
        (le_refl w.length))
  have hu' : ((u ++ [b]).length : ZMod q) = a + 1 := by
    simp [hu]
  have hv' : ((v ++ [b]).length : ZMod q) = a + 1 := by
    simp [hv]
  unfold desired
  rw [hu', hv']
  by_cases ha : A (a + 1) = blank
  · simp [ha]
  · have hs : w <:+ (u ++ [b]) ↔ w <:+ (v ++ [b]) := by
      simpa only [ne_eq, ha, not_false_eq_true, and_true] using hfull
    simp only [hs]

private noncomputable def representative
    (encode : Word → Cell w A blank)
    (c : Cell w A blank) : Word := by
  classical
  exact if h : ∃ u, encode u = c then Classical.choose h else []

private theorem representative_encode
    (encode : Word → Cell w A blank)
    (u : Word) :
    encode (representative w A blank encode (encode u)) = encode u := by
  classical
  have h : ∃ v, encode v = encode u := ⟨u, rfl⟩
  unfold representative
  rw [dite_eq_left h]
  exact Classical.choose_spec h

private noncomputable def encodedMachine
    (encode : Word → Cell w A blank) :
    Machine (Cell w A blank) Y where
  init := encode []
  step := fun c b =>
    encode (representative w A blank encode c ++ [b])
  emit := fun c b =>
    desired w A blank (representative w A blank encode c ++ [b])

private theorem encodedMachine_run
    (encode : Word → Cell w A blank)
    (hstep : ∀ (u v : Word) (b : Bool), encode u = encode v →
      encode (u ++ [b]) = encode (v ++ [b]))
    (u : Word) :
    run (encodedMachine w A blank encode) u = encode u := by
  have aux : ∀ (xs v : Word),
      xs.foldl (encodedMachine w A blank encode).step (encode v) =
        encode (v ++ xs) := by
    intro xs
    induction xs with
    | nil =>
      intro v
      simp
    | cons b xs ih =>
      intro v
      rw [List.foldl_cons]
      have hs :
          (encodedMachine w A blank encode).step (encode v) b =
            encode (v ++ [b]) :=
        hstep _ v b (representative_encode w A blank encode v)
      rw [hs, ih (v ++ [b])]
      simp [List.append_assoc]
  change u.foldl (encodedMachine w A blank encode).step (encode []) =
    encode u
  simpa using aux u []

private theorem encodedMachine_correct
    (encode : Word → Cell w A blank)
    (hstep : ∀ (u v : Word) (b : Bool), encode u = encode v →
      encode (u ++ [b]) = encode (v ++ [b]))
    (hemit : ∀ (u v : Word) (b : Bool), encode u = encode v →
      desired w A blank (u ++ [b]) = desired w A blank (v ++ [b])) :
    Correct w A blank (encodedMachine w A blank encode) := by
  intro u b
  rw [encodedMachine_run w A blank encode hstep u]
  exact hemit _ u b (representative_encode w A blank encode u)

private lemma distinguish_phases [NeZero q]
    (hprim : Primitive A) (u v : Word)
    (hne : (u.length : ZMod q) ≠ (v.length : ZMod q)) :
    ∃ x : Word, x ≠ [] ∧
      desired w A blank (u ++ x) ≠ desired w A blank (v ++ x) := by
  classical
  by_contra h
  apply hne
  apply sub_eq_zero.mp
  apply hprim
  intro a
  -- Adding a whole period makes the extension observable even for an empty pattern.
  let n := (a - (v.length : ZMod q) - (w.length : ZMod q)).val + q
  let x : Word := List.replicate n false ++ w
  have hx : x ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [x, n, List.length_append, List.length_replicate, List.length_nil] at hlen
    have hq := NeZero.ne q
    omega
  have heq :
      desired w A blank (u ++ x) = desired w A blank (v ++ x) := by
    by_contra hd
    exact h ⟨x, hx, hd⟩
  have hu : w <:+ (u ++ x) := by
    exact ⟨u ++ List.replicate n false, by simp [x, List.append_assoc]⟩
  have hv : w <:+ (v ++ x) := by
    exact ⟨v ++ List.replicate n false, by simp [x, List.append_assoc]⟩
  have hn : (n : ZMod q) =
      a - (v.length : ZMod q) - (w.length : ZMod q) := by
    simp only [n, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
  have hvphase : ((v ++ x).length : ZMod q) = a := by
    simp only [x, List.length_append, List.length_replicate, Nat.cast_add]
    rw [hn, sub_add_cancel, add_comm, sub_add_cancel]
  have huphase : ((u ++ x).length : ZMod q) =
      a + ((u.length : ZMod q) - (v.length : ZMod q)) := by
    simp only [x, List.length_append, List.length_replicate, Nat.cast_add]
    rw [hn, sub_add_cancel, add_comm, sub_add_eq_add_sub, add_sub_assoc]
  simpa only [desired, ite_eq_left hu, ite_eq_left hv, huphase, hvphase] using heq

private def padBit : Bool := !(w.headD false)

private def padLength (r : ZMod q) (j : ℕ) : ℕ :=
  w.length + (r - (w.length : ZMod q) - (j : ZMod q)).val

private def paddedHistory (r : ZMod q) (j : ℕ) : Word :=
  List.replicate (padLength w r j) (padBit w) ++ w.take j

private theorem padLength_phase [NeZero q] (r : ZMod q) (j : ℕ) :
    (padLength w r j : ZMod q) + (j : ZMod q) = r := by
  unfold padLength
  rw [Nat.cast_add, ZMod.natCast_zmod_val, add_assoc,
      sub_add_cancel, add_comm, sub_add_cancel]

private theorem paddedHistory_length (r : ZMod q) (j : ℕ)
    (hj : j ≤ w.length) :
    (paddedHistory w r j).length = padLength w r j + j := by
  unfold paddedHistory
  rw [List.length_append, List.length_replicate,
      List.length_take, min_eq_left hj]

private theorem paddedHistory_phase [NeZero q] (r : ZMod q) (j : ℕ)
    (hj : j ≤ w.length) :
    ((paddedHistory w r j).length : ZMod q) = r := by
  rw [paddedHistory_length w r j hj, Nat.cast_add]
  exact padLength_phase w r j

private theorem no_longer_prefix_suffix
    (n i j : ℕ) (hij : i < j) (hi : i < w.length) :
    ¬ List.IsSuffix (w.take j)
      (List.replicate n (!(w.headD false)) ++ w.take i) := by
  induction n with
  | zero =>
    intro h
    have hlen := h.length_le
    simp only [List.replicate_zero, List.nil_append,
      List.length_take] at hlen
    omega
  | succ n ih =>
    rintro ⟨u, hu⟩
    rw [List.replicate_succ, List.cons_append] at hu
    cases u with
    | nil =>
      cases w with
      | nil => simp at hi
      | cons a t =>
        cases j with
        | zero => exact (Nat.not_lt_zero i) hij
        | succ j => cases a <;> simp at hu
    | cons a u =>
      rw [List.cons_append] at hu
      exact ih ⟨u, (List.cons.inj hu).2⟩

private lemma desired_ne_of_active_hit
    {j : ℕ} {u v : Word}
    (hu : w.take j <:+ u)
    (hv : ¬ (w.take j <:+ v))
    (hactive : A ((u.length : ZMod q) +
      ((w.length - j : ℕ) : ZMod q)) ≠ blank) :
    desired w A blank (u ++ w.drop j) ≠
      desired w A blank (v ++ w.drop j) := by
  classical
  have hhit : w <:+ u ++ w.drop j := by
    obtain ⟨s, hs⟩ := hu
    refine ⟨s, ?_⟩
    rw [← hs, List.append_assoc, List.take_append_drop]
  have hmiss : ¬ (w <:+ v ++ w.drop j) := by
    rintro ⟨s, hs⟩
    apply hv
    refine ⟨s, ?_⟩
    have he : (s ++ w.take j) ++ w.drop j = v ++ w.drop j := by
      rw [List.append_assoc, List.take_append_drop]
      exact hs
    exact List.append_cancel_right he
  unfold desired
  rw [ite_eq_left hhit, ite_eq_right hmiss, List.length_append,
      List.length_drop, Nat.cast_add]
  exact hactive

private theorem primitive_of_unique_active
    (e : Active A blank)
    (hunique : ∀ a : ZMod q, A a = A e.val → a = e.val) :
    Primitive A := by
  intro z hz
  have he := hunique (e.val + z) (hz e.val)
  exact add_left_cancel (show e.val + z = e.val + 0 by rw [he, add_zero])

private theorem primitive_of_distinct_active
    (hne : Nonempty (Active A blank))
    (hinj : Function.Injective
      (fun e : Active A blank => A e.val)) :
    Primitive A := by
  obtain ⟨e⟩ := hne
  apply primitive_of_unique_active A blank e
  intro a ha
  have hactive : A a ≠ blank := by
    rw [ha]
    exact e.property
  have hx : (⟨a, hactive⟩ : Active A blank) = e := hinj ha
  exact congrArg Subtype.val hx

/-- The phase and longest eligible suffix suffice even if the clock is redundant. -/
private theorem construct :
    ∃ M : Machine (Cell w A blank) Y, Correct w A blank M := by
  let enc := fun u : Word => encode w A blank u (u.length : ZMod q)
  have agree (u v : Word) (h : enc u = enc v) :
      (u.length : ZMod q) = (v.length : ZMod q) ∧
      ∀ j, eligible w A blank u (u.length : ZMod q) j ↔
           eligible w A blank v (u.length : ZMod q) j := by
    have hph := congrArg (phase w A blank) h
    have hl := congrArg (size w A blank) h
    simp only [enc, phase_encode] at hph
    simp only [enc, size_encode, hph] at hl
    refine ⟨hph, fun j => ?_⟩
    rw [hph, eligible_recovery w A blank u _ j,
      eligible_recovery w A blank v _ j, hl]
  refine ⟨encodedMachine w A blank enc, encodedMachine_correct w A blank enc ?_ ?_⟩
  · intro u v b h
    obtain ⟨hp, ha⟩ := agree u v h
    apply phase_size_injective w A blank
    apply Prod.ext
    · change phase w A blank (enc (u ++ [b])) = phase w A blank (enc (v ++ [b]))
      simp [enc, phase_encode, hp]
    · change size w A blank (enc (u ++ [b])) = size w A blank (enc (v ++ [b]))
      simp only [enc, size_encode, List.length_append, List.length_cons,
        List.length_nil, Nat.zero_add, Nat.cast_add, Nat.cast_one, ← hp]
      exact best_eq w A blank (eligible_append_bit_iff w A blank ha b)
  · intro u v b h
    obtain ⟨hp, ha⟩ := agree u v h
    exact desired_append_bit_eq w A blank rfl hp.symm ha b

abbrev Reachable (M : Machine σ Y) :=
  {s : σ // ∃ u : Word, run M u = s}

private def witness (c : Cell w A blank) : Word :=
  paddedHistory w (phase w A blank c) (size w A blank c)

private theorem witness_phase [NeZero q] (c : Cell w A blank) :
    ((witness w A blank c).length : ZMod q) = phase w A blank c := by
  unfold witness
  apply paddedHistory_phase
  rcases c with a | ⟨i, e⟩
  · exact Nat.zero_le _
  · change i.val + 1 ≤ w.length
    have := i.isLt
    omega

private theorem active_end (c : Cell w A blank) (hc : 0 < size w A blank c) :
    A (phase w A blank c + ((w.length - size w A blank c : ℕ) : ZMod q)) ≠ blank := by
  rcases c with a | ⟨i, e⟩
  · exact (Nat.lt_irrefl 0 hc).elim
  · simp only [phase, size, sub_add_cancel]
    exact e.property

private theorem size_forced [NeZero q] (M : Machine σ Y)
    (ok : Correct w A blank M) (c c' : Cell w A blank)
    (hr : run M (witness w A blank c) =
      run M (witness w A blank c')) :
    size w A blank c ≤ size w A blank c' := by
  by_contra hn
  have lt := Nat.lt_of_not_ge hn
  have hc := Nat.zero_lt_of_lt lt
  have hj : size w A blank c < w.length := by
    rcases c with a | ⟨i, e⟩
    · exact (Nat.lt_irrefl 0 hc).elim
    · change i.val + 1 < w.length
      have := i.isLt
      omega
  have hit : w.take (size w A blank c) <:+ witness w A blank c :=
    ⟨List.replicate
      (padLength w (phase w A blank c) (size w A blank c))
      (padBit w), rfl⟩
  have miss : ¬ w.take (size w A blank c) <:+ witness w A blank c' :=
    no_longer_prefix_suffix w
      (padLength w (phase w A blank c') (size w A blank c'))
      _ _ lt (Nat.lt_trans lt hj)
  have active := active_end w A blank c hc
  rw [← witness_phase w A blank c] at active
  apply desired_ne_of_active_hit w A blank hit miss active
  apply desired_append_eq_of_run_eq w A blank M ok hr
  intro he
  have hd := congrArg List.length he
  rw [List.length_drop, List.length_nil] at hd
  omega

variable [NeZero q]

open Classical in
private theorem reachable_lower_bound (prim : Primitive A)
    [Fintype σ] (M : Machine σ Y) (ok : Correct w A blank M) :
    q + (w.length - 1) * Fintype.card (Active A blank) ≤ Fintype.card (Reachable M) := by
  let f : Cell w A blank → Reachable M := fun c =>
    ⟨run M (witness w A blank c), witness w A blank c, rfl⟩
  rw [← card_cell w A blank]
  apply Fintype.card_le_of_injective f
  intro c c' h
  have hr : run M (witness w A blank c) = run M (witness w A blank c') :=
    congrArg Subtype.val h
  have ph : phase w A blank c = phase w A blank c' := by
    rw [← witness_phase w A blank c, ← witness_phase w A blank c']
    by_contra ne
    obtain ⟨z, hz, hd⟩ := distinguish_phases w A blank prim _ _ ne
    exact hd (desired_append_eq_of_run_eq w A blank M ok hr z hz)
  apply phase_size_injective w A blank
  exact Prod.ext ph (le_antisymm
    (size_forced w A blank M ok c c' hr)
    (size_forced w A blank M ok c' c hr.symm))

open Classical in
/-- All binary inputs, counting reachable states only. -/
private theorem exact_minimum (prim : Primitive A) :
    IsLeast {n : ℕ | ∃ (σ : Type) (_inst : Fintype σ) (M : Machine σ Y),
      Correct w A blank M ∧ Fintype.card (Reachable M) = n}
      (q + (w.length - 1) * Fintype.card (Active A blank)) := by
  constructor
  · obtain ⟨M, ok⟩ := construct w A blank
    refine ⟨Cell w A blank, inferInstance, M, ok, le_antisymm ?_
      (reachable_lower_bound w A blank prim M ok)⟩
    rw [← card_cell w A blank]
    exact Fintype.card_le_of_injective (fun s : Reachable M => s.val) Subtype.val_injective
  · rintro n ⟨σ, inst, M, ok, rfl⟩
    exact reachable_lower_bound w A blank prim M ok

open Classical in
/-- Different labels at the active phases force the entire clock period. -/
theorem distinct_phase_minimum {Y : Type} {q : ℕ} [NeZero q]
    (w : Word) (A : ZMod q → Y) (blank : Y)
    (hne : Nonempty (Active A blank))
    (hinj : Function.Injective (fun e : Active A blank => A e.val)) :
    IsLeast {n : ℕ | ∃ (τ : Type) (_inst : Fintype τ) (M : Machine τ Y),
      Correct w A blank M ∧ Fintype.card (Reachable M) = n}
      (q + (w.length - 1) * Fintype.card (Active A blank)) :=
  exact_minimum w A blank (primitive_of_distinct_active A blank hne hinj)

end D5.S0.Automata.PeriodicReport

namespace D5.S0.Automata.PeriodicReport

variable {Y σ : Type} {q : ℕ}

private def cyclicTable (q : ℕ) (A0 : ℕ → Y) : ZMod q → Y :=
  fun a => A0 a.val

private theorem cyclicTable_cast (A0 : ℕ → Y)
    (hper : ∀ n : ℕ, A0 (n + q) = A0 n)
    (n : ℕ) :
    cyclicTable q A0 (n : ZMod q) = A0 n := by
  have hm (r k : ℕ) : A0 (r + q * k) = A0 r := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, hper, ih]
  unfold cyclicTable
  rw [ZMod.val_natCast]
  exact (hm (n % q) (n / q)).symm.trans
    (congrArg A0 (Nat.mod_add_div n q))

open Classical in
noncomputable def desiredNat
    (w : Word) (A0 : ℕ → Y) (blank : Y) (u : Word) : Y :=
  if w <:+ u then A0 u.length else blank

noncomputable def desiredTraceNat
    (w : Word) (A0 : ℕ → Y) (blank : Y) :
    Word → Word → List Y
  | _, [] => []
  | u, b :: v =>
      desiredNat w A0 blank (u ++ [b]) ::
        desiredTraceNat w A0 blank (u ++ [b]) v

def TraceCorrectNat
    (w : Word) (A0 : ℕ → Y) (blank : Y)
    (M : Machine σ Y) : Prop :=
  ∀ v : Word,
    traceFrom M M.init v = desiredTraceNat w A0 blank [] v

private theorem traceCorrectNat_iff
    (w : Word) (A0 : ℕ → Y) (blank : Y)
    (hper : ∀ n : ℕ, A0 (n + q) = A0 n)
    (M : Machine σ Y) :
    TraceCorrectNat w A0 blank M ↔
      Correct w (cyclicTable q A0) blank M := by
  have hd (u : Word) :
      desired w (cyclicTable q A0) blank u =
        desiredNat w A0 blank u := by
    unfold desired desiredNat
    rw [cyclicTable_cast A0 hper]
  have ht (u v : Word) :
      desiredTrace w (cyclicTable q A0) blank u v =
        desiredTraceNat w A0 blank u v := by
    induction v generalizing u with
    | nil => rfl
    | cons b v ih =>
      rw [desiredTrace, desiredTraceNat, hd, ih]
  constructor
  · intro h
    have aux (u : Word) :
        ∀ v : Word,
          traceFrom M (run M u) v =
            desiredTraceNat w A0 blank u v := by
      induction u using List.reverseRecOn with
      | nil => exact h
      | append_singleton u b ih =>
        intro v
        have he := ih (b :: v)
        rw [traceFrom, desiredTraceNat] at he
        rw [run_append_singleton]
        exact (List.cons.inj he).2
    intro u b
    have he := aux u [b]
    rw [traceFrom, desiredTraceNat] at he
    rw [hd]
    exact (List.cons.inj he).1
  · intro h v
    exact (Correct.trace_eq w (cyclicTable q A0) blank h v).trans
      (ht [] v)

open Classical in
/-- The least number of reachable states realizing the entire trace, with attainment.
    For the empty word natural subtraction gives zero proper positive prefix lengths. -/
theorem exact_minimum_nat {Y : Type} {q : ℕ} [NeZero q]
    (w : Word) (A0 : ℕ → Y) (blank : Y)
    (hper : ∀ n : ℕ, A0 (n + q) = A0 n)
    (hleast : ∀ k : ℕ, 0 < k →
      (∀ n : ℕ, A0 (n + k) = A0 n) → q ≤ k) :
    IsLeast
      {n : ℕ | ∃ (τ : Type) (_inst : Fintype τ)
          (M : Machine τ Y),
        TraceCorrectNat w A0 blank M ∧
          Fintype.card (Reachable M) = n}
      (q + (w.length - 1) *
        Fintype.card {a : ZMod q // A0 a.val ≠ blank}) := by
  have hp : Primitive (cyclicTable q A0) :=
    primitive_of_least_period (cyclicTable q A0) A0
      (cyclicTable_cast A0 hper) hleast
  have he := exact_minimum w (cyclicTable q A0) blank hp
  constructor
  · obtain ⟨τ, inst, M, ok, hc⟩ := he.1
    exact ⟨τ, inst, M,
      (traceCorrectNat_iff w A0 blank hper M).mpr ok, hc⟩
  · rintro n ⟨τ, inst, M, ok, hc⟩
    exact he.2 ⟨τ, inst, M,
      (traceCorrectNat_iff w A0 blank hper M).mp ok, hc⟩

end D5.S0.Automata.PeriodicReport

namespace D5.S0.Automata.PeriodicReport

def word010 : Word := [false, true, false]

def table4 (a : ZMod 2) : Fin 3 :=
  if a = 1 then 1 else 0

def table8 (a : ZMod 4) : Fin 3 :=
  if a = 1 then 1 else if a = 3 then 2 else 0

theorem table4_values :
    [table4 0, table4 1, table4 0, table4 1] = [0, 1, 0, 1] := by
  decide

theorem table8_values :
    [table8 0, table8 1, table8 2, table8 3] =
      [0, 1, 0, 2] := by
  decide

def active4Equiv : Active table4 0 ≃ Fin 1 where
  toFun := fun _ => 0
  invFun := fun _ => ⟨1, by decide⟩
  left_inv := by
    intro e
    apply Subtype.ext
    change (1 : ZMod 2) = e.val
    by_contra h
    exact e.property (by simp [table4, Ne.symm h])
  right_inv := by
    intro i
    exact Subsingleton.elim _ _

def active8Equiv : Active table8 0 ≃ Fin 2 where
  toFun := fun e => if e.val = 1 then 0 else 1
  invFun := fun i =>
    if i = 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
  left_inv := by
    intro e
    have he : e.val = 1 ∨ e.val = 3 := by
      by_cases h0 : e.val = 1
      · exact Or.inl h0
      · right
        by_contra h2
        exact e.property (by simp [table8, h0, h2])
    apply Subtype.ext
    rcases he with h | h <;> simp [h, show (3 : ZMod 4) ≠ 1 by decide]
  right_inv := by
    intro i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> decide

theorem table4_primitive : Primitive table4 := by
  apply primitive_of_unique_active table4 0 ⟨1, by decide⟩
  intro a ha
  change table4 a = table4 1 at ha
  change a = 1
  by_contra h
  simp [table4, h] at ha

theorem table8_primitive : Primitive table8 := by
  apply primitive_of_unique_active table8 0 ⟨1, by decide⟩
  intro a ha
  change table8 a = table8 1 at ha
  change a = 1
  by_contra h
  by_cases h2 : a = 3
  · subst a
    exact (show table8 3 ≠ table8 1 by decide) ha
  · simp [table8, h, h2] at ha

open Classical in
theorem word010_exact_four :
    IsLeast {n : ℕ |
      ∃ (σ : Type) (_inst : Fintype σ)
        (M : Machine σ (Fin 3)),
        Correct word010 table4 0 M ∧
        Fintype.card (Reachable M) = n} 4 := by
  have hc (I : Fintype (Active table4 0)) :
      @Fintype.card (Active table4 0) I = 1 := by
    let _ : Fintype (Active table4 0) := I
    exact (Fintype.card_congr active4Equiv).trans (Fintype.card_fin 1)
  have h := exact_minimum word010 table4 0
    table4_primitive
  rw [hc] at h
  exact h

open Classical in
theorem word010_exact_eight :
    IsLeast {n : ℕ |
      ∃ (σ : Type) (_inst : Fintype σ)
        (M : Machine σ (Fin 3)),
        Correct word010 table8 0 M ∧
        Fintype.card (Reachable M) = n} 8 := by
  have hc (I : Fintype (Active table8 0)) :
      @Fintype.card (Active table8 0) I = 2 := by
    let _ : Fintype (Active table8 0) := I
    exact (Fintype.card_congr active8Equiv).trans (Fintype.card_fin 2)
  have h := exact_minimum word010 table8 0
    table8_primitive
  rw [hc] at h
  exact h

end D5.S0.Automata.PeriodicReport

namespace D5.S0.Automata.PeriodicReport

open Classical in
private theorem trace_minimum_of_cyclic
    {Y : Type} {q : ℕ} [NeZero q]
    (w : Word) (A : ZMod q → Y) (blank : Y) (k : ℕ)
    (cyclic_minimum :
      IsLeast {n : ℕ |
        ∃ (σ : Type) (_inst : Fintype σ) (M : Machine σ Y),
          Correct w A blank M ∧
          Fintype.card (Reachable M) = n} k) :
    IsLeast {n : ℕ |
      ∃ (σ : Type) (_inst : Fintype σ) (M : Machine σ Y),
        TraceCorrectNat w (fun n : ℕ => A (n : ZMod q)) blank M ∧
        Fintype.card (Reachable M) = n} k := by
  let A0 : ℕ → Y := fun n => A (n : ZMod q)
  have hper : ∀ n : ℕ, A0 (n + q) = A0 n := by
    intro n
    simp only [A0, Nat.cast_add, ZMod.natCast_self, add_zero]
  have htable : cyclicTable q A0 = A := by
    funext a
    change A (a.val : ZMod q) = A a
    rw [ZMod.natCast_zmod_val]
  have hiff {σ : Type} (M : Machine σ Y) :
      TraceCorrectNat w A0 blank M ↔ Correct w A blank M := by
    rw [traceCorrectNat_iff w A0 blank hper M, htable]
  constructor
  · obtain ⟨σ, inst, M, ok, hc⟩ := cyclic_minimum.1
    exact ⟨σ, inst, M, (hiff M).mpr ok, hc⟩
  · rintro n ⟨σ, inst, M, ok, hc⟩
    exact cyclic_minimum.2 ⟨σ, inst, M, (hiff M).mp ok, hc⟩

open Classical in
theorem word010_trace_exact_four :
    IsLeast {n : ℕ |
      ∃ (σ : Type) (_inst : Fintype σ) (M : Machine σ (Fin 3)),
        TraceCorrectNat word010
          (fun t : ℕ => table4 (t : ZMod 2)) 0 M ∧
        Fintype.card (Reachable M) = n} 4 :=
  trace_minimum_of_cyclic word010 table4 0 4 word010_exact_four

open Classical in
theorem word010_trace_exact_eight :
    IsLeast {n : ℕ |
      ∃ (σ : Type) (_inst : Fintype σ) (M : Machine σ (Fin 3)),
        TraceCorrectNat word010
          (fun t : ℕ => table8 (t : ZMod 4)) 0 M ∧
        Fintype.card (Reachable M) = n} 8 :=
  trace_minimum_of_cyclic word010 table8 0 8 word010_exact_eight

end D5.S0.Automata.PeriodicReport
