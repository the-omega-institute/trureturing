/- GID: D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Multiplicity complementation, labelled cyclic moves and directed connectivity. -/

import OmegaBuild.Commands
import D5.S3.Combinatorics.Partitions.KPlancherel.RaisingOperatorLaurent
import D5.S3.Combinatorics.Partitions.KPlancherel.SquarefreeValues
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Rat.Cast.Order
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.FieldSimp


/-! Multiplicity complementation, labelled cyclic moves and directed connectivity. -/

compile_only_with_mathlib

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Partitions.KPlancherelComplement

abbrev Multiplicities (k : ℕ) := Fin k → ℕ

abbrev Reduced (k : ℕ) := (i : Fin k) → Fin (k - i.val)

/-- Regard a reduced partition as an unrestricted bounded partition. -/
def liftReduced {k : ℕ} (m : Reduced k) : Multiplicities k := fun i => (m i).val

def degree {k : ℕ} (m : Multiplicities k) : ℕ :=
  ∑ i, (i.val + 1) * m i

def rectangle {k : ℕ} (i : Fin k) : Multiplicities k :=
  fun j => if j = i then k - i.val else 0

def reduce {k : ℕ} (m : Multiplicities k) : Reduced k :=
  fun i => ⟨m i % (k - i.val), Nat.mod_lt _ (Nat.sub_pos_of_lt i.isLt)⟩

def complement {k : ℕ} (m : Reduced k) : Reduced k :=
  fun i => (m i).rev

theorem complement_value {k : ℕ} (m : Reduced k) (i : Fin k) :
    (complement m i).val = k - i.val - 1 - (m i).val := by
  change (m i).rev.val = _
  rw [Fin.val_rev]
  calc
    (k - i.val) - ((m i).val + 1) = (k - i.val) - (1 + (m i).val) := by
      rw [Nat.add_comm (m i).val 1]
    _ = k - i.val - 1 - (m i).val := (Nat.sub_sub _ _ _).symm

theorem complement_involutive {k : ℕ} :
    Function.Involutive (complement (k := k)) := by
  intro m
  funext i
  exact Fin.rev_involutive (m i)

section CyclicMoves

variable {L F : Type*} [LinearOrder L] [AddCommMonoid F]

def exchange (s : Equiv.Perm L) (i j : L) : Equiv.Perm L :=
  (Equiv.swap i j).permCongr s

def LabelledMove (s t : Equiv.Perm L) (i j : L) : Prop :=
  i < j ∧ s j = i ∧ t = exchange s i j

private theorem exchange_exchange (s : Equiv.Perm L) (i j : L) :
    exchange (exchange s i j) i j = s := by
  ext x
  simp [exchange]

private theorem exchange_symm (s : Equiv.Perm L) (i j : L) :
    (exchange s i j).symm = exchange s.symm i j := by
  rfl

private theorem LabelledMove.reverse {s t : Equiv.Perm L} {i j : L}
    (move : LabelledMove s t i j) : LabelledMove t.symm s.symm i j := by
  obtain ⟨hij, hs, ht⟩ := move
  have hit : t i = j := by
    rw [ht]
    simp [exchange, hs]
  refine ⟨hij, ?_, ?_⟩
  · rw [← hit, Equiv.symm_apply_apply]
  · rw [ht, exchange_symm, exchange_exchange]

theorem labelledMove_reverse_iff (s t : Equiv.Perm L) (i j : L) :
    LabelledMove s t i j ↔ LabelledMove t.symm s.symm i j := by
  constructor
  · exact LabelledMove.reverse
  · intro move
    simpa using move.reverse

variable [Fintype L]

noncomputable def labelledKernel (weight : L → L → F) (s t : Equiv.Perm L) : F := by
  classical
  exact ∑ label : L × L,
    if LabelledMove s t label.1 label.2 then weight label.1 label.2 else 0

theorem labelledKernel_reverse (weight : L → L → F) (s t : Equiv.Perm L) :
    labelledKernel weight s t = labelledKernel weight t.symm s.symm := by
  classical
  unfold labelledKernel
  apply Finset.sum_congr rfl
  intro label _
  rw [labelledMove_reverse_iff s t label.1 label.2]

end CyclicMoves

section ReducedCycle

private def tailReduced {k : ℕ} (m : Reduced (k + 1)) : Reduced k :=
  fun i => Fin.cast (Nat.succ_sub_succ_eq_sub k i.val) (m i.succ)

private theorem tailReduced_complement {k : ℕ} (m : Reduced (k + 1)) :
    tailReduced (complement m) = complement (tailReduced m) := by
  funext i
  apply Fin.ext
  simp only [tailReduced, complement_value, Fin.val_cast, Fin.val_succ,
    Nat.succ_sub_succ_eq_sub]

/-- A word for the cyclic order in §3.4, starting at the smallest label.
The first digit counts the labels strictly between the new smallest label and
its successor in rank, in the forward cyclic direction. -/
def cycleWord : (k : ℕ) → Reduced k → List (Fin (k + 1))
  | 0, _ => [0]
  | k + 1, m =>
    let larger := (cycleWord k (tailReduced m)).map Fin.succ
    0 :: larger.rotate (k + 1 - (m 0).val)

theorem cycleWord_length (k : ℕ) (m : Reduced k) :
    (cycleWord k m).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [cycleWord, ih]

theorem cycleWord_nodup (k : ℕ) (m : Reduced k) : (cycleWord k m).Nodup := by
  induction k with
  | zero => simp [cycleWord]
  | succ k ih =>
    rw [cycleWord, List.nodup_cons, List.nodup_rotate]
    constructor
    · simp
    · exact (ih (tailReduced m)).map (Fin.succ_injective k.succ)

private theorem mem_cycleWord (k : ℕ) (m : Reduced k) (i : Fin (k + 1)) :
    i ∈ cycleWord k m := by
  induction k with
  | zero =>
    have hi : i = 0 := Fin.ext (by have hi := i.isLt; omega)
    simp [cycleWord, hi]
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [cycleWord]
    · rw [cycleWord, List.mem_cons, List.mem_rotate]
      exact Or.inr (List.mem_map_of_mem (ih (tailReduced m) j))

/-- The successor permutation of the cyclic word for a reduced partition. -/
def reducedCycle {k : ℕ} (m : Reduced k) : Equiv.Perm (Fin (k + 1)) :=
  (cycleWord k m).formPerm

theorem reducedCycle_isCycleOn {k : ℕ} (m : Reduced k) :
    (reducedCycle m).IsCycleOn Set.univ := by
  simpa only [reducedCycle, Set.ofPred_true, mem_cycleWord] using
    (cycleWord_nodup k m).isCycleOn_formPerm

private theorem reverse_rotate_sub {A : Type*} (l : List A) (d : ℕ) (hd : d < l.length) :
    (l.rotate (l.length - d)).reverse = l.reverse.rotate d := by
  rw [List.reverse_rotate]
  by_cases hz : d = 0
  · subst d
    simpa only [Nat.sub_zero, Nat.mod_self, List.rotate_zero, List.length_reverse] using
      List.rotate_length l.reverse
  · have hmod : l.length - d < l.length := by omega
    rw [Nat.mod_eq_of_lt hmod]
    congr 1
    omega

private theorem cycleWord_complement (k : ℕ) (m : Reduced k) :
    cycleWord k (complement m) =
      (cycleWord k m).reverse.rotate ((cycleWord k m).length - 1) := by
  induction k with
  | zero => simp [cycleWord]
  | succ k ih =>
    let l := (cycleWord k (tailReduced m)).map Fin.succ
    have hl : l.length = k + 1 := by simp [l, cycleWord_length]
    have hd : (m 0).val < k + 1 := by simpa using (m 0).isLt
    have shift : k + 1 - (complement m 0).val = (m 0).val + 1 := by
      simp only [complement_value, Fin.val_zero, Nat.sub_zero]
      omega
    rw [cycleWord, tailReduced_complement, ih (tailReduced m), List.map_rotate,
      List.map_reverse, cycleWord, List.length_cons, Nat.add_sub_cancel, List.reverse_cons,
      ← List.length_reverse (as := l.rotate (k + 1 - (m 0).val)), List.rotate_append_length_eq]
    change 0 :: (l.reverse.rotate ((cycleWord k (tailReduced m)).length - 1)).rotate
      (k + 1 - (complement m 0).val) = 0 :: (l.rotate (k + 1 - (m 0).val)).reverse
    rw [cycleWord_length, shift, List.rotate_rotate]
    have hshift : k + 1 - 1 + ((m 0).val + 1) = l.reverse.length + (m 0).val := by
      rw [List.length_reverse, hl]
      omega
    rw [hshift, ← List.rotate_rotate, List.rotate_length,
      ← reverse_rotate_sub l _ (by omega), hl]

/-- Complementing each rectangle-reduction digit reverses the cyclic order. -/
theorem reducedCycle_complement {k : ℕ} (m : Reduced k) :
    reducedCycle (complement m) = (reducedCycle m).symm := by
  unfold reducedCycle
  rw [cycleWord_complement, List.formPerm_rotate _ (List.nodup_reverse.mpr (cycleWord_nodup k m)),
    List.formPerm_reverse]
  rfl

private theorem formPerm_delete_head {A : Type*} [DecidableEq A] {a x y : A}
    {l : List A} (ha : a ∉ l) (hx : x ∈ l) (hy : y ≠ a)
    (edge : (a :: l).formPerm x = y) : l.formPerm x = y := by
  obtain _ | ⟨b, l⟩ := l
  · simp at hx
  have hmem := List.formPerm_apply_mem_of_mem hx
  have hne : (b :: l).formPerm x ≠ a := by
    intro h
    exact ha (h ▸ hmem)
  rw [List.formPerm_cons_cons, Equiv.Perm.mul_apply] at edge
  by_cases hb : (b :: l).formPerm x = b
  · rw [hb, Equiv.swap_apply_right] at edge
    exact (hy edge.symm).elim
  · rwa [Equiv.swap_apply_of_ne_of_ne hne hb] at edge

private theorem formPerm_map_apply {A B : Type*} [DecidableEq A] [DecidableEq B]
    (f : A → B) (hf : Function.Injective f) (l : List A) (x : A) :
    (l.map f).formPerm (f x) = f (l.formPerm x) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      simp only [List.map_cons, List.formPerm_cons_cons, Equiv.Perm.mul_apply]
      have step : (f b :: l.map f).formPerm (f x) = f ((b :: l).formPerm x) := ih
      rw [step]
      by_cases ha : (b :: l).formPerm x = a
      · rw [ha, Equiv.swap_apply_left, Equiv.swap_apply_left]
      · by_cases hb : (b :: l).formPerm x = b
        · rw [hb, Equiv.swap_apply_right, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne (hf.ne ha) (hf.ne hb),
            Equiv.swap_apply_of_ne_of_ne ha hb]

private theorem formPerm_map_equiv {A B : Type*} [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (l : List A) : (l.map e).formPerm = e.permCongr l.formPerm := by
  ext x
  obtain ⟨y, rfl⟩ := e.surjective x
  simpa [Equiv.permCongr_apply] using formPerm_map_apply e e.injective l y

private theorem swapAdjacent_labelled {A : Type*} [LinearOrder A] (p q : List A)
    {i j : A} (hij : i < j) (hd : (p ++ j :: i :: q).Nodup) :
    LabelledMove (p ++ j :: i :: q).formPerm (p ++ i :: j :: q).formPerm i j := by
  have rot₁ : (p ++ j :: i :: q) ~r (j :: i :: (q ++ p)) :=
    List.isRotated_append
  have rot₂ : (p ++ i :: j :: q) ~r (i :: j :: (q ++ p)) :=
    List.isRotated_append
  have hn := rot₁.nodup_iff.mp hd
  have hn' : (p ++ i :: j :: q).Nodup :=
    ((List.Perm.swap i j q).append_left p).nodup_iff.mp hd
  rw [List.formPerm_eq_of_isRotated hd rot₁, List.formPerm_eq_of_isRotated hn' rot₂]
  refine ⟨hij, List.formPerm_apply_head j i _ hn, ?_⟩
  have hmap : (q ++ p).map (Equiv.swap i j) = q ++ p := by
    conv_rhs => rw [← List.map_id (l := q ++ p)]
    apply List.map_congr_left
    intro a ha
    have hai : a ≠ i := fun h => hn.of_cons.notMem (h ▸ ha)
    have haj : a ≠ j := fun h => hn.notMem (List.mem_cons_of_mem _ (h ▸ ha))
    exact Equiv.swap_apply_of_ne_of_ne hai haj
  unfold exchange
  rw [← formPerm_map_equiv]
  simp only [List.map_cons, Equiv.swap_apply_right, Equiv.swap_apply_left, hmap]

private inductive WordStep {A : Type*} [LT A] : List A → List A → Prop
  | rotate (p q : List A) : WordStep (p ++ q) (q ++ p)
  | swap (p q : List A) {i j : A} (h : i < j) :
      WordStep (p ++ j :: i :: q) (p ++ i :: j :: q)

private theorem WordStep.perm {A : Type*} [LT A] {l t : List A}
    (h : WordStep l t) : l.Perm t := by
  cases h with
  | rotate => exact List.perm_append_comm
  | swap p q _ => exact (List.Perm.swap _ _ q).append_left p

private theorem wordPath_of_rotation {A : Type*} [LT A] {l t : List A}
    (h : l ~r t) : Relation.ReflTransGen WordStep l t := by
  obtain ⟨n, hn, ht⟩ := List.isRotated_iff_mod.mp h
  rw [List.rotate_eq_drop_append_take hn] at ht
  simpa only [List.take_append_drop, ht] using
    (Relation.ReflTransGen.single (WordStep.rotate (l.take n) (l.drop n)))

private theorem moveZeroLeft {k : ℕ} (p q : List (Fin (k + 1))) :
    Relation.ReflTransGen WordStep (p.map Fin.succ ++ 0 :: q.map Fin.succ)
      (0 :: (p ++ q).map Fin.succ) := by
  induction p using List.reverseRecOn generalizing q with
  | nil => exact .refl
  | append_singleton p j ih =>
    have step := WordStep.swap (p.map Fin.succ) (q.map Fin.succ) (Fin.succ_pos j)
    simpa only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append] using
      (ih (j :: q)).head step

private theorem liftWordStep {k : ℕ} {l t : List (Fin (k + 1))} (h : WordStep l t) :
    Relation.ReflTransGen WordStep (0 :: l.map Fin.succ) (0 :: t.map Fin.succ) := by
  cases h with
  | rotate p q =>
    have hrot : WordStep
        ((0 :: p.map Fin.succ) ++ q.map Fin.succ)
        (q.map Fin.succ ++ 0 :: p.map Fin.succ) := WordStep.rotate _ _
    simpa only [List.map_append, List.cons_append] using (moveZeroLeft q p).head hrot
  | swap p q hij =>
    simpa only [List.map_append, List.map_cons, List.cons_append] using
      (Relation.ReflTransGen.single (WordStep.swap
        (0 :: p.map Fin.succ) (q.map Fin.succ) (Fin.succ_lt_succ_iff.mpr hij)))

private theorem exists_map_succ {n : ℕ} {l : List (Fin (n + 1))} (h : 0 ∉ l) :
    ∃ t : List (Fin n), l = t.map Fin.succ := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (fun hzero => h (hzero ▸ List.mem_cons_self))
    obtain ⟨t, rfl⟩ := ih (fun hm => h (List.mem_cons_of_mem _ hm))
    exact ⟨j :: t, rfl⟩

private theorem rotateToZero {k : ℕ} {l : List (Fin (k + 2))}
    (hd : l.Nodup) (hm : ∀ i, i ∈ l) :
    ∃ t : List (Fin (k + 1)), l ~r (0 :: t.map Fin.succ) ∧
      t.Nodup ∧ (∀ i, i ∈ t) := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem (hm 0)
  have hrot : (p ++ 0 :: q) ~r (0 :: (q ++ p)) := List.isRotated_append
  have hn := hrot.nodup_iff.mp hd
  obtain ⟨t, ht⟩ := exists_map_succ hn.notMem
  rw [ht] at hrot hn
  refine ⟨t, hrot, List.Nodup.of_map _ hn.of_cons, fun i => ?_⟩
  have hmem := hrot.mem_iff.mp (hm i.succ)
  simpa only [List.mem_cons, Fin.succ_ne_zero, false_or, List.mem_map,
    Fin.succ_inj, exists_eq_right] using hmem

private theorem fullWord_fin_one {l : List (Fin 1)} (hd : l.Nodup) (h : 0 ∈ l) :
    l = [0] := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem h
  have hrot : (p ++ 0 :: q) ~r (0 :: (q ++ p)) := List.isRotated_append
  have hn := (hrot.nodup_iff.mp hd).notMem
  have hnil : q ++ p = [] := List.eq_nil_iff_forall_not_mem.mpr (fun x => by
    rwa [Subsingleton.elim x 0])
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hnil
  rfl

/-- Delete the smallest label, lift a path on the other labels, and move the
smallest label left around the ring to realize rotations of the shorter word. -/
private theorem fullWord_connected (k : ℕ) (l t : List (Fin (k + 1)))
    (hl : l.Nodup) (ht : t.Nodup) (hml : ∀ i, i ∈ l) (hmt : ∀ i, i ∈ t) :
    Relation.ReflTransGen WordStep l t := by
  induction k with
  | zero => rw [fullWord_fin_one hl (hml 0), fullWord_fin_one ht (hmt 0)]
  | succ k ih =>
    obtain ⟨p, hp, hpd, hpm⟩ := rotateToZero hl hml
    obtain ⟨q, hq, hqd, hqm⟩ := rotateToZero ht hmt
    have lift := (ih p q hpd hqd hpm hqm).lift'
      (fun w => (0 : Fin (k + 2)) :: w.map Fin.succ) (fun _ _ => liftWordStep)
    exact (wordPath_of_rotation hp).trans (lift.trans (wordPath_of_rotation hq.symm))

theorem cycleWord_represents (k : ℕ) (l : List (Fin (k + 1)))
    (hd : l.Nodup) (hm : ∀ i, i ∈ l) :
    ∃ m : Reduced k, cycleWord k m ~r l := by
  induction k with
  | zero =>
    rw [fullWord_fin_one hd (hm 0)]
    exact ⟨fun i => Fin.elim0 i, by rfl⟩
  | succ k ih =>
    obtain ⟨p, hrot, hpd, hpm⟩ := rotateToZero hd hm
    obtain ⟨m, hpm'⟩ := ih p hpd hpm
    let larger := (cycleWord k m).map Fin.succ
    have hl : larger.length = k + 1 := by simp [larger, cycleWord_length]
    obtain ⟨n, hn, he⟩ := List.isRotated_iff_mod.mp (hpm'.map Fin.succ)
    have hn' : n ≤ k + 1 := by simpa [cycleWord_length] using hn
    have hshift : ∃ d < k + 1, larger.rotate (k + 1 - d) = p.map Fin.succ := by
      change larger.rotate n = p.map Fin.succ at he
      by_cases hzero : n = 0
      · refine ⟨0, by omega, ?_⟩
        simpa only [Nat.sub_zero, ← hl, List.rotate_length, hzero, List.rotate_zero] using he
      · refine ⟨k + 1 - n, by omega, ?_⟩
        rwa [show k + 1 - (k + 1 - n) = n by omega]
    obtain ⟨d, hd, he⟩ := hshift
    let a : Reduced (k + 1) := Fin.cases (⟨d, by simpa using hd⟩)
      (fun i => Fin.cast (Nat.succ_sub_succ_eq_sub k i.val).symm (m i))
    have ha : tailReduced a = m := by
      funext i
      apply Fin.ext
      rfl
    refine ⟨a, ?_⟩
    rw [cycleWord, ha]
    change (0 :: larger.rotate (k + 1 - d)) ~r l
    rw [he]
    exact hrot.symm

private theorem eq_of_rotated_cons {A : Type*} {a : A} {p q : List A}
    (hd : (a :: p).Nodup) (h : (a :: p) ~r (a :: q)) : p = q := by
  obtain ⟨n, hn⟩ := h
  rw [← List.rotate_mod] at hn
  have hlt : n % (a :: p).length < (a :: p).length := Nat.mod_lt _ (by simp)
  have hh := congrArg List.head? hn
  rw [List.head?_rotate hlt, List.getElem?_eq_getElem hlt] at hh
  have he : (a :: p)[n % (a :: p).length] = (a :: p)[0] := by simpa using hh
  have hz := hd.getElem_inj_iff.mp he
  simpa only [hz, List.rotate_zero, List.cons.injEq, true_and] using hn

private theorem cycleWord_injective_of_rotation (k : ℕ) (m μ : Reduced k)
    (h : cycleWord k m ~r cycleWord k μ) : m = μ := by
  induction k with
  | zero => funext i; exact Fin.elim0 i
  | succ k ih =>
    have hn := cycleWord_nodup (k + 1) m
    rw [cycleWord, cycleWord] at h
    rw [cycleWord] at hn
    have htail := eq_of_rotated_cons hn h
    let p := cycleWord k (tailReduced m)
    let q := cycleWord k (tailReduced μ)
    let a := k + 1 - (m 0).val
    let b := k + 1 - (μ 0).val
    change (p.map Fin.succ).rotate a = (q.map Fin.succ).rotate b at htail
    rw [← List.map_rotate, ← List.map_rotate] at htail
    have he := List.map_injective_iff.mpr (Fin.succ_injective (k + 1)) htail
    have hsmall : tailReduced m = tailReduced μ :=
      ih _ _ ((show p ~r p.rotate a from ⟨a, rfl⟩).trans
        (he ▸ (show q ~r q.rotate b from ⟨b, rfl⟩).symm))
    have hpq : p = q := congrArg (cycleWord k) hsmall
    rw [← hpq] at he
    have hp : p.Nodup := cycleWord_nodup k _
    have hl : p.length = k + 1 := cycleWord_length k _
    have hpos : p ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hmod := hp.rotate_congr hpos a b he
    rw [hl] at hmod
    have hm : (m 0).val < k + 1 := by simpa using (m 0).isLt
    have hμ : (μ 0).val < k + 1 := by simpa using (μ 0).isLt
    have ha : 0 < a ∧ a ≤ k + 1 := by dsimp [a]; omega
    have hb : 0 < b ∧ b ≤ k + 1 := by dsimp [b]; omega
    have hab : a = b := by
      by_cases h₁ : a = k + 1
      · by_contra h₂
        rw [h₁, Nat.mod_self, Nat.mod_eq_of_lt (show b < k + 1 by omega)] at hmod
        omega
      · have h₂ : b ≠ k + 1 := by
          intro h₂
          rw [h₂, Nat.mod_self, Nat.mod_eq_of_lt (show a < k + 1 by omega)] at hmod
          omega
        rwa [Nat.mod_eq_of_lt (show a < k + 1 by omega),
          Nat.mod_eq_of_lt (show b < k + 1 by omega)] at hmod
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · apply Fin.ext
      dsimp [a, b] at hab
      omega
    · apply Fin.ext
      exact congrArg (fun f : Reduced k => (f j).val) hsmall

theorem reducedCycle_injective {k : ℕ} : Function.Injective (@reducedCycle k) := by
  intro m μ h
  cases k with
  | zero => funext i; exact Fin.elim0 i
  | succ k =>
    apply cycleWord_injective_of_rotation
    have hr := (List.formPerm_eq_formPerm_iff (cycleWord_nodup (k + 1) m)
      (cycleWord_nodup (k + 1) μ)).mp h
    rcases hr with hrot | hshort
    · exact hrot
    · rw [cycleWord_length] at hshort
      omega

/-- Every pair of reduced states is connected by directed cyclic descent swaps. -/
theorem labelledMove_connected {k : ℕ} (m μ : Reduced k) :
    Relation.ReflTransGen
      (fun a b => ∃ i j, LabelledMove (reducedCycle a) (reducedCycle b) i j) m μ := by
  let R := fun a b : Reduced k => ∃ i j, LabelledMove (reducedCycle a) (reducedCycle b) i j
  have path := fullWord_connected k (cycleWord k m) (cycleWord k μ)
    (cycleWord_nodup k m) (cycleWord_nodup k μ) (mem_cycleWord k m) (mem_cycleWord k μ)
  have preservesLabels {l} (h : Relation.ReflTransGen WordStep (cycleWord k m) l) :
      (cycleWord k m).Perm l := by
    induction h with
    | refl => exact .refl _
    | tail _ edge ih => exact ih.trans edge.perm
  suffices ∀ {l}, Relation.ReflTransGen WordStep (cycleWord k m) l →
      ∀ b : Reduced k, reducedCycle b = l.formPerm → Relation.ReflTransGen R m b by
    exact this path μ rfl
  intro l h
  induction h with
  | refl =>
    intro b hb
    rw [show b = m from reducedCycle_injective hb]
  | @tail l t prev step ih =>
    intro b hb
    have hperm := preservesLabels prev
    have hd := hperm.nodup_iff.mp (cycleWord_nodup k m)
    have hm i := hperm.mem_iff.mp (mem_cycleWord k m i)
    obtain ⟨a, ha⟩ := cycleWord_represents k l hd hm
    have he : reducedCycle a = l.formPerm :=
      List.formPerm_eq_of_isRotated (cycleWord_nodup k a) ha
    have hpa := ih a he
    cases step with
    | rotate p q =>
      have hab : reducedCycle a = reducedCycle b :=
        he.trans ((List.formPerm_eq_of_isRotated hd List.isRotated_append).trans hb.symm)
      rwa [← reducedCycle_injective hab]
    | @swap p q i j hij =>
      apply hpa.tail
      exact ⟨i, j, by rw [he, hb]; exact swapAdjacent_labelled p q hij hd⟩

private theorem cycleWord_head (k : ℕ) (m : Reduced k) :
    ∃ l, cycleWord k m = 0 :: l := by
  cases k
  · exact ⟨[], rfl⟩
  · exact ⟨_, rfl⟩

private theorem firstDigit_max_iff {k : ℕ} (m : Reduced (k + 1)) (j : Fin (k + 2))
    (edge : reducedCycle m j = 0) :
    (m 0).val + 1 = k + 1 ↔ j.val = 1 := by
  let l := (cycleWord k (tailReduced m)).map Fin.succ
  let d := (m 0).val
  let r := l.rotate (k + 1 - d)
  have hl : l.length = k + 1 := by simp [l, cycleWord_length]
  have hr : r.length = k + 1 := by simp [r, hl]
  have hd : d < k + 1 := by simpa [d] using (m 0).isLt
  have hn : l.Nodup := (cycleWord_nodup k _).map (Fin.succ_injective _)
  change (0 :: r).formPerm j = 0 at edge
  have hj := (List.formPerm_eq_head_iff_eq_getLast r j 0).mp edge
  have hj' : j = r[k]'(by omega) := by
    rw [List.getLast_eq_getElem] at hj
    exact hj.trans (by simp [hr])
  have hidx : (k + (k + 1 - d)) % l.length = k - d := by
    have heq : k + (k + 1 - d) = k - d + l.length := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hget : r[k]'(by omega) = l[k - d]'(by omega) := by
    simp only [r, List.getElem_rotate, hidx]
  obtain ⟨t, ht⟩ := cycleWord_head k (tailReduced m)
  have hhead : l[0]'(by omega) = (1 : Fin (k + 2)) := by
    simp [l, ht]
  have hlast : j = (1 : Fin (k + 2)) ↔ k - d = 0 := by
    rw [hj', hget, ← hhead, hn.getElem_inj_iff]
  change d + 1 = k + 1 ↔ j.val = 1
  have hval : j = (1 : Fin (k + 2)) ↔ j.val = 1 := by
    simp [Fin.ext_iff]
  rw [← hval, hlast]
  omega

/-- When the predecessor is larger, inserting a box fills a rectangle precisely
when the predecessor's label is one greater. -/
theorem digit_max_iff_of_edge {k : ℕ} (m : Reduced k) (i : Fin k)
    (j : Fin (k + 1)) (hlt : i.castSucc < j) (edge : reducedCycle m j = i.castSucc) :
    (m i).val + 1 = k - i.val ↔ j.val = i.val + 1 := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    revert hlt edge
    refine Fin.cases ?_ (fun i => ?_) i
    · intro _ edge
      exact firstDigit_max_iff m j edge
    · intro hlt edge
      have hj : j ≠ 0 := (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hlt))
      let b := j.pred hj
      have hb : b.succ = j := Fin.succ_pred j hj
      have hlt' : i.castSucc < b := by
        rw [← hb] at hlt
        have h : i.val + 1 < b.val + 1 := hlt
        change i.val < b.val
        omega
      let l := (cycleWord k (tailReduced m)).map Fin.succ
      let r := l.rotate (k + 1 - (m 0).val)
      have hr0 : (0 : Fin (k + 2)) ∉ r := by simp [r, l]
      have hmem : b.succ ∈ r :=
        List.mem_rotate.mpr (List.mem_map_of_mem (mem_cycleWord k _ b))
      have hn : l.Nodup := (cycleWord_nodup k _).map (Fin.succ_injective _)
      have e : (0 :: r).formPerm b.succ = (i.castSucc).succ := by
        rw [hb]
        exact edge
      have er := formPerm_delete_head hr0 hmem (Fin.succ_ne_zero _) e
      have el : l.formPerm b.succ = (i.castSucc).succ := by
        rw [← List.formPerm_rotate l hn (k + 1 - (m 0).val)]
        exact er
      have em := formPerm_map_apply Fin.succ (Fin.succ_injective _) (cycleWord k (tailReduced m)) b
      have et : reducedCycle (tailReduced m) b = i.castSucc :=
        Fin.succ_injective _ (em.symm.trans el)
      have hbval : b.val + 1 = j.val := congrArg Fin.val hb
      simpa only [tailReduced, Fin.val_cast, Fin.val_succ, Nat.succ_sub_succ_eq_sub,
        ← hbval, Nat.add_right_cancel_iff, Nat.add_assoc] using
        ih (tailReduced m) i b hlt' et

private theorem rotated_filter {α : Type*} {l t : List α}
    (h : l ~r t) (f : α → Bool) : l.filter f ~r t.filter f := by
  obtain ⟨n, rfl⟩ := h
  let p := l.take (n % l.length)
  let q := l.drop (n % l.length)
  have hpq : p ++ q = l := List.take_append_drop _ _
  have hrot : l.rotate n = q ++ p := List.rotate_eq_drop_append_take_mod
  rw [hrot, ← hpq, List.filter_append, List.filter_append]
  exact List.isRotated_append

/-- Read a digit from any representative of the insertion cycle that starts at
the smaller of two successive ranks. Only the intervening larger ranks count. -/
theorem cycleWord_count_arc (k : ℕ) (m : Reduced k) (i : Fin k)
    (p q : List (Fin (k + 1)))
    (h : cycleWord k m ~r (i.castSucc :: p ++ i.succ :: q)) :
    (p.countP fun x => decide (i.succ < x)) = (m i).val := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    revert p q h
    refine Fin.cases ?_ (fun i => ?_) i
    · intro p q h
      let l := (cycleWord k (tailReduced m)).map Fin.succ
      let d := (m 0).val
      let n := k + 1
      let r := l.rotate (n - d)
      have hl : l.length = n := by simp [l, n, cycleWord_length]
      have hr : r.length = n := by simp [r, hl]
      have hd : d < n := by simpa [d, n] using (m 0).isLt
      change (0 :: r) ~r (0 :: (p ++ (1 : Fin (k + 2)) :: q)) at h
      have hnd : (0 :: r).Nodup := cycleWord_nodup _ _
      have he := eq_of_rotated_cons hnd h
      have hpn : p.length < n := by
        have hh := congrArg List.length he
        simp [hr] at hh
        omega
      have hpget : r[p.length]'(by omega) = (1 : Fin (k + 2)) := by
        have hpq : (p ++ (1 : Fin (k + 2)) :: q)[p.length]'(by simp) = 1 := by
          simp
        exact (List.getElem_of_eq he (by omega)).trans hpq
      have hhead : l[0]'(by omega) = (1 : Fin (k + 2)) := by
        obtain ⟨t, ht⟩ := cycleWord_head k (tailReduced m)
        simp [l, ht]
      have hlnd : l.Nodup := (cycleWord_nodup k _).map (Fin.succ_injective _)
      have hidx : (p.length + (n - d)) % n = 0 := by
        have heq : l[(p.length + (n - d)) % l.length]'(Nat.mod_lt _ (by omega)) =
            l[0]'(by omega) := by
          calc
            _ = r[p.length]'(by omega) :=
              (List.getElem_rotate l (n - d) _ (by simp [hl, hpn])).symm
            _ = _ := hpget.trans hhead.symm
        simpa only [hl] using hlnd.getElem_inj_iff.mp heq
      have hval : p.length = d := by
        by_cases hp : d ≤ p.length
        · have heq : p.length + (n - d) = p.length - d + n := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hidx
          omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hidx
          omega
      change (p.countP fun x => decide ((1 : Fin (k + 2)) < x)) = d
      rw [← hval, List.countP_eq_length]
      intro x hx
      have hn0 : (0 : Fin (k + 2)) ∉ p ++ (1 : Fin (k + 2)) :: q :=
        he ▸ (List.nodup_cons.mp hnd).1
      have hn1 : (1 : Fin (k + 2)) ∉ p := by
        intro hmem
        have hn : (p ++ (1 : Fin (k + 2)) :: q).Nodup :=
          he ▸ (List.nodup_cons.mp hnd).2
        exact (List.nodup_append.mp hn).2.2 _ hmem _ (by simp) rfl
      apply decide_eq_true
      have hx0 : x ≠ 0 := fun hz => hn0 (List.mem_append_left _ (hz ▸ hx))
      have hx1 : x ≠ 1 := fun hz => hn1 (hz ▸ hx)
      exact Fin.lt_def.mpr (by
        have h0 : x.val ≠ 0 := fun hh => hx0 (Fin.ext hh)
        have h1 : x.val ≠ 1 := fun hh => hx1 (Fin.ext (by simp [hh]))
        simp
        omega)
    · intro p q h
      let larger := (cycleWord k (tailReduced m)).map Fin.succ
      let r := larger.rotate (k + 1 - (m 0).val)
      let keep (x : Fin (k + 2)) := decide (x ≠ 0)
      let lower : Fin (k + 2) → Fin (k + 1) := Fin.cases 0 id
      have hr : r.filter keep = r := by
        apply List.filter_eq_self.mpr
        intro x hx
        have hx' : x ∈ larger := List.mem_rotate.mp hx
        obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx'
        exact decide_eq_true (Fin.succ_ne_zero z)
      have hi (x : Fin (k + 1)) : lower x.succ = x := by simp [lower]
      have ha : (i.succ.castSucc : Fin (k + 2)) = i.castSucc.succ := rfl
      have hkeepa : keep i.succ.castSucc = true := by rw [ha]; simp [keep]
      have hkeepb : keep i.succ.succ = true := by simp [keep]
      have hfilter := rotated_filter h keep
      change ((0 :: r).filter keep) ~r ((i.succ.castSucc :: p ++ i.succ.succ :: q).filter keep)
        at hfilter
      simp only [List.filter_cons, List.filter_append, hkeepa, hkeepb,
        keep, decide_false, ne_eq, not_true_eq_false, Bool.false_eq_true, ite_false,
        ite_true, hr] at hfilter
      have hfilter' : r ~r (i.succ.castSucc :: p.filter keep ++ i.succ.succ :: q.filter keep) :=
        hfilter
      have hrotate : larger ~r r := ⟨_, rfl⟩
      have hsmall := (hrotate.trans hfilter').map lower
      have hleft : larger.map lower = cycleWord k (tailReduced m) := by
        rw [List.map_map]
        simp [Function.comp_def, hi]
      simp only [hleft, List.map_cons, List.map_append, ha, hi] at hsmall
      have hIH := ih (tailReduced m) i ((p.filter keep).map lower) ((q.filter keep).map lower) hsmall
      rw [List.countP_map, List.countP_filter] at hIH
      change _ = (m i.succ).val
      rw [← show (tailReduced m i).val = (m i.succ).val from rfl, ← hIH]
      apply List.countP_congr
      intro x hx
      refine Fin.cases ?_ (fun y => ?_) x
      · simp [keep, lower]
      · have hlt : i.succ < y ↔ i.succ.succ < y.succ := by
          simp only [Fin.lt_def, Fin.val_succ, Nat.add_lt_add_iff_right]
        change decide (i.succ.succ < y.succ) = true ↔
          ((decide (i.succ < lower y.succ) && keep y.succ) = true)
        have hv : keep y.succ = true := decide_eq_true (Fin.succ_ne_zero y)
        rw [hi, hv, Bool.and_true]
        simpa only [decide_eq_true_eq] using hlt.symm

end ReducedCycle

end D5.S3.Combinatorics.Partitions.KPlancherelComplement
