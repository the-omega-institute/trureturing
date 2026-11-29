/- GID: D5/S3/Combinatorics/Partitions/KPlancherelComplement
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/KPlancherelComplement
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Labelled cyclic reversal and the stationary product for harmonic kernels. -/

import OmegaBuild.Commands
import OmegaMath.Combinatorics.RaisingOperatorLaurent
import OmegaMath.Combinatorics.SquarefreeValues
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

/-! Labelled cyclic moves and stationary weights for the finite k-Plancherel chain. -/

compile_only_with_mathlib

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Partitions.KPlancherelComplement

/-- Index i represents positive source row length i.val + 1. -/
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

private theorem cycleWord_length (k : ℕ) (m : Reduced k) :
    (cycleWord k m).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [cycleWord, ih]

private theorem cycleWord_nodup (k : ℕ) (m : Reduced k) : (cycleWord k m).Nodup := by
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

private theorem cycleWord_represents (k : ℕ) (l : List (Fin (k + 1)))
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

private theorem reducedCycle_injective {k : ℕ} : Function.Injective (@reducedCycle k) := by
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
private theorem labelledMove_connected {k : ℕ} (m μ : Reduced k) :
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
private theorem digit_max_iff_of_edge {k : ℕ} (m : Reduced k) (i : Fin k)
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
private theorem cycleWord_count_arc (k : ℕ) (m : Reduced k) (i : Fin k)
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

section FiniteKernel

variable {S F : Type*} [Fintype S] [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def Stationary (P : S → S → F) (u : S → F) : Prop :=
  ∀ y, (∑ x, u x * P x y) = u y

def StationaryProbability (P : S → S → F) (u : S → F) : Prop :=
  (∀ x, 0 ≤ u x) ∧ (∑ x, u x) = 1 ∧ Stationary P u

def doob (Q : S → S → F) (h : S → F) (x y : S) : F :=
  Q x y * h y / h x

omit [IsStrictOrderedRing F] in
theorem doob_row_sum (Q : S → S → F) (h : S → F)
    (positive : ∀ x, 0 < h x) (harmonic : ∀ x, (∑ y, Q x y * h y) = h x)
    (x : S) : (∑ y, doob Q h x y) = 1 := by
  simp only [doob, ← Finset.sum_div, harmonic, div_self (positive x).ne']

omit [IsStrictOrderedRing F] in
theorem stationary_product (Q : S → S → F) (h : S → F) (c : S ≃ S)
    (positive : ∀ x, 0 < h x) (harmonic : ∀ x, (∑ y, Q x y * h y) = h x)
    (reverse : ∀ x y, Q x y = Q (c y) (c x)) :
    Stationary (doob Q h) (fun x => h x * h (c x)) := by
  classical
  intro y
  calc
    (∑ x, (h x * h (c x)) * doob Q h x y) =
        ∑ x, h y * (Q (c y) (c x) * h (c x)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [doob, reverse x y]
      field_simp [(positive x).ne']
    _ = ∑ x, h y * (Q (c y) x * h x) :=
      c.sum_comp (fun x => h y * (Q (c y) x * h x))
    _ = h y * h (c y) := by rw [← Finset.mul_sum, harmonic]

private theorem stationary_proportional [Nonempty S] (P : S → S → F) (w u : S → F)
    (nonnegative : ∀ x y, 0 ≤ P x y) (positive : ∀ x, 0 < w x)
    (connected : ∀ x y, Relation.ReflTransGen (fun a b => 0 < P a b) x y)
    (hw : Stationary P w) (hu : Stationary P u) :
    ∃ m, ∀ x, u x = m * w x := by
  classical
  obtain ⟨t, _, ht⟩ := Finset.exists_max_image Finset.univ
    (fun x => u x / w x) Finset.univ_nonempty
  let m := u t / w t
  have bound (x : S) : u x ≤ m * w x :=
    (div_le_iff₀ (positive x)).mp (ht x (Finset.mem_univ x))
  have equalityAtMax : u t = m * w t := (div_mul_cancel₀ _ (positive t).ne').symm
  have propagate (x y : S) (hxy : 0 < P x y) (hy : u y = m * w y) :
      u x = m * w x := by
    have nonnegTerm (z : S) : 0 ≤ (m * w z - u z) * P z y :=
      mul_nonneg (sub_nonneg.mpr (bound z)) (nonnegative z y)
    have scaled : (∑ z, (m * w z) * P z y) = m * w y := by
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, hw y]
    have zeroSum : (∑ z, (m * w z - u z) * P z y) = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, scaled, hu y, hy, sub_self]
    have leSum := Finset.single_le_sum (f := fun z => (m * w z - u z) * P z y)
      (fun z _ => nonnegTerm z) (Finset.mem_univ x)
    have termZero : (m * w x - u x) * P x y = 0 :=
      le_antisymm (by simpa only [zeroSum] using leSum) (nonnegTerm x)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp termZero).resolve_right hxy.ne')).symm
  refine ⟨m, fun x => ?_⟩
  refine Relation.ReflTransGen.head_induction_on
    (motive := fun a _ => u a = m * w a) (connected x t) equalityAtMax ?_
  intro a b hab _ hb
  exact propagate a b hab hb

theorem unique_normalized_product [Nonempty S] (Q : S → S → F) (h : S → F) (c : S ≃ S)
    (involutive : Function.Involutive c)
    (nonnegative : ∀ x y, 0 ≤ Q x y) (positive : ∀ x, 0 < h x)
    (harmonic : ∀ x, (∑ y, Q x y * h y) = h x)
    (reverse : ∀ x y, Q x y = Q (c y) (c x))
    (connected : ∀ x y, Relation.ReflTransGen (fun a b => 0 < doob Q h a b) x y) :
    let w := fun x => h x * h (c x)
    let Z := ∑ x, w x
    let π := fun x => w x / Z
    StationaryProbability (doob Q h) π ∧
      (∀ u, StationaryProbability (doob Q h) u → u = π) ∧
      (∀ x, π (c x) = π x) := by
  classical
  dsimp only
  let w := fun x => h x * h (c x)
  let Z := ∑ x, w x
  change StationaryProbability (doob Q h) (fun x => w x / Z) ∧
    (∀ u, StationaryProbability (doob Q h) u → u = fun x => w x / Z) ∧
    (∀ x, w (c x) / Z = w x / Z)
  have wp (x : S) : 0 < w x := mul_pos (positive x) (positive (c x))
  have Zp : 0 < Z := Finset.sum_pos (fun x _ => wp x) Finset.univ_nonempty
  have Pn (x y : S) : 0 ≤ doob Q h x y :=
    div_nonneg (mul_nonneg (nonnegative x y) (positive y).le) (positive x).le
  have ws : Stationary (doob Q h) w :=
    stationary_product Q h c positive harmonic reverse
  refine ⟨⟨fun x => div_nonneg (wp x).le Zp.le, ?_, ?_⟩, ?_, ?_⟩
  · rw [← Finset.sum_div]
    exact div_self Zp.ne'
  · intro y
    calc
      (∑ x, (w x / Z) * doob Q h x y) = ∑ x, (w x * doob Q h x y) / Z := by
        apply Finset.sum_congr rfl
        intro x _
        field_simp [Zp.ne']
      _ = w y / Z := by rw [← Finset.sum_div, ws y]
  · intro u hu
    obtain ⟨m, hm⟩ := stationary_proportional _ _ _ Pn wp connected ws hu.2.2
    have hmass : m * Z = 1 := by
      change m * (∑ x, w x) = 1
      rw [Finset.mul_sum]
      simpa only [← hm] using hu.2.1
    have hm' : m = 1 / Z := (eq_div_iff Zp.ne').mpr hmass
    funext x
    calc
      u x = (1 / Z) * w x := by rw [hm x, hm']
      _ = w x / Z := by simp [div_eq_mul_inv, mul_comm]
  · intro x
    simp only [w, involutive x, mul_comm (h (c x)) (h x)]

end FiniteKernel

section Source

variable {k : ℕ}

/-- The row lengths of a bounded partition in descending order. -/
def rows (m : Multiplicities k) : List ℕ :=
  (List.finRange k).reverse.flatMap fun i => List.replicate (m i) (i.val + 1)

private def raisingPairs (k : ℕ) (parts : List ℕ) :
    Finset (Fin parts.length × Fin parts.length) :=
  Finset.univ.filter fun (a, b) => a < b ∧ b.val + parts.get a ≤ a.val + k

private abbrev reciprocalFactorial := Omega.RaisingOperatorDeterminant.reciprocalFactorial

/-- The squarefree coefficient divided by degree factorial, expanded by the raising
operators of Linusson and Özdemir, Eq. (3). All shifts precede the factorial evaluation. -/
def sourceCoefficient (m : Multiplicities k) : ℚ :=
  let parts := rows m
  ∑ U ∈ (raisingPairs k parts).powerset, (-1 : ℚ) ^ U.card *
    ∏ a : Fin parts.length, reciprocalFactorial
      ((parts.get a : ℤ) + ((U.filter fun p => p.1 = a).card : ℤ) -
        ((U.filter fun p => p.2 = a).card : ℤ))

private theorem rows_rectangle {k : ℕ} (i : Fin k) :
    rows (rectangle i) = List.replicate (k - i.val) (i.val + 1) := by
  have hd (l : List (Fin k)) (hn : l.Nodup) :
      (l.flatMap fun j => List.replicate (rectangle i j) (j.val + 1)) =
        if i ∈ l then List.replicate (k - i.val) (i.val + 1) else [] := by
    induction l with
    | nil => simp
    | cons j l ih =>
      rcases List.nodup_cons.mp hn with ⟨hj, hl⟩
      rw [List.flatMap_cons, ih hl]
      by_cases h : j = i
      · subst j
        simp [rectangle, hj]
      · simp [rectangle, h, Ne.symm h]
  unfold rows
  rw [hd _ (List.nodup_reverse.mpr (List.nodup_finRange k))]
  simp

private theorem rectangle_raising_sum_eq_det {R : Type*} [CommRing R]
    (i : Fin k) (f : ℤ → R) :
    (∑ U ∈ (raisingPairs k (rows (rectangle i))).powerset, (-1 : R) ^ U.card *
      ∏ a : Fin (rows (rectangle i)).length, f
        (((rows (rectangle i)).get a : ℤ) + ((U.filter fun p => p.1 = a).card : ℤ) -
          ((U.filter fun p => p.2 = a).card : ℤ))) =
      (Matrix.of fun a b : Fin (k - i.val) => f ((i.val : ℤ) + 1 + a.val - b.val)).det := by
  classical
  rw [rows_rectangle]
  let w := i.val + 1
  let D (t : ℕ) : R :=
    (Matrix.of fun a b : Fin t => f ((w : ℤ) + a.val - b.val)).det
  have h (l : List ℕ) (hl : l.length + w ≤ k + 1) (hget : ∀ a, l.get a = w) :
      (∑ U ∈ (raisingPairs k l).powerset, (-1 : R) ^ U.card *
        ∏ a : Fin l.length, f
          ((l.get a : ℤ) + ((U.filter fun p => p.1 = a).card : ℤ) -
            ((U.filter fun p => p.2 = a).card : ℤ))) = D l.length := by
    have hp : raisingPairs k l = Omega.RaisingOperatorDeterminant.upperPairs l.length := by
      ext ⟨a, b⟩
      simp only [raisingPairs, Omega.RaisingOperatorDeterminant.upperPairs, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · exact And.left
      · intro hab
        have hb := b.isLt
        refine ⟨hab, ?_⟩
        rw [hget a]
        omega
    rw [hp]
    simp_rw [hget]
    exact Omega.RaisingOperatorDeterminant.allPairs_eq_det f l.length w
  have ht : (List.replicate (k - i.val) w).length + w ≤ k + 1 := by
    simp only [List.length_replicate, w]
    have hi := i.isLt
    omega
  refine (h _ ht (fun a => by simp)).trans ?_
  calc
    D (List.replicate (k - i.val) w).length = D (k - i.val) := by rw [List.length_replicate]
    _ = _ := by simp only [D, w, Nat.cast_add, Nat.cast_one]

private theorem sourceCoefficient_rectangle (i : Fin k) :
    sourceCoefficient (rectangle i) =
      (∏ a : Fin (k - i.val), ((i.val + 1 + a.val).factorial : ℚ)⁻¹) *
        (∏ a : Fin (k - i.val), ∏ b ∈ Finset.Ioi a, ((b.val : ℚ) - a.val)) := by
  have h := rectangle_raising_sum_eq_det i reciprocalFactorial
  exact h.trans
    (Omega.RaisingOperatorDeterminant.reciprocalFactorial_det (k - i.val) (i.val + 1))

private theorem sourceCoefficient_rectangle_pos (i : Fin k) :
    0 < sourceCoefficient (rectangle i) := by
  rw [sourceCoefficient_rectangle]
  refine mul_pos (Finset.prod_pos fun a _ => inv_pos.mpr (Rat.natCast_pos.mpr (Nat.factorial_pos _)))
    (Finset.prod_pos fun a _ => Finset.prod_pos fun b hb => ?_)
  have hab : a < b := Finset.mem_Ioi.mp hb
  exact sub_pos.mpr (by exact_mod_cast (show a.val < b.val from hab))

private def hookLength (κ : YoungDiagram) (c : ℕ × ℕ) : ℕ :=
  (κ.rowLen c.1 - (c.2 + 1)) + (κ.colLen c.2 - (c.1 + 1)) + 1

private def IsCore (k : ℕ) (κ : YoungDiagram) : Prop :=
  ∀ c ∈ κ.cells, hookLength κ c ≠ k + 1

/- The charge-zero convention uses upper occupied tails. The column boundary
steps are occupied and the row boundary steps are vacant. -/
private def abacusBead (κ : YoungDiagram) (j : ℕ) : ℤ :=
  (j : ℤ) - κ.colLen j

private def abacusHole (κ : YoungDiagram) (i : ℕ) : ℤ :=
  (κ.rowLen i : ℤ) - i - 1

private def Occupied (κ : YoungDiagram) (x : ℤ) : Prop :=
  ∃ j : ℕ, abacusBead κ j = x

private theorem abacusBead_strictMono (κ : YoungDiagram) :
    StrictMono (abacusBead κ) := by
  intro a b hab
  have h := κ.colLen_anti a b hab.le
  unfold abacusBead
  omega

private theorem abacusHole_strictAnti (κ : YoungDiagram) :
    StrictAnti (abacusHole κ) := by
  intro a b hab
  have h := κ.rowLen_anti a b hab.le
  unfold abacusHole
  omega

private theorem abacus_gap_sign (κ : YoungDiagram) (i j : ℕ) :
    (if (i, j) ∈ κ then abacusBead κ j < abacusHole κ i
      else abacusHole κ i < abacusBead κ j) := by
  by_cases hc : (i, j) ∈ κ
  · have hr := YoungDiagram.mem_iff_lt_rowLen.mp hc
    have hl := YoungDiagram.mem_iff_lt_colLen.mp hc
    simp only [ite_eq_left hc, abacusBead, abacusHole]
    omega
  · have hr := not_lt.mp (mt YoungDiagram.mem_iff_lt_rowLen.mpr hc)
    have hl := not_lt.mp (mt YoungDiagram.mem_iff_lt_colLen.mpr hc)
    simp only [ite_eq_right hc, abacusBead, abacusHole]
    omega

private theorem abacusBead_lt_hole_iff (κ : YoungDiagram) (i j : ℕ) :
    abacusBead κ j < abacusHole κ i ↔ (i, j) ∈ κ := by
  have h := abacus_gap_sign κ i j
  by_cases hc : (i, j) ∈ κ
  · simpa [hc] using h
  · simp only [ite_eq_right hc] at h
    simp [hc, not_lt.mpr h.le]

private theorem abacus_hook_gap (κ : YoungDiagram) {i j : ℕ} (hc : (i, j) ∈ κ) :
    (hookLength κ (i, j) : ℤ) = abacusHole κ i - abacusBead κ j := by
  have hr := YoungDiagram.mem_iff_lt_rowLen.mp hc
  have hl := YoungDiagram.mem_iff_lt_colLen.mp hc
  unfold hookLength abacusHole abacusBead
  dsimp only
  omega

private theorem abacusBead_ne_hole (κ : YoungDiagram) (j i : ℕ) :
    abacusBead κ j ≠ abacusHole κ i := by
  have h := abacus_gap_sign κ i j
  split at h <;> omega

private theorem abacusBead_of_ge_width (κ : YoungDiagram) {j : ℕ}
    (hj : κ.rowLen 0 ≤ j) : abacusBead κ j = j := by
  have hz : κ.colLen j = 0 := by
    have hn : ¬ (0, j) ∈ κ := fun hc => not_lt.mpr hj
      (YoungDiagram.mem_iff_lt_rowLen.mp hc)
    have hn' : ¬ 0 < κ.colLen j := mt YoungDiagram.mem_iff_lt_colLen.mpr hn
    omega
  simp [abacusBead, hz]

private theorem abacusHole_of_ge_height (κ : YoungDiagram) {i : ℕ}
    (hi : κ.colLen 0 ≤ i) : abacusHole κ i = -(i : ℤ) - 1 := by
  have hz : κ.rowLen i = 0 := by
    have hn : ¬ (i, 0) ∈ κ := fun hc => not_lt.mpr hi
      (YoungDiagram.mem_iff_lt_colLen.mp hc)
    have hn' : ¬ 0 < κ.rowLen i := mt YoungDiagram.mem_iff_lt_rowLen.mpr hn
    omega
  simp [abacusHole, hz]

private theorem abacus_charge_sign (κ : YoungDiagram) (d : ℕ) :
    abacusBead κ d < 0 ↔ 0 ≤ abacusHole κ d := by
  have h : d < κ.colLen d ↔ d < κ.rowLen d :=
    YoungDiagram.mem_iff_lt_colLen.symm.trans YoungDiagram.mem_iff_lt_rowLen
  unfold abacusBead abacusHole
  omega

private theorem abacus_occupied_or_hole (κ : YoungDiagram) (x : ℤ) :
    Occupied κ x ∨ ∃ i : ℕ, abacusHole κ i = x := by
  classical
  by_cases h : Occupied κ x
  · exact Or.inl h
  right
  have hex : ∃ j : ℕ, x < abacusBead κ j := by
    let j := κ.rowLen 0 + x.toNat + 1
    have hj : κ.rowLen 0 ≤ j := by dsimp [j]; omega
    refine ⟨j, ?_⟩
    rw [abacusBead_of_ge_width κ hj]
    dsimp [j]
    omega
  let j := Nat.find hex
  have hj : x < abacusBead κ j := Nat.find_spec hex
  let i := ((j : ℤ) - x - 1).toNat
  have hi : (i : ℤ) = (j : ℤ) - x - 1 := by
    apply Int.toNat_of_nonneg
    unfold abacusBead at hj
    omega
  have hcol : κ.colLen j ≤ i := by
    unfold abacusBead at hj
    omega
  have hupper : κ.rowLen i ≤ j := by
    by_contra! hlt
    have hc := YoungDiagram.mem_iff_lt_rowLen.mpr hlt
    have hlt' := YoungDiagram.mem_iff_lt_colLen.mp hc
    omega
  have hlower : j ≤ κ.rowLen i := by
    by_cases hz : j = 0
    · omega
    have hprev : j - 1 < j := by omega
    have hle : abacusBead κ (j - 1) ≤ x :=
      not_lt.mp (Nat.find_min hex hprev)
    have hne : abacusBead κ (j - 1) ≠ x := fun he => h ⟨_, he⟩
    have hlt := lt_of_le_of_ne hle hne
    unfold abacusBead at hlt
    have hc : i < κ.colLen (j - 1) := by omega
    have hr := YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr hc)
    omega
  refine ⟨i, ?_⟩
  unfold abacusHole
  omega

private theorem abacus_not_occupied_iff (κ : YoungDiagram) (x : ℤ) :
    ¬ Occupied κ x ↔ ∃ i : ℕ, abacusHole κ i = x := by
  constructor
  · intro h
    exact (abacus_occupied_or_hole κ x).resolve_left h
  · rintro ⟨i, hi⟩ ⟨j, hj⟩
    exact abacusBead_ne_hole κ j i (hj.trans hi.symm)

/-- A finite set of vacancies above zero is realized by a native diagram after
the common translation that puts its boundary at charge zero. -/
private theorem exists_abacus_translate (occupied : ℤ → Prop)
    (low : ∀ x < 0, ¬ occupied x) (cutoff : ℕ)
    (high : ∀ x : ℤ, (cutoff : ℤ) ≤ x → occupied x) :
    ∃ κ : YoungDiagram, ∃ shift : ℕ,
      ∀ x : ℤ, Occupied κ x ↔ occupied (x + shift) := by
  classical
  let holes := (Finset.range cutoff).filter fun x : ℕ => ¬ occupied (x : ℤ)
  let h := holes.card
  let ord : Fin h ↪o ℕ := holes.orderEmbOfFin rfl
  have hor (i : Fin h) : ord i ∈ holes := Finset.orderEmbOfFin_mem _ _ _
  have hos (y : ℕ) (hy : y ∈ holes) : ∃ i, ord i = y := by
    have hm : y ∈ Set.range ord := by
      rw [Finset.range_orderEmbOfFin]
      exact hy
    exact hm
  let holeCount (y : ℕ) := ((Finset.range y).filter fun x : ℕ => ¬ occupied (x : ℤ)).card
  let beadCount (y : ℕ) := ((Finset.range y).filter fun x : ℕ => occupied (x : ℤ)).card
  have cardSplit (y : ℕ) : beadCount y + holeCount y = y := by
    simpa [beadCount, holeCount] using
      Finset.card_filter_add_card_filter_not (s := Finset.range y) (fun (x : ℕ) => occupied (x : ℤ))
  have hcount (i : Fin h) : holeCount (ord i) = i.val := by
    have hset : ((Finset.range (ord i)).filter fun x : ℕ => ¬ occupied (x : ℤ)) =
        (holes.filter fun x => x < ord i) := by
      ext y
      simp only [holes, Finset.mem_filter, Finset.mem_range]
      have hbound := Finset.mem_range.mp (Finset.mem_filter.mp (hor i)).1
      exact ⟨fun h => ⟨⟨h.1.trans hbound, h.2⟩, h.1⟩,
        fun h => ⟨h.2, h.1.2⟩⟩
    have hbij : (holes.filter fun x => x < ord i).card =
        (Finset.univ.filter fun j : Fin h => j.val < i.val).card := by
      symm
      refine Finset.card_bij (fun j _ => ord j) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_filter.mpr ⟨hor j, ord.strictMono (Finset.mem_filter.mp hj).2⟩
      · intro a _ b _ hab
        exact ord.injective hab
      · intro y hy
        obtain ⟨j, rfl⟩ := hos y (Finset.mem_filter.mp hy).1
        exact ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ord.lt_iff_lt.mp (Finset.mem_filter.mp hy).2⟩, rfl⟩
    unfold holeCount
    rw [hset, hbij, Fin.card_filter_val_lt, min_eq_right i.isLt.le]
  let shape := (List.finRange h).map fun i => beadCount (ord i.rev)
  have hshape : shape.length = h := by simp [shape]
  have hsorted : shape.SortedGE := by
    apply List.Pairwise.sortedGE
    dsimp only [shape]
    rw [List.pairwise_map]
    apply (List.pairwise_le_finRange h).imp
    intro a b hab
    apply Finset.card_le_card
    apply Finset.filter_subset_filter
    apply Finset.range_subset_range.mpr
    exact ord.monotone (Fin.rev_le_rev.mpr hab)
  let κ := YoungDiagram.ofRowLens shape hsorted
  have hrow (i : Fin h) : κ.rowLen i.val = beadCount (ord i.rev) := by
    have hi : i.val < shape.length := by omega
    rw [YoungDiagram.rowLen_ofRowLens (w := shape) (hw := hsorted) ⟨i.val, hi⟩]
    simp [shape]
  have hhole (i : Fin h) : abacusHole κ i.val + h = ord i.rev := by
    have hc := cardSplit (ord i.rev)
    rw [hcount] at hc
    have hrv := Fin.val_rev i
    have hi := i.isLt
    rw [abacusHole, hrow i]
    omega
  have htail (i : ℕ) (hi : h ≤ i) : abacusHole κ i = -(i : ℤ) - 1 := by
    have hz : κ.rowLen i = 0 := by
      by_contra! hne
      have hc : (i, 0) ∈ κ := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
      obtain ⟨hlt, _⟩ := YoungDiagram.mem_ofRowLens.mp hc
      omega
    simp [abacusHole, hz]
  refine ⟨κ, h, fun x => ?_⟩
  rw [← not_iff_not, abacus_not_occupied_iff κ x]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i < h
    · have hq := hhole ⟨i, hi⟩
      rw [hq]
      exact (Finset.mem_filter.mp (hor (Fin.rev ⟨i, hi⟩))).2
    · apply low
      rw [htail i (not_lt.mp hi)]
      omega
  · intro hx
    by_cases hlow : x + h < 0
    · let i := (-x - 1).toNat
      have hi : h ≤ i := by dsimp [i]; omega
      exact ⟨i, by rw [htail i hi]; dsimp [i]; omega⟩
    · let y := (x + h).toNat
      have hcast : (y : ℤ) = x + h := Int.toNat_of_nonneg (not_lt.mp hlow)
      have hy : y < cutoff := by
        by_contra! hn
        exact hx (high _ (by omega))
      have hmem : y ∈ holes := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hy, by rw [hcast]; exact hx⟩
      obtain ⟨i, hi⟩ := hos y hmem
      have hq := hhole i.rev
      rw [Fin.rev_rev, hi, hcast] at hq
      exact ⟨i.rev.val, by omega⟩

private theorem isCore_iff_abacus_closed (κ : YoungDiagram) (k : ℕ) :
    IsCore k κ ↔ ∀ x : ℤ, Occupied κ x → Occupied κ (x + (k + 1 : ℤ)) := by
  constructor
  · intro core x hx
    by_contra h
    obtain ⟨j, rfl⟩ := hx
    obtain ⟨i, hi⟩ := (abacus_not_occupied_iff κ _).mp h
    have hc : (i, j) ∈ κ := (abacusBead_lt_hole_iff κ i j).mp (by omega)
    have hg := abacus_hook_gap κ hc
    exact core (i, j) hc (by omega)
  · intro closed c hc h
    obtain ⟨i, j⟩ := c
    have hg := abacus_hook_gap κ hc
    have hocc := closed (abacusBead κ j) ⟨j, rfl⟩
    exact (abacus_not_occupied_iff κ _).mpr ⟨i, by omega⟩ hocc

private theorem abacus_occupied_of_ge_width (κ : YoungDiagram) {x : ℤ}
    (hx : (κ.rowLen 0 : ℤ) ≤ x) : Occupied κ x := by
  have hj : κ.rowLen 0 ≤ x.toNat := by omega
  refine ⟨x.toNat, ?_⟩
  rw [abacusBead_of_ge_width κ hj]
  omega

private theorem abacus_occupied_ge_neg_height (κ : YoungDiagram) {x : ℤ}
    (hx : Occupied κ x) : -(κ.colLen 0 : ℤ) ≤ x := by
  obtain ⟨j, rfl⟩ := hx
  have hj := κ.colLen_anti 0 j (Nat.zero_le j)
  unfold abacusBead
  omega

private theorem abacus_closed_add_mul (κ : YoungDiagram) (k : ℕ)
    (core : IsCore k κ) (x : ℤ) (hx : Occupied κ x) (n : ℕ) :
    Occupied κ (x + (k + 1 : ℤ) * n) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have hh := (isCore_iff_abacus_closed κ k).mp core _ ih
    simpa [Nat.cast_succ, mul_add, add_assoc] using hh

/-- Every runner of a core is an upper tail, with a unique minimum. -/
private theorem abacus_residue_tail (κ : YoungDiagram) (k : ℕ)
    (core : IsCore k κ) (r : Fin (k + 1)) :
    ∃! b : ℤ, b % (k + 1 : ℤ) = r.val ∧
      ∀ x : ℤ, x % (k + 1 : ℤ) = r.val →
        (Occupied κ x ↔ b ≤ x) := by
  classical
  let K : ℤ := (k + 1 : ℤ)
  have hK : 0 < K := by dsimp [K]; omega
  let base : ℤ := -(κ.colLen 0 : ℤ)
  let P (n : ℕ) := Occupied κ (base + n) ∧ (base + n) % K = r.val
  let z : ℤ := (r.val : ℤ) + K * ((κ.rowLen 0 : ℤ) + 1)
  have hz : (κ.rowLen 0 : ℤ) ≤ z := by
    have hmul := mul_le_mul_of_nonneg_right (show 1 ≤ K by omega)
      (show 0 ≤ (κ.rowLen 0 : ℤ) + 1 by omega)
    dsimp [z]
    omega
  have hr : (r.val : ℤ) < K := by dsimp [K]; exact_mod_cast r.isLt
  have hzr : z % K = r.val := by
    dsimp [z]
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) hr]
  have hbz : base ≤ z := by dsimp [base]; omega
  have hex : ∃ n : ℕ, P n := by
    refine ⟨(z - base).toNat, ?_⟩
    have heq : base + ((z - base).toNat : ℤ) = z := by omega
    simpa only [P, heq] using ⟨abacus_occupied_of_ge_width κ hz, hzr⟩
  let b : ℤ := base + Nat.find hex
  have hspec : Occupied κ b ∧ b % K = r.val := Nat.find_spec hex
  have hleast (x : ℤ) (hx : Occupied κ x) (hrx : x % K = r.val) : b ≤ x := by
    have hbase : base ≤ x := abacus_occupied_ge_neg_height κ hx
    have heq : base + ((x - base).toNat : ℤ) = x := by omega
    have hp : P (x - base).toNat := by simpa only [P, heq] using And.intro hx hrx
    have hn := Nat.find_min' hex hp
    dsimp [b]
    omega
  have htail (x : ℤ) (hrx : x % K = r.val) : Occupied κ x ↔ b ≤ x := by
    refine ⟨fun h => hleast x h hrx, ?_⟩
    intro hbx
    have hmod : Int.ModEq K b x := hspec.2.trans hrx.symm
    obtain ⟨t, ht⟩ := Int.modEq_iff_add_fac.mp hmod
    have ht0 : 0 ≤ t := by
      by_contra! hn
      have hp := mul_neg_of_pos_of_neg hK hn
      omega
    have heq : x = b + K * (t.toNat : ℤ) := by
      rw [Int.toNat_of_nonneg ht0]
      exact ht
    rw [heq]
    exact abacus_closed_add_mul κ k core b hspec.1 t.toNat
  refine ⟨b, ⟨hspec.2, htail⟩, ?_⟩
  intro c hc
  apply le_antisymm
  · exact (hc.2 b hspec.2).mp hspec.1
  · exact hleast c ((hc.2 c hc.1).mpr le_rfl) hc.1

private def shortHookCount (κ : YoungDiagram) (k i : ℕ) : ℕ :=
  (κ.row i |>.filter fun c => hookLength κ c ≤ k).card

open Classical in
/-- The short hooks in a row correspond bijectively to occupied positions
in the preceding k steps of the abacus. -/
private theorem shortHookCount_eq_abacus (κ : YoungDiagram) (k i : ℕ) :
    shortHookCount κ k i =
      ((Finset.range k).filter fun d : ℕ =>
        Occupied κ (abacusHole κ i - (d : ℤ) - 1)).card := by
  classical
  unfold shortHookCount
  refine Finset.card_bij (fun c _ => hookLength κ c - 1) ?_ ?_ ?_
  · rintro ⟨a, j⟩ hc
    obtain ⟨hrow, hle⟩ := Finset.mem_filter.mp hc
    obtain ⟨hcell, ha⟩ := YoungDiagram.mem_row_iff.mp hrow
    change a = i at ha
    subst a
    have hp : 0 < hookLength κ (i, j) := by
      simp [hookLength]
    have hg := abacus_hook_gap κ hcell
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega), j, ?_⟩
    omega
  · rintro ⟨a, j⟩ hc ⟨b, l⟩ ht he
    obtain ⟨hcell, ha⟩ := YoungDiagram.mem_row_iff.mp (Finset.mem_filter.mp hc).1
    obtain ⟨hother, hb⟩ := YoungDiagram.mem_row_iff.mp (Finset.mem_filter.mp ht).1
    change a = i at ha
    change b = i at hb
    subst a
    subst b
    have hg := abacus_hook_gap κ hcell
    have hh := abacus_hook_gap κ hother
    have hp : 0 < hookLength κ (i, j) := by simp [hookLength]
    have hq : 0 < hookLength κ (i, l) := by simp [hookLength]
    have hbead : abacusBead κ j = abacusBead κ l := by omega
    rw [(abacusBead_strictMono κ).injective hbead]
  · intro d hd
    obtain ⟨hdk, j, hj⟩ := Finset.mem_filter.mp hd
    have hlt : d < k := Finset.mem_range.mp hdk
    have hcell : (i, j) ∈ κ := (abacusBead_lt_hole_iff κ i j).mp (by omega)
    have hg := abacus_hook_gap κ hcell
    refine ⟨(i, j), Finset.mem_filter.mpr ⟨YoungDiagram.mk_mem_row_iff.mpr hcell, ?_⟩, ?_⟩
    · omega
    · omega

/-- The next vacancy on the same abacus runner is the first row excluded
by the raising bound for the present row. -/
private theorem abacusHole_downRow (κ : YoungDiagram) (k : ℕ) (core : IsCore k κ) (i : ℕ) :
    abacusHole κ (i + k + 1 - shortHookCount κ k i) = abacusHole κ i - (k + 1 : ℤ) := by
  classical
  have hhole : ¬ Occupied κ (abacusHole κ i) :=
    (abacus_not_occupied_iff κ _).mpr ⟨i, rfl⟩
  have hdown : ¬ Occupied κ (abacusHole κ i - (k + 1 : ℤ)) := by
    intro h
    apply hhole
    convert (isCore_iff_abacus_closed κ k).mp core _ h using 1
    ring
  obtain ⟨j, hj⟩ := (abacus_not_occupied_iff κ _).mp hdown
  have hij : i < j := (abacusHole_strictAnti κ).lt_iff_gt.mp (by rw [hj]; omega)
  let C := (Finset.range k).filter fun d : ℕ =>
    ¬ Occupied κ (abacusHole κ i - (d : ℤ) - 1)
  have hc : shortHookCount κ k i + C.card = k := by
    rw [shortHookCount_eq_abacus]
    exact (Finset.card_filter_add_card_filter_not _).trans (Finset.card_range k)
  have hcard : (Finset.Ioo i j).card = C.card := by
    refine Finset.card_bij (fun r _ => (abacusHole κ i - abacusHole κ r - 1).toNat) ?_ ?_ ?_
    · intro r hr
      obtain ⟨hir, hrj⟩ := Finset.mem_Ioo.mp hr
      have h₁ := abacusHole_strictAnti κ hir
      have h₂ := abacusHole_strictAnti κ hrj
      have hindex : ((abacusHole κ i - abacusHole κ r - 1).toNat : ℤ) =
          abacusHole κ i - abacusHole κ r - 1 := Int.toNat_of_nonneg (by omega)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      exact (abacus_not_occupied_iff κ _).mpr ⟨r, by rw [hindex]; omega⟩
    · intro r hr s hs h
      have h₁ := abacusHole_strictAnti κ (Finset.mem_Ioo.mp hr).1
      have h₂ := abacusHole_strictAnti κ (Finset.mem_Ioo.mp hs).1
      exact (abacusHole_strictAnti κ).injective (by omega)
    · intro d hd
      obtain ⟨hdk, hh⟩ := Finset.mem_filter.mp hd
      have hlt := Finset.mem_range.mp hdk
      obtain ⟨r, hr⟩ := (abacus_not_occupied_iff κ _).mp hh
      have h₁ : i < r := (abacusHole_strictAnti κ).lt_iff_gt.mp (by rw [hr]; omega)
      have h₂ : r < j := (abacusHole_strictAnti κ).lt_iff_gt.mp (by rw [hr, hj]; omega)
      exact ⟨r, Finset.mem_Ioo.mpr ⟨h₁, h₂⟩, by rw [hr]; omega⟩
  rw [Nat.card_Ioo] at hcard
  have hidx : i + k + 1 - shortHookCount κ k i = j := by omega
  rwa [hidx]

private noncomputable def tailMin (κ : YoungDiagram) (k : ℕ)
    (core : IsCore k κ) (r : Fin (k + 1)) : ℤ :=
  Classical.choose (abacus_residue_tail κ k core r)

private theorem tailMin_spec (κ : YoungDiagram) (k : ℕ)
    (core : IsCore k κ) (r : Fin (k + 1)) :
    tailMin κ k core r % (k + 1 : ℤ) = r.val ∧
      ∀ x : ℤ, x % (k + 1 : ℤ) = r.val →
        (Occupied κ x ↔ tailMin κ k core r ≤ x) :=
  (Classical.choose_spec (abacus_residue_tail κ k core r)).1

/-- In particular the tail minima have distinct residues and hence distinct ranks. -/
private theorem tailMin_injective (κ : YoungDiagram) (k : ℕ) (core : IsCore k κ) :
    Function.Injective (tailMin κ k core) := by
  intro r s h
  have hr := (tailMin_spec κ k core r).1
  have hs := (tailMin_spec κ k core s).1
  rw [h, hs] at hr
  exact Fin.ext (by omega)

private def runner (k : ℕ) (x : ℤ) : Fin (k + 1) :=
  ⟨(x % (k + 1 : ℤ)).toNat, by
    have h := Int.emod_lt_of_pos x (show 0 < (k + 1 : ℤ) by omega)
    omega⟩

private theorem runner_val (k : ℕ) (x : ℤ) :
    ((runner k x).val : ℤ) = x % (k + 1 : ℤ) := by
  unfold runner
  dsimp only
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

private theorem occupied_iff_tailMin (κ : YoungDiagram) (k : ℕ) (core : IsCore k κ)
    (x : ℤ) : Occupied κ x ↔ tailMin κ k core (runner k x) ≤ x :=
  (tailMin_spec κ k core (runner k x)).2 x (runner_val k x).symm

/-- A row's bounded length is its hole's rank among the tail minima.
Each smaller minimum supplies the unique occupied position of its residue
within the k positions immediately preceding the hole. -/
private theorem shortHookCount_eq_tailRank (κ : YoungDiagram) (k : ℕ)
    (core : IsCore k κ) (i : ℕ) :
    shortHookCount κ k i =
      (Finset.univ.filter fun r : Fin (k + 1) =>
        tailMin κ k core r < abacusHole κ i).card := by
  classical
  let y := abacusHole κ i
  let K : ℤ := (k + 1 : ℤ)
  have hK : 0 < K := by dsimp [K]; omega
  have hy : ¬ Occupied κ y :=
    (abacus_not_occupied_iff κ y).mpr ⟨i, rfl⟩
  rw [shortHookCount_eq_abacus]
  refine Finset.card_bij (fun d _ => runner k (y - (d : ℤ) - 1)) ?_ ?_ ?_
  · intro d hd
    obtain ⟨_, hocc⟩ := Finset.mem_filter.mp hd
    have hmin := (occupied_iff_tailMin κ k core _).mp hocc
    change tailMin κ k core (runner k (y - (d : ℤ) - 1)) ≤ y - (d : ℤ) - 1 at hmin
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change tailMin κ k core (runner k (y - (d : ℤ) - 1)) < y
    omega
  · intro a ha b hb he
    have hal := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hbl := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have hm : (y - (a : ℤ) - 1) % K = (y - (b : ℤ) - 1) % K := by
      rw [← runner_val k, ← runner_val k, he]
    have hm' : (y - (y - (a : ℤ) - 1)) % K =
        (y - (y - (b : ℤ) - 1)) % K := by
      rw [Int.sub_emod, Int.sub_emod y (y - (b : ℤ) - 1), hm]
    have ea : y - (y - (a : ℤ) - 1) = (a : ℤ) + 1 := by omega
    have eb : y - (y - (b : ℤ) - 1) = (b : ℤ) + 1 := by omega
    rw [ea, eb, Int.emod_eq_of_lt (by omega) (by dsimp [K]; omega),
      Int.emod_eq_of_lt (by omega) (by dsimp [K]; omega)] at hm'
    omega
  · intro r hr
    let b := tailMin κ k core r
    have hb : b < y := (Finset.mem_filter.mp hr).2
    have hbr : b % K = r.val := (tailMin_spec κ k core r).1
    let δ := (y - b) % K
    have hδ₀ : 0 ≤ δ := Int.emod_nonneg _ hK.ne'
    have hδK : δ < K := Int.emod_lt_of_pos _ hK
    have hδ : 0 < δ := by
      by_contra! hn
      have heq : δ = 0 := by omega
      have hres : y % K = r.val :=
        (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr heq).trans hbr
      exact hy ((tailMin_spec κ k core r).2 y hres |>.mpr hb.le)
    let d := δ.toNat - 1
    have hd : (d : ℤ) + 1 = δ := by dsimp [d]; omega
    have hdk : d < k := by dsimp [K] at hδK; omega
    have hx : y - (d : ℤ) - 1 = b + K * ((y - b) / K) := by
      have hdiv := Int.emod_add_ediv_mul (y - b) K
      rw [mul_comm ((y - b) / K) K] at hdiv
      change δ + K * ((y - b) / K) = y - b at hdiv
      omega
    have hxres : (y - (d : ℤ) - 1) % K = r.val := by
      rw [hx, Int.add_mul_emod_self_left, hbr]
    have hxb : b ≤ y - (d : ℤ) - 1 := by
      rw [hx]
      have hq := Int.ediv_nonneg (show 0 ≤ y - b by omega) hK.le
      have := mul_nonneg hK.le hq
      omega
    refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hdk, ?_⟩, ?_⟩
    · exact (tailMin_spec κ k core r).2 _ hxres |>.mpr hxb
    · apply Fin.ext
      have hv := runner_val k (y - (d : ℤ) - 1)
      rw [hxres] at hv
      omega

private noncomputable def sortedTail (κ : YoungDiagram) (k : ℕ)
    (core : IsCore k κ) : Fin (k + 1) ↪o ℤ :=
  (Finset.univ.image (tailMin κ k core)).orderEmbOfFin (by
    rw [Finset.card_image_of_injective _ (tailMin_injective κ k core)]
    simp)

private theorem sortedTail_runner (κ : YoungDiagram) (k : ℕ)
    (core : IsCore k κ) (l : Fin (k + 1)) :
    tailMin κ k core (runner k (sortedTail κ k core l)) = sortedTail κ k core l := by
  have hm : sortedTail κ k core l ∈ Finset.univ.image (tailMin κ k core) :=
    Finset.orderEmbOfFin_mem _ _ _
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hm
  have he : runner k (sortedTail κ k core l) = r := by
    apply Fin.ext
    have hv := runner_val k (sortedTail κ k core l)
    have hrmod : sortedTail κ k core l % (k + 1 : ℤ) = r.val := by
      rw [← hr, (tailMin_spec κ k core r).1]
    exact_mod_cast hv.trans hrmod
  rw [he, hr]

private theorem sortedTail_residue_bijective (κ : YoungDiagram) (k : ℕ)
    (core : IsCore k κ) : Function.Bijective
      (fun l : Fin (k + 1) => runner k (sortedTail κ k core l)) := by
  apply Function.Injective.bijective_of_finite
  intro a b h
  change runner k (sortedTail κ k core a) = runner k (sortedTail κ k core b) at h
  apply (sortedTail κ k core).injective
  rw [← sortedTail_runner κ k core a, ← sortedTail_runner κ k core b, h]

/-- Label the actual runners with their ranks in the increasing list of minima. -/
private noncomputable def rankedRunner (κ : YoungDiagram) (k : ℕ)
    (core : IsCore k κ) : Equiv.Perm (Fin (k + 1)) :=
  Equiv.ofBijective _ (sortedTail_residue_bijective κ k core)

private theorem rankedRunner_spec (κ : YoungDiagram) (k : ℕ)
    (core : IsCore k κ) (l : Fin (k + 1)) :
    tailMin κ k core (rankedRunner κ k core l) = sortedTail κ k core l :=
  sortedTail_runner κ k core l

/-- A bounded row has more than `l.val` hooks exactly when its hole lies above
 the tail minimum of label `l`. -/
private theorem boundedRow_rank_threshold (κ : YoungDiagram) (k : ℕ)
    (core : IsCore k κ) (i : ℕ) (l : Fin (k + 1)) :
    l.val < shortHookCount κ k i ↔ sortedTail κ k core l < abacusHole κ i := by
  classical
  let e := rankedRunner κ k core
  have hc :
      ((Finset.univ : Finset (Fin (k + 1))).filter fun a =>
        sortedTail κ k core a < abacusHole κ i).card =
        ((Finset.univ : Finset (Fin (k + 1))).filter fun r =>
        tailMin κ k core r < abacusHole κ i).card := by
    refine Finset.card_bij (fun a _ => e a) ?_ ?_ ?_
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [rankedRunner_spec κ k core a]
        exact (Finset.mem_filter.mp ha).2⟩
    · intro a _ b _ h
      exact e.injective h
    · intro r hr
      obtain ⟨a, rfl⟩ := e.surjective r
      refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [← rankedRunner_spec κ k core a]
      exact (Finset.mem_filter.mp hr).2
  rw [shortHookCount_eq_tailRank κ k core i, ← hc]
  exact Fin.lt_card_filter_univ_iff_apply_of_imp _ (fun a b h hab =>
    lt_of_le_of_lt ((sortedTail κ k core).monotone h) hab)

/-- Positive row length `l.val+1` is equivalent to a hole strictly between
 adjacent ranked minima. This is the exact interval to count for that digit. -/
private theorem boundedRow_rank_interval (κ : YoungDiagram) (k : ℕ)
    (core : IsCore k κ) (i : ℕ) (l : Fin k) :
    shortHookCount κ k i = l.val + 1 ↔
      sortedTail κ k core l.castSucc < abacusHole κ i ∧
      abacusHole κ i < sortedTail κ k core l.succ := by
  have hlow := boundedRow_rank_threshold κ k core i l.castSucc
  have hhigh := boundedRow_rank_threshold κ k core i l.succ
  have hne : abacusHole κ i ≠ sortedTail κ k core l.succ := by
    intro h
    have hocc : Occupied κ (sortedTail κ k core l.succ) := by
      apply (occupied_iff_tailMin κ k core _).mpr
      rw [sortedTail_runner κ k core l.succ]
    exact (abacus_not_occupied_iff κ _).mpr ⟨i, h⟩ hocc
  constructor
  · intro h
    refine ⟨hlow.mp (by simp [h]), lt_of_le_of_ne ?_ hne⟩
    apply le_of_not_gt
    intro hh
    have hn := hhigh.mpr hh
    simp [h] at hn
  · rintro ⟨ha, hb⟩
    have hlo := hlow.mpr ha
    have hhi : ¬ l.succ.val < shortHookCount κ k i := fun h =>
      (not_lt.mpr hb.le) (hhigh.mp h)
    simp only [Fin.val_castSucc, Fin.val_succ] at hlo hhi
    omega

private def boundedRows (k : ℕ) (κ : YoungDiagram) : List ℕ :=
  (((List.range (κ.colLen 0)).map (shortHookCount κ k)).filter (0 < ·))

private theorem count_rows (m : Multiplicities k) (i : Fin k) :
    (rows m).count (i.val + 1) = m i := by
  classical
  have count (l : List (Fin k)) (hd : l.Nodup) :
      (l.flatMap fun j => List.replicate (m j) (j.val + 1)).count (i.val + 1) =
        if i ∈ l then m i else 0 := by
    induction l with
    | nil => simp
    | cons j l ih =>
      obtain ⟨hj, hl⟩ := List.nodup_cons.mp hd
      rw [List.flatMap_cons, List.count_append, ih hl]
      by_cases h : j = i
      · subst j
        simp [hj]
      · have hval : j.val ≠ i.val := fun he => h (Fin.ext he)
        simp [List.count_replicate, hval, Ne.symm h]
  simpa [rows] using count (List.finRange k).reverse
    (List.nodup_reverse.mpr (List.nodup_finRange k))

private theorem shortHookCount_pos_lt_height {κ : YoungDiagram} {i k : ℕ}
    (h : 0 < shortHookCount κ k i) : i < κ.colLen 0 := by
  obtain ⟨⟨a, b⟩, hc⟩ := Finset.card_pos.mp h
  obtain ⟨hc', rfl⟩ := YoungDiagram.mem_row_iff.mp (Finset.mem_filter.mp hc).1
  exact YoungDiagram.mem_iff_lt_colLen.mp (κ.up_left_mem le_rfl (Nat.zero_le b) hc')

private theorem shortHookCount_antitone (κ : YoungDiagram) (core : IsCore k κ) :
    Antitone (shortHookCount κ k) := by
  classical
  intro i j hij
  rw [shortHookCount_eq_tailRank κ k core i, shortHookCount_eq_tailRank κ k core j]
  apply Finset.card_le_card
  intro l hl
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (Finset.mem_filter.mp hl).2.trans_le ((abacusHole_strictAnti κ).antitone hij)⟩

private theorem shortHookCount_pos_of_lt_height (κ : YoungDiagram) (hk : 0 < k)
    (core : IsCore k κ) {i : ℕ} (hi : i < κ.colLen 0) :
    0 < shortHookCount κ k i := by
  let b := κ.colLen 0 - 1
  let j := κ.rowLen b - 1
  have hb : b < κ.colLen 0 := by dsimp [b]; omega
  have h0 : (b, 0) ∈ κ := YoungDiagram.mem_iff_lt_colLen.mpr hb
  have hrow := YoungDiagram.mem_iff_lt_rowLen.mp h0
  have hc : (b, j) ∈ κ := YoungDiagram.mem_iff_lt_rowLen.mpr (by dsimp [j]; omega)
  have hl := YoungDiagram.mem_iff_lt_colLen.mp hc
  have hcol := κ.colLen_anti 0 j (Nat.zero_le j)
  have hone : hookLength κ (b, j) = 1 := by
    unfold hookLength
    dsimp [b, j] at *
    omega
  have hs : 0 < shortHookCount κ k b := by
    apply Finset.card_pos.mpr
    exact ⟨(b, j), Finset.mem_filter.mpr ⟨YoungDiagram.mk_mem_row_iff.mpr hc, hone ▸ hk⟩⟩
  exact hs.trans_le (shortHookCount_antitone κ core (by dsimp [b]; omega))

private theorem boundedRows_eq_map_shortHookCount (κ : YoungDiagram) (hk : 0 < k)
    (core : IsCore k κ) :
    boundedRows k κ = (List.range (κ.colLen 0)).map (shortHookCount κ k) := by
  unfold boundedRows
  apply List.filter_eq_self.mpr
  intro n hn
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
  exact decide_eq_true (shortHookCount_pos_of_lt_height κ hk core (List.mem_range.mp hi))

private theorem boundedRows_length (κ : YoungDiagram) (hk : 0 < k) (core : IsCore k κ) :
    (boundedRows k κ).length = κ.colLen 0 := by
  rw [boundedRows_eq_map_shortHookCount κ hk core, List.length_map, List.length_range]

private theorem boundedRows_get (κ : YoungDiagram) (hk : 0 < k) (core : IsCore k κ)
    (i : Fin (boundedRows k κ).length) :
    (boundedRows k κ).get i = shortHookCount κ k i.val := by
  match κ, boundedRows k κ, boundedRows_eq_map_shortHookCount κ hk core, i with
  | κ, _, rfl, ⟨i, hi⟩ =>
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]

private theorem abacusHole_eq_of_boundedRows_eq (κ τ : YoungDiagram) (hk : 0 < k)
    (hκ : IsCore k κ) (hτ : IsCore k τ) (hrows : boundedRows k κ = boundedRows k τ)
    (i : ℕ) : abacusHole κ i = abacusHole τ i := by
  classical
  have hheight : κ.colLen 0 = τ.colLen 0 := by
    rw [← boundedRows_length κ hk hκ, ← boundedRows_length τ hk hτ, hrows]
  have hbound (j : ℕ) (hj : j < κ.colLen 0) :
      shortHookCount κ k j = shortHookCount τ k j := by
    have hh : j < (boundedRows k κ).length := by rwa [boundedRows_length κ hk hκ]
    have hτj : j < (boundedRows k τ).length := hrows ▸ hh
    have he := congrArg (fun L : List ℕ => L[j]?) hrows
    rw [List.getElem?_eq_getElem hh, List.getElem?_eq_getElem hτj, Option.some.injEq] at he
    change (boundedRows k κ).get ⟨j, hh⟩ = (boundedRows k τ).get ⟨j, hτj⟩ at he
    rwa [boundedRows_get κ hk hκ, boundedRows_get τ hk hτ] at he
  generalize hm : κ.colLen 0 - i = N
  induction N using Nat.strong_induction_on generalizing i with
  | h N ih =>
    by_cases hi : i < κ.colLen 0
    · let j := i + k + 1 - shortHookCount κ k i
      have hle : shortHookCount κ k i ≤ k := by
        rw [shortHookCount_eq_abacus]
        exact (Finset.card_filter_le _ _).trans (Finset.card_range k).le
      have hij : i < j := by dsimp [j]; omega
      have hdown := ih (κ.colLen 0 - j) (by omega) j rfl
      have hleft := abacusHole_downRow κ k hκ i
      have hright := abacusHole_downRow τ k hτ i
      rw [← hbound i hi] at hright
      change abacusHole κ j = _ at hleft
      change abacusHole τ j = _ at hright
      omega
    · rw [abacusHole_of_ge_height κ (Nat.le_of_not_gt hi),
        abacusHole_of_ge_height τ (hheight ▸ Nat.le_of_not_gt hi)]

private theorem core_eq_of_boundedRows_eq (κ τ : YoungDiagram) (hk : 0 < k)
    (hκ : IsCore k κ) (hτ : IsCore k τ) (hrows : boundedRows k κ = boundedRows k τ) : κ = τ := by
  have hlen (i : ℕ) : κ.rowLen i = τ.rowLen i := by
    have h := abacusHole_eq_of_boundedRows_eq κ τ hk hκ hτ hrows i
    unfold abacusHole at h
    omega
  apply SetLike.ext
  rintro ⟨i, j⟩
  change (i, j) ∈ κ ↔ (i, j) ∈ τ
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, hlen]

private theorem boundedRows_count_at_height (κ : YoungDiagram) (height p : ℕ)
    (hp : 0 < p) (hh : κ.colLen 0 ≤ height) :
    (boundedRows k κ).count p =
      ((Finset.range height).filter fun i => shortHookCount κ k i = p).card := by
  classical
  rw [boundedRows, List.count_filter (by simp [hp]), List.count_eq_countP,
    List.countP_map, List.countP_eq_length_filter]
  let indices := (List.range (κ.colLen 0)).filter (fun j => shortHookCount κ k j == p)
  change indices.length = _
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_range))]
  congr 1
  ext j
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq,
    Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => ⟨h.1.trans_le hh, h.2⟩, fun h =>
    ⟨shortHookCount_pos_lt_height (h.2.symm ▸ hp), h.2⟩⟩

private theorem boundedRows_count (κ : YoungDiagram) (core : IsCore k κ)
    (m : Multiplicities k) (hm : boundedRows k κ = rows m) (i : Fin k) :
    m i = ((Finset.range (κ.colLen 0)).filter fun j =>
      sortedTail κ k core i.castSucc < abacusHole κ j ∧
      abacusHole κ j < sortedTail κ k core i.succ).card := by
  classical
  rw [← count_rows m i, ← hm, boundedRows_count_at_height κ _ _ (by omega) le_rfl]
  congr 1
  ext j
  simp [boundedRow_rank_interval κ k core j i]

private theorem card_range_residue (gap period residue : ℕ) (hp : 0 < period)
    (hr : residue < period) :
    ((Finset.range gap).filter fun t => t % period = residue).card =
      gap / period + if residue < gap % period then 1 else 0 := by
  let q := gap / period
  let d := gap % period
  have hd : d < period := Nat.mod_lt _ hp
  have hg : period * q + d = gap := Nat.div_add_mod gap period
  let limit := q + if residue < d then 1 else 0
  have hcut (n : ℕ) : period * n + residue < gap ↔ n < limit := by
    have hbefore (hn : n < q) : period * n + residue < gap := by
      have hmul := Nat.mul_le_mul_left period (show n + 1 ≤ q by omega)
      rw [Nat.mul_succ] at hmul
      omega
    have hafter (hn : q < n) : gap ≤ period * n + residue := by
      have hmul := Nat.mul_le_mul_left period (show q + 1 ≤ n by omega)
      rw [Nat.mul_succ] at hmul
      omega
    rcases lt_trichotomy n q with hn | rfl | hn
    · simp [hbefore hn, show n < limit from lt_of_lt_of_le hn (Nat.le_add_right ..)]
    · by_cases h : residue < d <;> simp [limit, h, ← hg]
    · have hh : limit ≤ n := by
        dsimp [limit]
        split <;> omega
      simp [not_lt.mpr (hafter hn), not_lt.mpr hh]
  change _ = limit
  rw [← Finset.card_range limit]
  symm
  refine Finset.card_bij (fun n _ => period * n + residue) ?_ ?_ ?_
  · intro n hn
    simp [Nat.mod_eq_of_lt hr, hcut, Finset.mem_range.mp hn]
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hp (by omega)
  · intro t ht
    obtain ⟨ht, hmod⟩ := Finset.mem_filter.mp ht
    have ht' : period * (t / period) + residue = t := by
      rw [← hmod, Nat.div_add_mod]
    exact ⟨t / period, Finset.mem_range.mpr ((hcut _).mp (ht'.trans_lt (Finset.mem_range.mp ht))), ht'⟩

private noncomputable def residueArcCount (e : Equiv.Perm (Fin (k + 1))) (i : Fin k) : ℕ :=
  let distance (l : Fin (k + 1)) : ℤ :=
    (((e l).val : ℤ) - (e i.castSucc).val) % (k + 1 : ℤ)
  (Finset.univ.filter fun l => i.succ < l ∧ 0 < distance l ∧ distance l < distance i.succ).card

/-- The full periods and the open residue arc determine the native bounded-row multiplicity. -/
private theorem rowMultiplicity_eq_periods_add_arc (κ : YoungDiagram) (core : IsCore k κ)
    (m : Multiplicities k) (hm : boundedRows k κ = rows m) (i : Fin k) :
    let e := rankedRunner κ k core
    let T := sortedTail κ k core
    m i = (k - i.val) * ((T i.succ - T i.castSucc).toNat / (k + 1)) + residueArcCount e i ∧
      m i % (k - i.val) = residueArcCount e i := by
  classical
  let a := i.castSucc
  let b := i.succ
  let T := sortedTail κ k core
  let e := rankedRunner κ k core
  let A := T a
  let B := T b
  let N := k + 1
  let gap := (B - A).toNat
  let offset (l : Fin (k + 1)) := (((e l).val : ℤ) - (e a).val) % (N : ℤ)
  let lab (t : ℕ) := e.symm (runner k (A + t))
  have hAB : A < B := T.strictMono (show a < b by exact Nat.lt_succ_self _)
  have hgap : (gap : ℤ) = B - A := Int.toNat_of_nonneg (by omega)
  have hT (l : Fin (k + 1)) : T l % (N : ℤ) = (e l).val := by
    rw [← rankedRunner_spec κ k core l]
    exact (tailMin_spec κ k core (e l)).1
  have hoff (l : Fin (k + 1)) : offset l = (T l - A) % (N : ℤ) := by
    dsimp only [offset]
    conv_rhs => rw [Int.sub_emod, hT, show A % (N : ℤ) = (e a).val from hT a]
  have hbounds (l : Fin (k + 1)) :
      0 ≤ offset l ∧ offset l < (N : ℤ) :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  have hpos (l : Fin (k + 1)) (hl : a < l) : 0 < offset l := by
    have hlne := e.injective.ne hl.ne
    have h1 := (e l).isLt
    have h2 := (e a).isLt
    have hval : (e l).val ≠ (e a).val := fun h => hlne.symm (Fin.ext h)
    apply lt_of_le_of_ne (hbounds l).1
    intro he
    have hmod : ((e l).val : ℤ) % (N : ℤ) = ((e a).val : ℤ) % (N : ℤ) :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr he.symm
    rw [Int.emod_eq_of_lt (by omega) (by omega),
      Int.emod_eq_of_lt (by omega) (by omega)] at hmod
    exact hval (by omega)
  have hlast : offset b = (gap % N : ℕ) := by
    rw [hoff, Int.natCast_mod, hgap]
  have hlab (t : ℕ) (l : Fin (k + 1)) : lab t = l ↔ (t % N : ℕ) = offset l := by
    have hv : ((runner k (A + (t : ℤ))).val : ℤ) = (A + (t : ℤ)) % (N : ℤ) :=
      runner_val k _
    change e.symm (runner k (A + ↑t)) = l ↔ _
    rw [Equiv.symm_apply_eq]
    constructor
    · intro h
      rw [h] at hv
      rw [Int.natCast_mod, ← show A + (t : ℤ) - A = t by omega,
        Int.sub_emod, ← hv, hT a]
    · intro h
      apply Fin.ext
      have hv' : (A + (t : ℤ)) % (N : ℤ) = (e l).val := by
        rw [Int.add_emod, hT a, ← Int.natCast_mod, h]
        dsimp only [offset]
        rw [Int.add_emod_emod]
        have he := (e l).isLt
        rw [show ((e a).val : ℤ) + ((e l).val - (e a).val) = (e l).val by omega]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      exact_mod_cast hv.trans hv'
  have hclass (t : ℕ) (ht : t < gap) :
      ¬ Occupied κ (A + t) ↔ a < lab t := by
    rw [occupied_iff_tailMin κ k core]
    have hrun : e (lab t) = runner k (A + (t : ℤ)) := e.apply_symm_apply _
    rw [← hrun, rankedRunner_spec, not_le]
    have hlo : A ≤ A + (t : ℤ) := by omega
    have hhi : A + (t : ℤ) < B := by omega
    refine ⟨fun h => T.lt_iff_lt.mp (hlo.trans_lt h), fun h => ?_⟩
    have hnext : b ≤ lab t := by
      change i.val + 1 ≤ (lab t).val
      exact Nat.succ_le_of_lt h
    exact hhi.trans_le (T.monotone hnext)
  let labels := Finset.univ.filter fun l : Fin (k + 1) => a < l
  let holes := (Finset.range gap).filter fun t => a < lab t
  have hcard : m i = holes.card := by
    rw [boundedRows_count κ core m hm i]
    refine Finset.card_bij (fun j _ => (abacusHole κ j - A).toNat) ?_ ?_ ?_
    · intro j hj
      have hb : A < abacusHole κ j ∧ abacusHole κ j < B := (Finset.mem_filter.mp hj).2
      have hcast := Int.toNat_of_nonneg (show 0 ≤ abacusHole κ j - A by omega)
      have ht : (abacusHole κ j - A).toNat < gap := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, (hclass _ ht).mp ?_⟩
      rw [hcast, show A + (abacusHole κ j - A) = abacusHole κ j by omega]
      exact (abacus_not_occupied_iff _ _).mpr ⟨j, rfl⟩
    · intro j hj l hl heq
      have hj' : A < abacusHole κ j := (Finset.mem_filter.mp hj).2.1
      have hl' : A < abacusHole κ l := (Finset.mem_filter.mp hl).2.1
      exact (abacusHole_strictAnti κ).injective (by omega)
    · intro t ht
      obtain ⟨ht, hlt⟩ := Finset.mem_filter.mp ht
      have hlt' := Finset.mem_range.mp ht
      obtain ⟨j, hj⟩ := (abacus_not_occupied_iff _ _).mp ((hclass t hlt').mpr hlt)
      have hoffpos := hpos (lab t) hlt
      have hrem := (hlab t (lab t)).mp rfl
      have htpos : 0 < t := by
        by_contra! h
        have he : t = 0 := by omega
        exact (ne_of_gt hoffpos) (hrem.symm.trans (by simp [he]))
      have hb : A < abacusHole κ j ∧ abacusHole κ j < B := by
        rw [hj]
        omega
      have hlen := (boundedRow_rank_interval κ k core j i).mpr hb
      have hjheight := shortHookCount_pos_lt_height (show 0 < shortHookCount κ k j by omega)
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjheight, hb⟩, by omega⟩
  have hlabels : labels.card = k - i.val := by
    have hp (l : Fin (k + 1)) : ¬ a < l ↔ l.val < i.val + 1 := by
      change ¬ i.val < l.val ↔ _
      omega
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (k + 1)))) (fun l => a < l)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    have heq : (Finset.univ.filter fun l : Fin (k + 1) => ¬ a < l).card =
        i.val + 1 := by
      simp_rw [hp]
      rw [Fin.card_filter_val_lt, min_eq_right (by omega)]
    change labels.card + _ = _ at h
    rw [heq] at h
    omega
  let arc := labels.filter fun l => offset l < offset b
  have harc : arc = Finset.univ.filter (fun l => b < l ∧ 0 < offset l ∧ offset l < offset b) := by
    ext l
    simp only [arc, labels, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hl, hd⟩
      have hbl : b ≤ l := Nat.succ_le_of_lt hl
      exact ⟨lt_of_le_of_ne hbl (fun he => (ne_of_lt hd) (congrArg offset he.symm)),
        hpos _ hl, hd⟩
    · rintro ⟨hl, _, hd⟩
      exact ⟨lt_trans (Nat.lt_succ_self _) hl, hd⟩
  have harc_lt : arc.card < k - i.val := by
    rw [← hlabels]
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun he => by
        have hbmem : b ∈ labels := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Nat.lt_succ_self _⟩
        have hab := (Finset.mem_filter.mp (he.symm ▸ hbmem : b ∈ arc)).2
        exact (lt_irrefl _) hab⟩
  have hfibres : holes.card = ∑ l ∈ labels, ((Finset.range gap).filter fun t =>
      t % N = (offset l).toNat).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := lab)
      (t := labels) (fun t ht => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩)]
    refine Finset.sum_congr rfl (fun l hl => ?_)
    have ha := (Finset.mem_filter.mp hl).2
    congr 1
    ext t
    simp only [Finset.mem_filter, hlab]
    have hcast := Int.toNat_of_nonneg (hbounds l).1
    constructor
    · rintro ⟨⟨ht, _⟩, he⟩
      exact ⟨ht, by omega⟩
    · rintro ⟨ht, he⟩
      have hll := (hlab t l).mpr (by omega)
      exact ⟨⟨ht, hll.symm ▸ ha⟩, by omega⟩
  have hterms (l : Fin (k + 1)) :
      ((Finset.range gap).filter fun t => t % N = (offset l).toNat).card =
        gap / N + if offset l < offset b then 1 else 0 := by
    rw [card_range_residue gap N _ (by omega) (by have := (hbounds l).2; omega)]
    congr 1
    have hcmp : (offset l).toNat < gap % N ↔ offset l < offset b := by
      have := Int.toNat_of_nonneg (hbounds l).1
      omega
    simp [hcmp]
  have hfull : m i = labels.card * (gap / N) + arc.card := by
    rw [hcard, hfibres]
    simp_rw [hterms, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_filter]
    simp [arc]
  have hArc : arc.card = residueArcCount e i := by rw [harc]; rfl
  refine ⟨?_, ?_⟩
  · rw [← hArc, ← hlabels]
    exact hfull
  · rw [hfull, hlabels, Nat.mul_add_mod, Nat.mod_eq_of_lt harc_lt, hArc]

/-- The remainder of a native bounded-row multiplicity counts the larger
labels on the open arc between successive minima. -/
private theorem rowMultiplicity_mod (κ : YoungDiagram) (core : IsCore k κ)
    (m : Multiplicities k) (hm : boundedRows k κ = rows m) (i : Fin k) :
    m i % (k - i.val) = residueArcCount (rankedRunner κ k core) i :=
  (rowMultiplicity_eq_periods_add_arc κ core m hm i).2

private def residueWord (e : Equiv.Perm (Fin (k + 1))) : List (Fin (k + 1)) :=
  (List.finRange (k + 1)).map e.symm

private theorem residueWord_nodup (e : Equiv.Perm (Fin (k + 1))) :
    (residueWord e).Nodup :=
  (List.nodup_finRange _).map e.symm.injective

private theorem residueWord_count_of_rotation (e : Equiv.Perm (Fin (k + 1)))
    (μ : Reduced k) (hμ : cycleWord k μ ~r residueWord e) (i : Fin k) :
    (μ i).val = residueArcCount e i := by
  classical
  let w := residueWord e
  have hn : w.Nodup := residueWord_nodup e
  have hall (l : Fin (k + 1)) : l ∈ w :=
    List.mem_map.mpr ⟨e l, List.mem_finRange _, e.symm_apply_apply _⟩
  let a := i.castSucc
  let b := i.succ
  let shift := (e a).val
  let t := w.rotate shift
  let distance (l : Fin (k + 1)) : ℤ := ((e l).val - (e a).val : ℤ) % (k + 1 : ℤ)
  have ht : t.length = k + 1 := by simp [t, w, residueWord]
  have hget (n : ℕ) (hn : n < t.length) (l : Fin (k + 1)) :
      t[n]'hn = l ↔ (n : ℤ) = distance l := by
    have hval : ((e (t[n]'hn)).val : ℤ) = ((n : ℤ) + shift) % (k + 1 : ℤ) := by
      simp only [t, List.getElem_rotate, w, residueWord, List.length_map,
        List.length_finRange, List.getElem_map, List.getElem_finRange, Equiv.apply_symm_apply, Fin.val_cast]
      rw [Int.natCast_mod, Int.natCast_add]
      rfl
    constructor
    · intro he
      rw [he] at hval
      dsimp only [distance]
      rw [hval]
      change (n : ℤ) = (((n : ℤ) + shift) % (k + 1 : ℤ) - shift) % (k + 1 : ℤ)
      rw [Int.emod_sub_emod, Int.add_sub_cancel]
      exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
    · intro he
      apply e.injective
      apply Fin.ext
      have hr : ((n : ℤ) + shift) % (k + 1 : ℤ) = (e l).val := by
        rw [he]
        change ((((e l).val : ℤ) - shift) % (k + 1 : ℤ) + shift) % (k + 1 : ℤ) = _
        rw [Int.emod_add_emod, Int.sub_add_cancel]
        exact Int.emod_eq_of_lt (by omega) (by have := (e l).isLt; omega)
      exact_mod_cast hval.trans hr
  have hhead : t[0]'(by omega) = a := (hget 0 (by omega) a).mpr (by simp [distance])
  have ha : a ≠ b := by
    intro he
    have h := congrArg Fin.val he
    simp [a, b] at h
  have htb : b ∈ t := List.mem_rotate.mpr (hall b)
  obtain ⟨tail, htail⟩ : ∃ tail, t = a :: tail := by
    cases h : t with
    | nil => simp [h] at ht
    | cons x tail =>
      have hxa : x = a := (List.getElem_of_eq h (by omega)).symm.trans hhead
      exact ⟨tail, congrArg (fun n => n :: tail) hxa⟩
  have hb : b ∈ tail := by
    rw [htail, List.mem_cons] at htb
    exact htb.resolve_left ha.symm
  obtain ⟨p, q, hpq⟩ := List.append_of_mem hb
  let split := a :: p ++ b :: q
  have hsplit : t = split := htail.trans (congrArg (List.cons a) hpq)
  have hsplitlen : split.length = k + 1 := hsplit ▸ ht
  have hindex : p.length + 1 < t.length := by
    have h := congrArg List.length hsplit
    simp [split] at h
    omega
  have hgetb : t[p.length + 1]'hindex = b := by
    have he := List.getElem_of_eq hsplit hindex
    exact he.trans (by simp [split])
  have hdistb : ((p.length + 1 : ℕ) : ℤ) = distance b := (hget _ hindex b).mp hgetb
  have hbetween (l : Fin (k + 1)) :
      l ∈ p ↔ 0 < distance l ∧ distance l < distance b := by
    constructor
    · intro hl
      obtain ⟨n, hn, hnl⟩ := List.mem_iff_getElem.mp hl
      have hlt : n + 1 < t.length := by omega
      have he := List.getElem_of_eq hsplit hlt
      have hh : t[n + 1]'hlt = l :=
        he.trans (by simpa [split, List.getElem_append_left hn] using hnl)
      have hd := (hget _ hlt l).mp hh
      omega
    · rintro ⟨h₀, hb⟩
      have hcast : ((distance l).toNat : ℤ) = distance l := Int.toNat_of_nonneg h₀.le
      let n := (distance l).toNat - 1
      have hn : n < p.length := by dsimp [n]; omega
      have hlt : n + 1 < t.length := by omega
      have hd : ((n + 1 : ℕ) : ℤ) = distance l := by dsimp [n]; omega
      have he := List.getElem_of_eq hsplit hlt
      have hl := (hget _ hlt l).mpr hd
      exact List.mem_iff_getElem.mpr ⟨n, hn,
        by simpa [split, List.getElem_append_left hn] using he.symm.trans hl⟩
  have hpc : p.Nodup := by
    have hh : t.Nodup := List.nodup_rotate.mpr hn
    rw [hsplit] at hh
    exact (List.nodup_append.mp (List.nodup_cons.mp hh).2).1
  have hdigit := cycleWord_count_arc k μ i p q (hμ.trans ⟨shift, hsplit⟩)
  rw [← hdigit, List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup (hpc.filter _)]
  have hset : (p.filter fun l => decide (b < l)).toFinset =
      Finset.univ.filter fun l => b < l ∧ 0 < distance l ∧ distance l < distance b := by
    ext l
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter,
      Finset.mem_univ, true_and, hbetween]
    tauto
  rw [hset]
  rfl

/-- The cyclic insertion digits of a bounded diagram are the open arcs of
its native ranked abacus minima. -/
private theorem reducedCycle_eq_residueWord (κ : YoungDiagram) (core : IsCore k κ)
    (m : Multiplicities k) (hm : boundedRows k κ = rows m) :
    reducedCycle (reduce m) = (residueWord (rankedRunner κ k core)).formPerm := by
  classical
  let e := rankedRunner κ k core
  let w := residueWord e
  have hall (l : Fin (k + 1)) : l ∈ w :=
    List.mem_map.mpr ⟨e l, List.mem_finRange _, e.symm_apply_apply _⟩
  obtain ⟨μ, hμ⟩ := cycleWord_represents k w (residueWord_nodup e) hall
  have he : reduce m = μ := by
    funext i
    exact Fin.ext ((rowMultiplicity_mod κ core m hm i).trans
      (residueWord_count_of_rotation e μ hμ i).symm)
  rw [he, reducedCycle, List.formPerm_eq_of_isRotated (cycleWord_nodup _ _) hμ]

private def content (c : ℕ × ℕ) : ℤ := (c.2 : ℤ) - c.1

private theorem consecutive_residue_ne (k : ℕ) (hk : 0 < k) (x : ℤ) :
    (x + 1) % (k + 1 : ℤ) ≠ x % (k + 1 : ℤ) := by
  intro h
  have hz := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h
  rw [show x + 1 - x = 1 by omega,
    Int.emod_eq_of_lt (by omega) (show (1 : ℤ) < k + 1 by omega)] at hz
  omega

/-- In a monochromatic skew inclusion every new cell changes exactly one
row boundary step and one column boundary step. Their coordinates exchange. -/
private theorem sameResidue_corner_boundary (κ τ : YoungDiagram) (k : ℕ)
    (hk : 0 < k) (r : ℤ)
    (same : ∀ c ∈ τ.cells \ κ.cells, content c % (k + 1 : ℤ) = r)
    {i j : ℕ} (hc : (i, j) ∈ τ.cells \ κ.cells) :
    abacusHole κ i = content (i, j) - 1 ∧ abacusBead κ j = content (i, j) ∧
      abacusHole τ i = content (i, j) ∧ abacusBead τ j = content (i, j) - 1 := by
  obtain ⟨hτ, hκ⟩ := Finset.mem_sdiff.mp hc
  have hτrow := YoungDiagram.mem_iff_lt_rowLen.mp hτ
  have hτcol := YoungDiagram.mem_iff_lt_colLen.mp hτ
  have hκrow := not_lt.mp (mt YoungDiagram.mem_iff_lt_rowLen.mpr hκ)
  have hκcol := not_lt.mp (mt YoungDiagram.mem_iff_lt_colLen.mpr hκ)
  have hres := same (i, j) hc
  have hκrow' : j ≤ κ.rowLen i := by
    by_contra! hlt
    have hprev : j - 1 < j := by omega
    have hpτ : (i, j - 1) ∈ τ := τ.up_left_mem le_rfl hprev.le hτ
    have hpκ : (i, j - 1) ∉ κ := by
      intro hp
      have hh := YoungDiagram.mem_iff_lt_rowLen.mp hp
      omega
    have hp := same (i, j - 1) (Finset.mem_sdiff.mpr ⟨hpτ, hpκ⟩)
    have heq : content (i, j - 1) + 1 = content (i, j) := by
      unfold content
      dsimp only
      omega
    exact consecutive_residue_ne k hk _ (by rw [heq, hres, hp])
  have hκcol' : i ≤ κ.colLen j := by
    by_contra! hlt
    have hprev : i - 1 < i := by omega
    have hpτ : (i - 1, j) ∈ τ := τ.up_left_mem hprev.le le_rfl hτ
    have hpκ : (i - 1, j) ∉ κ := by
      intro hp
      have hh := YoungDiagram.mem_iff_lt_colLen.mp hp
      omega
    have hp := same (i - 1, j) (Finset.mem_sdiff.mpr ⟨hpτ, hpκ⟩)
    have heq : content (i, j) + 1 = content (i - 1, j) := by
      unfold content
      dsimp only
      omega
    exact consecutive_residue_ne k hk _ (by rw [heq, hres, hp])
  have hτrow' : τ.rowLen i ≤ j + 1 := by
    by_contra! hlt
    have hpτ : (i, j + 1) ∈ τ := YoungDiagram.mem_iff_lt_rowLen.mpr hlt
    have hpκ : (i, j + 1) ∉ κ := by
      intro hp
      have hh := YoungDiagram.mem_iff_lt_rowLen.mp hp
      omega
    have hp := same (i, j + 1) (Finset.mem_sdiff.mpr ⟨hpτ, hpκ⟩)
    have heq : content (i, j) + 1 = content (i, j + 1) := by
      unfold content
      dsimp only
      omega
    exact consecutive_residue_ne k hk _ (by rw [heq, hres, hp])
  have hτcol' : τ.colLen j ≤ i + 1 := by
    by_contra! hlt
    have hpτ : (i + 1, j) ∈ τ := YoungDiagram.mem_iff_lt_colLen.mpr hlt
    have hpκ : (i + 1, j) ∉ κ := by
      intro hp
      have hh := YoungDiagram.mem_iff_lt_colLen.mp hp
      omega
    have hp := same (i + 1, j) (Finset.mem_sdiff.mpr ⟨hpτ, hpκ⟩)
    have heq : content (i + 1, j) + 1 = content (i, j) := by
      unfold content
      dsimp only
      omega
    exact consecutive_residue_ne k hk _ (by rw [heq, hres, hp])
  unfold abacusHole abacusBead content
  dsimp only
  omega

private theorem runner_eq_iff {k : ℕ} {x y : ℤ} :
    runner k x = runner k y ↔ x % (k + 1 : ℤ) = y % (k + 1 : ℤ) := by
  rw [Fin.ext_iff]
  exact ⟨fun h => by rw [← runner_val, ← runner_val, h],
    fun h => by exact_mod_cast (runner_val k x).trans (h.trans (runner_val k y).symm)⟩

private theorem tailMin_runner (κ : YoungDiagram) (core : IsCore k κ) (r : Fin (k + 1)) :
    runner k (tailMin κ k core r) = r := by
  apply Fin.ext
  have h := (runner_val k _).trans (tailMin_spec κ k core r).1
  exact_mod_cast h

/-- A changed column indexes the unique new cell at its old lower boundary. -/
private theorem sameResidue_bead_change (κ τ : YoungDiagram) (hk : 0 < k)
    (hle : κ ≤ τ) {residue : ℤ}
    (same : ∀ c ∈ τ.cells \ κ.cells, content c % (k + 1 : ℤ) = residue)
    (j : ℕ) (hne : abacusBead κ j ≠ abacusBead τ j) :
    ∃ c ∈ τ.cells \ κ.cells,
      c.2 = j ∧ abacusBead κ j = content c ∧ abacusBead τ j = content c - 1 := by
  have hlen : κ.colLen j < τ.colLen j := by
    apply lt_of_le_of_ne
    · by_contra! hlt
      have hc : (τ.colLen j, j) ∈ κ := YoungDiagram.mem_iff_lt_colLen.mpr hlt
      exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_colLen.mp (hle hc))
    · intro h
      exact hne (by simp [abacusBead, h])
  have hc : (κ.colLen j, j) ∈ τ.cells \ κ.cells := Finset.mem_sdiff.mpr
    ⟨YoungDiagram.mem_iff_lt_colLen.mpr hlen,
      mt YoungDiagram.mem_iff_lt_colLen.mp (lt_irrefl _)⟩
  have h := sameResidue_corner_boundary κ τ k hk residue same hc
  exact ⟨_, hc, rfl, h.2.1, h.2.2.2⟩

private theorem sameResidue_occupancy_changes (κ τ : YoungDiagram) (hk : 0 < k)
    (hle : κ ≤ τ) (residue : ℤ)
    (same : ∀ c ∈ τ.cells \ κ.cells, content c % (k + 1 : ℤ) = residue) :
    (∀ x : ℤ, (∃ c ∈ τ.cells \ κ.cells, content c = x) ↔ Occupied κ x ∧ ¬ Occupied τ x) ∧
    (∀ x : ℤ, (∃ c ∈ τ.cells \ κ.cells, content c = x + 1) ↔ ¬ Occupied κ x ∧ Occupied τ x) := by
  let moved (x : ℤ) := ∃ c ∈ τ.cells \ κ.cells, content c = x
  have hremove (x : ℤ) : moved x ↔ Occupied κ x ∧ ¬ Occupied τ x := by
    constructor
    · rintro ⟨⟨i, j⟩, hc, rfl⟩
      have h := sameResidue_corner_boundary κ τ k hk residue same hc
      exact ⟨⟨j, h.2.1⟩, (abacus_not_occupied_iff τ _).mpr ⟨i, h.2.2.1⟩⟩
    · rintro ⟨⟨j, rfl⟩, hx⟩
      have hn : abacusBead κ j ≠ abacusBead τ j := fun h => hx ⟨j, h.symm⟩
      obtain ⟨c, hc, _, h, _⟩ := sameResidue_bead_change κ τ hk hle same j hn
      exact ⟨c, hc, h.symm⟩
  have hfill (x : ℤ) : moved (x + 1) ↔ ¬ Occupied κ x ∧ Occupied τ x := by
    constructor
    · rintro ⟨⟨i, j⟩, hc, hx⟩
      have h := sameResidue_corner_boundary κ τ k hk residue same hc
      exact ⟨(abacus_not_occupied_iff κ _).mpr ⟨i, by omega⟩, ⟨j, by omega⟩⟩
    · rintro ⟨hx, ⟨j, rfl⟩⟩
      have hn : abacusBead κ j ≠ abacusBead τ j := fun h => hx ⟨j, h⟩
      obtain ⟨c, hc, _, _, h⟩ := sameResidue_bead_change κ τ hk hle same j hn
      exact ⟨c, hc, by omega⟩
  exact ⟨hremove, hfill⟩

/-- A nonempty same-residue skew between cores exhausts the legal adjacent
abacus exchanges. Its new minima are the two shifted endpoints of the packet. -/
private theorem sameResidue_core_packet (κ τ : YoungDiagram) (hk : 0 < k)
    (core : IsCore k κ) (core' : IsCore k τ) (hlt : κ < τ) (residue : ℤ)
    (same : ∀ c ∈ τ.cells \ κ.cells, content c % (k + 1 : ℤ) = residue) :
    ∃ r s : Fin (k + 1),
      s = runner k ((r.val : ℤ) - 1) ∧ (r.val : ℤ) = residue ∧
      tailMin κ k core r < tailMin κ k core s ∧
      (∀ t, tailMin τ k core' t =
        if t = r then tailMin κ k core s + 1
        else if t = s then tailMin κ k core r - 1
        else tailMin κ k core t) ∧
      ∀ x : ℤ, (∃ c ∈ τ.cells \ κ.cells, content c = x) ↔
        runner k x = r ∧ tailMin κ k core r ≤ x ∧ x - 1 < tailMin κ k core s := by
  classical
  have hne : ¬ τ.cells ⊆ κ.cells := fun h => hlt.not_ge (YoungDiagram.cells_subset_iff.mp h)
  obtain ⟨⟨i, j⟩, hc⟩ := Finset.sdiff_nonempty.mpr hne
  have hres₀ := same _ hc
  let x₀ := content (i, j)
  let r := runner k x₀
  let s := runner k (x₀ - 1)
  let moved (x : ℤ) := ∃ c ∈ τ.cells \ κ.cells, content c = x
  have start : moved x₀ := ⟨_, hc, rfl⟩
  have hs (x : ℤ) : runner k (x - 1) = s ↔ runner k x = r := by
    simp only [s, r, runner_eq_iff]
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.emod_eq_emod_iff_emod_sub_eq_zero,
      show x - 1 - (x₀ - 1) = x - x₀ by omega]
  have hrval : s = runner k ((r.val : ℤ) - 1) := by
    symm
    apply (hs _).mpr
    apply runner_eq_iff.mpr
    simp only [r, runner_val, Int.emod_emod]
  have hrs : r ≠ s := by
    intro h
    have he := runner_eq_iff.mp h
    apply consecutive_residue_ne k hk (x₀ - 1)
    rwa [show x₀ - 1 + 1 = x₀ by omega]
  have hr (x : ℤ) (hx : moved x) : runner k x = r := by
    obtain ⟨c, hc, rfl⟩ := hx
    exact runner_eq_iff.mpr ((same c hc).trans hres₀.symm)
  obtain ⟨hremove, hfill⟩ := sameResidue_occupancy_changes κ τ hk hlt.le residue same
  let R := tailMin κ k core r
  let S := tailMin κ k core s
  let R' := tailMin τ k core' r
  let S' := tailMin τ k core' s
  have intervals (x : ℤ) (hx : runner k x = r) :
      (R ≤ x ∧ x < R') ↔ (S' + 1 ≤ x ∧ x < S + 1) := by
    have hsx := (hs x).mpr hx
    have hleft := hremove x
    have hright := hfill (x - 1)
    rw [occupied_iff_tailMin κ k core, occupied_iff_tailMin τ k core', hx, not_le] at hleft
    rw [occupied_iff_tailMin κ k core, occupied_iff_tailMin τ k core', hsx, not_le,
      show x - 1 + 1 = x by omega] at hright
    exact hleft.symm.trans (hright.trans (by omega))
  have hstart₁ : R ≤ x₀ ∧ x₀ < R' := by
    have h := (hremove x₀).mp start
    rwa [occupied_iff_tailMin κ k core, occupied_iff_tailMin τ k core', not_le] at h
  have hstart₂ := (intervals x₀ rfl).mp hstart₁
  have hre : R' = S + 1 := by
    apply le_antisymm
    · by_contra! h
      have hres : runner k (S + 1) = r :=
        (hs _).mp (by rw [show S + 1 - 1 = S by omega]; exact tailMin_runner κ core s)
      have h := (intervals _ hres).mp ⟨by omega, h⟩
      exact (lt_irrefl _) h.2
    · by_contra! h
      have h := (intervals R' (tailMin_runner τ core' r)).mpr ⟨by omega, h⟩
      exact (lt_irrefl _) h.2
  have hse : S' + 1 = R := by
    apply le_antisymm
    · have h := (intervals R (tailMin_runner κ core r)).mp ⟨le_rfl, by omega⟩
      exact h.1
    · have hres : runner k (S' + 1) = r :=
        (hs _).mp (by rw [show S' + 1 - 1 = S' by omega]; exact tailMin_runner τ core' s)
      exact ((intervals _ hres).mpr ⟨le_rfl, by omega⟩).1
  have hRS : R < S := by
    have hne : R ≠ S := (tailMin_injective κ k core).ne hrs
    omega
  refine ⟨r, s, hrval, (runner_val k x₀).trans hres₀, hRS, ?_, ?_⟩
  · intro t
    by_cases htr : t = r
    · subst t
      simpa [R', S] using hre
    · by_cases hts : t = s
      · subst t
        simp only [htr, ite_false, ite_true]
        change S' = R - 1
        omega
      · simp only [htr, hts, ite_false]
        have sameOccupancy (x : ℤ) (hx : runner k x = t) :
            Occupied τ x ↔ Occupied κ x := by
          constructor
          · intro hτ
            by_contra hκ
            have hm := (hfill x).mpr ⟨hκ, hτ⟩
            have hsx := (hs (x + 1)).mpr (hr _ hm)
            rw [add_sub_cancel_right, hx] at hsx
            exact hts hsx
          · intro hκ
            by_contra hτ
            exact htr (hx.symm.trans (hr _ ((hremove x).mpr ⟨hκ, hτ⟩)))
        apply le_antisymm
        all_goals first
          | exact (tailMin_spec τ k core' t).2 _ (tailMin_spec κ k core t).1 |>.mp
              ((sameOccupancy _ (tailMin_runner κ core t)).mpr
                (((tailMin_spec κ k core t).2 _ (tailMin_spec κ k core t).1).mpr le_rfl))
          | exact (tailMin_spec κ k core t).2 _ (tailMin_spec τ k core' t).1 |>.mp
              ((sameOccupancy _ (tailMin_runner τ core' t)).mp
                (((tailMin_spec τ k core' t).2 _ (tailMin_spec τ k core' t).1).mpr le_rfl))
  · intro x
    constructor
    · intro hx
      have hxr := hr x hx
      have h := (hremove x).mp hx
      rw [occupied_iff_tailMin κ k core, occupied_iff_tailMin τ k core', hxr, not_le] at h
      change R ≤ x ∧ x < R' at h
      exact ⟨hxr, h.1, by omega⟩
    · rintro ⟨hxr, hlow, hhigh⟩
      apply (hremove x).mpr
      rw [occupied_iff_tailMin κ k core, occupied_iff_tailMin τ k core', hxr, not_le]
      exact ⟨hlow, by change x < R'; change x - 1 < S at hhigh; omega⟩

/-- Shifting the two endpoints by one exchanges their runners in ranked order. -/
private theorem rankedRunner_of_packet (κ τ : YoungDiagram)
    (core : IsCore k κ) (core' : IsCore k τ) {r s : Fin (k + 1)}
    (hlt : tailMin κ k core r < tailMin κ k core s)
    (minima : ∀ t, tailMin τ k core' t =
      if t = r then tailMin κ k core s + 1
      else if t = s then tailMin κ k core r - 1
      else tailMin κ k core t) :
    rankedRunner τ k core' = (rankedRunner κ k core).trans (Equiv.swap r s) := by
  classical
  let T := sortedTail κ k core
  let e := rankedRunner κ k core
  let next := e.trans (Equiv.swap r s)
  let f (l : Fin (k + 1)) := tailMin τ k core' (next l)
  have hrs : r ≠ s := fun h => hlt.ne (congrArg _ h)
  have update (l : Fin (k + 1)) :
      f l = T l + (if e l = r then -1 else if e l = s then 1 else 0) := by
    rw [← rankedRunner_spec κ k core l]
    change tailMin τ k core' (Equiv.swap r s (e l)) = _
    by_cases hr : e l = r
    · rw [hr, Equiv.swap_apply_left, minima]
      simp [hrs.symm]
      omega
    · by_cases hs : e l = s
      · rw [hs, Equiv.swap_apply_right, minima]
        simp [hrs.symm]
      · rw [Equiv.swap_apply_of_ne_of_ne hr hs, minima]
        simp only [hr, hs, ite_false, add_zero]
        rfl
  have lower (l : Fin (k + 1)) : T l - 1 ≤ f l := by
    rw [update]
    split <;> omega
  have upper (l : Fin (k + 1)) : f l ≤ T l + 1 := by
    rw [update]
    split <;> omega
  have hf : StrictMono f := by
    intro a b hab
    have hTab := T.strictMono hab
    have hle : f a ≤ f b := by
      by_cases ha : e a = s
      · have hb : e b ≠ r := by
          intro hb
          have hs' : T a = tailMin κ k core s := by
            rw [← rankedRunner_spec κ k core a]
            exact congrArg _ ha
          have hr' : T b = tailMin κ k core r := by
            rw [← rankedRunner_spec κ k core b]
            exact congrArg _ hb
          exact (not_lt_of_ge hlt.le) (hs' ▸ hr' ▸ hTab)
        have hf_b : T b ≤ f b := by
          rw [update]
          simp only [hb, ite_false]
          split <;> omega
        have hf_a := upper a
        omega
      · have hf_a : f a ≤ T a := by
          rw [update]
          simp only [ha, ite_false]
          split <;> omega
        have hf_b := lower b
        omega
    exact lt_of_le_of_ne hle (((tailMin_injective τ k core').comp next.injective).ne hab.ne)
  have hc : (Finset.univ.image (tailMin τ k core')).card = k + 1 := by
    rw [Finset.card_image_of_injective _ (tailMin_injective τ k core')]
    simp
  have he : f = sortedTail τ k core' :=
    Finset.orderEmbOfFin_unique hc
      (fun l => Finset.mem_image.mpr ⟨next l, Finset.mem_univ _, rfl⟩) hf
  apply Equiv.ext
  intro l
  apply tailMin_injective τ k core'
  rw [rankedRunner_spec, ← he]

/-- The native weak cover grows one bounded row by one. Its old length is the
rank of the runner that loses beads. Length zero supplies a new positive row. -/
private theorem sameResidue_boundedRow_update (κ τ : YoungDiagram) (hk : 0 < k)
    (core : IsCore k κ) (core' : IsCore k τ) (hlt : κ < τ) (residue : ℤ)
    (same : ∀ c ∈ τ.cells \ κ.cells, content c % (k + 1 : ℤ) = residue)
    {r s : Fin (k + 1)} (hrs : tailMin κ k core r < tailMin κ k core s)
    (minima : ∀ t, tailMin τ k core' t =
      if t = r then tailMin κ k core s + 1 else if t = s then tailMin κ k core r - 1
      else tailMin κ k core t)
    (packet : ∀ x : ℤ, (∃ c ∈ τ.cells \ κ.cells, content c = x) ↔
      runner k x = r ∧ tailMin κ k core r ≤ x ∧ x - 1 < tailMin κ k core s) :
    let a := (rankedRunner κ k core).symm r
    ∃ row : ℕ, shortHookCount κ k row = a.val ∧
      ∀ j : ℕ, shortHookCount τ k j = shortHookCount κ k j + if j = row then 1 else 0 := by
  classical
  let T := sortedTail κ k core
  let U := sortedTail τ k core'
  let e := rankedRunner κ k core
  let a := e.symm r
  let A := tailMin κ k core r
  let B := tailMin κ k core s
  have hrne : r ≠ s := fun h => hrs.ne (congrArg _ h)
  have update (l : Fin (k + 1)) :
      U l = T l + (if e l = r then -1 else if e l = s then 1 else 0) := by
    change sortedTail τ k core' l = sortedTail κ k core l + _
    rw [← rankedRunner_spec τ k core', rankedRunner_of_packet κ τ core core' hrs minima,
      ← rankedRunner_spec κ k core l]
    change tailMin τ k core' (Equiv.swap r s (e l)) = tailMin κ k core (e l) + _
    by_cases hl : e l = r
    · rw [hl, Equiv.swap_apply_left, minima]
      simp [hrne.symm, sub_eq_add_neg]
    · by_cases hs : e l = s
      · rw [hs, Equiv.swap_apply_right, minima]
        simp [hrne.symm]
      · rw [Equiv.swap_apply_of_ne_of_ne hl hs, minima]
        simp [hl, hs]
  obtain ⟨⟨row, col⟩, hcell, hx⟩ :=
    (packet A).mpr ⟨tailMin_runner κ core r, le_rfl, by change A < B at hrs; omega⟩
  have hcut := sameResidue_corner_boundary κ τ k hk residue same hcell
  have hrow : abacusHole κ row = A - 1 ∧ abacusHole τ row = A := by
    exact ⟨by omega, by omega⟩
  have step (j : ℕ) : abacusHole κ j ≤ abacusHole τ j ∧
      abacusHole τ j ≤ abacusHole κ j + 1 := by
    have hlen : κ.rowLen j ≤ τ.rowLen j := by
      by_contra! hh
      have hc : (j, τ.rowLen j) ∈ κ := YoungDiagram.mem_iff_lt_rowLen.mpr hh
      exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp (hlt.le hc))
    rcases lt_or_eq_of_le hlen with hh | he
    · have hc : (j, κ.rowLen j) ∈ τ.cells \ κ.cells := Finset.mem_sdiff.mpr
        ⟨YoungDiagram.mem_iff_lt_rowLen.mpr hh,
          mt YoungDiagram.mem_iff_lt_rowLen.mp (lt_irrefl _)⟩
      have hb := sameResidue_corner_boundary κ τ k hk residue same hc
      omega
    · unfold abacusHole
      rw [he]
      omega
  have noHoleAtTail {δ : YoungDiagram} (h : IsCore k δ) (l : Fin (k + 1)) (j : ℕ) :
      abacusHole δ j ≠ tailMin δ k h l := by
    intro he
    exact (abacus_not_occupied_iff δ _).mpr ⟨j, he⟩
      ((tailMin_spec δ k h l).2 _ (tailMin_spec δ k h l).1 |>.mpr le_rfl)
  have compare (j : ℕ) (l : Fin (k + 1)) :
      U l < abacusHole τ j ↔ T l < abacusHole κ j ∨ (j = row ∧ l = a) := by
    obtain ⟨hlo, hhi⟩ := step j
    have hT : T l = tailMin κ k core (e l) := (rankedRunner_spec κ k core l).symm
    have hne : abacusHole κ j ≠ T l := hT ▸ noHoleAtTail core (e l) j
    have hlra : e l = r ↔ l = a := e.eq_symm_apply.symm
    rw [update]
    by_cases hl : e l = r
    · have hla := hlra.mp hl
      rw [hT, hl]
      simp only [ite_true, eq_self]
      change A + -1 < _ ↔ A < _ ∨ (j = row ∧ l = a)
      have hnA : abacusHole κ j ≠ A := noHoleAtTail core r j
      by_cases hj : j = row
      · subst j
        simp [hrow.1, hrow.2, hla]
      · have hne' : abacusHole κ j ≠ A - 1 := fun he =>
          hj ((abacusHole_strictAnti κ).injective (he.trans hrow.1.symm))
        simp only [hj, false_and, or_false]
        omega
    · have hla := mt hlra.mpr hl
      simp only [hl, hla, ite_false, and_false, or_false]
      by_cases hs : e l = s
      · simp only [hs, ite_true]
        have hU : U l = B + 1 := by
          rw [update, hT, hs]
          simp [hrne.symm, B]
        have hne' : abacusHole τ j ≠ U l := by
          rw [← rankedRunner_spec τ k core']
          exact noHoleAtTail core' _ _
        rw [hU] at hne'
        rw [hT, hs] at hne ⊢
        change (B + 1 < abacusHole τ j ↔ B < abacusHole κ j)
        change abacusHole κ j ≠ B at hne
        omega
      · simp only [hs, ite_false, add_zero]
        omega
  have lens (δ : YoungDiagram) (j : ℕ) : shortHookCount δ k j ≤ k := by
    rw [shortHookCount_eq_abacus]
    exact (Finset.card_filter_le _ _).trans (Finset.card_range k).le
  have compareLen (j : ℕ) (l : Fin (k + 1)) :
      l.val < shortHookCount τ k j ↔
        l.val < shortHookCount κ k j ∨ (j = row ∧ l = a) := by
    rw [boundedRow_rank_threshold τ k core', boundedRow_rank_threshold κ k core]
    exact compare j l
  have hno : ¬ a.val < shortHookCount κ k row := by
    rw [boundedRow_rank_threshold κ k core, ← rankedRunner_spec κ k core, hrow.1]
    have h : rankedRunner κ k core a = r := e.apply_symm_apply r
    rw [h]
    exact (by change ¬ A < A - 1; omega)
  have hy : a.val < shortHookCount τ k row := (compareLen row a).mpr (Or.inr ⟨rfl, rfl⟩)
  have hbefore : shortHookCount κ k row = a.val := by
    by_contra hne
    let l : Fin (k + 1) := ⟨shortHookCount κ k row, Nat.lt_succ_of_le (lens κ row)⟩
    have hl : l ≠ a := fun h => hne (congrArg Fin.val h)
    have hlt' : l.val < shortHookCount τ k row := by dsimp [l]; omega
    exact ((compareLen row l).mp hlt').elim (lt_irrefl _) (fun h => hl h.2)
  refine ⟨row, hbefore, fun j => ?_⟩
  by_cases hj : j = row
  · subst j
    simp only [ite_true, hbefore]
    by_contra hne
    have hlt' : a.val + 1 < shortHookCount τ k row := by omega
    let l : Fin (k + 1) := ⟨a.val + 1, by have := lens τ row; omega⟩
    have hl : l ≠ a := fun h => by have he := congrArg Fin.val h; dsimp [l] at he; omega
    rcases (compareLen row l).mp hlt' with h | h
    · change a.val + 1 < shortHookCount κ k row at h
      omega
    · exact hl h.2
  · simp only [hj, ite_false, add_zero]
    apply le_antisymm <;> by_contra! h
    · let l : Fin (k + 1) := ⟨shortHookCount κ k j, Nat.lt_succ_of_le (lens κ j)⟩
      exact ((compareLen j l).mp h).elim (lt_irrefl _) (fun hh => hj hh.1)
    · let l : Fin (k + 1) := ⟨shortHookCount τ k j, Nat.lt_succ_of_le (lens τ j)⟩
      exact (lt_irrefl _) ((compareLen j l).mpr (Or.inl h))

/-- Moving a bead into its preceding vacancy identifies an actual addable
Young diagram corner of the same integer content. -/
private theorem corner_of_bead_and_hole (κ : YoungDiagram) {x : ℤ}
    (hb : Occupied κ x) (hh : ¬ Occupied κ (x - 1)) :
    ∃ i j : ℕ, i = κ.colLen j ∧ j = κ.rowLen i ∧ content (i, j) = x := by
  obtain ⟨j, hj⟩ := hb
  obtain ⟨i, hi⟩ := (abacus_not_occupied_iff κ _).mp hh
  have hc : (i, j) ∉ κ := by
    rw [← abacusBead_lt_hole_iff, hj, hi]
    omega
  have hcol := not_lt.mp (mt YoungDiagram.mem_iff_lt_colLen.mpr hc)
  have hrow := not_lt.mp (mt YoungDiagram.mem_iff_lt_rowLen.mpr hc)
  simp only [abacusBead, abacusHole] at hj hi
  refine ⟨i, j, ?_, ?_, ?_⟩
  · omega
  · omega
  · unfold content
    dsimp
    omega

private theorem runner_of_val (r : Fin (k + 1)) : runner k (r.val : ℤ) = r := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [runner_val]
  exact Int.emod_eq_of_lt (by omega) (by have := r.isLt; omega)

private theorem runner_pred_iff (r : Fin (k + 1)) (x : ℤ) :
    runner k (x - 1) = runner k ((r.val : ℤ) - 1) ↔ runner k x = r := by
  conv_rhs => rw [← runner_of_val r]
  simp only [runner_eq_iff]
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.emod_eq_emod_iff_emod_sub_eq_zero,
    show x - 1 - ((r.val : ℤ) - 1) = x - r.val by omega]

/-- The full packet of addable native corners on a descending adjacent runner
pair forms a core. In particular this existence statement is about actual
Young diagram inclusion and its skew cells. -/
private theorem exists_sameResidue_core_packet (κ : YoungDiagram) (hk : 0 < k)
    (core : IsCore k κ) (r : Fin (k + 1))
    (hdesc : tailMin κ k core r < tailMin κ k core (runner k ((r.val : ℤ) - 1))) :
    ∃ τ : YoungDiagram, IsCore k τ ∧ κ < τ ∧
      ∀ c ∈ τ.cells \ κ.cells, content c % (k + 1 : ℤ) = r.val := by
  classical
  let s := runner k ((r.val : ℤ) - 1)
  let A := tailMin κ k core r
  let B := tailMin κ k core s
  change A < B at hdesc
  have hsr : s ≠ r := fun h => hdesc.ne (congrArg (tailMin κ k core) h.symm)
  let corners :=
    ((Finset.range (κ.colLen 0 + 1)) ×ˢ (Finset.range (κ.rowLen 0 + 1))).filter
      fun c => c.1 = κ.colLen c.2 ∧ c.2 = κ.rowLen c.1 ∧ runner k (content c) = r
  have hcorn (i j : ℕ) :
      (i, j) ∈ corners ↔ i = κ.colLen j ∧ j = κ.rowLen i ∧ runner k (content (i, j)) = r := by
    simp only [corners, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨And.right, fun h => ⟨⟨?_, ?_⟩, h⟩⟩
    · rw [h.1]
      exact Nat.lt_succ_of_le (κ.colLen_anti 0 j (Nat.zero_le j))
    · rw [h.2.1]
      exact Nat.lt_succ_of_le (κ.rowLen_anti 0 i (Nat.zero_le i))
  let τ : YoungDiagram :=
    { cells := κ.cells ∪ corners
      isLowerSet := by
        rintro ⟨i', j'⟩ ⟨i, j⟩ ⟨hi, hj⟩ hc
        rcases Finset.mem_union.mp hc with hc | hc
        · exact Finset.mem_union.mpr (.inl (κ.up_left_mem hi hj hc))
        · obtain ⟨hcol, hrow, _⟩ := (hcorn i' j').mp hc
          rcases lt_or_eq_of_le hi with hi' | rfl
          · have hc' : (i, j') ∈ κ := YoungDiagram.mem_iff_lt_colLen.mpr (hcol ▸ hi')
            exact Finset.mem_union.mpr (.inl (κ.up_left_mem le_rfl hj hc'))
          · rcases lt_or_eq_of_le hj with hj' | rfl
            · exact Finset.mem_union.mpr (.inl (YoungDiagram.mem_iff_lt_rowLen.mpr (hrow ▸ hj')))
            · exact Finset.mem_union.mpr (.inr hc) }
  have hle : κ ≤ τ := fun _ hc => Finset.mem_union.mpr (.inl hc)
  have hskew (c : ℕ × ℕ) : c ∈ τ.cells \ κ.cells ↔ c ∈ corners := by
    obtain ⟨i, j⟩ := c
    constructor
    · intro h
      exact (Finset.mem_union.mp (Finset.mem_sdiff.mp h).1).resolve_left
        (Finset.mem_sdiff.mp h).2
    · intro h
      have he := ((hcorn i j).mp h).2.1
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (.inr h), fun h => by
        have hh := YoungDiagram.mem_iff_lt_rowLen.mp h
        omega⟩
  have hsame (c : ℕ × ℕ) (hc : c ∈ τ.cells \ κ.cells) :
      content c % (k + 1 : ℤ) = r.val := by
    obtain ⟨i, j⟩ := c
    have h := ((hcorn i j).mp ((hskew _).mp hc)).2.2
    rw [← runner_val, h]
  let moved (x : ℤ) := ∃ c ∈ τ.cells \ κ.cells, content c = x
  have packet (x : ℤ) : moved x ↔ runner k x = r ∧ A ≤ x ∧ x - 1 < B := by
    constructor
    · rintro ⟨⟨i, j⟩, hc, rfl⟩
      have hres := ((hcorn i j).mp ((hskew _).mp hc)).2.2
      have hres' := (runner_pred_iff r _).mpr hres
      have hb := sameResidue_corner_boundary κ τ k hk r.val hsame hc
      refine ⟨hres, ?_, ?_⟩
      · have h := (occupied_iff_tailMin κ k core _).mp ⟨j, hb.2.1⟩
        rwa [hres] at h
      · have h := (abacus_not_occupied_iff κ _).mpr ⟨i, hb.1⟩
        rw [occupied_iff_tailMin κ k core, hres', not_le] at h
        exact h
    · rintro ⟨hr, hx, hx'⟩
      have hs := (runner_pred_iff r x).mpr hr
      have occupied : Occupied κ x := (occupied_iff_tailMin κ k core _).mpr (hr.symm ▸ hx)
      have vacant : ¬ Occupied κ (x - 1) := by
        rw [occupied_iff_tailMin κ k core, hs, not_le]
        exact hx'
      obtain ⟨i, j, hi, hj, hc⟩ := corner_of_bead_and_hole κ occupied vacant
      exact ⟨_, (hskew _).mpr ((hcorn i j).mpr ⟨hi, hj, hc.symm ▸ hr⟩), hc⟩
  obtain ⟨hremove, hfill⟩ := sameResidue_occupancy_changes κ τ hk hle r.val hsame
  have hstep (x : ℤ) : runner k (x + (k + 1 : ℤ)) = runner k x := by
    apply runner_eq_iff.mpr
    exact Int.add_emod_right _ _
  have hτr (x : ℤ) (hx : runner k x = r) : Occupied τ x ↔ B + 1 ≤ x := by
    have ho : Occupied κ x ↔ A ≤ x := by rw [occupied_iff_tailMin κ k core, hx]
    have hplus : runner k (x + 1) ≠ r := by
      intro he
      have hr := (runner_pred_iff r (x + 1)).mpr he
      rw [add_sub_cancel_right, hx] at hr
      exact hsr hr.symm
    have hf : ¬ moved (x + 1) := fun hh => hplus ((packet _).mp hh).1
    have hd : moved x ↔ A ≤ x ∧ x - 1 < B := by simp [packet, hx]
    constructor
    · intro ht
      have hκ : Occupied κ x := by
        by_contra hκ
        exact hf ((hfill x).mpr ⟨hκ, ht⟩)
      have hlo := ho.mp hκ
      by_contra! hhi
      exact ((hremove x).mp (hd.mpr ⟨hlo, by omega⟩)).2 ht
    · intro hhi
      by_contra ht
      have hκ := ho.mpr (show A ≤ x by omega)
      have hlow := (hd.mp ((hremove x).mpr ⟨hκ, ht⟩)).2
      omega
  have hτs (x : ℤ) (hx : runner k x = s) : Occupied τ x ↔ A - 1 ≤ x := by
    have ho : Occupied κ x ↔ B ≤ x := by rw [occupied_iff_tailMin κ k core, hx]
    have hnot : ¬ moved x := fun hh => hsr (hx.symm.trans ((packet _).mp hh).1)
    have hplus : runner k (x + 1) = r := (runner_pred_iff r (x + 1)).mp (by
      rwa [add_sub_cancel_right])
    have hd : moved (x + 1) ↔ A ≤ x + 1 ∧ x < B := by
      simp [packet, hplus]
    constructor
    · intro ht
      by_cases hκ : Occupied κ x
      · have hlo := ho.mp hκ
        omega
      · have hlo := (hd.mp ((hfill x).mpr ⟨hκ, ht⟩)).1
        omega
    · intro hlo
      by_contra ht
      by_cases hκ : Occupied κ x
      · exact hnot ((hremove x).mpr ⟨hκ, ht⟩)
      · have hhi := not_le.mpr (show x < B by
          exact lt_of_not_ge (mt ho.mpr hκ))
        exact ht ((hfill x).mp (hd.mpr ⟨by omega, by omega⟩)).2
  have hτother (x : ℤ) (hr : runner k x ≠ r) (hs : runner k x ≠ s) :
      Occupied τ x ↔ Occupied κ x := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hh
      have hm := (hfill x).mpr ⟨hh, h⟩
      have hp := (runner_pred_iff r (x + 1)).mpr ((packet _).mp hm).1
      rw [add_sub_cancel_right] at hp
      exact hs hp
    · by_contra hh
      exact hr ((packet _).mp ((hremove x).mpr ⟨h, hh⟩)).1
  have hcore : IsCore k τ := by
    apply (isCore_iff_abacus_closed τ k).mpr
    intro x hx
    by_cases hr : runner k x = r
    · exact (hτr _ (hstep x ▸ hr)).mpr (by have := (hτr _ hr).mp hx; omega)
    · by_cases hs : runner k x = s
      · exact (hτs _ (hstep x ▸ hs)).mpr (by have := (hτs _ hs).mp hx; omega)
      · exact (hτother _ (hstep x ▸ hr) (hstep x ▸ hs)).mpr
          ((isCore_iff_abacus_closed κ k).mp core _ ((hτother _ hr hs).mp hx))
  obtain ⟨c, hc, _⟩ :=
    (packet A).mpr ⟨tailMin_runner κ core r, le_rfl, by omega⟩
  exact ⟨τ, hcore, lt_of_le_not_ge hle (fun h => (Finset.mem_sdiff.mp hc).2
    (h (Finset.mem_sdiff.mp hc).1)), hsame⟩

/-- A weak cover in the paper's core presentation, before rectangle removal. -/
def WeakCover (m n : Multiplicities k) : Prop :=
  ∃ κ τ : YoungDiagram,
    IsCore k κ ∧ IsCore k τ ∧ boundedRows k κ = rows m ∧ boundedRows k τ = rows n ∧ κ < τ ∧
      ∃ r : ℤ, ∀ c ∈ τ.cells \ κ.cells, (content c) % (k + 1 : ℤ) = r

private def columnAddable (m : Multiplicities k) (i : Fin k) : Prop :=
  ∀ j : Fin k, j.val + 1 = i.val → 0 < m j

/-- The raw shape after adding one box in column `i.val + 1`. -/
def rawColumnTarget (m : Multiplicities k) (i : Fin k) : Multiplicities k :=
  fun j => if j = i then m j + 1 else if j.val + 1 = i.val then m j - 1 else m j

private noncomputable def weakCoverColumns (m : Multiplicities k) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun i => columnAddable m i ∧ WeakCover m (rawColumnTarget m i)

/-- Replacing the length of one native bounded row gives the exact raw
multiplicities, including the decrease in the preceding positive row length. -/
private theorem boundedRows_rawColumnTarget_counts (κ τ : YoungDiagram)
    {m : Multiplicities k} (hm : boundedRows k κ = rows m)
    (hκτ : κ ≤ τ) (i : Fin k) (row : ℕ) (hrow : shortHookCount κ k row = i.val)
    (update : ∀ j, shortHookCount τ k j = shortHookCount κ k j + if j = row then 1 else 0) :
    columnAddable m i ∧ ∀ l : Fin k,
      (boundedRows k τ).count (l.val + 1) = rawColumnTarget m i l := by
  classical
  let height := τ.colLen 0
  have hheight : κ.colLen 0 ≤ height := by
    by_contra! h
    have hc : (height, 0) ∈ κ := YoungDiagram.mem_iff_lt_colLen.mpr h
    exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_colLen.mp (hκτ hc))
  have hnew : shortHookCount τ k row = i.val + 1 := by rw [update, hrow, ite_eq_left rfl]
  have hmem : row ∈ Finset.range height :=
    Finset.mem_range.mpr (shortHookCount_pos_lt_height (by rw [hnew]; omega))
  have cardErase (s : Finset ℕ) :
      s.card = (s.erase row).card + if row ∈ s then 1 else 0 := by
    by_cases h : row ∈ s
    · simpa only [ite_eq_left h] using (Finset.card_erase_add_one h).symm
    · simp [h, Finset.erase_eq_of_notMem]
  have formula (l : Fin k) :
      ∃ n : ℕ, m l = n + (if l.val + 1 = i.val then 1 else 0) ∧
        (boundedRows k τ).count (l.val + 1) = n + if l = i then 1 else 0 := by
    let old := (Finset.range height).filter (fun j => shortHookCount κ k j = l.val + 1)
    let new := (Finset.range height).filter (fun j => shortHookCount τ k j = l.val + 1)
    have hsame : old.erase row = new.erase row := by
      ext j
      simp only [Finset.mem_erase, old, new, Finset.mem_filter]
      by_cases hj : j = row
      · simp [hj]
      · simp [hj, update]
    have holdmem : row ∈ old ↔ l.val + 1 = i.val := by simp [old, hmem, hrow, eq_comm]
    have hnewmem : row ∈ new ↔ l = i := by
      simp [new, hmem, hnew, Fin.ext_iff, eq_comm]
    have hold : m l = old.card := by
      rw [← count_rows m l, ← hm, boundedRows_count_at_height κ height _ (by omega) hheight]
    have hcount : (boundedRows k τ).count (l.val + 1) = new.card :=
      boundedRows_count_at_height τ height _ (by omega) le_rfl
    refine ⟨(old.erase row).card, ?_, ?_⟩
    · rw [hold, cardErase old]
      simp only [holdmem]
    · rw [hcount, cardErase new, ← hsame]
      simp only [hnewmem]
  constructor
  · intro l hl
    obtain ⟨n, hold, _⟩ := formula l
    simp [hl] at hold
    omega
  · intro l
    obtain ⟨n, hold, hnewCount⟩ := formula l
    rw [hnewCount, rawColumnTarget, hold]
    split <;> rename_i h
    · subst l
      simp
    · by_cases h' : l.val + 1 = i.val <;> simp [h']

private theorem boundedRows_eq_rows_of_counts (κ : YoungDiagram) (core : IsCore k κ)
    (m : Multiplicities k) (counts : ∀ l : Fin k,
      (boundedRows k κ).count (l.val + 1) = m l) :
    boundedRows k κ = rows m := by
  classical
  have hb : (boundedRows k κ).SortedGE := by
    have anti : Antitone (shortHookCount κ k) := by
      intro i j hij
      rw [shortHookCount_eq_tailRank κ k core i, shortHookCount_eq_tailRank κ k core j]
      apply Finset.card_le_card
      intro l hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hl).2.trans_le ((abacusHole_strictAnti κ).antitone hij)⟩
    apply List.Pairwise.sortedGE
    apply List.Pairwise.filter
    rw [List.pairwise_map]
    exact List.pairwise_le_range.imp (fun hab => anti hab)
  have hm : (rows m).SortedGE := by
    apply List.Pairwise.sortedGE
    rw [rows, List.pairwise_flatMap]
    refine ⟨fun _ _ => List.pairwise_replicate_of_refl, ?_⟩
    rw [List.pairwise_reverse]
    apply (List.pairwise_le_finRange k).imp
    intro a b hab x hx y hy
    rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]
    exact Nat.add_le_add_right hab 1
  apply List.Perm.eq_of_sortedGE hb hm
  rw [List.perm_iff_count]
  intro p
  by_cases hp : 0 < p ∧ p ≤ k
  · let i : Fin k := ⟨p - 1, by omega⟩
    have hi : i.val + 1 = p := by dsimp [i]; omega
    rw [← hi, count_rows]
    exact counts i
  · have hb' : p ∉ boundedRows k κ := by
      intro h
      rw [boundedRows, List.mem_filter, List.mem_map] at h
      obtain ⟨⟨j, _, rfl⟩, hj⟩ := h
      have hle : shortHookCount κ k j ≤ k := by
        rw [shortHookCount_eq_abacus]
        exact (Finset.card_filter_le _ _).trans (Finset.card_range k).le
      exact hp ⟨of_decide_eq_true hj, hle⟩
    have hm' : p ∉ rows m := by
      intro h
      obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
      have hil := i.isLt
      have he := List.eq_of_mem_replicate hi
      exact hp ⟨by omega, by omega⟩
    rw [List.count_eq_zero.mpr hb', List.count_eq_zero.mpr hm']

/-- The same-residue packet of a native weak cover determines the unique raw
column, before reducing modulo rectangles. -/
private theorem sameResidue_rawColumnTarget (κ τ : YoungDiagram) (hk : 0 < k)
    (core : IsCore k κ) (core' : IsCore k τ) (hlt : κ < τ) (residue : ℤ)
    (same : ∀ c ∈ τ.cells \ κ.cells, content c % (k + 1 : ℤ) = residue)
    {m : Multiplicities k} (hm : boundedRows k κ = rows m) :
    ∃ i : Fin k, columnAddable m i ∧
      boundedRows k τ = rows (rawColumnTarget m i) ∧
      (((rankedRunner κ k core) i.castSucc).val : ℤ) = residue ∧
      ∃ j : Fin (k + 1), i.castSucc < j ∧
        (rankedRunner κ k core) j =
          runner k (((rankedRunner κ k core i.castSucc).val : ℤ) - 1) ∧
        rankedRunner τ k core' =
          (rankedRunner κ k core).trans
            (Equiv.swap (rankedRunner κ k core i.castSucc) (rankedRunner κ k core j)) := by
  classical
  obtain ⟨r, s, hs, hres, hmin, minima, packet⟩ :=
    sameResidue_core_packet κ τ hk core core' hlt residue same
  let e := rankedRunner κ k core
  let a := e.symm r
  let b := e.symm s
  have ha : e a = r := e.apply_symm_apply _
  have hb : e b = s := e.apply_symm_apply _
  have hab : a < b := by
    rw [← (sortedTail κ k core).lt_iff_lt, ← rankedRunner_spec κ k core a,
      ← rankedRunner_spec κ k core b]
    change tailMin κ k core (e a) < tailMin κ k core (e b)
    rwa [ha, hb]
  let i : Fin k := ⟨a.val, by have := b.isLt; have := Fin.lt_def.mp hab; omega⟩
  have hi : i.castSucc = a := rfl
  obtain ⟨row, hrow, update⟩ :=
    sameResidue_boundedRow_update κ τ hk core core' hlt residue same hmin minima packet
  obtain ⟨addable, counts⟩ := boundedRows_rawColumnTarget_counts κ τ hm hlt.le i row hrow update
  refine ⟨i, addable, boundedRows_eq_rows_of_counts τ core' _ counts, ?_, b, hi ▸ hab, ?_, ?_⟩
  · change ((e i.castSucc).val : ℤ) = residue
    rw [hi, ha, hres]
  · change e b = runner k ((e i.castSucc).val - 1)
    simpa only [hi, ha, hb] using hs
  · rw [rankedRunner_of_packet κ τ core core' hmin minima]
    change e.trans (Equiv.swap r s) = e.trans (Equiv.swap (e i.castSucc) (e b))
    rw [hi, ha, hb]

private theorem degree_rawColumnTarget (m : Multiplicities k) (i : Fin k)
    (ha : columnAddable m i) :
    degree (rawColumnTarget m i) = degree m + 1 := by
  classical
  have update (j : Fin k) :
      rawColumnTarget m i j + (if j.val + 1 = i.val then 1 else 0) =
        m j + (if j = i then 1 else 0) := by
    by_cases hj : j = i
    · subst j
      simp [rawColumnTarget]
    · by_cases hp : j.val + 1 = i.val
      · have hm := ha j hp
        simp only [rawColumnTarget, ite_eq_right hj, ite_eq_left hp, Nat.add_zero]
        omega
      · simp [rawColumnTarget, hj, hp]
  have removed :
      (∑ j : Fin k, if j.val + 1 = i.val then j.val + 1 else 0) = i.val := by
    by_cases hz : i.val = 0
    · simp [hz]
    · let j : Fin k := ⟨i.val - 1, by have hi := i.isLt; omega⟩
      have hj : j.val + 1 = i.val := by change i.val - 1 + 1 = i.val; omega
      rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro a _ hne
        have h : a.val + 1 ≠ i.val := fun h => hne (Fin.ext (by omega))
        simp [h]
      · simp
  have weighted := congrArg (fun f : Fin k → ℕ => ∑ j, (j.val + 1) * f j)
    (funext update)
  simp only [Nat.mul_add, Finset.sum_add_distrib, mul_ite, Nat.mul_one, Nat.mul_zero] at weighted
  rw [removed, Finset.sum_ite_eq'] at weighted
  simp only [Finset.mem_univ, ite_true] at weighted
  change degree (rawColumnTarget m i) + i.val = degree m + (i.val + 1) at weighted
  omega

section SquarefreeCoefficients

open Omega.SquarefreeValues

private def shiftedRow {l : List ℕ} (U : Finset (Fin l.length × Fin l.length))
    (a : Fin l.length) : ℤ :=
  (l.get a : ℤ) + ((U.filter fun p => p.1 = a).card : ℤ) -
    ((U.filter fun p => p.2 = a).card : ℤ)

private theorem sum_shiftedRow {l : List ℕ} (U : Finset (Fin l.length × Fin l.length)) :
    (∑ a, shiftedRow U a) = (l.sum : ℤ) := by
  classical
  have hcard (f : Fin l.length × Fin l.length → Fin l.length) :
      ∑ a, ((U.filter fun p => f p = a).card : ℤ) = (U.card : ℤ) := by
    rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise (fun p _ => Finset.mem_univ (f p))]
  have hs : ∑ a : Fin l.length, l.get a = l.sum := by
    rw [← List.sum_ofFn, List.ofFn_get]
  simp only [shiftedRow, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Nat.cast_sum]
  rw [hs]
  push_cast
  rw [hcard Prod.fst, hcard Prod.snd, add_sub_cancel_right]

private theorem rows_sum (m : Multiplicities k) : (rows m).sum = degree m := by
  have h (l : List (Fin k)) :
      (l.flatMap fun i => List.replicate (m i) (i.val + 1)).sum =
        (l.map fun i => (i.val + 1) * m i).sum := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp [List.sum_append, ih, Nat.mul_comm]
  rw [rows, h, List.map_reverse, List.sum_reverse, degree]
  simp only [List.finRange, List.map_ofFn, List.sum_ofFn, Function.comp_apply]

private theorem rows_sortedGE (m : Multiplicities k) : (rows m).SortedGE := by
  apply List.Pairwise.sortedGE
  rw [rows, List.pairwise_flatMap]
  refine ⟨fun _ _ => List.pairwise_replicate_of_refl, ?_⟩
  rw [List.pairwise_reverse]
  apply (List.pairwise_le_finRange k).imp
  intro a b hab x hx y hy
  rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]
  exact Nat.add_le_add_right hab 1

private theorem rows_split_at_width (m : Multiplicities k) (w : ℕ) :
    let A := (rows m).filter fun p => decide (w ≤ p)
    let B := (rows m).filter fun p => decide (p < w)
    rows m = A ++ B := by
  let A := (rows m).filter fun p => decide (w ≤ p)
  let B := (rows m).filter fun p => decide (p < w)
  change rows m = A ++ B
  have hperm : List.Perm (A ++ B) (rows m) := by
    have hp : (fun p => !decide (w ≤ p)) = (fun p => decide (p < w)) := by
      funext p
      by_cases h : w ≤ p <;> simp [h, Nat.lt_of_not_ge]
    simpa only [hp, A, B] using
      (List.filter_append_perm (fun p => decide (w ≤ p)) (rows m))
  refine List.Perm.eq_of_sortedGE (rows_sortedGE m) ?_ hperm.symm
  apply List.Pairwise.sortedGE
  rw [List.pairwise_append]
  refine ⟨(rows_sortedGE m).pairwise.filter _, (rows_sortedGE m).pairwise.filter _, ?_⟩
  intro a ha b hb
  have ha' : w ≤ a := by simpa [A] using (List.mem_filter.mp ha).2
  have hb' : b < w := by simpa [B] using (List.mem_filter.mp hb).2
  omega

private theorem rows_add_rectangle_split (m : Multiplicities k) (i : Fin k) :
    let w := i.val + 1
    let A := (rows m).filter fun p => decide (w ≤ p)
    let B := (rows m).filter fun p => decide (p < w)
    rows (fun j => m j + rectangle i j) =
      A ++ List.replicate (k - i.val) w ++ B := by
  classical
  let w := i.val + 1
  let A := (rows m).filter fun p => decide (w ≤ p)
  let B := (rows m).filter fun p => decide (p < w)
  let C := List.replicate (k - i.val) w
  change rows (fun j => m j + rectangle i j) = A ++ C ++ B
  have hA (a : ℕ) (ha : a ∈ A) : w ≤ a := of_decide_eq_true (List.mem_filter.mp ha).2
  have hB (b : ℕ) (hb : b ∈ B) : b < w := of_decide_eq_true (List.mem_filter.mp hb).2
  have hC (a : ℕ) (ha : a ∈ C) : a = w := List.eq_of_mem_replicate ha
  have hsorted : (A ++ C ++ B).SortedGE := by
    apply List.Pairwise.sortedGE
    rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨(rows_sortedGE m).pairwise.filter _, List.pairwise_replicate_of_refl, ?_⟩,
      (rows_sortedGE m).pairwise.filter _, ?_⟩
    · intro a ha c hc
      rw [hC c hc]
      exact hA a ha
    · intro a ha b hb
      have hbw := hB b hb
      obtain ha | ha := List.mem_append.mp ha
      · exact hbw.le.trans (hA a ha)
      · rw [hC a ha]
        exact hbw.le
  refine List.Perm.eq_of_sortedGE (rows_sortedGE _) hsorted (List.perm_iff_count.mpr ?_)
  intro p
  have hsplit : rows m = A ++ B := rows_split_at_width m w
  have hold : (rows m).count p = A.count p + B.count p := by
    rw [hsplit, List.count_append]
  simp only [List.count_append]
  have hsum : A.count p + C.count p + B.count p = (rows m).count p + C.count p := by omega
  rw [hsum]
  by_cases hp : 0 < p ∧ p ≤ k
  · let j : Fin k := ⟨p - 1, by omega⟩
    have hj : j.val + 1 = p := by dsimp [j]; omega
    rw [← hj, count_rows, count_rows]
    congr 1
    dsimp only [C, w]
    rw [← rows_rectangle i, count_rows]
  · have hout (m' : Multiplicities k) : p ∉ rows m' := by
      intro hm'
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hm'
      have hval := j.isLt
      have he := List.eq_of_mem_replicate hj
      exact hp ⟨by omega, by omega⟩
    dsimp only [C, w]
    rw [← rows_rectangle i, List.count_eq_zero.mpr (hout _), List.count_eq_zero.mpr (hout _),
      List.count_eq_zero.mpr (hout _), Nat.add_zero]


private def leftRow (A B : List ℕ) (u : Fin A.length) : Fin (A ++ B).length :=
  ⟨u.val, by simp; omega⟩

private def rightRow (A B : List ℕ) (u : Fin B.length) : Fin (A ++ B).length :=
  ⟨A.length + u.val, by simp⟩

@[simp] private theorem get_leftRow (A B : List ℕ) (u : Fin A.length) :
    (A ++ B).get (leftRow A B u) = A.get u :=
  List.getElem_append_left u.isLt

@[simp] private theorem get_rightRow (A B : List ℕ) (u : Fin B.length) :
    (A ++ B).get (rightRow A B u) = B.get u :=
  by
    change (A ++ B)[A.length + u.val] = B[u.val]
    rw [List.getElem_append_right (by omega)]
    congr 1
    omega

@[simp] private theorem get_rectRow (t w : ℕ) (a : Fin (List.replicate t w).length) :
    (List.replicate t w).get a = w :=
  List.eq_of_mem_replicate (List.get_mem _ _)

private def crossThreshold (k : ℕ) (A : List ℕ) (u : Fin A.length) : ℤ :=
  (u.val : ℤ) + k - A.get u - A.length + 1

private theorem crossThreshold_strictMono (k : ℕ) {A : List ℕ} (hA : A.SortedGE) :
    StrictMono (crossThreshold k A) := by
  intro u v huv
  have hvu : A.get v ≤ A.get u := hA.pairwise.rel_get_of_lt huv
  have h : u.val < v.val := huv
  unfold crossThreshold
  omega

private theorem crossThreshold_le_height (k w t : ℕ) {A : List ℕ}
    (hA : ∀ p ∈ A, w ≤ p) (ht : w + t = k + 1) (u : Fin A.length) :
    crossThreshold k A u ≤ (t : ℤ) - 1 := by
  have hw := hA (A.get u) (List.get_mem A u)
  have hu := u.isLt
  unfold crossThreshold
  omega

private noncomputable def incomingRows (k : ℕ) (A : List ℕ) (a : ℕ) : Finset (Fin A.length) :=
  Finset.univ.filter fun u => (a : ℤ) < crossThreshold k A u

private theorem card_incomingRows_lt (k w t : ℕ) {A : List ℕ}
    (hs : A.SortedGE) (hA : ∀ p ∈ A, w ≤ p) (ht : w + t = k + 1) (a : Fin t) :
    (incomingRows k A a.val).card < t - a.val := by
  classical
  have ha := a.isLt
  have hcard :
      (incomingRows k A a.val).card ≤ (Finset.range (t - a.val - 1)).card := by
    apply Finset.card_le_card_of_injOn
      (fun u => (crossThreshold k A u - a.val - 1).toNat)
    · intro u hu
      have hlt : (a.val : ℤ) < crossThreshold k A u :=
        (Finset.mem_filter.mp hu).2
      have hle := crossThreshold_le_height k w t hA ht u
      change (crossThreshold k A u - a.val - 1).toNat ∈ Finset.range _
      apply Finset.mem_range.mpr
      omega
    · intro u hu v hv he
      have hltu : (a.val : ℤ) < crossThreshold k A u :=
        (Finset.mem_filter.mp hu).2
      have hltv : (a.val : ℤ) < crossThreshold k A v :=
        (Finset.mem_filter.mp hv).2
      apply (crossThreshold_strictMono k hs).injective
      change (crossThreshold k A u - a.val - 1).toNat =
        (crossThreshold k A v - a.val - 1).toNat at he
      omega
  rw [Finset.card_range] at hcard
  omega

private theorem raisingPairs_append_cross (k : ℕ) (A B : List ℕ)
    (u : Fin A.length) (b : Fin B.length) :
    (leftRow A B u, rightRow A B b) ∈ raisingPairs k (A ++ B) ↔
      (b.val : ℤ) < crossThreshold k A u := by
  have hu := u.isLt
  simp only [raisingPairs, Finset.mem_filter, Finset.mem_univ, true_and, get_leftRow]
  simp only [Fin.lt_def, leftRow, rightRow, crossThreshold]
  omega

private theorem raisingPairs_rectangle_edges (k w t : ℕ) (A B : List ℕ)
    (ht : w + t = k + 1) (hA : ∀ p ∈ A, w ≤ p) :
    let C := List.replicate t w
    let u₀ := fun u : Fin A.length => leftRow (A ++ C) B (leftRow A C u)
    let a₀ := fun a : Fin C.length => leftRow (A ++ C) B (rightRow A C a)
    let b₀ := fun b : Fin B.length => rightRow (A ++ C) B b
    (∀ u a, (u₀ u, a₀ a) ∈ raisingPairs k (A ++ C ++ B) ↔
      (a.val : ℤ) < crossThreshold k A u) ∧
    (∀ a b, (a₀ a, b₀ b) ∈ raisingPairs k (A ++ C ++ B) ↔ b.val < a.val) ∧
    (∀ u b, (u₀ u, b₀ b) ∉ raisingPairs k (A ++ C ++ B)) ∧
    (∀ a a', (a₀ a, a₀ a') ∈ raisingPairs k (A ++ C ++ B) ↔ a < a') := by
  dsimp only
  simp only [raisingPairs, Finset.mem_filter, Finset.mem_univ, true_and, get_leftRow,
    get_rightRow, get_rectRow]
  simp only [List.length_append, List.length_replicate, Fin.lt_def, leftRow, rightRow,
    crossThreshold]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u a
    have hu := u.isLt
    omega
  · intro a b
    have ha := a.isLt
    simp only [List.length_replicate] at ha
    omega
  · intro u b
    have hu := u.isLt
    have hw := hA (A.get u) (List.get_mem A u)
    omega
  · intro a a'
    have ha' := a'.isLt
    simp only [List.length_replicate] at ha'
    omega


variable (σ : Type*) [Fintype σ] [DecidableEq σ]

private noncomputable def completeAt (z : ℤ) : MvPolynomial σ ℚ :=
  if z < 0 then 0 else MvPolynomial.hsymm σ ℚ z.toNat

private theorem completeAt_hasValue (z : ℤ) :
    HasValue (completeAt σ z) z.toNat (reciprocalFactorial z) := by
  by_cases hz : z < 0
  · simp [completeAt, Omega.RaisingOperatorDeterminant.reciprocalFactorial, hz, HasValue]
  · simpa only [completeAt, Omega.RaisingOperatorDeterminant.reciprocalFactorial,
      ite_eq_right hz] using hasValue_hsymm (σ := σ) z.toNat

private noncomputable def raisingPolynomialRows (k : ℕ) (l : List ℕ) : MvPolynomial σ ℚ := by
  classical
  exact ∑ U ∈ (raisingPairs k l).powerset, MvPolynomial.C ((-1 : ℚ) ^ U.card) *
    ∏ a : Fin l.length, completeAt σ (shiftedRow U a)

/-- Eq. (3) in the finite alphabet, with h₀ = 1 and hᵣ = 0 for r < 0. -/
private noncomputable def sourcePolynomial (m : Multiplicities k) : MvPolynomial σ ℚ :=
  raisingPolynomialRows σ k (rows m)

/-- The ordinary Schur polynomial of the rectangle, in Jacobi–Trudi form. -/
private noncomputable def rectangleSchur (i : Fin k) : MvPolynomial σ ℚ :=
  (Matrix.of fun a b : Fin (k - i.val) =>
    completeAt σ ((i.val : ℤ) + 1 + a.val - b.val)).det

private theorem sourcePolynomial_rectangle (i : Fin k) :
    sourcePolynomial σ (rectangle i) = rectangleSchur σ i := by
  classical
  unfold sourcePolynomial raisingPolynomialRows rectangleSchur
  simp only [map_pow, map_neg, map_one]
  exact rectangle_raising_sum_eq_det i (completeAt σ)

open Omega.RaisingOperatorDeterminant

private def rowEdge (k : ℕ) (l : List ℕ) (a b : Fin l.length) : Prop :=
  a < b ∧ b.val + l.get a ≤ a.val + k

private instance (k : ℕ) (l : List ℕ) : DecidableRel (rowEdge k l) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

private theorem raisingPolynomialRows_eq_exteriorEval
    {α G : Type*} [Fintype α] [AddCommGroup G]
    (k : ℕ) (l : List ℕ) (d : α ≃ Fin l.length) (F : (Fin l.length → ℤ) →+ G)
    (v : α → G) (g : G → MvPolynomial σ ℚ)
    (hv : ∀ a, F (Pi.single (d a) 1) = v a)
    (hg : ∀ δ, g (F δ) = ∏ a : Fin l.length, completeAt σ ((l.get a : ℤ) + δ a)) :
    raisingPolynomialRows σ k l = exteriorEval g
      (rootFactors (fun a b => rowEdge k l (d a) (d b)) v) := by
  classical
  symm
  have he : v = fun a => F (Pi.single (d a) 1) := funext fun a => (hv a).symm
  rw [he, eval_reindexed_rootFactors (rowEdge k l) d F g]
  unfold raisingPolynomialRows
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [hg]
  simp only [map_pow, map_neg, map_one, shiftedRow, add_sub_assoc]

private def appendRowEquiv (A B : List ℕ) :
    Fin A.length ⊕ Fin B.length ≃ Fin (A ++ B).length :=
  finSumFinEquiv.trans (finCongr (List.length_append (as := A) (bs := B)).symm)

@[simp] private theorem appendRowEquiv_inl (A B : List ℕ) (u : Fin A.length) :
    appendRowEquiv A B (.inl u) = leftRow A B u := rfl

@[simp] private theorem appendRowEquiv_inr (A B : List ℕ) (b : Fin B.length) :
    appendRowEquiv A B (.inr b) = rightRow A B b := rfl

private abbrev ExteriorRows (A B : List ℕ) := Fin A.length ⊕ Fin B.length

private def appendedWidth (A B : List ℕ) : ExteriorRows A B → ℕ :=
  Sum.elim A.get B.get

private theorem exteriorEval_append_one {R G ι : Type*} [CommRing R] [AddCommGroup G]
    (s : Finset ι) (x : ι → G) (g : G → R) (f : ℤ → R)
    (hzero : f 0 = 1) (hneg : ∀ z < 0, f z = 0) (p : AddMonoidAlgebra R G) :
    exteriorEval (fun e : G × ℤ => g e.1 * f (1 + e.2))
        (AddMonoidAlgebra.mapDomainRingHom R (AddMonoidHom.inl G ℤ) p *
          ∏ a ∈ s, (1 - exponentMonomial (x a, (-1 : ℤ)))) =
      f 1 * exteriorEval g p -
        ∑ a ∈ s, exteriorEval (fun e => g (e + x a)) p := by
  classical
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq =>
    simp only [map_add, add_mul, mul_add, hp, hq, Finset.sum_add_distrib]
    abel
  | single v c =>
    let C : R →+* AddMonoidAlgebra R (G × ℤ) := AddMonoidAlgebra.singleZeroRingHom
    have hsign (n : ℕ) : (-1 : AddMonoidAlgebra R (G × ℤ)) ^ n =
        AddMonoidAlgebra.single 0 ((-1 : R) ^ n) := by
      change _ = C _
      rw [map_pow, map_neg, map_one]
    change exteriorEval _ (AddMonoidAlgebra.mapDomain (AddMonoidHom.inl G ℤ)
      (AddMonoidAlgebra.single v c) * _) = _
    rw [AddMonoidAlgebra.mapDomain_single, Finset.prod_sub, Finset.mul_sum, map_sum]
    have hfst (U : Finset ι) :
        (∑ a ∈ U, (x a, (-1 : ℤ))).1 = ∑ a ∈ U, x a := by
      change AddMonoidHom.fst G ℤ (∑ a ∈ U, (x a, (-1 : ℤ))) = _
      rw [map_sum]
      rfl
    have hsnd (U : Finset ι) :
        (∑ a ∈ U, (x a, (-1 : ℤ))).2 = -(U.card : ℤ) := by
      change AddMonoidHom.snd G ℤ (∑ a ∈ U, (x a, (-1 : ℤ))) = _
      simp [map_sum, AddMonoidHom.snd, Finset.sum_const]
    simp only [hsign, exponentMonomial, Finset.prod_const_one, AddMonoidAlgebra.prod_single,
      AddMonoidAlgebra.single_mul_single, AddMonoidHom.inl_apply, mul_one,
      exteriorEval, AddMonoidAlgebra.liftNC_single, AddMonoidHom.id_apply,
      Multiplicative.toAdd, Equiv.symm_apply_apply, Prod.fst_add, Prod.snd_add, zero_add,
      hfst, hsnd]
    let term (U : Finset ι) :=
      c * (-1 : R) ^ U.card * (g (v + ∑ a ∈ U, x a) * f (1 - U.card))
    have hsum :
        (∑ U ∈ s.powerset, term U) =
          ∑ U ∈ s.powersetCard 0 ∪ s.powersetCard 1, term U := by
      symm
      apply Finset.sum_subset
      · intro U hU
        rcases Finset.mem_union.mp hU with hU | hU
        · exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hU).1
        · exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hU).1
      · intro U hU hout
        have hcard : 1 < U.card := by
          by_contra! hcard
          have hc : U.card = 0 ∨ U.card = 1 := by omega
          exact hout (Finset.mem_union.mpr (hc.imp
            (fun h => Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hU, h⟩)
            (fun h => Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hU, h⟩)))
        simp [term, hneg _ (by omega : (1 : ℤ) - U.card < 0)]
    change (∑ U ∈ s.powerset, term U) = _
    rw [hsum, Finset.sum_union (Finset.disjoint_powersetCard_of_ne (by decide) s s),
      Finset.powersetCard_zero, Finset.powersetCard_one, Finset.sum_map]
    simp only [term, Finset.sum_singleton, Finset.card_empty, Finset.sum_empty, add_zero,
      Nat.cast_zero, sub_zero, pow_zero, mul_one, Finset.card_singleton, Function.Embedding.coeFn_mk,
      Nat.cast_one, sub_self, hzero, pow_one, mul_neg]
    simp only [neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
    congr 1
    ring

private noncomputable def rowShiftEval (A : List ℕ) (e : Fin A.length → ℤ) :
    MvPolynomial σ ℚ :=
  ∏ a : Fin A.length, completeAt σ ((A.get a : ℤ) + e a)

private noncomputable def rowRaisingProduct (k : ℕ) (A : List ℕ) :
    AddMonoidAlgebra (MvPolynomial σ ℚ) (Fin A.length → ℤ) :=
  rootFactors (rowEdge k A) fun a => Pi.single a 1

private noncomputable def raisingPolynomialRowsShifted (k : ℕ) (A : List ℕ)
    (e : Fin A.length → ℤ) : MvPolynomial σ ℚ :=
  exteriorEval (fun v => rowShiftEval σ A (v + e)) (rowRaisingProduct σ k A)

private theorem raisingPolynomialRowsShifted_zero (k : ℕ) (A : List ℕ) :
    raisingPolynomialRowsShifted σ k A 0 = raisingPolynomialRows σ k A := by
  simp only [raisingPolynomialRowsShifted, add_zero]
  symm
  exact raisingPolynomialRows_eq_exteriorEval σ k A (Equiv.refl _)
    (AddMonoidHom.id _) (fun a => Pi.single a 1) (rowShiftEval σ A)
    (fun _ => rfl) (fun _ => rfl)

/-- The length-one row selects either no incoming root or one incoming root.
All selections of two or more evaluate to zero at the appended coordinate. -/
private theorem raisingPolynomialRows_append_one (k : ℕ) (A : List ℕ) :
    MvPolynomial.hsymm σ ℚ 1 * raisingPolynomialRows σ k A =
      raisingPolynomialRows σ k (A ++ [1]) +
        ∑ a ∈ incomingRows k A 0, raisingPolynomialRowsShifted σ k A (Pi.single a 1) := by
  classical
  let B : List ℕ := [1]
  let : Unique (Fin B.length) := inferInstanceAs (Unique (Fin 1))
  let last : Fin B.length := 0
  let G := Fin A.length → ℤ
  let F : (Fin (A ++ B).length → ℤ) →+ G × ℤ :=
    { toFun := fun e => (fun a => e (leftRow A B a), e (rightRow A B last))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let d := appendRowEquiv A B
  let v : ExteriorRows A B → G × ℤ :=
    Sum.elim (fun a => (Pi.single a 1, 0)) (fun _ => (0, 1))
  let g := rowShiftEval σ A
  let f := completeAt σ
  have hleft (a b : Fin A.length) : leftRow A B a = leftRow A B b ↔ a = b := by
    simpa only [d, appendRowEquiv_inl, Sum.inl.injEq] using
      (d.injective.eq_iff (a := Sum.inl a) (b := Sum.inl b))
  have hmix (a : Fin A.length) (b : Fin B.length) : leftRow A B a ≠ rightRow A B b := by
    intro h
    have h' : d (.inl a) = d (.inr b) := h
    exact Sum.inl_ne_inr (d.injective h')
  have hbasis (a : ExteriorRows A B) : F (Pi.single (d a) 1) = v a := by
    cases a with
    | inl a =>
      apply Prod.ext
      · funext b
        simp only [F, d, v, AddMonoidHom.coe_mk, ZeroHom.coe_mk, appendRowEquiv_inl,
          Sum.elim_inl, Pi.single_apply, hleft]
      · simp [F, d, v, Pi.single_apply, (hmix a last).symm]
    | inr b =>
      have hb : b = last := Subsingleton.elim _ _
      subst b
      apply Prod.ext
      · funext a
        simp [F, d, v, Pi.single_apply, hmix a last]
        rfl
      · simp [F, d, v]
  have heval (e : Fin (A ++ B).length → ℤ) :
      g (F e).1 * f (1 + (F e).2) =
        ∏ a : Fin (A ++ B).length, completeAt σ (((A ++ B).get a : ℤ) + e a) := by
    rw [← d.prod_comp, Fintype.prod_sum_type]
    have hlast (b : Fin B.length) : b = last := Subsingleton.elim _ _
    simp only [g, f, rowShiftEval, d, F, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      appendRowEquiv_inl, appendRowEquiv_inr, get_leftRow, get_rightRow]
    congr 1
    rw [Fintype.prod_unique]
    simp [hlast, B, last]
  have hOld (a b : Fin A.length) :
      rowEdge k (A ++ B) (d (.inl a)) (d (.inl b)) ↔ rowEdge k A a b := by
    simp only [d, appendRowEquiv_inl, rowEdge, get_leftRow, Fin.lt_def]
    rfl
  have hCross (a : Fin A.length) (b : Fin B.length) :
      rowEdge k (A ++ B) (d (.inl a)) (d (.inr b)) ↔ a ∈ incomingRows k A 0 := by
    have hb : b.val = 0 := by have := b.isLt; change b.val < 1 at this; omega
    have ht := raisingPairs_append_cross k A B a b
    simpa [d, rowEdge, raisingPairs, incomingRows, hb] using ht
  have hBack (a : Fin B.length) (b : ExteriorRows A B) :
      ¬ rowEdge k (A ++ B) (d (.inr a)) (d b) := by
    intro h
    have hlt := Fin.lt_def.mp h.1
    cases b with
    | inl b =>
      have hb := b.isLt
      simp only [d, appendRowEquiv_inl, appendRowEquiv_inr, leftRow, rightRow] at hlt
      omega
    | inr b =>
      have hab : a = b := Subsingleton.elim _ _
      simp [hab] at hlt
  have hGraph :
      rootFactors (R := MvPolynomial σ ℚ) (fun a b => rowEdge k (A ++ B) (d a) (d b)) v =
        AddMonoidAlgebra.mapDomainRingHom _ (AddMonoidHom.inl G ℤ) (rowRaisingProduct σ k A) *
          ∏ a ∈ incomingRows k A 0, (1 - exponentMonomial (Pi.single a 1, (-1 : ℤ))) := by
    have hmap (e : G) :
        AddMonoidAlgebra.mapDomainRingHom (MvPolynomial σ ℚ) (AddMonoidHom.inl G ℤ)
          (exponentMonomial e) = exponentMonomial (e, (0 : ℤ)) := by
      exact AddMonoidAlgebra.mapDomain_single
    conv_lhs => unfold rootFactors
    rw [Fintype.prod_sum_type]
    simp only [hBack, ite_false, Finset.prod_const_one, mul_one]
    simp only [Fintype.prod_sum_type, hOld, hCross, v, Sum.elim_inl, Sum.elim_inr,
      Prod.mk_sub_mk, sub_zero, zero_sub, Fintype.prod_unique]
    rw [Finset.prod_mul_distrib]
    congr 1
    · unfold rowRaisingProduct rootFactors
      rw [map_prod]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [map_prod]
      refine Finset.prod_congr rfl fun b _ => ?_
      by_cases h : rowEdge k A a b
      · rw [ite_eq_left h, ite_eq_left h, map_sub, map_one, hmap]
      · rw [ite_eq_right h, ite_eq_right h, map_one]
    · rw [← Finset.prod_filter]
      simp
  have hnew := raisingPolynomialRows_eq_exteriorEval σ k (A ++ B) d F v
    (fun e => g e.1 * f (1 + e.2)) hbasis heval
  have hzero : f 0 = 1 := by simp [f, completeAt]
  have hneg (z : ℤ) (hz : z < 0) : f z = 0 := by simp [f, completeAt, hz]
  have hsplit := exteriorEval_append_one (incomingRows k A 0) (fun a => Pi.single a 1)
    g f hzero hneg (rowRaisingProduct σ k A)
  rw [hGraph, hsplit] at hnew
  have hold : exteriorEval g (rowRaisingProduct σ k A) = raisingPolynomialRows σ k A := by
    simpa only [raisingPolynomialRowsShifted, add_zero] using raisingPolynomialRowsShifted_zero σ k A
  have hone : f 1 = MvPolynomial.hsymm σ ℚ 1 := by simp [f, completeAt]
  rw [hold, hone] at hnew
  change raisingPolynomialRows σ k (A ++ [1]) = _ at hnew
  unfold raisingPolynomialRowsShifted
  rw [hnew]
  abel

private noncomputable def finiteRootProduct {R ι : Type*} [CommRing R] [DecidableEq ι]
    (E : Finset (ι × ι)) : AddMonoidAlgebra R (ι → ℤ) :=
  ∏ p ∈ E, (1 - rootMonomial p)

private noncomputable def evalFiniteRoots {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (f : ℤ → R) (E : Finset (ι × ι)) (v : ι → ℤ) : R :=
  exteriorEval (fun e => ∏ a, f ((v + e) a)) (finiteRootProduct E)

private theorem evalFiniteRoots_erase {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (f : ℤ → R) {E : Finset (ι × ι)} {p : ι × ι} (hp : p ∈ E)
    (v : ι → ℤ) :
    evalFiniteRoots f E v = evalFiniteRoots f (E.erase p) v -
      evalFiniteRoots f (E.erase p) (v + (Pi.single p.1 1 - Pi.single p.2 1)) := by
  classical
  let Q := finiteRootProduct (R := R) (E.erase p)
  let x : ι → ℤ := Pi.single p.1 1 - Pi.single p.2 1
  have hprod : finiteRootProduct (R := R) E = (1 - rootMonomial p) * Q := by
    dsimp only [Q, finiteRootProduct]
    rw [mul_comm, Finset.prod_erase_mul _ _ hp]
  unfold evalFiniteRoots
  rw [hprod, sub_mul, one_mul, map_sub]
  congr 1
  change exteriorEval (fun e => ∏ a, f ((v + e) a))
    (AddMonoidAlgebra.single x 1 * Q) = exteriorEval (fun e => ∏ a, f ((v + x + e) a)) Q
  induction Q using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mul_add, map_add, ha, hb, map_add]
  | single a c =>
    simp only [AddMonoidAlgebra.single_mul_single, one_mul, exteriorEval,
      AddMonoidAlgebra.liftNC_single, AddMonoidHom.id_apply, Multiplicative.toAdd,
      Equiv.symm_apply_apply, add_assoc]

private theorem evalFiniteRoots_reindex {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (f : ℤ → R) (E : Finset (ι × ι)) (s : Equiv.Perm ι)
    (hE : E.map (Equiv.prodCongr s s).toEmbedding = E) (v : ι → ℤ) :
    evalFiniteRoots f E v = evalFiniteRoots f E (v ∘ s) := by
  classical
  let F : (ι → ℤ) →+ (ι → ℤ) :=
    { toFun := fun e => e ∘ s.symm
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hb (a : ι) : F (Pi.single a 1) = Pi.single (s a) 1 := by
    ext b
    change (Pi.single a 1 : ι → ℤ) (s.symm b) = (Pi.single (s a) 1 : ι → ℤ) b
    simp only [Pi.single_apply, s.symm_apply_eq]
  have hMap : AddMonoidAlgebra.mapDomainRingHom R F (finiteRootProduct E) =
      finiteRootProduct (E.map (Equiv.prodCongr s s).toEmbedding) := by
    unfold finiteRootProduct
    rw [map_prod, Finset.prod_map]
    apply Finset.prod_congr rfl
    intro a _
    rw [map_sub, map_one]
    congr 1
    change AddMonoidAlgebra.mapDomain F (AddMonoidAlgebra.single _ 1) =
      AddMonoidAlgebra.single (Pi.single (s a.1) 1 - Pi.single (s a.2) 1) 1
    rw [AddMonoidAlgebra.mapDomain_single, map_sub, hb, hb]
  unfold evalFiniteRoots
  conv_lhs => rw [← hE, ← hMap]
  rw [exteriorEval_mapDomain]
  congr 2
  funext e
  change (∏ a, f (v a + e (s.symm a))) = ∏ a, f (v (s a) + e a)
  rw [← Equiv.prod_comp s (fun a => f (v a + e (s.symm a)))]
  simp only [Equiv.symm_apply_apply]


private theorem evalFiniteRoots_twin {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (f : ℤ → R) (E : Finset (ι × ι)) (a b : ι) (hab : a ≠ b)
    (hp : (a, b) ∈ E)
    (hs : let s := Equiv.swap a b
      (E.erase (a, b)).map (Equiv.prodCongr s s).toEmbedding = E.erase (a, b))
    (v : ι → ℤ) :
    let x : ι → ℤ := Pi.single a 1 - Pi.single b 1
    evalFiniteRoots f E (v ∘ Equiv.swap a b - x) = -evalFiniteRoots f E v := by
  classical
  let s := Equiv.swap a b
  let x : ι → ℤ := Pi.single a 1 - Pi.single b 1
  change evalFiniteRoots f E (v ∘ s - x) = _
  have h (w : ι → ℤ) := evalFiniteRoots_reindex f (E.erase (a, b)) s hs w
  have hx : (v + x) ∘ s = v ∘ s - x := by
    funext c
    by_cases ha : c = a
    · subst c
      simp [s, x, hab, Ne.symm hab, sub_eq_add_neg]
    · by_cases hb : c = b
      · subst c
        simp [s, x, hab, Ne.symm hab, sub_eq_add_neg]
      · simp [s, x, ha, hb, Equiv.swap_apply_of_ne_of_ne]
  rw [evalFiniteRoots_erase f hp, evalFiniteRoots_erase f hp]
  change evalFiniteRoots f _ (v ∘ s - x) - evalFiniteRoots f _ (v ∘ s - x + x) =
    -(evalFiniteRoots f _ v - evalFiniteRoots f _ (v + x))
  rw [sub_add_cancel, ← hx, ← h (v + x), ← h v]
  abel

private theorem evalFiniteRoots_twin_zero {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (f : ℤ → R) (E : Finset (ι × ι)) (a b : ι) (hab : a ≠ b)
    (hp : (a, b) ∈ E)
    (hs : let s := Equiv.swap a b
      (E.erase (a, b)).map (Equiv.prodCongr s s).toEmbedding = E.erase (a, b))
    (v : ι → ℤ) (hv : v a + 1 = v b) : evalFiniteRoots f E v = 0 := by
  classical
  let s := Equiv.swap a b
  let x : ι → ℤ := Pi.single a 1 - Pi.single b 1
  have hx : v ∘ s = v + x := by
    funext c
    by_cases ha : c = a
    · subst c
      simp [s, x, hab, hv]
    · by_cases hb : c = b
      · subst c
        simp [s, x, Ne.symm hab, ← hv]
      · simp [s, x, ha, hb, Equiv.swap_apply_of_ne_of_ne]
  rw [evalFiniteRoots_erase f hp]
  change evalFiniteRoots f _ v - evalFiniteRoots f _ (v + x) = 0
  rw [← hx, ← evalFiniteRoots_reindex f _ s hs v, sub_self]

private noncomputable def incrementedRowRoots (k : ℕ) (A : List ℕ) (b : Fin A.length) :
    Finset (Fin A.length × Fin A.length) :=
  (raisingPairs k A).filter fun p => p.1 ≠ b ∨ p.2.val + A.get p.1 < p.1.val + k

private noncomputable def boundaryInto (k : ℕ) (A : List ℕ) (a : Fin A.length) :
    Finset (Fin A.length × Fin A.length) :=
  (raisingPairs k A).filter fun p => p.2 = a ∧ p.2.val + A.get p.1 = p.1.val + k

private theorem boundaryInto_eq_singleton (k : ℕ) {A : List ℕ} (hs : A.SortedGE)
    {a : Fin A.length} {p : Fin A.length × Fin A.length} (hp : p ∈ boundaryInto k A a) :
    boundaryInto k A a = {p} := by
  classical
  refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hp, fun q hq => ?_⟩
  have h₁ := (Finset.mem_filter.mp hp).2
  have h₂ := (Finset.mem_filter.mp hq).2
  have hsrc : p.1 = q.1 := by
    apply (crossThreshold_strictMono k hs).injective
    unfold crossThreshold
    have ht : p.2.val = q.2.val := congrArg Fin.val (h₁.1.trans h₂.1.symm)
    omega
  exact Prod.ext hsrc.symm (h₂.1.trans h₁.1.symm)

private theorem equalAdjacentRows_symmetric_roots (k : ℕ) (A : List ℕ)
    (a b : Fin A.length) (hab : b.val = a.val + 1) (heq : A.get a = A.get b)
    (hwidth : A.get b < k) :
    let E := incrementedRowRoots k A b \ boundaryInto k A a
    let s := Equiv.swap a b
    (a, b) ∈ E ∧ (E.erase (a, b)).map (Equiv.prodCongr s s).toEmbedding = E.erase (a, b) := by
  classical
  let E := incrementedRowRoots k A b \ boundaryInto k A a
  let s := Equiv.swap a b
  change (a, b) ∈ E ∧ (E.erase (a, b)).map (Equiv.prodCongr s s).toEmbedding = E.erase (a, b)
  have hn : a ≠ b := by intro h; subst b; omega
  have hmem (x y : Fin A.length) :
      (x, y) ∈ E ↔
        x.val < y.val ∧ y.val + A.get x ≤ x.val + k ∧
          (x = b → y.val + A.get x < x.val + k) ∧
          (y = a → y.val + A.get x < x.val + k) := by
    unfold E incrementedRowRoots boundaryInto raisingPairs
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    constructor
    · rintro ⟨⟨⟨hxy, hle⟩, hout⟩, hin⟩
      refine ⟨hxy, hle, ?_, ?_⟩
      · intro hx
        exact hout.resolve_left (not_not_intro hx)
      · intro hy
        have hne : y.val + A.get x ≠ x.val + k := fun h => hin ⟨⟨hxy, hle⟩, hy, h⟩
        omega
    · rintro ⟨hxy, hle, hout, hin⟩
      refine ⟨⟨⟨hxy, hle⟩, or_iff_not_imp_left.mpr (fun h => hout (not_not.mp h))⟩, ?_⟩
      rintro ⟨_, hy, he⟩
      exact (hin hy).ne he
  refine ⟨(hmem a b).mpr ⟨by omega, by omega, by simp [hn], by simp [Ne.symm hn]⟩, ?_⟩
  have hinv (x : Fin A.length) : s (s x) = x := Equiv.swap_apply_self a b x
  have he (x y : Fin A.length) :
      (s x, s y) ∈ E.erase (a, b) ↔ (x, y) ∈ E.erase (a, b) := by
    have aux (x y : Fin A.length) (hx : x ≠ a) (hxb : x ≠ b)
        (hy : y ≠ a) (hyb : y ≠ b) :
        s x = x ∧ s y = y :=
      ⟨Equiv.swap_apply_of_ne_of_ne hx hxb, Equiv.swap_apply_of_ne_of_ne hy hyb⟩
    have hv (x : Fin A.length) (hx : x ≠ a) (hy : x ≠ b) :
        x.val ≠ a.val ∧ x.val ≠ b.val :=
      ⟨fun h => hx (Fin.ext h), fun h => hy (Fin.ext h)⟩
    by_cases hxa : x = a
    · subst x
      by_cases hya : y = a
      · subst y
        simp [s, hmem, hn, Ne.symm hn]
      · by_cases hyb : y = b
        · subst y
          simp [s, hmem, hn, Ne.symm hn]
          omega
        · obtain ⟨ha, hb⟩ := hv y hya hyb
          simp only [s, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hya hyb,
            Finset.mem_erase, hmem, heq]
          simp [hn, Ne.symm hn, hya, hyb]
          omega
    · by_cases hxb : x = b
      · subst x
        by_cases hya : y = a
        · subst y
          simp [s, hmem, hn, Ne.symm hn]
          omega
        · by_cases hyb : y = b
          · subst y
            simp [s, hmem, hn, Ne.symm hn]
          · obtain ⟨ha, hb⟩ := hv y hya hyb
            simp only [s, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hya hyb,
              Finset.mem_erase, hmem, heq]
            simp [hn, Ne.symm hn, hya, hyb]
            omega
      · by_cases hya : y = a
        · subst y
          obtain ⟨ha, hb⟩ := hv x hxa hxb
          simp [s, hmem, hn, Ne.symm hn, hxa, hxb, Equiv.swap_apply_of_ne_of_ne hxa hxb]
          omega
        · by_cases hyb : y = b
          · subst y
            obtain ⟨ha, hb⟩ := hv x hxa hxb
            simp [s, hmem, hn, Ne.symm hn, hxa, hxb, Equiv.swap_apply_of_ne_of_ne hxa hxb]
            omega
          · rw [(aux x y hxa hxb hya hyb).1, (aux x y hxa hxb hya hyb).2]
  ext ⟨x, y⟩
  constructor
  · intro h
    obtain ⟨⟨u, v⟩, huv, hxy⟩ := Finset.mem_map.mp h
    change (s u, s v) = (x, y) at hxy
    rw [← hxy]
    exact (he u v).mpr huv
  · intro h
    exact Finset.mem_map.mpr ⟨(s x, s y), (he x y).mpr h, Prod.ext (hinv x) (hinv y)⟩

private def integerRows (A : List ℕ) (a : Fin A.length) : ℤ := A.get a

/-- Straighten a single increment in the later of two equal adjacent rows.
The earlier incoming boundary determines the new increment. The old outgoing
boundary stays erased and is restored separately along the adjacent-row sequence. -/
private theorem equalAdjacentRows_increment_eval {R : Type*} [CommRing R]
    (f : ℤ → R) (k : ℕ) {A : List ℕ} (hs : A.SortedGE)
    (a b : Fin A.length) (hab : b.val = a.val + 1) (heq : A.get a = A.get b)
    (hwidth : A.get b < k) :
    let E := incrementedRowRoots k A b
    let S := boundaryInto k A a
    let v : Fin A.length → ℤ := integerRows A + Pi.single b 1
    (S = ∅ → evalFiniteRoots f E v = 0) ∧
      ∀ p ∈ S, evalFiniteRoots f E v =
        evalFiniteRoots f (E \ S) (integerRows A + Pi.single p.1 1) := by
  classical
  dsimp only
  let E := incrementedRowRoots k A b
  let S := boundaryInto k A a
  let v : Fin A.length → ℤ := integerRows A + Pi.single b 1
  change (S = ∅ → evalFiniteRoots f E v = 0) ∧
    ∀ p ∈ S, evalFiniteRoots f E v =
      evalFiniteRoots f (E \ S) (integerRows A + Pi.single p.1 1)
  have hne : a ≠ b := by intro h; subst b; omega
  obtain ⟨hroot, hsym⟩ := equalAdjacentRows_symmetric_roots k A a b hab heq hwidth
  have heqz : integerRows A a = integerRows A b := congrArg (fun n : ℕ => (n : ℤ)) heq
  have hv : v a + 1 = v b := by
    simp [v, hne, heqz]
  have hzero := evalFiniteRoots_twin_zero f (E \ S) a b hne hroot hsym v hv
  constructor
  · intro hS
    simpa [hS] using hzero
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    have ht := hp'.2.1
    have hlt : p.1.val < a.val := by
      have he := hp'.1
      simp only [raisingPairs, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at he
      simpa only [ht] using he.1
    have hpa : p.1 ≠ a := by intro he; simp [he] at hlt
    have hpb : p.1 ≠ b := by intro he; simp [he] at hlt; omega
    have hpE : p ∈ E := Finset.mem_filter.mpr ⟨hp'.1, Or.inl hpb⟩
    have hS : S = {p} := boundaryInto_eq_singleton k hs hp
    have hES : E.erase p = E \ S := by rw [hS, Finset.sdiff_singleton_eq_erase]
    rw [evalFiniteRoots_erase f hpE, hES, hzero, zero_sub]
    let w : Fin A.length → ℤ := v + (Pi.single p.1 1 - Pi.single p.2 1)
    have hw := evalFiniteRoots_twin f (E \ S) a b hne hroot hsym w
    rw [← hw]
    congr 1
    funext c
    by_cases ha : c = a
    · subst c
      simp [w, v, ht, hne, heqz, Ne.symm hne, Ne.symm hpb, Ne.symm hpa]
    · by_cases hb : c = b
      · subst c
        simp [w, v, ht, hne, heqz, Ne.symm hne, Ne.symm hpa, Ne.symm hpb]
      · simp [w, v, ht, ha, hb, Equiv.swap_apply_of_ne_of_ne]

private def raisingBoundary (k : ℕ) (A : List ℕ) (b : Fin A.length) : ℕ :=
  b.val + k - A.get b

private theorem incrementedRowRoots_eq_erase (k : ℕ) {A : List ℕ} (b c : Fin A.length)
    (hc : c.val = raisingBoundary k A b) (hw : A.get b < k) :
    incrementedRowRoots k A b = (raisingPairs k A).erase (b, c) := by
  classical
  have hc' : c.val + A.get b = b.val + k := by unfold raisingBoundary at hc; omega
  ext ⟨i, j⟩
  simp only [incrementedRowRoots, Finset.mem_filter, Finset.mem_erase]
  have hmem : (i, j) ∈ raisingPairs k A → j.val + A.get i ≤ i.val + k := by
    simp only [raisingPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact And.right
  constructor
  · rintro ⟨h, hne⟩
    refine ⟨?_, h⟩
    intro he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact hne.elim (fun h => h rfl) (hc'.not_lt)
  · rintro ⟨hne, h⟩
    refine ⟨h, ?_⟩
    by_cases hi : i = b
    · subst i
      have hj : j.val ≠ c.val := fun h => hne (Prod.ext rfl (Fin.ext h))
      exact Or.inr (by have := hmem h; omega)
    · exact Or.inl hi

private theorem equalAdjacentRows_symmetric_of_eq_after (k : ℕ) (A : List ℕ) (a b : Fin A.length)
    (hab : b.val = a.val + 1) (heq : A.get a = A.get b) (hwidth : A.get b < k)
    (E : Finset (Fin A.length × Fin A.length))
    (horder : ∀ p ∈ E, p.1 < p.2)
    (hE : ∀ p : Fin A.length × Fin A.length, a.val ≤ p.2.val →
      (p ∈ E ↔ p ∈ incrementedRowRoots k A b \ boundaryInto k A a)) :
    let s := Equiv.swap a b
    (a, b) ∈ E ∧ (E.erase (a, b)).map (Equiv.prodCongr s s).toEmbedding = E.erase (a, b) := by
  classical
  let E₀ := incrementedRowRoots k A b \ boundaryInto k A a
  let s := Equiv.swap a b
  obtain ⟨hab₀, hsym⟩ := equalAdjacentRows_symmetric_roots k A a b hab heq hwidth
  change (E₀.erase (a, b)).map (Equiv.prodCongr s s).toEmbedding = E₀.erase (a, b) at hsym
  refine ⟨(hE (a, b) (by change a.val ≤ b.val; omega)).mpr hab₀, ?_⟩
  have hinv (x : Fin A.length) : s (s x) = x := Equiv.swap_apply_self a b x
  have hfix (x : Fin A.length) (hx : x.val < a.val) : s x = x := by
    exact Equiv.swap_apply_of_ne_of_ne (by intro h; subst x; omega)
      (by intro h; subst x; omega)
  have htake (p : Fin A.length × Fin A.length) (hp : p ∈ E.erase (a, b)) :
      (s p.1, s p.2) ∈ E.erase (a, b) := by
    by_cases h : a.val ≤ p.2.val
    · have h' : a.val ≤ (s p.2).val := by
        by_contra! hs
        have hf := hfix (s p.2) hs
        rw [hinv] at hf
        have hv := congrArg Fin.val hf
        omega
      have h₀ : p ∈ E₀.erase (a, b) := by
        rw [Finset.mem_erase] at hp ⊢
        exact ⟨hp.1, (hE p h).mp hp.2⟩
      have hs₀ : (s p.1, s p.2) ∈ E₀.erase (a, b) := by
        rw [← hsym]
        exact Finset.mem_map.mpr ⟨p, h₀, rfl⟩
      rw [Finset.mem_erase] at hs₀ ⊢
      exact ⟨hs₀.1, (hE _ h').mpr hs₀.2⟩
    · have hlt : p.1.val < p.2.val := horder p (Finset.mem_of_mem_erase hp)
      simpa only [hfix p.1 (by omega), hfix p.2 (by omega), Prod.mk.eta] using hp
  ext ⟨x, y⟩
  constructor
  · intro hm
    obtain ⟨p, hp, hp'⟩ := Finset.mem_map.mp hm
    change (s p.1, s p.2) = (x, y) at hp'
    rw [← hp']
    exact htake p hp
  · intro hm
    exact Finset.mem_map.mpr ⟨(s x, s y), htake _ hm, Prod.ext (hinv x) (hinv y)⟩

private inductive AdjacentRowSuffix (k : ℕ) (A : List ℕ) :
    Fin A.length → Fin A.length → Prop
  | terminal (a b) (hab : b.val = a.val + 1) (heq : A.get a = A.get b)
      (h : A.length ≤ raisingBoundary k A b) : AdjacentRowSuffix k A a b
  | step (a b c d) (hab : b.val = a.val + 1) (heq : A.get a = A.get b)
      (hc : c.val = raisingBoundary k A b) (h : AdjacentRowSuffix k A c d) :
      AdjacentRowSuffix k A a b

private theorem incrementedRowRoots_eq_of_le_boundary (k : ℕ) {A : List ℕ} (b : Fin A.length)
    (hb : A.length ≤ raisingBoundary k A b) :
    incrementedRowRoots k A b = raisingPairs k A := by
  classical
  ext ⟨i, j⟩
  simp only [incrementedRowRoots, Finset.mem_filter, and_iff_left_iff_imp]
  intro _
  by_cases h : i = b
  · subst i
    exact Or.inr (by have := j.isLt; unfold raisingBoundary at hb; omega)
  · exact Or.inl h

private theorem AdjacentRowSuffix.adjacent {k : ℕ} {A : List ℕ} {a b : Fin A.length}
    (h : AdjacentRowSuffix k A a b) : b.val = a.val + 1 := by
  cases h <;> assumption

/-- The defect vanishes after each outgoing boundary is expanded along the
sequence of adjacent equal rows. Roots strictly above the first pair may vary. -/
private theorem evalFiniteRoots_zero_of_adjacentRowSuffix {R : Type*} [CommRing R]
    (f : ℤ → R) {k : ℕ} {A : List ℕ} (hs : A.SortedGE)
    (hw : ∀ b : Fin A.length, A.get b < k) {a b : Fin A.length}
    (h : AdjacentRowSuffix k A a b) (E : Finset (Fin A.length × Fin A.length))
    (horder : ∀ p ∈ E, p.1 < p.2)
    (hE : ∀ p : Fin A.length × Fin A.length, a.val ≤ p.2.val →
      (p ∈ E ↔ p ∈ raisingPairs k A \ boundaryInto k A a))
    (v : Fin A.length → ℤ) (hv : v a + 1 = v b)
    (hafter : ∀ u : Fin A.length, b.val < u.val → v u = integerRows A u) :
    evalFiniteRoots f E v = 0 := by
  classical
  induction h generalizing E v with
  | terminal a b hab heq ht =>
    have hinc := incrementedRowRoots_eq_of_le_boundary k b ht
    have hn : a ≠ b := fun he => by have := congrArg Fin.val he; omega
    obtain ⟨hroot, hsym⟩ :=
      equalAdjacentRows_symmetric_of_eq_after k A a b hab heq (hw b) E horder
        (fun p hp => by rw [hinc]; exact hE p hp)
    exact evalFiniteRoots_twin_zero f E a b hn hroot hsym v hv
  | step a b c d hab heq hc hcd ih =>
    have hn : a ≠ b := fun he => by have := congrArg Fin.val he; omega
    have hbc : b.val < c.val := by have := hw b; unfold raisingBoundary at hc; omega
    have hac : a.val < c.val := by omega
    have hcd' := hcd.adjacent
    have hroot : (b, c) ∈ raisingPairs k A := by
      simp only [raisingPairs, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      refine ⟨hbc, ?_⟩
      unfold raisingBoundary at hc
      have := hw b
      omega
    have hout : (b, c) ∈ E := by
      apply (hE _ hac.le).mpr
      exact Finset.mem_sdiff.mpr ⟨hroot, fun h =>
        (Nat.ne_of_gt hac) (congrArg Fin.val (Finset.mem_filter.mp h).2.1)⟩
    let P := E.erase (b, c)
    have horder' (p : Fin A.length × Fin A.length) (hp : p ∈ P) : p.1 < p.2 :=
      horder p (Finset.mem_of_mem_erase hp)
    have hE' (p : Fin A.length × Fin A.length) (hp : a.val ≤ p.2.val) :
        p ∈ P ↔ p ∈ incrementedRowRoots k A b \ boundaryInto k A a := by
      rw [incrementedRowRoots_eq_erase k b c hc (hw b)]
      simp only [P, Finset.mem_erase, Finset.mem_sdiff, hE p hp]
      tauto
    obtain ⟨hroot', hsym⟩ :=
      equalAdjacentRows_symmetric_of_eq_after k A a b hab heq (hw b) P horder' hE'
    rw [evalFiniteRoots_erase f hout, evalFiniteRoots_twin_zero f P a b hn hroot' hsym v hv]
    have hroot₀ : (b, c) ∈ boundaryInto k A c := by
      refine Finset.mem_filter.mpr ⟨hroot, rfl, ?_⟩
      change c.val + A.get b = b.val + k
      unfold raisingBoundary at hc
      have := hw b
      omega
    have hB := boundaryInto_eq_singleton k hs hroot₀
    have hP (p : Fin A.length × Fin A.length) (hp : c.val ≤ p.2.val) :
        p ∈ P ↔ p ∈ raisingPairs k A \ boundaryInto k A c := by
      have hp' : a.val ≤ p.2.val := by omega
      have hout' : p ∉ boundaryInto k A a := by
        intro hm
        have he := congrArg Fin.val (Finset.mem_filter.mp hm).2.1
        omega
      simp only [P, Finset.mem_erase, hE p hp', Finset.mem_sdiff, hout', hB,
        Finset.mem_singleton]
      tauto
    let w : Fin A.length → ℤ := v + (Pi.single b 1 - Pi.single c 1)
    have hbd : b ≠ d := fun e => by have := congrArg Fin.val e; omega
    have hbc' : b ≠ c := fun e => by have := congrArg Fin.val e; omega
    have hcd₀ : c ≠ d := fun e => by have := congrArg Fin.val e; omega
    have hd_eq : A.get c = A.get d := by cases hcd <;> assumption
    have hlen : integerRows A c = integerRows A d := congrArg (fun n : ℕ => (n : ℤ)) hd_eq
    have hw0 : w c + 1 = w d := by
      simp [w, Ne.symm hbc', Ne.symm hbd, Ne.symm hcd₀,
        hafter c hbc, hafter d (by omega), hlen]
    have hwafter (u : Fin A.length) (hu : d.val < u.val) : w u = integerRows A u := by
      have hub : u ≠ b := fun e => by have := congrArg Fin.val e; omega
      have huc : u ≠ c := fun e => by have := congrArg Fin.val e; omega
      simp [w, hub, huc, hafter u (by omega)]
    change 0 - evalFiniteRoots f P w = 0
    rw [ih P horder' hP w hw0 hwafter, sub_zero]

private theorem AdjacentRowSuffix.eq_width {k : ℕ} {A : List ℕ} {a b : Fin A.length}
    (h : AdjacentRowSuffix k A a b) : A.get a = A.get b := by
  cases h <;> assumption

private theorem evalFiniteRoots_restore_boundary {R : Type*} [CommRing R]
    (f : ℤ → R) {k : ℕ} {A : List ℕ} (hs : A.SortedGE)
    (hw : ∀ b : Fin A.length, A.get b < k) {a b : Fin A.length}
    (h : AdjacentRowSuffix k A a b) (v : Fin A.length → ℤ)
    (hafter : ∀ u : Fin A.length, b.val < u.val → v u = integerRows A u) :
    evalFiniteRoots f (incrementedRowRoots k A b \ boundaryInto k A a) v =
      evalFiniteRoots f (raisingPairs k A \ boundaryInto k A a) v := by
  classical
  cases h with
  | terminal a b hab heq ht => rw [incrementedRowRoots_eq_of_le_boundary k b ht]
  | step a b c d hab heq hc hcd =>
    let E := raisingPairs k A \ boundaryInto k A a
    have hbc : b.val < c.val := by unfold raisingBoundary at hc; have := hw b; omega
    have hc' : c.val + A.get b = b.val + k := by unfold raisingBoundary at hc; have := hw b; omega
    have hac : a.val < c.val := by omega
    have hd := hcd.adjacent
    have hroot : (b, c) ∈ raisingPairs k A := by
      simp only [raisingPairs, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      exact ⟨hbc, hc'.le⟩
    have hrootB : (b, c) ∈ boundaryInto k A c := Finset.mem_filter.mpr ⟨hroot, rfl, hc'⟩
    have hbnd := boundaryInto_eq_singleton k hs hrootB
    have hp : (b, c) ∈ E := Finset.mem_sdiff.mpr ⟨hroot, fun h =>
      (Nat.ne_of_gt hac) (congrArg Fin.val (Finset.mem_filter.mp h).2.1)⟩
    have hgraph : incrementedRowRoots k A b \ boundaryInto k A a = E.erase (b, c) := by
      rw [incrementedRowRoots_eq_erase k b c hc (hw b)]
      ext q
      simp only [E, Finset.mem_erase, Finset.mem_sdiff]
      tauto
    rw [hgraph, evalFiniteRoots_erase f hp]
    let w : Fin A.length → ℤ := v + (Pi.single b 1 - Pi.single c 1)
    have hout (q : Fin A.length × Fin A.length) (hq : c.val ≤ q.2.val) :
        q ∈ E.erase (b, c) ↔ q ∈ raisingPairs k A \ boundaryInto k A c := by
      have hqa : q ∉ boundaryInto k A a := by
        intro h
        have ht := congrArg Fin.val (Finset.mem_filter.mp h).2.1
        omega
      simp only [E, Finset.mem_erase, Finset.mem_sdiff, hqa, hbnd, Finset.mem_singleton]
      tauto
    have horder (q : Fin A.length × Fin A.length) (hq : q ∈ E.erase (b, c)) :
        q.1 < q.2 := by
      have he := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hq)).1
      exact (Finset.mem_filter.mp he).2.1
    have hneq (u z : Fin A.length) (hu : u.val < z.val) : z ≠ u :=
      fun h => (Nat.ne_of_gt hu) (congrArg Fin.val h)
    have hlen : integerRows A c = integerRows A d :=
      congrArg (fun n : ℕ => (n : ℤ)) hcd.eq_width
    have hv : w c + 1 = w d := by
      simp [w, hneq b c hbc, hneq b d (by omega), hneq c d (by omega),
        hafter c hbc, hafter d (by omega), hlen]
    have hv' (u : Fin A.length) (hu : d.val < u.val) : w u = integerRows A u := by
      simp [w, hneq b u (by omega), hneq c u (by omega), hafter u (by omega)]
    rw [evalFiniteRoots_zero_of_adjacentRowSuffix f hs hw hcd _ horder hout w hv hv', sub_zero]

private theorem evalFiniteRoots_incremented_of_adjacentRowSuffix {R : Type*} [CommRing R]
    (f : ℤ → R) {k : ℕ} {A : List ℕ} (hs : A.SortedGE)
    (hw : ∀ b : Fin A.length, A.get b < k) {a b : Fin A.length} (h : AdjacentRowSuffix k A a b) :
    let Y := fun c => evalFiniteRoots f (incrementedRowRoots k A c) (integerRows A + Pi.single c 1)
    (boundaryInto k A a = ∅ → Y b = 0) ∧ ∀ p ∈ boundaryInto k A a, Y b = Y p.1 := by
  classical
  dsimp only
  obtain ⟨hzero, hstep⟩ := equalAdjacentRows_increment_eval f k hs a b h.adjacent h.eq_width (hw b)
  refine ⟨hzero, fun p hp => ?_⟩
  have ht := (Finset.mem_filter.mp hp).2.1
  have he := (Finset.mem_filter.mp hp).2.2
  have hbnd : p.2.val = raisingBoundary k A p.1 := by unfold raisingBoundary; omega
  have ha : p.1.val < a.val := by
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
    simpa only [ht] using Fin.lt_def.mp hlt
  rw [hstep p hp, evalFiniteRoots_restore_boundary f hs hw h]
  · rw [boundaryInto_eq_singleton k hs hp, Finset.sdiff_singleton_eq_erase,
      incrementedRowRoots_eq_erase k p.1 p.2 hbnd (hw p.1)]
  · intro u hu
    have hne : u ≠ p.1 := fun h' => by have := congrArg Fin.val h'; have := h.adjacent; omega
    simp [hne]

omit [Fintype σ] [DecidableEq σ] in
private theorem rowRaisingProduct_eq_finiteRootProduct (k : ℕ) (A : List ℕ) :
    rowRaisingProduct σ k A = finiteRootProduct (raisingPairs k A) := by
  classical
  unfold rowRaisingProduct rootFactors finiteRootProduct raisingPairs
  rw [Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
  rfl

private theorem raisingPolynomialRowsShifted_eq_evalFiniteRoots (k : ℕ) (A : List ℕ)
    (v : Fin A.length → ℤ) :
    raisingPolynomialRowsShifted σ k A v =
      evalFiniteRoots (completeAt σ) (raisingPairs k A) (integerRows A + v) := by
  rw [raisingPolynomialRowsShifted, evalFiniteRoots, rowRaisingProduct_eq_finiteRootProduct]
  congr 2
  funext e
  unfold rowShiftEval
  refine Finset.prod_congr rfl fun a _ => ?_
  change completeAt σ (integerRows A a + (e a + v a)) =
    completeAt σ (integerRows A a + v a + e a)
  rw [add_comm (e a), add_assoc]

private theorem incrementedRowRoots_eq_of_incoming (k : ℕ) (A : List ℕ)
    {a : Fin A.length} (ha : a ∈ incomingRows k A 0) :
    incrementedRowRoots k A a = raisingPairs k A := by
  classical
  have ht : (A.length : ℤ) + A.get a ≤ a.val + k := by
    have h := (Finset.mem_filter.mp ha).2
    unfold crossThreshold at h
    omega
  ext ⟨u, v⟩
  simp only [incrementedRowRoots, Finset.mem_filter, and_iff_left_iff_imp]
  intro _
  by_cases he : u = a
  · subst u
    exact Or.inr (by have := v.isLt; omega)
  · exact Or.inl he

private theorem raisingPolynomialRows_append_one_eq_incrementedRowRoots (k : ℕ) (A : List ℕ) :
    MvPolynomial.hsymm σ ℚ 1 * raisingPolynomialRows σ k A =
      raisingPolynomialRows σ k (A ++ [1]) +
        ∑ a ∈ incomingRows k A 0,
          evalFiniteRoots (completeAt σ) (incrementedRowRoots k A a)
            (integerRows A + Pi.single a 1) := by
  rw [raisingPolynomialRows_append_one]
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [raisingPolynomialRowsShifted_eq_evalFiniteRoots,
    incrementedRowRoots_eq_of_incoming k A ha]

private def rectangleRowsEquiv (A B : List ℕ) (t w : ℕ) :
    (Fin A.length ⊕ Fin t) ⊕ Fin B.length ≃ Fin (A ++ List.replicate t w ++ B).length :=
  (Equiv.sumCongr (Equiv.sumCongr (Equiv.refl _) (finCongr (List.length_replicate).symm))
      (Equiv.refl _)).trans
    ((Equiv.sumCongr (appendRowEquiv A (List.replicate t w)) (Equiv.refl _)).trans
      (appendRowEquiv (A ++ List.replicate t w) B))

private def outsideRect {A B : List ℕ} {t : ℕ} :
    ExteriorRows A B → (Fin A.length ⊕ Fin t) ⊕ Fin B.length :=
  Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr

private def insideRect {A B : List ℕ} {t : ℕ} :
    Fin t → (Fin A.length ⊕ Fin t) ⊕ Fin B.length :=
  Sum.inl ∘ Sum.inr

private def rectangleShift (A B : List ℕ) (t w : ℕ) :
    (Fin (A ++ List.replicate t w ++ B).length → ℤ) →+
      (ExteriorRows A B → ℤ) × (Fin t → ℤ) where
  toFun δ :=
    (fun u => δ (rectangleRowsEquiv A B t w (outsideRect u)),
      fun a => δ (rectangleRowsEquiv A B t w (insideRect a)))
  map_zero' := rfl
  map_add' _ _ := rfl

private abbrev TopVertex (A B : List ℕ) (u : Fin A.length) : ExteriorRows A B → ℤ :=
  Pi.single (.inl u) 1

private abbrev BottomVertex (A B : List ℕ) (b : Fin B.length) : ExteriorRows A B → ℤ :=
  Pi.single (.inr b) 1

open Omega.RaisingOperatorDeterminant in
private def rectangleVertex (A B : List ℕ) (t : ℕ) :
    (Fin A.length ⊕ Fin t) ⊕ Fin B.length → (ExteriorRows A B → ℤ) × (Fin t → ℤ) :=
  Sum.elim (Sum.elim (fun u => exteriorInsert _ t (TopVertex A B u))
    (fun a => (0, Pi.single a 1))) (fun b => exteriorInsert _ t (BottomVertex A B b))

private theorem rectangleShift_single (A B : List ℕ) (t w : ℕ)
    (u : (Fin A.length ⊕ Fin t) ⊕ Fin B.length) :
    rectangleShift A B t w (Pi.single (rectangleRowsEquiv A B t w u) 1) =
      rectangleVertex A B t u := by
  classical
  have he (x y : (Fin A.length ⊕ Fin t) ⊕ Fin B.length) :
      rectangleRowsEquiv A B t w x = rectangleRowsEquiv A B t w y ↔ x = y :=
    (rectangleRowsEquiv A B t w).injective.eq_iff
  cases u with
  | inl u =>
    cases u with
    | inl u =>
      apply Prod.ext
      · funext v
        cases v <;> simp [rectangleShift, rectangleVertex, exteriorInsert, outsideRect,
          Pi.single_apply, he]
      · funext a
        simp [rectangleShift, rectangleVertex, exteriorInsert, insideRect, Pi.single_apply, he]
    | inr a =>
      apply Prod.ext
      · funext u
        cases u <;> simp [rectangleShift, rectangleVertex, exteriorInsert, outsideRect,
          Pi.single_apply, he]
      · funext b
        simp [rectangleShift, rectangleVertex, insideRect, Pi.single_apply, he]
  | inr b =>
    apply Prod.ext
    · funext u
      cases u <;> simp [rectangleShift, rectangleVertex, exteriorInsert, outsideRect,
        Pi.single_apply, he]
    · funext a
      simp [rectangleShift, rectangleVertex, exteriorInsert, insideRect, Pi.single_apply, he]

private noncomputable def outsideEval (A B : List ℕ) (δ : ExteriorRows A B → ℤ) : MvPolynomial σ ℚ :=
  ∏ a : ExteriorRows A B, completeAt σ ((appendedWidth A B a : ℤ) + δ a)

private theorem rectangleEval_eq (A B : List ℕ) (w t : ℕ)
    (δ : Fin (A ++ List.replicate t w ++ B).length → ℤ) :
    jointEval (outsideEval σ A B) (completeAt σ) w (rectangleShift A B t w δ) =
      ∏ a : Fin (A ++ List.replicate t w ++ B).length,
        completeAt σ (((A ++ List.replicate t w ++ B).get a : ℤ) + δ a) := by
  rw [← (rectangleRowsEquiv A B t w).prod_comp]
  simp only [jointEval, outsideEval, Fintype.prod_sum_type, rectangleShift,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, rectangleRowsEquiv, Equiv.trans_apply,
    Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply, outsideRect, insideRect, Function.comp_apply,
    appendedWidth, Sum.elim_inl, Sum.elim_inr, appendRowEquiv_inl, appendRowEquiv_inr,
    get_leftRow, get_rightRow, get_rectRow]
  ac_rfl


private def bottomShift (A B : List ℕ) (j : ℕ) : Option (ExteriorRows A B → ℤ) :=
  if hj : j < B.length then some (-BottomVertex A B ⟨j, hj⟩) else none

private noncomputable def outsideInternalProduct (k : ℕ) (A B : List ℕ) :
    AddMonoidAlgebra (MvPolynomial σ ℚ) (ExteriorRows A B → ℤ) :=
  rootFactors (rowEdge k A) (TopVertex A B) *
    rootFactors (rowEdge k B) (BottomVertex A B)

private theorem prod_two_ranges_swap {M : Type*} [CommMonoid M]
    (u v : ℕ) (F : ℕ → M) :
    (∏ i : Fin u, if i.val < v then F i.val else 1) =
      ∏ i ∈ Finset.range v, if i < u then F i else 1 := by
  rw [Fin.prod_univ_eq_prod_range (fun j => if j < v then F j else 1)]
  simp_rw [← Finset.prod_filter]
  congr 1
  ext i
  simp [and_comm]

private theorem rectangleRowsEquiv_top (A B : List ℕ) (t w : ℕ) (u : Fin A.length) :
    rectangleRowsEquiv A B t w (.inl (.inl u)) =
      leftRow (A ++ List.replicate t w) B (leftRow A (List.replicate t w) u) := rfl

private theorem rectangleRowsEquiv_middle (A B : List ℕ) (t w : ℕ) (u : Fin t) :
    rectangleRowsEquiv A B t w (.inl (.inr u)) =
      leftRow (A ++ List.replicate t w) B (rightRow A (List.replicate t w)
        ((finCongr (List.length_replicate).symm) u)) := rfl

private theorem rectangleRowsEquiv_bottom (A B : List ℕ) (t w : ℕ) (u : Fin B.length) :
    rectangleRowsEquiv A B t w (.inr u) =
      rightRow (A ++ List.replicate t w) B u := rfl

omit [Fintype σ] [DecidableEq σ] in
private theorem oldRectangleProducts (k w t : ℕ) (A B : List ℕ)
    (hA : ∀ p ∈ A, w ≤ p) (ht : w + t = k + 1) :
    rootFactors (R := MvPolynomial σ ℚ)
        (fun a b => rowEdge k (A ++ B) (appendRowEquiv A B a) (appendRowEquiv A B b))
        (fun a => Pi.single a 1) =
      outsideInternalProduct σ k A B *
        ∏ a : Fin t, ∏ u ∈ incomingRows k A a.val,
          (1 - exponentMonomial (TopVertex A B u) * optionalMonomial (bottomShift A B a.val)) := by
  classical
  have hc (u : Fin A.length) (b : Fin B.length) :
      rowEdge k (A ++ B) (leftRow A B u) (rightRow A B b) ↔
        (b.val : ℤ) < crossThreshold k A u := by
    simpa only [rowEdge, raisingPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      using raisingPairs_append_cross k A B u b
  have ha (u v : Fin A.length) :
      rowEdge k (A ++ B) (leftRow A B u) (leftRow A B v) ↔ rowEdge k A u v := by
    simp only [rowEdge, get_leftRow]
    simp only [Fin.lt_def, leftRow]
  have hb (u v : Fin B.length) :
      rowEdge k (A ++ B) (rightRow A B u) (rightRow A B v) ↔ rowEdge k B u v := by
    simp only [rowEdge, get_rightRow]
    simp only [Fin.lt_def, rightRow]
    omega
  have hn (u : Fin B.length) (v : Fin A.length) :
      ¬rowEdge k (A ++ B) (rightRow A B u) (leftRow A B v) := by
    have hv := v.isLt
    simp only [rowEdge, Fin.lt_def, rightRow, leftRow]
    omega
  have hx :
      (∏ u : Fin A.length, ∏ b : Fin B.length,
        if (b.val : ℤ) < crossThreshold k A u then
          (1 - exponentMonomial (R := MvPolynomial σ ℚ)
            (TopVertex A B u - BottomVertex A B b)) else 1) =
        ∏ a : Fin t, ∏ u ∈ incomingRows k A a.val,
          (1 - exponentMonomial (TopVertex A B u) * optionalMonomial (bottomShift A B a.val)) := by
    simp only [incomingRows, Finset.prod_filter]
    conv_rhs => rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun u _ => ?_
    let F (a : ℕ) : AddMonoidAlgebra (MvPolynomial σ ℚ) (ExteriorRows A B → ℤ) :=
      if (a : ℤ) < crossThreshold k A u then
        1 - exponentMonomial (TopVertex A B u) * optionalMonomial (bottomShift A B a) else 1
    have hcap := crossThreshold_le_height k w t hA ht u
    have hleft :
        (∏ b : Fin B.length, if (b.val : ℤ) < crossThreshold k A u then
          (1 - exponentMonomial (R := MvPolynomial σ ℚ)
            (TopVertex A B u - BottomVertex A B b)) else 1) =
          ∏ b : Fin B.length, if b.val < t then F b.val else 1 := by
      refine Finset.prod_congr rfl fun b _ => ?_
      by_cases h₁ : b.val < t
      · simp [F, bottomShift, b.isLt, h₁, optionalMonomial, exponentMonomial,
          AddMonoidAlgebra.single_mul_single, sub_eq_add_neg]
      · have h₂ : ¬(b.val : ℤ) < crossThreshold k A u := by omega
        simp [h₁, h₂]
    rw [hleft, prod_two_ranges_swap]
    rw [Fin.prod_univ_eq_prod_range F]
    refine Finset.prod_congr rfl fun a _ => ?_
    by_cases h₁ : a < B.length
    · simp [F, h₁]
    · simp [F, h₁, bottomShift, optionalMonomial]
  simp only [rootFactors, Fintype.prod_sum_type, appendRowEquiv_inl, appendRowEquiv_inr,
    ha, hb, hc, hn, ite_false, Finset.prod_const_one, Finset.prod_mul_distrib]
  change _ = outsideInternalProduct σ k A B * _
  rw [← hx]
  unfold outsideInternalProduct rootFactors
  ac_rfl


private theorem finCongr_value {m n : ℕ} (h : m = n) (a : Fin m) :
    (finCongr h a).val = a.val := rfl

omit [Fintype σ] [DecidableEq σ] in
private theorem newRectangleProducts (k w t : ℕ) (A B : List ℕ)
    (hA : ∀ p ∈ A, w ≤ p) (ht : w + t = k + 1) :
    let l := A ++ List.replicate t w ++ B
    let d := rectangleRowsEquiv A B t w
    rootFactors (R := MvPolynomial σ ℚ) (fun a b => rowEdge k l (d a) (d b))
        (rectangleVertex A B t) =
      AddMonoidAlgebra.mapDomainRingHom (MvPolynomial σ ℚ)
        (exteriorInsert (ExteriorRows A B → ℤ) t) (outsideInternalProduct σ k A B) *
        (jointCrossProduct (fun a : Fin t => incomingRows k A a.val)
          (TopVertex A B) (bottomShift A B) * blockRootProduct (MvPolynomial σ ℚ) _ t) := by
  classical
  let C := List.replicate t w
  let L := A ++ C ++ B
  let d := rectangleRowsEquiv A B t w
  let v := rectangleVertex A B t
  change rootFactors (fun a b => rowEdge k L (d a) (d b)) v = _
  have hAA (u u' : Fin A.length) :
      rowEdge k L (d (.inl (.inl u))) (d (.inl (.inl u'))) ↔ rowEdge k A u u' := by
    simp only [L, C, d, rectangleRowsEquiv_top, rowEdge, get_leftRow]
    simp only [Fin.lt_def, leftRow]
  have hBB (b b' : Fin B.length) :
      rowEdge k L (d (.inr b)) (d (.inr b')) ↔ rowEdge k B b b' := by
    simp only [L, C, d, rectangleRowsEquiv_bottom, rowEdge, get_rightRow]
    simp only [Fin.lt_def, rightRow]
    omega
  have hAM (u : Fin A.length) (a : Fin t) :
      rowEdge k L (d (.inl (.inl u))) (d (.inl (.inr a))) ↔
        (a.val : ℤ) < crossThreshold k A u := by
    simpa only [L, C, d, rectangleRowsEquiv_top, rectangleRowsEquiv_middle,
      rowEdge, raisingPairs, Finset.mem_filter, Finset.mem_univ, true_and, finCongr_value]
      using (raisingPairs_rectangle_edges k w t A B ht hA).1 u
        ((finCongr (List.length_replicate).symm) a)
  have hMB (a : Fin t) (b : Fin B.length) :
      rowEdge k L (d (.inl (.inr a))) (d (.inr b)) ↔ b.val < a.val := by
    simpa only [L, C, d, rectangleRowsEquiv_middle, rectangleRowsEquiv_bottom,
      rowEdge, raisingPairs, Finset.mem_filter, Finset.mem_univ, true_and, finCongr_value]
      using (raisingPairs_rectangle_edges k w t A B ht hA).2.1
        ((finCongr (List.length_replicate).symm) a) b
  have hMM (a a' : Fin t) :
      rowEdge k L (d (.inl (.inr a))) (d (.inl (.inr a'))) ↔ a < a' := by
    simpa only [L, C, d, rectangleRowsEquiv_middle, rowEdge, raisingPairs,
      Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, finCongr_value]
      using (raisingPairs_rectangle_edges k w t A B ht hA).2.2.2
        ((finCongr (List.length_replicate).symm) a)
        ((finCongr (List.length_replicate).symm) a')
  have hAB (u : Fin A.length) (b : Fin B.length) :
      ¬rowEdge k L (d (.inl (.inl u))) (d (.inr b)) := by
    simpa only [L, C, d, rectangleRowsEquiv_top, rectangleRowsEquiv_bottom,
      rowEdge, raisingPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      using (raisingPairs_rectangle_edges k w t A B ht hA).2.2.1 u b
  have hMA (a : Fin t) (u : Fin A.length) :
      ¬rowEdge k L (d (.inl (.inr a))) (d (.inl (.inl u))) := by
    have hu := u.isLt
    simp only [L, C, d, rectangleRowsEquiv_middle, rectangleRowsEquiv_top, rowEdge,
      Fin.lt_def, leftRow, rightRow, finCongr_value]
    omega
  have hBA (b : Fin B.length) (u : Fin A.length) :
      ¬rowEdge k L (d (.inr b)) (d (.inl (.inl u))) := by
    have hu := u.isLt
    simp only [L, C, d, rectangleRowsEquiv_bottom, rectangleRowsEquiv_top, rowEdge,
      Fin.lt_def, leftRow, rightRow, List.length_append, List.length_replicate]
    omega
  have hBM (b : Fin B.length) (a : Fin t) :
      ¬rowEdge k L (d (.inr b)) (d (.inl (.inr a))) := by
    have ha := a.isLt
    simp only [L, C, d, rectangleRowsEquiv_bottom, rectangleRowsEquiv_middle, rowEdge,
      Fin.lt_def, leftRow, rightRow, finCongr_value, List.length_append, List.length_replicate]
    omega
  have hExt (e : ExteriorRows A B → ℤ) :
      AddMonoidAlgebra.mapDomainRingHom (MvPolynomial σ ℚ)
          (exteriorInsert (ExteriorRows A B → ℤ) t) (exponentMonomial e) =
        exponentMonomial (exteriorInsert (ExteriorRows A B → ℤ) t e) := by
    change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single _ 1) = _
    rw [AddMonoidAlgebra.mapDomain_single]
    rfl
  have hMapped (p : Prop) [Decidable p] (e : ExteriorRows A B → ℤ) :
      AddMonoidAlgebra.mapDomainRingHom (MvPolynomial σ ℚ)
          (exteriorInsert (ExteriorRows A B → ℤ) t)
          (if p then 1 - exponentMonomial e else 1) =
        (if p then 1 - exponentMonomial (exteriorInsert (ExteriorRows A B → ℤ) t e) else 1) := by
    by_cases hp : p
    · simp only [ite_eq_left hp, map_sub, map_one, hExt]
    · simp only [ite_eq_right hp, map_one]
  have hCrossIn (a : Fin t) (u : Fin A.length) :
      v (.inl (.inl u)) - v (.inl (.inr a)) = (TopVertex A B u, -Pi.single a 1) := by
    change (TopVertex A B u, 0) - (0, Pi.single a 1) = _
    simp [Prod.mk_sub_mk]
  have hCrossOut (a : Fin t) (b : Fin B.length) :
      v (.inl (.inr a)) - v (.inr b) = (-BottomVertex A B b, Pi.single a 1) := by
    change (0, Pi.single a 1) - (BottomVertex A B b, 0) = _
    simp [Prod.mk_sub_mk]
  have hBlock (a a' : Fin t) :
      v (.inl (.inr a)) - v (.inl (.inr a')) = (0, Pi.single a 1 - Pi.single a' 1) := by
    change (0, Pi.single a 1) - (0, Pi.single a' 1) = _
    simp [Prod.mk_sub_mk]
  have hTop (u u' : Fin A.length) :
      v (.inl (.inl u)) - v (.inl (.inl u')) =
        exteriorInsert _ t (TopVertex A B u - TopVertex A B u') :=
    (map_sub (exteriorInsert (ExteriorRows A B → ℤ) t) _ _).symm
  have hBottom (b b' : Fin B.length) :
      v (.inr b) - v (.inr b') =
        exteriorInsert _ t (BottomVertex A B b - BottomVertex A B b') :=
    (map_sub (exteriorInsert (ExteriorRows A B → ℤ) t) _ _).symm
  have hOutgoing (a : Fin t) :
      (∏ b : Fin B.length, if b.val < a.val then
        (1 - exponentMonomial (R := MvPolynomial σ ℚ) (-BottomVertex A B b, Pi.single a 1))
        else 1) = ∏ j ∈ Finset.range a.val,
          (1 - optionalMonomial ((bottomShift A B j).map
            fun e => (e, (Pi.single a 1 : Fin t → ℤ)))) := by
    let F (j : ℕ) : AddMonoidAlgebra (MvPolynomial σ ℚ)
        ((ExteriorRows A B → ℤ) × (Fin t → ℤ)) :=
      1 - optionalMonomial ((bottomShift A B j).map fun e => (e, Pi.single a 1))
    have hm (b : Fin B.length) :
        (1 - exponentMonomial (R := MvPolynomial σ ℚ) (-BottomVertex A B b, Pi.single a 1)) =
          F b.val := by simp [F, bottomShift, b.isLt, optionalMonomial]
    simp_rw [hm]
    rw [prod_two_ranges_swap]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j < B.length <;> simp [F, hj, bottomShift, optionalMonomial]
  simp only [rootFactors, Fintype.prod_sum_type, hAA, hBB, hAM, hMB, hMM, hAB, hMA, hBA, hBM,
    ite_false, Finset.prod_const_one, mul_one, one_mul, Finset.prod_mul_distrib,
    hCrossIn, hCrossOut, hBlock, hTop, hBottom]
  unfold outsideInternalProduct rootFactors jointCrossProduct blockRootProduct
  simp only [map_mul, map_prod, hMapped, incomingRows, Finset.prod_filter,
    upperPairs, Fintype.prod_prod_type, Finset.prod_mul_distrib]
  simp_rw [← hOutgoing]
  have hc :
      (∏ u : Fin A.length, ∏ a : Fin t, if (a.val : ℤ) < crossThreshold k A u then
        1 - exponentMonomial (R := MvPolynomial σ ℚ) (TopVertex A B u, -(Pi.single a 1 : Fin t → ℤ)) else 1) =
      ∏ a : Fin t, ∏ u : Fin A.length, if (a.val : ℤ) < crossThreshold k A u then
        1 - exponentMonomial (R := MvPolynomial σ ℚ) (TopVertex A B u, -(Pi.single a 1 : Fin t → ℤ)) else 1 :=
    Finset.prod_comm
  rw [hc]
  let e := exteriorInsert (ExteriorRows A B → ℤ) t
  let R := MvPolynomial σ ℚ
  generalize (∏ u : Fin A.length, ∏ u' : Fin A.length, if rowEdge k A u u' then
    (1 - exponentMonomial (R := R) (e (TopVertex A B u - TopVertex A B u'))) else 1) = P
  generalize (∏ b : Fin B.length, ∏ b' : Fin B.length, if rowEdge k B b b' then
    (1 - exponentMonomial (R := R) (e (BottomVertex A B b - BottomVertex A B b'))) else 1) = Q
  generalize (∏ a : Fin t, ∏ u : Fin A.length, if (a.val : ℤ) < crossThreshold k A u then
    (1 - exponentMonomial (R := R) (TopVertex A B u, -(Pi.single a 1 : Fin t → ℤ))) else 1) = X
  generalize (∏ a : Fin t, ∏ b : Fin B.length, if b.val < a.val then
    (1 - exponentMonomial (R := R) (-BottomVertex A B b, (Pi.single a 1 : Fin t → ℤ))) else 1) = Y
  generalize (∏ a : Fin t, ∏ a' : Fin t, if a < a' then
    (1 - exponentMonomial (R := R) ((0 : ExteriorRows A B → ℤ),
      (Pi.single a 1 - Pi.single a' 1 : Fin t → ℤ))) else 1) = Z
  ac_rfl


private theorem raisingPolynomialRows_insert_rectangle (k w t : ℕ) (A B : List ℕ)
    (hA : ∀ p ∈ A, w ≤ p) (hSorted : A.SortedGE) (ht : w + t = k + 1) :
    raisingPolynomialRows σ k (A ++ List.replicate t w ++ B) =
      raisingPolynomialRows σ k (A ++ B) *
        (Matrix.of fun a b : Fin t => completeAt σ ((w : ℤ) + b.val - a.val)).det := by
  classical
  let F : (Fin (A ++ B).length → ℤ) →+ (ExteriorRows A B → ℤ) :=
    { toFun := fun δ a => δ (appendRowEquiv A B a)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hBasis (a : ExteriorRows A B) : F (Pi.single (appendRowEquiv A B a) 1) = Pi.single a 1 := by
    funext b
    have h := (appendRowEquiv A B).injective.eq_iff (a := b) (b := a)
    simp only [F, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.single_apply, h]
  have hOldEval (δ : Fin (A ++ B).length → ℤ) :
      outsideEval σ A B (F δ) =
        ∏ a : Fin (A ++ B).length, completeAt σ (((A ++ B).get a : ℤ) + δ a) := by
    rw [← (appendRowEquiv A B).prod_comp]
    apply Finset.prod_congr rfl
    intro a _
    cases a <;> simp only [appendedWidth, F, Sum.elim_inl, Sum.elim_inr,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, appendRowEquiv_inl, appendRowEquiv_inr,
      get_leftRow, get_rightRow]
  have hOld := raisingPolynomialRows_eq_exteriorEval σ k (A ++ B) (appendRowEquiv A B)
    F (fun a => Pi.single a 1) (outsideEval σ A B) hBasis hOldEval
  have hNew := raisingPolynomialRows_eq_exteriorEval σ k (A ++ List.replicate t w ++ B)
    (rectangleRowsEquiv A B t w) (rectangleShift A B t w) (rectangleVertex A B t)
    (jointEval (outsideEval σ A B) (completeAt σ) w)
    (rectangleShift_single A B t w) (rectangleEval_eq σ A B w t)
  rw [hNew]
  have hGraph := newRectangleProducts σ k w t A B hA ht
  change rootFactors _ _ = _ at hGraph
  rw [hGraph, eval_exterior_mul_jointRectangle _
    (TopVertex A B) (bottomShift A B) (card_incomingRows_lt k w t hSorted hA ht)]
  rw [← oldRectangleProducts σ k w t A B hA ht, ← hOld]

private theorem sourcePolynomial_add_rectangle (m : Multiplicities k) (i : Fin k) :
    sourcePolynomial σ (fun j => m j + rectangle i j) =
      sourcePolynomial σ m * rectangleSchur σ i := by
  let w := i.val + 1
  let t := k - i.val
  let A := (rows m).filter fun p => decide (w ≤ p)
  let B := (rows m).filter fun p => decide (p < w)
  have hA (p : ℕ) (hp : p ∈ A) : w ≤ p := of_decide_eq_true (List.mem_filter.mp hp).2
  have ht : w + t = k + 1 := by
    have := i.isLt
    dsimp [w, t]
    omega
  have hSorted : A.SortedGE := List.Pairwise.sortedGE ((rows_sortedGE m).pairwise.filter _)
  have ho : rows m = A ++ B := rows_split_at_width m w
  have hn : rows (fun j => m j + rectangle i j) = A ++ List.replicate t w ++ B :=
    rows_add_rectangle_split m i
  unfold sourcePolynomial rectangleSchur
  rw [ho, hn, raisingPolynomialRows_insert_rectangle σ k w t A B hA hSorted ht]
  have hDet :
      (Matrix.of fun a b : Fin t => completeAt σ ((w : ℤ) + b.val - a.val)).det =
        (Matrix.of fun a b : Fin t => completeAt σ ((i.val : ℤ) + 1 + a.val - b.val)).det := by
    rw [← Matrix.det_transpose (Matrix.of fun a b : Fin t =>
      completeAt σ ((w : ℤ) + b.val - a.val))]
    congr 1
  rw [hDet]


private theorem sourcePolynomial_hasValue (m : Multiplicities k) :
    HasValue (sourcePolynomial σ m) (degree m) (sourceCoefficient m) := by
  classical
  intro S
  unfold sourcePolynomial raisingPolynomialRows sourceCoefficient
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
  rw [Finset.mul_sum]
  have hsum : (if S.card = degree m then
      ∑ U ∈ (raisingPairs k (rows m)).powerset, (degree m).factorial *
        ((-1 : ℚ) ^ U.card * ∏ a, reciprocalFactorial (shiftedRow U a)) else 0) =
      ∑ U ∈ (raisingPairs k (rows m)).powerset, if S.card = degree m then
        (degree m).factorial * ((-1 : ℚ) ^ U.card * ∏ a, reciprocalFactorial (shiftedRow U a))
        else 0 := by split <;> simp_all
  simp only [shiftedRow] at hsum
  rw [hsum]
  refine Finset.sum_congr rfl fun U _ => ?_
  let z := shiftedRow (l := rows m) U
  have hprod := HasValue.prod Finset.univ (fun a => completeAt σ (z a)) (fun a => (z a).toNat)
    (fun a => reciprocalFactorial (z a)) (fun a => completeAt_hasValue σ (z a))
  change ((-1 : ℚ) ^ U.card) * (∏ a, completeAt σ (z a)).coeff (squarefree S) =
    if S.card = degree m then (degree m).factorial * ((-1 : ℚ) ^ U.card * ∏ a, reciprocalFactorial (z a))
      else 0
  rw [hprod S]
  by_cases h : ∀ a, 0 ≤ z a
  · have hdegree : (∑ a, (z a).toNat) = degree m := by
      apply Int.ofNat_inj.mp
      rw [Nat.cast_sum]
      simp only [Int.toNat_of_nonneg (h _)]
      rw [sum_shiftedRow, rows_sum]
    simp only [hdegree]
    split <;> simp [mul_left_comm]
  · push Not at h
    obtain ⟨a, ha⟩ := h
    have he : (∏ a, reciprocalFactorial (z a)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a)
        (by simp [Omega.RaisingOperatorDeterminant.reciprocalFactorial, ha])
    simp [he]

private theorem degree_add_rectangle (m : Multiplicities k) (i : Fin k) :
    degree (fun j => m j + rectangle i j) = degree m + degree (rectangle i) := by
  simp only [degree, Nat.mul_add, Finset.sum_add_distrib]

private theorem rectangleProduct_of_polynomial (m : Multiplicities k) (i : Fin k)
    (h : let σ := Fin (degree m + degree (rectangle i))
         sourcePolynomial σ (fun j => m j + rectangle i j) =
           sourcePolynomial σ m * sourcePolynomial σ (rectangle i)) :
    sourceCoefficient (fun j => m j + rectangle i j) =
      sourceCoefficient m * sourceCoefficient (rectangle i) := by
  let n := degree m + degree (rectangle i)
  let S : Finset (Fin n) := Finset.univ
  have hS : S.card = n := by simp [S]
  have left := sourcePolynomial_hasValue (Fin n) (fun j => m j + rectangle i j) S
  have right := ((sourcePolynomial_hasValue (Fin n) m).mul
    (sourcePolynomial_hasValue (Fin n) (rectangle i))) S
  change sourcePolynomial (Fin n) _ = _ at h
  rw [h, right, degree_add_rectangle, hS, ite_eq_left rfl, ite_eq_left rfl] at left
  have hn : ((n.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  exact mul_left_cancel₀ hn left.symm

end SquarefreeCoefficients

private theorem rawProbability_eq_paperRatio (m : Multiplicities k) (i : Fin k)
    (hi : i ∈ weakCoverColumns m) :
    let n := rawColumnTarget m i
    sourceCoefficient n / sourceCoefficient m =
      (sourceCoefficient n * ((degree n).factorial : ℚ)) /
        (((degree m + 1 : ℕ) : ℚ) * (sourceCoefficient m * ((degree m).factorial : ℚ))) := by
  classical
  dsimp only
  have ha := (Finset.mem_filter.mp hi).2.1
  rw [degree_rawColumnTarget m i ha, Nat.factorial_succ, Nat.cast_mul]
  have hf : ((degree m).factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (degree m)
  have hd : ((degree m + 1 : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (degree m)
  have heq :
      ((degree m + 1 : ℕ) : ℚ) * (sourceCoefficient m * ((degree m).factorial : ℚ)) =
        sourceCoefficient m * (((degree m + 1 : ℕ) : ℚ) * ((degree m).factorial : ℚ)) := by
    ac_rfl
  rw [heq, mul_div_mul_right _ _ (mul_ne_zero hd hf)]

private noncomputable def projectedColumns (m μ : Reduced k) : Finset (Fin k) := by
  classical
  exact (weakCoverColumns (liftReduced m)).filter fun i =>
    reduce (rawColumnTarget (liftReduced m) i) = μ

/-- Successive residues in the native abacus give successive entries of the
residue word, including the wrap from the last runner to the first. -/
private theorem residueWord_formPerm_apply (e : Equiv.Perm (Fin (k + 1)))
    (l : Fin (k + 1)) :
    (residueWord e).formPerm l = e.symm (runner k ((e l).val + 1)) := by
  let w := residueWord e
  have hw : w.length = k + 1 := by simp [w, residueWord]
  have hi : (e l).val < w.length := by rw [hw]; exact (e l).isLt
  have hget (i : ℕ) (hlt : i < w.length) :
      w[i]'hlt = e.symm ⟨i, hw ▸ hlt⟩ := by
    simp [w, residueWord]
  have hl : w[(e l).val]'hi = l := (hget _ hi).trans (e.symm_apply_apply l)
  change w.formPerm l = _
  calc
    w.formPerm l = w.formPerm (w[(e l).val]'hi) := congrArg w.formPerm hl.symm
    _ = e.symm (runner k ((e l).val + 1)) := by
      rw [List.formPerm_apply_getElem w (residueWord_nodup e), hget]
      apply congrArg e.symm
      apply Fin.ext
      apply Int.ofNat_inj.mp
      change (((((e l).val + 1) % w.length) : ℕ) : ℤ) =
        ((runner k ((e l).val + 1)).val : ℤ)
      rw [hw, runner_val, Int.natCast_mod, Int.natCast_add, Int.natCast_one]
      rfl

private theorem residueWord_exchange (e : Equiv.Perm (Fin (k + 1))) (a b : Fin (k + 1)) :
    (residueWord (e.trans (Equiv.swap (e a) (e b)))).formPerm =
      exchange (residueWord e).formPerm a b := by
  classical
  have hswap (l : Fin (k + 1)) :
      Equiv.swap (e a) (e b) (e l) = e (Equiv.swap a b l) := by
    by_cases ha : l = a
    · subst l
      simp
    · by_cases hb : l = b
      · subst l
        simp
      · rw [Equiv.swap_apply_of_ne_of_ne (e.injective.ne ha) (e.injective.ne hb),
          Equiv.swap_apply_of_ne_of_ne ha hb]
  apply Equiv.ext
  intro l
  rw [residueWord_formPerm_apply]
  simp only [exchange, Equiv.permCongr_apply, Equiv.symm_swap]
  rw [residueWord_formPerm_apply]
  have he : e.trans (Equiv.swap (e a) (e b)) = (Equiv.swap a b).trans e :=
    Equiv.ext hswap
  simp only [he, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_swap]

private theorem residueWord_predecessor (e : Equiv.Perm (Fin (k + 1)))
    {a b : Fin (k + 1)} (h : e b = runner k (((e a).val : ℤ) - 1)) :
    (residueWord e).formPerm b = a := by
  rw [residueWord_formPerm_apply, e.symm_apply_eq, h]
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [runner_val, runner_val, Int.emod_add_emod,
    show ((e a).val : ℤ) - 1 + 1 = (e a).val by omega]
  exact Int.emod_eq_of_lt (by omega) (by have := (e a).isLt; omega)

private theorem rows_injective : Function.Injective (@rows k) := by
  intro m n h
  funext i
  rw [← count_rows m i, ← count_rows n i, h]

private theorem rawColumnTarget_injective (m : Multiplicities k) :
    Function.Injective (rawColumnTarget m) := by
  intro i j h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have he := congrFun h j
    have hnot : j.val + 1 ≠ i.val := by
      have := Fin.lt_def.mp hlt
      omega
    simp [rawColumnTarget, Ne.symm hne, hnot] at he
  · have he := congrFun h i
    have hnot : i.val + 1 ≠ j.val := by
      have := Fin.lt_def.mp hlt
      omega
    simp [rawColumnTarget, hne, hnot] at he

private theorem weakCoverColumns_iff_tailMin_lt (hk : 0 < k) {m : Multiplicities k}
    (κ : YoungDiagram) (core : IsCore k κ) (hm : boundedRows k κ = rows m) (i : Fin k) :
    let r := rankedRunner κ k core i.castSucc
    i ∈ weakCoverColumns m ↔
      tailMin κ k core r < tailMin κ k core (runner k ((r.val : ℤ) - 1)) := by
  classical
  let e := rankedRunner κ k core
  change i ∈ weakCoverColumns m ↔
    tailMin κ k core (e i.castSucc) < tailMin κ k core (runner k (((e i.castSucc).val : ℤ) - 1))
  constructor
  · intro hi
    obtain ⟨κ', τ, hκ', core', hm', hτ, hlt, r, hr⟩ := (Finset.mem_filter.mp hi).2.2
    have hκ : κ' = κ := core_eq_of_boundedRows_eq κ' κ hk hκ' core (hm'.trans hm.symm)
    subst κ'
    obtain ⟨c, _, hc, _, j, hj, hresj, _⟩ :=
      sameResidue_rawColumnTarget κ τ hk core core' hlt r hr hm
    have he := rawColumnTarget_injective m (rows_injective (hc.symm.trans hτ))
    subst c
    rw [← hresj, rankedRunner_spec, rankedRunner_spec]
    exact (sortedTail κ k core).strictMono hj
  · intro h
    obtain ⟨τ, core', hlt, hr⟩ := exists_sameResidue_core_packet κ hk core (e i.castSucc) h
    obtain ⟨c, hc, hτ, hres, _⟩ :=
      sameResidue_rawColumnTarget κ τ hk core core' hlt ((e i.castSucc).val : ℤ) hr hm
    have he : c.castSucc = i.castSucc := e.injective (Fin.ext (by exact_mod_cast hres))
    have hci : c = i := Fin.ext (congrArg (fun a : Fin (k + 1) => a.val) he)
    subst c
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc,
      ⟨κ, τ, core, core', hm, hτ, hlt, _, hr⟩⟩

private theorem runner_sub_period (k : ℕ) (x : ℤ) :
    runner k (x - (k + 1 : ℤ)) = runner k x := by
  apply runner_eq_iff.mpr
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  rw [show x - (k + 1 : ℤ) - x = -(k + 1 : ℤ) by ring]
  exact Int.neg_emod_self _

private theorem tailMin_eq_iff_first_occupied (κ : YoungDiagram) (core : IsCore k κ) (x : ℤ) :
    tailMin κ k core (runner k x) = x ↔
      Occupied κ x ∧ ¬ Occupied κ (x - (k + 1 : ℤ)) := by
  rw [occupied_iff_tailMin κ k core, occupied_iff_tailMin κ k core, runner_sub_period]
  let T := tailMin κ k core (runner k x)
  change T = x ↔ T ≤ x ∧ ¬ T ≤ x - (k + 1 : ℤ)
  have hmod : T % (k + 1 : ℤ) = x % (k + 1 : ℤ) := by
    exact (tailMin_spec κ k core (runner k x)).1.trans (runner_val k x)
  have hmul : (x - T) % (k + 1 : ℤ) = 0 :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod.symm
  constructor
  · intro h
    omega
  · rintro ⟨hle, hnot⟩
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hmul
    omega

private theorem shortHookCount_at_tailMin (κ : YoungDiagram) (core : IsCore k κ)
    (i : Fin (k + 1)) (j : ℕ) (hj : abacusHole κ j + 1 = sortedTail κ k core i) :
    shortHookCount κ k j = i.val := by
  have hnot (l : Fin (k + 1)) : sortedTail κ k core l ≠ abacusHole κ j := by
    rw [← rankedRunner_spec]
    intro h
    apply (abacus_not_occupied_iff κ _).mpr ⟨j, rfl⟩
    exact h ▸ (tailMin_spec κ k core _).2 _ (tailMin_spec κ k core _).1 |>.mpr le_rfl
  have hcut (l : Fin (k + 1)) : l.val < shortHookCount κ k j ↔ l.val < i.val := by
    rw [boundedRow_rank_threshold κ k core]
    change sortedTail κ k core l < abacusHole κ j ↔ l < i
    rw [← (sortedTail κ k core).lt_iff_lt, ← hj]
    have hn := hnot l
    omega
  have hle : shortHookCount κ k j ≤ k := by
    classical
    rw [shortHookCount_eq_abacus]
    exact (Finset.card_filter_le _ _).trans (Finset.card_range k).le
  apply le_antisymm
  · by_contra! h
    exact (Nat.lt_irrefl i.val) ((hcut i).mp h)
  · by_contra! h
    let l : Fin (k + 1) := ⟨shortHookCount κ k j, by omega⟩
    exact (Nat.lt_irrefl _) ((hcut l).mpr h)

/-- Weak columns are indexed by the first occupied positions immediately after
a vacancy. The column index is the number of short hooks in that vacancy's row. -/
private theorem weakCoverColumns_iff_first_occupied_row (hk : 0 < k) {m : Multiplicities k}
    (κ : YoungDiagram) (core : IsCore k κ) (hm : boundedRows k κ = rows m) (i : Fin k) :
    i ∈ weakCoverColumns m ↔
      ∃ j : ℕ, shortHookCount κ k j = i.val ∧
        Occupied κ (abacusHole κ j + 1) ∧
        ¬ Occupied κ (abacusHole κ (j + k + 1 - shortHookCount κ k j) + 1) := by
  rw [show _ ↔ _ from weakCoverColumns_iff_tailMin_lt hk κ core hm i]
  let r := rankedRunner κ k core i.castSucc
  let s := runner k ((r.val : ℤ) - 1)
  let T := tailMin κ k core r
  change T < tailMin κ k core s ↔ _
  have hr : runner k T = r := tailMin_runner κ core r
  have hs : runner k (T - 1) = s := (runner_pred_iff r T).mpr hr
  constructor
  · intro hlt
    have hnot : ¬ Occupied κ (T - 1) := by
      rw [occupied_iff_tailMin κ k core, hs]
      omega
    obtain ⟨j, hj⟩ := (abacus_not_occupied_iff κ _).mp hnot
    have he : abacusHole κ j + 1 = T := by omega
    refine ⟨j, shortHookCount_at_tailMin κ core i.castSucc j (he.trans (rankedRunner_spec κ k core _)), ?_⟩
    rw [abacusHole_downRow κ k core j,
      show abacusHole κ j - (k + 1 : ℤ) + 1 = abacusHole κ j + 1 - (k + 1 : ℤ) by ring,
      ← tailMin_eq_iff_first_occupied κ core, he, hr]
  · rintro ⟨j, hlen, hocc, hnext⟩
    let x := abacusHole κ j + 1
    let q := runner k x
    have hx : tailMin κ k core q = x := by
      apply (tailMin_eq_iff_first_occupied κ core x).mpr
      rw [abacusHole_downRow κ k core j,
        show abacusHole κ j - (k + 1 : ℤ) + 1 = x - (k + 1 : ℤ) by dsimp [x]; ring] at hnext
      exact ⟨hocc, hnext⟩
    have hq : (rankedRunner κ k core).symm q = i.castSucc := by
      let a := (rankedRunner κ k core).symm q
      have ha : sortedTail κ k core a = x := by
        rw [← rankedRunner_spec]
        change tailMin κ k core ((rankedRunner κ k core) ((rankedRunner κ k core).symm q)) = x
        rw [Equiv.apply_symm_apply, hx]
      apply Fin.ext
      exact (shortHookCount_at_tailMin κ core a j ha.symm).symm.trans hlen
    have hqr : q = r := (rankedRunner κ k core).symm_apply_eq.mp hq
    have he : x = T := hx.symm.trans (congrArg (tailMin κ k core) hqr)
    have hnot : ¬ Occupied κ (T - 1) := by
      exact (abacus_not_occupied_iff κ _).mpr ⟨j, by dsimp [x] at he; omega⟩
    rw [occupied_iff_tailMin κ k core, hs, not_le] at hnot
    have hne : T ≠ tailMin κ k core s := by
      intro h
      have hb := tailMin_runner κ core s
      rw [← h, hr] at hb
      apply consecutive_residue_ne k hk ((r.val : ℤ) - 1)
      rw [sub_add_cancel]
      apply runner_eq_iff.mp
      rw [runner_of_val]
      exact hb
    omega

private theorem occupied_after_hole_of_ge_height (κ : YoungDiagram) {j : ℕ}
    (hj : κ.colLen 0 ≤ j) :
    Occupied κ (abacusHole κ j + 1) ↔ j = κ.colLen 0 := by
  rcases eq_or_lt_of_le hj with h | h
  · subst j
    refine ⟨fun _ => rfl, fun _ => ⟨0, ?_⟩⟩
    rw [abacusHole_of_ge_height κ le_rfl]
    simp [abacusBead]
  · refine iff_of_false ?_ (by omega)
    apply (abacus_not_occupied_iff κ _).mpr
    refine ⟨j - 1, ?_⟩
    rw [abacusHole_of_ge_height κ (by omega), abacusHole_of_ge_height κ hj]
    omega

private theorem abacusHole_prev_of_not_occupied (κ : YoungDiagram) {j : ℕ}
    (h : ¬ Occupied κ (abacusHole κ j + 1)) :
    0 < j ∧ abacusHole κ (j - 1) = abacusHole κ j + 1 := by
  obtain ⟨i, hi⟩ := (abacus_not_occupied_iff κ _).mp h
  have hij : i < j := (abacusHole_strictAnti κ).lt_iff_gt.mp (by omega)
  have hi' : i = j - 1 := by
    by_contra! he
    have h₁ := abacusHole_strictAnti κ (show i < j - 1 by omega)
    have h₂ := abacusHole_strictAnti κ (show j - 1 < j by omega)
    omega
  exact ⟨by omega, hi' ▸ hi⟩

/-- When the next same-runner vacancy also has a vacancy immediately after it,
the present vacancy is immediately preceded in row order by an equal short row
exactly when the position after the present vacancy is unoccupied. -/
private theorem shortHookCount_prev_eq_iff (κ : YoungDiagram) (core : IsCore k κ)
    {j : ℕ} (hj : 0 < j)
    (hnext : ¬ Occupied κ (abacusHole κ (j + k + 1 - shortHookCount κ k j) + 1)) :
    shortHookCount κ k (j - 1) = shortHookCount κ k j ↔
      ¬ Occupied κ (abacusHole κ j + 1) := by
  constructor
  · intro hlen hocc
    let x := abacusHole κ j + 1
    have hnext' : ¬ Occupied κ (x - (k + 1 : ℤ)) := by
      rw [abacusHole_downRow κ k core j] at hnext
      rw [show x - (k + 1 : ℤ) = abacusHole κ j - (k + 1 : ℤ) + 1 by dsimp [x]; ring]
      exact hnext
    have hx := (tailMin_eq_iff_first_occupied κ core x).mpr ⟨hocc, hnext'⟩
    let r := runner k x
    let i := (rankedRunner κ k core).symm r
    have ht : sortedTail κ k core i = x := by
      rw [← rankedRunner_spec]
      change tailMin κ k core ((rankedRunner κ k core) ((rankedRunner κ k core).symm r)) = x
      rw [Equiv.apply_symm_apply, hx]
    have hlt := abacusHole_strictAnti κ (show j - 1 < j by omega)
    have hne : abacusHole κ (j - 1) ≠ x := fun h =>
      (abacus_not_occupied_iff κ _).mpr ⟨j - 1, h⟩ hocc
    have hrank : i.val < shortHookCount κ k (j - 1) :=
      (boundedRow_rank_threshold κ k core _ i).mpr (by rw [ht]; dsimp [x] at *; omega)
    rw [hlen, boundedRow_rank_threshold κ k core, ht] at hrank
    dsimp [x] at hrank
    omega
  · intro hv
    have hprev := (abacusHole_prev_of_not_occupied κ hv).2
    classical
    rw [shortHookCount_eq_tailRank κ k core, shortHookCount_eq_tailRank κ k core]
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hprev]
    have hn : tailMin κ k core r ≠ abacusHole κ j := by
      intro h
      exact (abacus_not_occupied_iff κ _).mpr ⟨j, h.symm⟩
        ((tailMin_spec κ k core r).2 _ (tailMin_spec κ k core r).1 |>.mpr le_rfl)
    omega

private theorem bottom_mem_weakCoverColumns (hk : 0 < k) {m : Multiplicities k}
    (κ : YoungDiagram) (core : IsCore k κ) (hm : boundedRows k κ = rows m) :
    (⟨0, hk⟩ : Fin k) ∈ weakCoverColumns m := by
  apply (weakCoverColumns_iff_first_occupied_row hk κ core hm _).mpr
  let j := κ.colLen 0
  have hj : shortHookCount κ k j = 0 := by
    by_contra! h
    exact (Nat.lt_irrefl _) (shortHookCount_pos_lt_height (Nat.pos_of_ne_zero h))
  refine ⟨j, hj, (occupied_after_hole_of_ge_height κ le_rfl).mpr rfl, ?_⟩
  rw [hj, Nat.sub_zero, occupied_after_hole_of_ge_height κ (by dsimp [j]; omega)]
  dsimp [j]
  omega

private def activeRow (κ : YoungDiagram) (k : ℕ) (A : List ℕ) (a : Fin A.length) : Prop :=
  ¬ Occupied κ (abacusHole κ (raisingBoundary k A a + 1) + 1)

private theorem activeRow_eq (κ : YoungDiagram) (A : List ℕ) (a : Fin A.length)
    (hw : A.get a ≤ k) (hget : A.get a = shortHookCount κ k a.val) :
    activeRow κ k A a ↔
      ¬ Occupied κ (abacusHole κ (a.val + k + 1 - shortHookCount κ k a.val) + 1) := by
  have h : raisingBoundary k A a + 1 = a.val + k + 1 - shortHookCount κ k a.val := by
    unfold raisingBoundary
    omega
  rw [activeRow, h]

private theorem activeRow_of_not_occupied (κ : YoungDiagram) (core : IsCore k κ)
    (A : List ℕ) (a : Fin A.length) (hw : A.get a ≤ k)
    (hget : A.get a = shortHookCount κ k a.val)
    (ha : ¬ Occupied κ (abacusHole κ a.val + 1)) :
    activeRow κ k A a := by
  rw [activeRow_eq κ A a hw hget, abacusHole_downRow κ k core]
  intro h
  apply ha
  have he := (isCore_iff_abacus_closed κ k).mp core _ h
  convert he using 1
  ring

private theorem adjacentRowSuffix_of_active (κ : YoungDiagram) (core : IsCore k κ)
    {A : List ℕ} (hsize : A.length = κ.colLen 0)
    (hget : ∀ a : Fin A.length, A.get a = shortHookCount κ k a.val)
    (hw : ∀ a : Fin A.length, A.get a < k) (a b : Fin A.length)
    (hab : b.val = a.val + 1) (heq : A.get a = A.get b) (hlive : activeRow κ k A b) :
    AdjacentRowSuffix k A a b := by
  classical
  generalize hd : A.length - b.val = n
  induction n using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases h : A.length ≤ raisingBoundary k A b
    · exact .terminal a b hab heq h
    · have hl : raisingBoundary k A b + 1 < A.length := by
        by_contra! hle
        have he : raisingBoundary k A b + 1 = κ.colLen 0 := by omega
        exact hlive ((occupied_after_hole_of_ge_height κ he.ge).mpr he)
      let c : Fin A.length := ⟨raisingBoundary k A b, by omega⟩
      let d : Fin A.length := ⟨raisingBoundary k A b + 1, hl⟩
      have hn : ¬ Occupied κ (abacusHole κ d.val + 1) := hlive
      have hdl := activeRow_of_not_occupied κ core A d (hw d).le (hget d) hn
      have hd' := (activeRow_eq κ A d (hw d).le (hget d)).mp hdl
      have he : A.get c = A.get d := by
        rw [hget c, hget d]
        exact (shortHookCount_prev_eq_iff κ core (j := d.val) (by dsimp [d]; omega) hd').mpr hn
      have hlt : A.length - d.val < n := by
        have hb := b.isLt
        have := hw b
        change A.length - (raisingBoundary k A b + 1) < n
        unfold raisingBoundary
        omega
      exact .step a b c d hab heq rfl (ih _ hlt c d rfl he hdl rfl)

private noncomputable def weakRows (κ : YoungDiagram) (k : ℕ) (A : List ℕ) :
    Finset (Fin A.length) :=
  open Classical in
  Finset.univ.filter fun a => activeRow κ k A a ∧ Occupied κ (abacusHole κ a.val + 1)

private theorem incomingRows_eq_filter_boundary (k : ℕ) {A : List ℕ}
    (hw : ∀ a : Fin A.length, A.get a < k) :
    incomingRows k A 0 = Finset.univ.filter fun a => A.length ≤ raisingBoundary k A a := by
  classical
  ext a
  simp only [incomingRows, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold crossThreshold raisingBoundary
  have := hw a
  constructor <;> intro h <;> omega

private theorem sum_incrementedRows_eq_sum_weakRows {R : Type*} [CommRing R]
    (f : ℤ → R) (κ : YoungDiagram) (core : IsCore k κ) {A : List ℕ} (hs : A.SortedGE)
    (hsize : A.length = κ.colLen 0)
    (hget : ∀ a : Fin A.length, A.get a = shortHookCount κ k a.val)
    (hw : ∀ a : Fin A.length, A.get a < k) :
    let Y := fun a => evalFiniteRoots f (incrementedRowRoots k A a) (integerRows A + Pi.single a 1)
    ∑ a ∈ incomingRows k A 0, Y a = ∑ a ∈ weakRows κ k A, Y a := by
  classical
  let Y := fun a => evalFiniteRoots f (incrementedRowRoots k A a) (integerRows A + Pi.single a 1)
  let Active := Finset.univ.filter (activeRow κ k A)
  let Start := incomingRows k A 0
  let W := weakRows κ k A
  let Bad := Active \ W
  let Nonstart := Active \ Start
  change ∑ a ∈ Start, Y a = ∑ a ∈ W, Y a
  -- A predecessor is detected by its boundary at the row immediately above the defect.
  let hasPred (b : Fin A.length) := ∃ a : Fin A.length,
    a.val < b.val - 1 ∧ raisingBoundary k A a + 1 = b.val
  let Parents := Bad.filter hasPred
  have hIncoming (a : Fin A.length) : a ∈ Start ↔ A.length ≤ raisingBoundary k A a := by
    simp [Start, incomingRows_eq_filter_boundary k hw]
  have hStart : Start ⊆ Active := by
    intro a ha
    have h := (hIncoming a).mp ha
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold activeRow
    rw [occupied_after_hole_of_ge_height κ (by omega)]
    omega
  have hW : W ⊆ Active := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.1⟩
  have hBad (b : Fin A.length) :
      b ∈ Bad ↔ activeRow κ k A b ∧ ¬ Occupied κ (abacusHole κ b.val + 1) := by
    simp only [Bad, Active, W, weakRows, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    tauto
  have hlocal (b : Fin A.length) (hb : b ∈ Bad) :
      let a : Fin A.length := ⟨b.val - 1, by have := b.isLt; omega⟩
      (boundaryInto k A a = ∅ → Y b = 0) ∧ ∀ p ∈ boundaryInto k A a, Y b = Y p.1 := by
    obtain ⟨hactive, hnot⟩ := (hBad b).mp hb
    have hpos := (abacusHole_prev_of_not_occupied κ hnot).1
    let a : Fin A.length := ⟨b.val - 1, by have := b.isLt; omega⟩
    have hab : b.val = a.val + 1 := by dsimp [a]; omega
    have heq : A.get a = A.get b := by
      rw [hget a, hget b]
      exact (shortHookCount_prev_eq_iff κ core hpos
        ((activeRow_eq κ A b (hw b).le (hget b)).mp hactive)).mpr hnot
    exact evalFiniteRoots_incremented_of_adjacentRowSuffix f hs hw
      (adjacentRowSuffix_of_active κ core hsize hget hw a b hab heq hactive)
  have hpair (b : Fin A.length) (hb : b ∈ Bad) (p : Fin A.length) :
      let a : Fin A.length := ⟨b.val - 1, by have := b.isLt; omega⟩
      (p, a) ∈ boundaryInto k A a ↔ p.val < b.val - 1 ∧ raisingBoundary k A p + 1 = b.val := by
    have hpos := (abacusHole_prev_of_not_occupied κ ((hBad b).mp hb).2).1
    simp only [boundaryInto, raisingPairs, raisingBoundary, Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.lt_def]
    have := hw p
    omega
  have hBadSum : ∑ b ∈ Bad, Y b = ∑ b ∈ Parents, Y b := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro b hb hnp
    apply (hlocal b hb).1
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have ht := (Finset.mem_filter.mp hp).2.1
    exact hnp (Finset.mem_filter.mpr ⟨hb, p.1, (hpair b hb p.1).mp (ht ▸ hp)⟩)
  have hnext (p : Fin A.length) (hp : p ∈ Nonstart) :
      raisingBoundary k A p + 1 < A.length := by
    have hlt : raisingBoundary k A p < A.length :=
      Nat.lt_of_not_ge (fun h => (Finset.mem_sdiff.mp hp).2 ((hIncoming p).mpr h))
    by_contra! h
    have he : raisingBoundary k A p + 1 = κ.colLen 0 := by omega
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
      ((occupied_after_hole_of_ge_height κ he.ge).mpr he)
  let next (p : Fin A.length) (hp : p ∈ Nonstart) : Fin A.length :=
    ⟨raisingBoundary k A p + 1, hnext p hp⟩
  have hI (p : Fin A.length) (hp : p ∈ Nonstart) : next p hp ∈ Parents := by
    have hnot : ¬ Occupied κ (abacusHole κ (next p hp).val + 1) :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
    have hlt : p.val < (next p hp).val - 1 := by
      have := hw p
      change p.val < raisingBoundary k A p + 1 - 1
      unfold raisingBoundary
      omega
    apply Finset.mem_filter.mpr
    exact ⟨(hBad _).mpr ⟨activeRow_of_not_occupied κ core A _ (hw _).le (hget _) hnot, hnot⟩,
      p, hlt, rfl⟩
  have hSum : ∑ p ∈ Nonstart, Y p = ∑ b ∈ Parents, Y b := by
    refine Finset.sum_bij next hI ?_ ?_ ?_
    · intro p hp q hq he
      apply (crossThreshold_strictMono k hs).injective
      have he' := congrArg Fin.val he
      have hp' := hw p
      have hq' := hw q
      change raisingBoundary k A p + 1 = raisingBoundary k A q + 1 at he'
      unfold crossThreshold raisingBoundary at *
      omega
    · intro b hb
      obtain ⟨hbad, p, hp, he⟩ := Finset.mem_filter.mp hb
      have hmem : p ∈ Nonstart := by
        refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
        · apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, ?_⟩
          unfold activeRow
          rw [he]
          exact ((hBad b).mp hbad).2
        · intro h
          have hh := (hIncoming p).mp h
          have := b.isLt
          omega
      exact ⟨p, hmem, Fin.ext he⟩
    · intro p hp
      obtain ⟨hb, _⟩ := Finset.mem_filter.mp (hI p hp)
      have hlt : p.val < (next p hp).val - 1 := by
        have := hw p
        change p.val < raisingBoundary k A p + 1 - 1
        unfold raisingBoundary
        omega
      exact ((hlocal _ hb).2 _ ((hpair _ hb p).mpr ⟨hlt, rfl⟩)).symm
  have h₁ := Finset.sum_sdiff hStart (f := Y)
  have h₂ := Finset.sum_sdiff hW (f := Y)
  change (∑ a ∈ Nonstart, Y a) + ∑ a ∈ Start, Y a = ∑ a ∈ Active, Y a at h₁
  change (∑ a ∈ Bad, Y a) + ∑ a ∈ W, Y a = ∑ a ∈ Active, Y a at h₂
  rw [hSum] at h₁
  rw [hBadSum] at h₂
  exact add_left_cancel (h₁.trans h₂.symm)

private noncomputable def weakCoverTargets (m : Multiplicities k) : Finset (Multiplicities k) :=
  (weakCoverColumns m).map ⟨rawColumnTarget m, rawColumnTarget_injective m⟩

private theorem mem_weakCoverTargets (hk : 0 < k) (m n : Multiplicities k) :
    n ∈ weakCoverTargets m ↔ WeakCover m n := by
  classical
  constructor
  · intro hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hn
    exact (Finset.mem_filter.mp hi).2.2
  · intro h
    obtain ⟨κ, τ, hκ, hτ, hm, hn, hlt, r, hr⟩ := h
    obtain ⟨i, hi, hirows, _⟩ := sameResidue_rawColumnTarget κ τ hk hκ hτ hlt r hr hm
    have heq := rows_injective (hirows.symm.trans hn)
    exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi,
      heq.symm ▸ (show WeakCover m n from ⟨κ, τ, hκ, hτ, hm, hn, hlt, r, hr⟩)⟩, heq⟩

/-- The one-box identity reduces to straightening the appended row and
the terms with one selected incoming edge, at fixed row indices. -/
private theorem sourcePolynomial_oneBoxPieri_iff_signedSum
    (σ : Type*) [Fintype σ] [DecidableEq σ] (m : Multiplicities k) :
    MvPolynomial.hsymm σ ℚ 1 * sourcePolynomial σ m =
        ∑ n ∈ weakCoverTargets m, sourcePolynomial σ n ↔
      raisingPolynomialRows σ k (rows m ++ [1]) +
          (∑ a ∈ incomingRows k (rows m) 0,
            evalFiniteRoots (completeAt σ) (incrementedRowRoots k (rows m) a)
              (integerRows (rows m) + Pi.single a 1)) =
        ∑ n ∈ weakCoverTargets m, sourcePolynomial σ n := by
  rw [show sourcePolynomial σ m = raisingPolynomialRows σ k (rows m) from rfl,
    raisingPolynomialRows_append_one_eq_incrementedRowRoots]

private theorem rows_mem_pos_le {m : Multiplicities k} {p : ℕ} (hp : p ∈ rows m) :
    0 < p ∧ p ≤ k := by
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hp
  rw [List.eq_of_mem_replicate hi]
  exact ⟨by omega, i.isLt⟩

private theorem rows_liftReduced_get_lt (r : Reduced k) (a : Fin (rows (liftReduced r)).length) :
    (rows (liftReduced r)).get a < k := by
  have ha := List.get_mem (rows (liftReduced r)) a
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ha
  have hp := (List.mem_replicate.mp hi).1
  have hw := (r i).isLt
  rw [List.eq_of_mem_replicate hi]
  change (r i).val ≠ 0 at hp
  omega

private theorem rows_rawColumnTarget_zero (hk : 0 < k) (m : Multiplicities k) :
    rows (rawColumnTarget m ⟨0, hk⟩) = rows m ++ [1] := by
  classical
  apply List.Perm.eq_of_sortedGE (rows_sortedGE _)
  · apply List.Pairwise.sortedGE
    refine List.pairwise_append.mpr ⟨(rows_sortedGE m).pairwise, by simp, ?_⟩
    intro a ha b hb
    have hp := (rows_mem_pos_le ha).1
    obtain rfl : b = 1 := List.mem_singleton.mp hb
    omega
  · apply List.perm_iff_count.mpr
    intro p
    by_cases hp : 0 < p ∧ p ≤ k
    · let j : Fin k := ⟨p - 1, by omega⟩
      have hj : j.val + 1 = p := by dsimp [j]; omega
      rw [List.count_append, ← hj, count_rows, count_rows]
      by_cases h : j = (⟨0, hk⟩ : Fin k)
      · rw [h]
        simp [rawColumnTarget]
      · have hv : j.val ≠ 0 := fun e => h (Fin.ext e)
        have h1 : 1 ≠ j.val + 1 := by omega
        have hz : ([1] : List ℕ).count (j.val + 1) = 0 :=
          List.count_eq_zero.mpr (fun hm => h1 (List.mem_singleton.mp hm).symm)
        simp [rawColumnTarget, h, hz]
    · have h₁ : p ∉ rows m := fun h => hp (rows_mem_pos_le h)
      have h₂ : p ∉ rows (rawColumnTarget m ⟨0, hk⟩) := fun h => hp (rows_mem_pos_le h)
      have h₃ : p ∉ ([1] : List ℕ) := by
        intro h
        obtain rfl : p = 1 := List.mem_singleton.mp h
        exact hp ⟨by decide, hk⟩
      rw [List.count_append, List.count_eq_zero.mpr h₁, List.count_eq_zero.mpr h₂,
        List.count_eq_zero.mpr h₃]

private theorem rows_rawColumnTarget_set {m : Multiplicities k} (i : Fin k)
    (a : Fin (rows m).length) (hi : (rows m).get a = i.val)
    (hfirst : ∀ b : Fin (rows m).length, b < a → i.val < (rows m).get b) :
    rows (rawColumnTarget m i) = (rows m).set a.val (i.val + 1) := by
  classical
  let A := rows m
  let B := A.set a.val (i.val + 1)
  have hsize : B.length = A.length := List.length_set
  have hget (j : Fin B.length) : B.get j =
      if j.val = a.val then i.val + 1 else A.get (Fin.cast hsize j) := by
    change (A.set a.val (i.val + 1))[j.val] = _
    rw [List.getElem_set]
    by_cases h : j.val = a.val <;> simp only [h, eq_comm (a := a.val),
      ite_true, ite_false, List.get_eq_getElem, Fin.val_cast]
  apply List.Perm.eq_of_sortedGE (rows_sortedGE _)
  · apply List.Pairwise.sortedGE
    apply List.pairwise_iff_get.mpr
    intro x y hxy
    rw [hget x, hget y]
    have hxy' : x.val < y.val := hxy
    split_ifs with hx hy hy
    · omega
    · let z := Fin.cast hsize y
      have hz : a < z := by change a.val < y.val; omega
      have hle := (rows_sortedGE m).pairwise.rel_get_of_lt hz
      change A.get z ≤ A.get a at hle
      have h : A.get a = i.val := hi
      rw [h] at hle
      exact hle.trans (Nat.le_succ _)
    · have hx' : Fin.cast hsize x < a := by change x.val < a.val; omega
      exact Nat.succ_le_of_lt (hfirst _ hx')
    · exact (rows_sortedGE m).pairwise.rel_get_of_lt (show Fin.cast hsize x < Fin.cast hsize y from hxy)
  · apply List.perm_iff_count.mpr
    intro p
    change (rows (rawColumnTarget m i)).count p = B.count p
    have hupd : B.count p = A.count p - (if i.val = p then 1 else 0) +
        (if i.val + 1 = p then 1 else 0) := by
      have h := List.count_set (a := i.val + 1) (b := p) a.isLt
      change B.count p = A.count p - (if A.get a == p then 1 else 0) +
        (if i.val + 1 == p then 1 else 0) at h
      have hA : A.get a = i.val := hi
      simpa only [hA, beq_iff_eq] using h
    rw [hupd]
    by_cases hp : 0 < p ∧ p ≤ k
    · let j : Fin k := ⟨p - 1, by omega⟩
      have hj : j.val + 1 = p := by dsimp [j]; omega
      change (rows (rawColumnTarget m i)).count p =
        (rows m).count p - (if i.val = p then 1 else 0) + (if i.val + 1 = p then 1 else 0)
      rw [← hj, count_rows, count_rows]
      by_cases he : j = i
      · rw [he]
        simp [rawColumnTarget]
      · have hv : i.val + 1 ≠ j.val + 1 := by
          intro h
          exact he (Fin.ext (by omega))
        rw [rawColumnTarget, ite_eq_right he, ite_eq_right hv, Nat.add_zero]
        by_cases hh : j.val + 1 = i.val
        · rw [ite_eq_left hh, ite_eq_left hh.symm, Nat.add_zero]
        · rw [ite_eq_right hh, ite_eq_right (Ne.symm hh), Nat.sub_zero, Nat.add_zero]
    · have h₁ : p ∉ rows m := fun h => hp (rows_mem_pos_le h)
      have h₂ : p ∉ rows (rawColumnTarget m i) := fun h => hp (rows_mem_pos_le h)
      have h₃ : i.val ≠ p := fun he => h₁ (he ▸ hi ▸ List.get_mem (rows m) a)
      have h₄ : i.val + 1 ≠ p := fun he => hp ⟨by omega, by have := i.isLt; omega⟩
      change (rows (rawColumnTarget m i)).count p = (rows m).count p - _ + _
      simp [h₃, h₄, List.count_eq_zero.mpr h₁, List.count_eq_zero.mpr h₂]

private theorem raisingPolynomialRows_set_increase
    (σ : Type*) [Fintype σ] [DecidableEq σ] (k : ℕ) (A : List ℕ) (a : Fin A.length) :
    raisingPolynomialRows σ k (A.set a.val (A.get a + 1)) =
      evalFiniteRoots (completeAt σ) (incrementedRowRoots k A a)
        (integerRows A + Pi.single a 1) := by
  classical
  let B := A.set a.val (A.get a + 1)
  let d : Fin A.length ≃ Fin B.length := finCongr List.length_set.symm
  let F : (Fin B.length → ℤ) →+ (Fin A.length → ℤ) :=
    { toFun := fun e => e ∘ d
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let base := integerRows A + Pi.single a 1
  let g : (Fin A.length → ℤ) → MvPolynomial σ ℚ :=
    fun e => ∏ u, completeAt σ ((base + e) u)
  have hget (u : Fin A.length) : B.get (d u) = A.get u + if u = a then 1 else 0 := by
    change (A.set a.val (A.get a + 1))[u.val] = A.get u + if u = a then 1 else 0
    rw [List.getElem_set]
    by_cases h : u = a
    · subst u
      simp
    · have he : a.val ≠ u.val := fun e => h (Fin.ext e.symm)
      simp [he, h]
  have hb (u : Fin A.length) : F (Pi.single (d u) 1) = Pi.single u 1 := by
    funext v
    change (Pi.single (d u) 1 : Fin B.length → ℤ) (d v) = (Pi.single u 1 : Fin A.length → ℤ) v
    simp only [Pi.single_apply, d.injective.eq_iff]
  have hg (e : Fin B.length → ℤ) :
      g (F e) = ∏ u : Fin B.length, completeAt σ ((B.get u : ℤ) + e u) := by
    rw [← d.prod_comp]
    refine Finset.prod_congr rfl fun u _ => ?_
    have he : (B.get (d u) : ℤ) = base u := by
      rw [hget, Nat.cast_add]
      simp only [base, integerRows, Pi.add_apply, Pi.single_apply]
      by_cases h : u = a <;> simp [h]
    change completeAt σ (base u + e (d u)) = _
    rw [he]
  have he := raisingPolynomialRows_eq_exteriorEval σ k B d F
    (fun u => Pi.single u 1) g hb hg
  change raisingPolynomialRows σ k B = _
  rw [he]
  unfold evalFiniteRoots finiteRootProduct Omega.RaisingOperatorDeterminant.rootFactors
      incrementedRowRoots raisingPairs
  congr 1
  rw [Finset.filter_filter, Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
  refine Finset.prod_congr rfl fun u _ => Finset.prod_congr rfl fun v _ => ?_
  have hmem : rowEdge k B (d u) (d v) ↔
      (u < v ∧ v.val + A.get u ≤ u.val + k) ∧
        (u ≠ a ∨ v.val + A.get u < u.val + k) := by
    unfold rowEdge
    rw [hget]
    change (u < v ∧ v.val + (A.get u + if u = a then 1 else 0) ≤ u.val + k) ↔ _
    by_cases h : u = a
    · simp [h]
      omega
    · simp [h]
  by_cases h : rowEdge k B (d u) (d v)
  · rw [ite_eq_left h, ite_eq_left ((hmem.mp h) : _)]
    rfl
  · rw [ite_eq_right h, ite_eq_right ((hmem.not.mp h) : _)]

private theorem sourceCoefficient_empty :
    sourceCoefficient (fun _ : Fin k => 0) = 1 := by
  have hrows : rows (fun _ : Fin k => 0) = [] := by
    simp [rows, List.flatMap_eq_nil_iff]
  unfold sourceCoefficient
  rw [hrows]
  dsimp only
  have h : raisingPairs k [] = ∅ := by
    ext ⟨a, _⟩
    exact Fin.elim0 a
  rw [h]
  simp

private theorem pieri_fails_zero (m : Multiplicities 0) :
    (∑ i ∈ weakCoverColumns m, sourceCoefficient (rawColumnTarget m i)) ≠ sourceCoefficient m := by
  have hm : m = fun _ => 0 := by
    funext i
    exact Fin.elim0 i
  rw [hm, sourceCoefficient_empty]
  rw [Finset.eq_empty_of_isEmpty (weakCoverColumns _)]
  simp

open Omega.SquarefreeValues in
private theorem pieri_of_polynomial {k : ℕ} (_hk : 0 < k) (m : Multiplicities k)
    (h : let σ := Fin (degree m + 1)
         MvPolynomial.hsymm σ ℚ 1 * sourcePolynomial σ m =
           ∑ n ∈ weakCoverTargets m, sourcePolynomial σ n) :
    ∑ i ∈ weakCoverColumns m, sourceCoefficient (rawColumnTarget m i) =
      sourceCoefficient m := by
  classical
  let n := degree m + 1
  let S : Finset (Fin n) := Finset.univ
  have hS : S.card = 1 + degree m := by simp [S, n, Nat.add_comm]
  have left := ((hasValue_hsymm (σ := Fin n) 1).mul (sourcePolynomial_hasValue (Fin n) m)) S
  change MvPolynomial.hsymm (Fin n) ℚ 1 * sourcePolynomial (Fin n) m = _ at h
  rw [weakCoverTargets, Finset.sum_map] at h
  change _ = ∑ i ∈ weakCoverColumns m, sourcePolynomial (Fin n) (rawColumnTarget m i) at h
  rw [h, MvPolynomial.coeff_sum, ite_eq_left hS] at left
  have hcoef (i : Fin k) (hi : i ∈ weakCoverColumns m) :
      (sourcePolynomial (Fin n) (rawColumnTarget m i)).coeff (squarefree S) =
        (n.factorial : ℚ) * sourceCoefficient (rawColumnTarget m i) := by
    have ha := (Finset.mem_filter.mp hi).2.1
    have hv := sourcePolynomial_hasValue (Fin n) (rawColumnTarget m i) S
    rw [degree_rawColumnTarget m i ha, show S.card = n from by simp [S], ite_eq_left rfl] at hv
    exact hv
  rw [Finset.sum_congr rfl hcoef, ← Finset.mul_sum] at left
  rw [Nat.add_comm 1 (degree m)] at left
  norm_num at left
  exact mul_left_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n) left


private theorem mem_weakRows_iff (κ : YoungDiagram) (A : List ℕ)
    (hget : ∀ a : Fin A.length, A.get a = shortHookCount κ k a.val)
    (hw : ∀ a : Fin A.length, A.get a < k) (a : Fin A.length) :
    a ∈ weakRows κ k A ↔
      Occupied κ (abacusHole κ a.val + 1) ∧
        ¬ Occupied κ (abacusHole κ (a.val + k + 1 - shortHookCount κ k a.val) + 1) := by
  classical
  simp only [weakRows, Finset.mem_filter, Finset.mem_univ, true_and,
    activeRow_eq κ A a (hw a).le (hget a), and_comm]

private theorem first_of_mem_weakRows (κ : YoungDiagram) (core : IsCore k κ)
    {A : List ℕ} (hs : A.SortedGE)
    (hget : ∀ a : Fin A.length, A.get a = shortHookCount κ k a.val)
    (hw : ∀ a : Fin A.length, A.get a < k) {a : Fin A.length}
    (ha : a ∈ weakRows κ k A) (b : Fin A.length) (hb : b < a) :
    A.get a < A.get b := by
  have hb' : b.val < a.val := hb
  let p : Fin A.length := ⟨a.val - 1, by have := a.isLt; omega⟩
  have hbefore : b ≤ p := by change b.val ≤ a.val - 1; omega
  obtain ⟨hocc, hnext⟩ := (mem_weakRows_iff κ A hget hw a).mp ha
  have hneq : A.get p ≠ A.get a := by
    intro he
    rw [hget p, hget a] at he
    exact (shortHookCount_prev_eq_iff κ core (by omega) hnext).mp he hocc
  have hpa : p < a := by change a.val - 1 < a.val; omega
  exact (lt_of_le_of_ne (hs.pairwise.rel_get_of_lt hpa) hneq.symm).trans_le
    (hs.antitone_get hbefore)

/-- Every projected native cover supplies its labelled edge in the same column.
Distinct columns keep their own labels even when their reduced targets coincide. -/
private theorem labelledMove_of_mem_projectedColumns (m μ : Reduced k) (i : Fin k)
    (h : i ∈ projectedColumns m μ) :
    LabelledMove (reducedCycle m) (reducedCycle μ)
      i.castSucc ((reducedCycle m).symm i.castSucc) := by
  classical
  obtain ⟨hcol, hred⟩ := Finset.mem_filter.mp h
  obtain ⟨_, hcover⟩ := (Finset.mem_filter.mp hcol).2
  obtain ⟨κ, τ, core, core', hm, hτ, hlt, residue, same⟩ := hcover
  obtain ⟨col, _, htarget, _, j, hlt', hadj, hswap⟩ :=
    sameResidue_rawColumnTarget κ τ (Nat.zero_lt_of_lt i.isLt) core core' hlt residue same hm
  have hi : col = i := rawColumnTarget_injective _
    (rows_injective (htarget.symm.trans hτ))
  subst col
  have hs := reducedCycle_eq_residueWord κ core (liftReduced m) hm
  have ht := reducedCycle_eq_residueWord τ core' _ hτ
  have hreduce : reduce (liftReduced m) = m := by
    funext l
    exact Fin.ext (Nat.mod_eq_of_lt (m l).isLt)
  rw [hreduce] at hs
  rw [hred] at ht
  have hpred : reducedCycle m j = i.castSucc := hs.symm ▸ residueWord_predecessor _ hadj
  have hj : (reducedCycle m).symm i.castSucc = j :=
    ((reducedCycle m).symm_apply_eq).mpr hpred.symm
  rw [hj]
  refine ⟨hlt', hpred, ?_⟩
  rw [ht, hs, hswap, residueWord_exchange]


/-- The insertion word supplies the permutation of labels onto residues. -/
private theorem exists_residueWord_eq_cycleWord (m : Reduced k) :
    ∃ e : Equiv.Perm (Fin (k + 1)), residueWord e = cycleWord k m := by
  let w := cycleWord k m
  have hlen : w.length = k + 1 := cycleWord_length k m
  let f (i : Fin (k + 1)) := w.get (Fin.cast hlen.symm i)
  have hf : Function.Bijective f := by
    refine (Function.Injective.bijective_of_finite (fun a b he => ?_))
    apply (Fin.cast_injective hlen.symm)
    exact (cycleWord_nodup k m).injective_get he
  let e := (Equiv.ofBijective f hf).symm
  refine ⟨e, ?_⟩
  apply List.ext_getElem
  · simp [residueWord, hlen, w]
  · intro i hi hw
    simp [residueWord, e, f, w]

/-- A reduced bounded shape has a charge-zero native core. Consecutive
minima have the least positive gap allowed by their directed residues. -/
private theorem exists_core_of_reduced (m : Reduced k) :
    ∃ κ : YoungDiagram, IsCore k κ ∧ boundedRows k κ = rows (liftReduced m) := by
  classical
  obtain ⟨e, hw⟩ := exists_residueWord_eq_cycleWord m
  let N : ℤ := k + 1
  let r (n : ℕ) : ℤ := if hn : n < k + 1 then ((e ⟨n, hn⟩).val : ℤ) else 0
  let d (n : ℕ) := if n < k then (r (n + 1) - r n) % N else 1
  let B (n : ℕ) := r 0 + ∑ j ∈ Finset.range n, d j
  have hN : 0 < N := by dsimp [N]; omega
  have hr (n : ℕ) (hn : n < k + 1) : r n = ((e ⟨n, hn⟩).val : ℤ) := by
    simp only [r, dite_eq_left hn]
  have hresBounds (n : ℕ) (hn : n < k + 1) : 0 ≤ r n ∧ r n < N := by
    rw [hr n hn]
    exact ⟨Int.natCast_nonneg _, by dsimp [N]; have := (e ⟨n, hn⟩).isLt; omega⟩
  have hdiff (n : ℕ) (hn : n < k) : d n = (r (n + 1) - r n) % N := by
    simp [d, hn]
  have dpos (n : ℕ) : 0 < d n := by
    by_cases hn : n < k
    · rw [hdiff n hn]
      apply lt_of_le_of_ne (Int.emod_nonneg _ hN.ne')
      intro he
      have h := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr he.symm
      have hb₁ := hresBounds n (by omega)
      have hb₂ := hresBounds (n + 1) (by omega)
      rw [Int.emod_eq_of_lt hb₁.1 hb₁.2, Int.emod_eq_of_lt hb₂.1 hb₂.2] at h
      have hn₀ : n < k + 1 := by omega
      have hn₁ : n + 1 < k + 1 := by omega
      rw [hr (n + 1) hn₁, hr n hn₀] at h
      have hFin : (⟨n + 1, hn₁⟩ : Fin (k + 1)) = ⟨n, hn₀⟩ :=
        e.injective (Fin.ext (by exact_mod_cast h))
      exact Nat.succ_ne_self n (congrArg (fun l : Fin (k + 1) => l.val) hFin)
    · simp [d, hn]
  have dlt (n : ℕ) (hn : n < k) : d n < N := by
    rw [hdiff n hn]
    exact Int.emod_lt_of_pos _ hN
  have step (n : ℕ) : B (n + 1) = B n + d n := by
    simp [B, Finset.sum_range_succ, add_assoc]
  have strictB : StrictMono B :=
    strictMono_nat_of_lt_succ (fun n => by rw [step]; have := dpos n; omega)
  have nonnegB (n : ℕ) : 0 ≤ B n := by
    have hr0 := (hresBounds 0 (by omega)).1
    have hB0 : B 0 = r 0 := by simp [B]
    exact (hB0 ▸ hr0).trans (strictB.monotone (Nat.zero_le n))
  have residueB (n : ℕ) (hn : n < k + 1) : B n % N = r n := by
    induction n with
    | zero =>
      simpa [B] using Int.emod_eq_of_lt (hresBounds 0 hn).1 (hresBounds 0 hn).2
    | succ n ih =>
      rw [step, Int.add_emod, ih (by omega), hdiff _ (by omega), Int.emod_emod,
        Int.add_emod_emod, show r n + (r (n + 1) - r n) = r (n + 1) by omega]
      exact Int.emod_eq_of_lt (hresBounds _ hn).1 (hresBounds _ hn).2
  have hresB (l : Fin (k + 1)) : runner k (B l.val) = e l := by
    apply Fin.ext
    apply Int.ofNat_inj.mp
    rw [runner_val]
    change B l.val % N = _
    rw [residueB _ l.isLt, hr _ l.isLt]
  let occupancy (x : ℤ) := B (e.symm (runner k x)).val ≤ x
  have low (x : ℤ) (hx : x < 0) : ¬ occupancy x := by
    have h := nonnegB (e.symm (runner k x)).val
    change ¬ B (e.symm (runner k x)).val ≤ x
    omega
  have high (x : ℤ) (hx : (B k).toNat ≤ x) : occupancy x := by
    change B (e.symm (runner k x)).val ≤ x
    have hb := strictB.monotone (Nat.le_of_lt_succ (e.symm (runner k x)).isLt)
    have he := Int.toNat_of_nonneg (nonnegB k)
    omega
  obtain ⟨κ, shift, hκ⟩ := exists_abacus_translate occupancy low (B k).toNat high
  have hcore : IsCore k κ := by
    apply (isCore_iff_abacus_closed κ k).mpr
    intro x hx
    rw [hκ] at hx ⊢
    rw [add_right_comm x (k + 1 : ℤ) (shift : ℤ)]
    have he : runner k (x + shift + (k + 1 : ℤ)) = runner k (x + shift) :=
      runner_eq_iff.mpr (Int.add_emod_right _ _)
    change B (e.symm (runner k (x + shift))).val ≤ x + shift at hx
    change B (e.symm (runner k (x + shift + (k + 1 : ℤ)))).val ≤ _
    rw [he]
    omega
  let C (l : Fin (k + 1)) := B l.val - shift
  let runner' (l : Fin (k + 1)) := runner k (C l)
  have htail (l : Fin (k + 1)) :
      tailMin κ k hcore (runner' l) = C l := by
    have htranslate (x : ℤ) (hx : runner k x = runner' l) :
        runner k (x + shift) = e l := by
      rw [← hresB l]
      apply runner_eq_iff.mpr
      have he := runner_eq_iff.mp hx
      change x % N = (B l.val - shift) % N at he
      change (x + shift) % N = B l.val % N
      rw [Int.add_emod, he, ← Int.add_emod, sub_add_cancel]
    have hOn (x : ℤ) (hx : runner k x = runner' l) : Occupied κ x ↔ C l ≤ x := by
      rw [hκ]
      change B (e.symm (runner k (x + shift))).val ≤ x + shift ↔ B l.val - shift ≤ x
      rw [htranslate x hx, Equiv.symm_apply_apply]
      omega
    have hMin := occupied_iff_tailMin κ k hcore (C l)
    change Occupied κ (C l) ↔ tailMin κ k hcore (runner' l) ≤ C l at hMin
    apply le_antisymm
    · exact hMin.mp ((hOn _ rfl).mpr le_rfl)
    · have hR := tailMin_runner κ hcore (runner' l)
      have hocc : Occupied κ (tailMin κ k hcore (runner' l)) := by
        rw [occupied_iff_tailMin κ k hcore, hR]
      exact (hOn _ hR).mp hocc
  have hsort : C = sortedTail κ k hcore := by
    have hc : (Finset.univ.image (tailMin κ k hcore)).card = k + 1 := by
      rw [Finset.card_image_of_injective _ (tailMin_injective κ k hcore)]
      simp
    apply Finset.orderEmbOfFin_unique hc
    · intro l
      exact Finset.mem_image.mpr ⟨runner' l, Finset.mem_univ _, htail l⟩
    · intro a b hab
      exact sub_lt_sub_right (strictB hab) _
  let e' := rankedRunner κ k hcore
  have hRunner (l : Fin (k + 1)) : e' l = runner' l := by
    change runner k (sortedTail κ k hcore l) = runner k (C l)
    rw [← hsort]
  have hArc (i : Fin k) : residueArcCount e' i = residueArcCount e i := by
    have hdiffMod (l a : Fin (k + 1)) :
        (((e' l).val : ℤ) - (e' a).val) % N = (((e l).val : ℤ) - (e a).val) % N := by
      rw [hRunner l, hRunner a, runner_val, runner_val, ← Int.sub_emod]
      change ((B l.val - shift) - (B a.val - shift)) % N = _
      rw [show (B l.val - (shift : ℤ)) - (B a.val - shift) = B l.val - B a.val by omega,
        Int.sub_emod, residueB _ l.isLt, residueB _ a.isLt, hr _ l.isLt, hr _ a.isLt]
    unfold residueArcCount
    apply congrArg Finset.card
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (_ ∧ 0 < (((e' l).val : ℤ) - (e' i.castSucc).val) % N ∧ _) ↔ _
    rw [hdiffMod l i.castSucc, hdiffMod i.succ i.castSucc]
  refine ⟨κ, hcore, ?_⟩
  let multiplicity : Multiplicities k := fun i => (boundedRows k κ).count (i.val + 1)
  have hrows := boundedRows_eq_rows_of_counts κ hcore multiplicity (fun _ => rfl)
  have heq : multiplicity = liftReduced m := by
    funext i
    have h := (rowMultiplicity_eq_periods_add_arc κ hcore multiplicity hrows i).1
    have hgap : (sortedTail κ k hcore i.succ - sortedTail κ k hcore i.castSucc).toNat <
        k + 1 := by
      rw [← hsort]
      change ((B (i.val + 1) - (shift : ℤ)) - (B i.val - shift)).toNat < k + 1
      rw [step]
      have hh := dlt i.val i.isLt
      have hh' := dpos i.val
      omega
    rw [Nat.div_eq_of_lt hgap, mul_zero, zero_add, hArc] at h
    exact h.trans (residueWord_count_of_rotation e m (by rw [hw]) i).symm
  rwa [heq] at hrows

private theorem sourcePolynomial_pieri_for_finite_alphabet
    (σ : Type*) [Fintype σ] [DecidableEq σ] {k : ℕ} (hk : 0 < k) (r : Reduced k) :
    MvPolynomial.hsymm σ ℚ 1 * sourcePolynomial σ (liftReduced r) =
      ∑ n ∈ weakCoverTargets (liftReduced r), sourcePolynomial σ n := by
  classical
  let m := liftReduced r
  let A := rows m
  obtain ⟨κ, core, hrows⟩ := exists_core_of_reduced r
  have hlen : (boundedRows k κ).length = A.length := congrArg List.length hrows
  have hsize : A.length = κ.colLen 0 := hlen.symm.trans (boundedRows_length κ hk core)
  have hget (a : Fin A.length) : A.get a = shortHookCount κ k a.val := by
    let b : Fin (boundedRows k κ).length := Fin.cast hlen.symm a
    have hd : (boundedRows k κ).get b = A.get a := by
      have he := congrArg (fun L : List ℕ => L[a.val]?) hrows
      have ha : a.val < (boundedRows k κ).length := b.isLt
      rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem a.isLt,
        Option.some.injEq] at he
      exact he
    exact hd.symm.trans (boundedRows_get κ hk core b)
  have hw (a : Fin A.length) : A.get a < k := rows_liftReduced_get_lt r a
  let w : Fin A.length → Fin k := fun a => ⟨A.get a, hw a⟩
  let zero : Fin k := ⟨0, hk⟩
  let W := weakRows κ k A
  let T := (weakCoverColumns m).erase zero
  let Y := fun a => evalFiniteRoots (completeAt σ) (incrementedRowRoots k A a)
    (integerRows A + Pi.single a 1)
  apply (sourcePolynomial_oneBoxPieri_iff_signedSum σ m).mpr
  change raisingPolynomialRows σ k (A ++ [1]) + (∑ a ∈ incomingRows k A 0, Y a) = _
  have hsum := sum_incrementedRows_eq_sum_weakRows (completeAt σ) κ core
    (rows_sortedGE m) hsize hget hw
  change (∑ a ∈ incomingRows k A 0, Y a) = ∑ a ∈ W, Y a at hsum
  rw [hsum, weakCoverTargets, Finset.sum_map]
  change _ = ∑ i ∈ weakCoverColumns m, sourcePolynomial σ (rawColumnTarget m i)
  have hzero : zero ∈ weakCoverColumns m := bottom_mem_weakCoverColumns hk κ core hrows
  have hzeroPoly : sourcePolynomial σ (rawColumnTarget m zero) =
      raisingPolynomialRows σ k (A ++ [1]) := by
    unfold sourcePolynomial
    rw [rows_rawColumnTarget_zero hk m]
  rw [← Finset.sum_erase_add _ _ hzero, hzeroPoly, add_comm (∑ _ ∈ _, _)]
  congr 1
  have hwmem (a : Fin A.length) (ha : a ∈ W) : w a ∈ T := by
    have hp := (rows_mem_pos_le (List.get_mem A a)).1
    apply Finset.mem_erase.mpr
    refine ⟨fun h => ?_, (weakCoverColumns_iff_first_occupied_row hk κ core hrows _).mpr
      ⟨a.val, (hget a).symm, (mem_weakRows_iff κ A hget hw a).mp ha⟩⟩
    have he := congrArg Fin.val h
    change A.get a = 0 at he
    omega
  refine Finset.sum_bij (fun a _ => w a) hwmem ?_ ?_ ?_
  · intro a ha b hb he
    have hv : A.get a = A.get b := congrArg Fin.val he
    have hf (u : Fin A.length) (hu : u ∈ W) (v : Fin A.length) (hvu : v < u) :=
      first_of_mem_weakRows κ core (rows_sortedGE m) hget hw hu v hvu
    by_contra! hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (hf b hb a hlt).ne hv.symm
    · exact (hf a ha b hlt).ne hv
  · intro i hi
    obtain ⟨hiz, himem⟩ := Finset.mem_erase.mp hi
    obtain ⟨j, hj, ho, hnext⟩ := (weakCoverColumns_iff_first_occupied_row hk κ core hrows i).mp himem
    have hipos : 0 < i.val := Nat.pos_of_ne_zero (fun h => hiz (Fin.ext h))
    have hjlt : j < A.length := by
      rw [hsize]
      exact shortHookCount_pos_lt_height (hj.symm ▸ hipos)
    let a : Fin A.length := ⟨j, hjlt⟩
    exact ⟨a, (mem_weakRows_iff κ A hget hw a).mpr ⟨ho, hnext⟩,
      Fin.ext ((hget a).trans hj)⟩
  · intro a ha
    have hfirst := first_of_mem_weakRows κ core (rows_sortedGE m) hget hw ha
    unfold sourcePolynomial
    rw [rows_rawColumnTarget_set (w a) a rfl hfirst]
    exact (raisingPolynomialRows_set_increase σ k A a).symm

private theorem sourcePolynomial_oneBoxPieri {k : ℕ} (hk : 0 < k) (r : Reduced k) :
    let m := liftReduced r
    let σ := Fin (degree m + 1)
    MvPolynomial.hsymm σ ℚ 1 * sourcePolynomial σ m =
      ∑ n ∈ weakCoverTargets m, sourcePolynomial σ n :=
  sourcePolynomial_pieri_for_finite_alphabet (Fin (degree (liftReduced r) + 1)) hk r

/-- A legal labelled edge out of a realized reduced shape yields the native
cover in the specified column of that shape. -/
private theorem mem_projectedColumns_of_labelledMove_of_core (m μ : Reduced k) (i : Fin k)
    (κ : YoungDiagram) (core : IsCore k κ) (hm : boundedRows k κ = rows (liftReduced m))
    (move : LabelledMove (reducedCycle m) (reducedCycle μ)
      i.castSucc ((reducedCycle m).symm i.castSucc)) :
    i ∈ projectedColumns m μ := by
  classical
  let e := rankedRunner κ k core
  let a := i.castSucc
  let b := (reducedCycle m).symm a
  have hreduce : reduce (liftReduced m) = m := by
    funext l
    exact Fin.ext (Nat.mod_eq_of_lt (m l).isLt)
  have hcycle : reducedCycle m = (residueWord e).formPerm :=
    hreduce ▸ reducedCycle_eq_residueWord κ core (liftReduced m) hm
  have hpred : (residueWord e).formPerm b = a := hcycle ▸ move.2.1
  rw [residueWord_formPerm_apply, e.symm_apply_eq] at hpred
  have hres : e b = runner k (((e a).val : ℤ) - 1) := by
    have h := (runner_pred_iff (e a) (((e b).val : ℤ) + 1)).mpr hpred
    simpa only [add_sub_cancel_right, runner_of_val] using h
  have hlt : tailMin κ k core (e a) < tailMin κ k core (e b) := by
    rw [rankedRunner_spec, rankedRunner_spec]
    exact (sortedTail κ k core).strictMono move.1
  obtain ⟨τ, core', hκτ, same⟩ := exists_sameResidue_core_packet κ
    (Nat.zero_lt_of_lt i.isLt) core (e a) (hres ▸ hlt)
  obtain ⟨col, hcol, hτ, hrescol, j, hj, hresj, hswap⟩ :=
    sameResidue_rawColumnTarget κ τ (Nat.zero_lt_of_lt i.isLt)
      core core' hκτ ((e a).val : ℤ) same hm
  have hcola : col.castSucc = a := e.injective (Fin.ext (by exact_mod_cast hrescol))
  have hcoli : col = i := Fin.ext (congrArg (fun n : Fin (k + 1) => n.val) hcola)
  subst col
  have hjb : j = b := e.injective (hresj.trans hres.symm)
  subst j
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol,
    ⟨κ, τ, core, core', hm, hτ, hκτ, _, same⟩⟩, ?_⟩
  apply reducedCycle_injective
  rw [reducedCycle_eq_residueWord τ core' _ hτ, hswap, residueWord_exchange, ← hcycle]
  exact move.2.2.symm

/-- Native projected edges and labelled moves agree for each raw column.
The predecessor is determined by the source cycle and stays paired with its
own column even if several moves share a reduced target. -/
private theorem projectedColumns_iff_labelledMove (m μ : Reduced k) (i : Fin k) :
    i ∈ projectedColumns m μ ↔
      LabelledMove (reducedCycle m) (reducedCycle μ)
        i.castSucc ((reducedCycle m).symm i.castSucc) := by
  refine ⟨labelledMove_of_mem_projectedColumns m μ i, fun move => ?_⟩
  obtain ⟨κ, core, hm⟩ := exists_core_of_reduced m
  exact mem_projectedColumns_of_labelledMove_of_core m μ i κ core hm move

/-- The projected probability adds every raw weak cover in the target fibre. -/
noncomputable def sourceTransition (m μ : Reduced k) : ℚ :=
  ∑ i ∈ projectedColumns m μ,
    sourceCoefficient (rawColumnTarget (liftReduced m) i) / sourceCoefficient (liftReduced m)

private abbrev createsRectangle (m : Reduced k) (i : Fin k) : Prop :=
  (m i).val + 1 = k - i.val

private theorem rawColumnTarget_eq (m : Reduced k) (i : Fin k) :
    rawColumnTarget (liftReduced m) i =
      fun j => liftReduced (reduce (rawColumnTarget (liftReduced m) i)) j +
        if createsRectangle m i then rectangle i j else 0 := by
  classical
  funext j
  by_cases hji : j = i
  · subst j
    have hm := (m i).isLt
    by_cases hwrap : createsRectangle m i
    · rw [ite_eq_left hwrap]
      simp [liftReduced, reduce, rawColumnTarget, rectangle, hwrap]
    · have hlt : (m i).val + 1 < k - i.val := by
        unfold createsRectangle at hwrap
        omega
      rw [ite_eq_right hwrap]
      simp [liftReduced, reduce, rawColumnTarget, Nat.mod_eq_of_lt hlt]
  · have hlt : rawColumnTarget (liftReduced m) i j < k - j.val := by
      have hm := (m j).isLt
      simp only [rawColumnTarget, ite_eq_right hji, liftReduced]
      split <;> omega
    simp only [liftReduced, reduce, Nat.mod_eq_of_lt hlt, rectangle, ite_eq_right hji]
    split <;> simp

private def columnWeight (m : Reduced k) (i : Fin k) : ℚ :=
  if createsRectangle m i then sourceCoefficient (rectangle i) else 1

private noncomputable def columnKernel (m μ : Reduced k) : ℚ :=
  ∑ i ∈ projectedColumns m μ, columnWeight m i

private theorem rawCoefficient_eq
    (rectangleProduct : ∀ (n : Reduced k) (i : Fin k),
      sourceCoefficient (fun j => liftReduced n j + rectangle i j) =
        sourceCoefficient (liftReduced n) * sourceCoefficient (rectangle i))
    (m μ : Reduced k) (i : Fin k)
    (hμ : reduce (rawColumnTarget (liftReduced m) i) = μ) :
    sourceCoefficient (rawColumnTarget (liftReduced m) i) =
      columnWeight m i * sourceCoefficient (liftReduced μ) := by
  have heq := rawColumnTarget_eq m i
  rw [hμ] at heq
  conv_lhs => rw [heq]
  by_cases hwrap : createsRectangle m i
  · simp only [columnWeight, ite_eq_left hwrap, rectangleProduct,
      mul_comm (sourceCoefficient (liftReduced μ))]
  · simp [columnWeight, hwrap]

private theorem sourceTransition_eq_doob (m μ : Reduced k)
    (rectangleProduct : ∀ (n : Reduced k) (i : Fin k),
      sourceCoefficient (fun j => liftReduced n j + rectangle i j) =
        sourceCoefficient (liftReduced n) * sourceCoefficient (rectangle i)) :
    sourceTransition m μ = doob columnKernel (sourceCoefficient ∘ liftReduced) m μ := by
  classical
  simp only [sourceTransition, doob, columnKernel, Function.comp_apply,
    Finset.sum_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [rawCoefficient_eq rectangleProduct m μ i (Finset.mem_filter.mp hi).2]

private theorem columnKernel_harmonic (m : Reduced k)
    (rectangleProduct : ∀ (n : Reduced k) (i : Fin k),
      sourceCoefficient (fun j => liftReduced n j + rectangle i j) =
        sourceCoefficient (liftReduced n) * sourceCoefficient (rectangle i))
    (pieri : ∑ i ∈ weakCoverColumns (liftReduced m),
      sourceCoefficient (rawColumnTarget (liftReduced m) i) = sourceCoefficient (liftReduced m)) :
    (∑ μ, columnKernel m μ * sourceCoefficient (liftReduced μ)) =
      sourceCoefficient (liftReduced m) := by
  classical
  calc
    (∑ μ, columnKernel m μ * sourceCoefficient (liftReduced μ)) =
        ∑ μ : Reduced k, ∑ i ∈ projectedColumns m μ,
          sourceCoefficient (rawColumnTarget (liftReduced m) i) := by
      apply Finset.sum_congr rfl
      intro μ _
      rw [columnKernel, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      exact (rawCoefficient_eq rectangleProduct m μ i (Finset.mem_filter.mp hi).2).symm
    _ = ∑ i ∈ weakCoverColumns (liftReduced m),
          sourceCoefficient (rawColumnTarget (liftReduced m) i) :=
      Finset.sum_fiberwise _ (fun i => reduce (rawColumnTarget (liftReduced m) i)) _
    _ = sourceCoefficient (liftReduced m) := pieri

private def rectangleLabelWeight (i j : Fin (k + 1)) : ℚ :=
  if hi : i.val < k then
    if j.val = i.val + 1 then sourceCoefficient (rectangle ⟨i.val, hi⟩) else 1
  else 1

private theorem columnKernel_eq_labelledKernel (m μ : Reduced k) :
    columnKernel m μ =
      labelledKernel rectangleLabelWeight (reducedCycle m) (reducedCycle μ) := by
  classical
  unfold columnKernel labelledKernel
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => (i.castSucc, (reducedCycle m).symm i.castSucc)) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (projectedColumns_iff_labelledMove m μ i).mp hi⟩
  · intro i _ j _ hij
    exact Fin.ext (congrArg (fun p : Fin (k + 1) × Fin (k + 1) => p.1.val) hij)
  · rintro ⟨i, j⟩ hij
    have hmove : LabelledMove (reducedCycle m) (reducedCycle μ) i j :=
      (Finset.mem_filter.mp hij).2
    have hi : i.val < k := by
      have hij' := Fin.lt_def.mp hmove.1
      have hj := j.isLt
      omega
    let col : Fin k := ⟨i.val, hi⟩
    have hcol : col.castSucc = i := Fin.ext rfl
    have hj := (reducedCycle m).symm_apply_eq.mpr hmove.2.1.symm
    refine ⟨col, (projectedColumns_iff_labelledMove m μ col).mpr ?_, ?_⟩
    · simpa only [hcol, hj] using hmove
    · rw [hcol, hj]
  · intro i hi
    have move := (projectedColumns_iff_labelledMove m μ i).mp hi
    have wrap := digit_max_iff_of_edge m i _ move.1 move.2.1
    simp only [columnWeight, rectangleLabelWeight, Fin.val_castSucc, dite_eq_left i.isLt,
      wrap, Fin.eta]

private theorem sourceTransition_connected
    (rectangleProduct : ∀ (n : Reduced k) (i : Fin k),
      sourceCoefficient (fun j => liftReduced n j + rectangle i j) =
        sourceCoefficient (liftReduced n) * sourceCoefficient (rectangle i))
    (positive : ∀ m : Reduced k, 0 < sourceCoefficient (liftReduced m))
    (rectanglePositive : ∀ i : Fin k, 0 < sourceCoefficient (rectangle i))
    (m μ : Reduced k) :
    Relation.ReflTransGen (fun a b => 0 < sourceTransition a b) m μ := by
  classical
  have weightPositive (i j : Fin (k + 1)) : 0 < rectangleLabelWeight i j := by
    unfold rectangleLabelWeight
    split
    · split
      · exact rectanglePositive _
      · exact zero_lt_one
    · exact zero_lt_one
  refine Relation.ReflTransGen.mono ?_ m μ (labelledMove_connected m μ)
  rintro a b ⟨i, j, edge⟩
  rw [sourceTransition_eq_doob a b rectangleProduct, doob,
    columnKernel_eq_labelledKernel a b]
  apply div_pos _ (positive a)
  apply mul_pos _ (positive b)
  unfold labelledKernel
  have hle := Finset.single_le_sum (s := Finset.univ)
    (f := fun label : Fin (k + 1) × Fin (k + 1) =>
      if LabelledMove (reducedCycle a) (reducedCycle b) label.1 label.2
      then rectangleLabelWeight label.1 label.2 else 0)
    (fun label _ => by split; exacts [(weightPositive _ _).le, le_rfl])
    (Finset.mem_univ (i, j))
  rw [ite_eq_left edge] at hle
  exact (weightPositive i j).trans_le hle

private def RootTwin {n : ℕ} (E : Finset (Fin n × Fin n)) (p : Fin n × Fin n) : Prop :=
  p.1 < p.2 ∧ p ∈ E ∧
    let s := Equiv.swap p.1 p.2
    (E.erase p).map (Equiv.prodCongr s s).toEmbedding = E.erase p

private def RootMirror {n : ℕ} : Finset (Fin n × Fin n) → List (Fin n × Fin n) → Prop
  | _, [] => False
  | E, [p] => RootTwin E p
  | E, p :: q :: qs =>
      let r := (q.2, p.1)
      r ∈ E ∧ RootTwin (E.erase r) p ∧ RootMirror (E.erase r) (q :: qs)

private theorem rootTwin_of_incidence {n : ℕ} {E : Finset (Fin n × Fin n)} {a b : Fin n}
    (hab : a < b) (hp : (a, b) ∈ E) (forward : ∀ p ∈ E, p.1 < p.2)
    (incoming : ∀ i, i ≠ a → i ≠ b → ((i, a) ∈ E ↔ (i, b) ∈ E))
    (outgoing : ∀ j, j ≠ a → j ≠ b → ((a, j) ∈ E ↔ (b, j) ∈ E)) :
    RootTwin E (a, b) := by
  refine ⟨hab, hp, ?_⟩
  let s := Equiv.swap a b
  ext ⟨i, j⟩
  rw [Finset.mem_map_equiv]
  change (s.symm i, s.symm j) ∈ E.erase (a, b) ↔ (i, j) ∈ E.erase (a, b)
  have hs : s.symm = s := Equiv.symm_swap a b
  rw [hs]
  have hn := ne_of_lt hab
  have haa : (a, a) ∉ E := fun h => lt_irrefl _ (forward _ h)
  have hbb : (b, b) ∉ E := fun h => lt_irrefl _ (forward _ h)
  have hba : (b, a) ∉ E := fun h => hab.not_gt (forward _ h)
  by_cases hia : i = a
  · subst i
    by_cases hja : j = a
    · subst j
      simp [s, haa, hbb]
    by_cases hjb : j = b
    · subst j
      simp [s, hba]
    simpa [s, Equiv.swap_apply_of_ne_of_ne hja hjb, Finset.mem_erase, hn, hjb] using
      (outgoing j hja hjb).symm
  by_cases hib : i = b
  · subst i
    by_cases hja : j = a
    · subst j
      simp [s, hba]
    by_cases hjb : j = b
    · subst j
      simp [s, haa, hbb]
    simpa [s, Equiv.swap_apply_of_ne_of_ne hja hjb, Finset.mem_erase, hn, hjb] using
      outgoing j hja hjb
  by_cases hja : j = a
  · subst j
    simpa [s, Equiv.swap_apply_of_ne_of_ne hia hib, Finset.mem_erase, hia] using
      (incoming i hia hib).symm
  by_cases hjb : j = b
  · subst j
    simpa [s, Equiv.swap_apply_of_ne_of_ne hia hib, Finset.mem_erase, hia] using
      incoming i hia hib
  simp [s, Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_of_ne_of_ne hja hjb]

private theorem RootTwin.eval_zero {R : Type*} [CommRing R] {n : ℕ} {E : Finset (Fin n × Fin n)}
    {p : Fin n × Fin n} (h : RootTwin E p) (f : ℤ → R) (v : Fin n → ℤ)
    (hv : v p.1 + 1 = v p.2) : evalFiniteRoots f E v = 0 := by
  exact evalFiniteRoots_twin_zero f E p.1 p.2 (ne_of_lt h.1) h.2.1 h.2.2 v hv

/-- The finite-product form of BMPS Mirror Lemma I. The mirror pairs are listed
from bottom to top, and the first asymmetric root links two consecutive pairs. -/
private theorem RootMirror.eval_zero {R : Type*} [CommRing R] {n : ℕ} (f : ℤ → R)
    (path : List (Fin n × Fin n)) (E : Finset (Fin n × Fin n))
    (hm : RootMirror E path)
    (ho : path.Pairwise (fun p q => q.2 < p.1))
    (hf : ∀ p ∈ path, p.1 < p.2)
    (v : Fin n → ℤ) (z : Fin n × Fin n) (hz : z ∈ path)
    (hv : ∀ p ∈ path, v p.1 + (if p = z then 1 else 0) = v p.2) :
    evalFiniteRoots f E v = 0 := by
  induction path generalizing E v z with
  | nil => cases hz
  | cons p tail ih =>
    cases tail with
    | nil =>
      have hpz : p = z := (List.mem_singleton.mp hz).symm
      exact RootTwin.eval_zero hm f v (by simpa [hpz] using hv p (by simp))
    | cons q qs =>
      let r := (q.2, p.1)
      change r ∈ E ∧ RootTwin (E.erase r) p ∧ RootMirror (E.erase r) (q :: qs) at hm
      obtain ⟨hr, hp, hm⟩ := hm
      obtain ⟨ho, htail⟩ := List.pairwise_cons.mp ho
      have hqp := ho q (by simp)
      have hq := hf q (by simp)
      have hf' : ∀ a ∈ q :: qs, a.1 < a.2 := fun a ha => hf a (List.mem_cons_of_mem _ ha)
      have hpv := hv p (by simp)
      rw [evalFiniteRoots_erase f hr]
      let w := v + (Pi.single q.2 1 - Pi.single p.1 1)
      change evalFiniteRoots f (E.erase r) v - evalFiniteRoots f (E.erase r) w = 0
      by_cases hpz : p = z
      · have hzv := hp.eval_zero f v (by simpa [hpz] using hpv)
        have hw : ∀ a ∈ q :: qs, w a.1 + (if a = q then 1 else 0) = w a.2 := by
          intro a ha
          have haorder := ho a ha
          have halt := hf' a ha
          have hane : a ≠ p := fun h => by rw [h] at haorder; exact (not_lt_of_ge hp.1.le) haorder
          have hvan : v a.1 = v a.2 := by
            simpa [hpz.symm, hane] using hv a (List.mem_cons_of_mem _ ha)
          rcases List.mem_cons.mp ha with rfl | ha
          · simp [w, Pi.single_eq_of_ne (ne_of_lt hq), Pi.single_eq_of_ne (ne_of_lt hqp),
              Pi.single_eq_of_ne (ne_of_lt (hq.trans hqp)), hvan]
          · have hqa := (List.pairwise_cons.mp htail).1 a ha
            have haneq : a ≠ q := fun h => by rw [h] at hqa; exact (not_lt_of_ge hq.le) hqa
            simp [w, haneq, Pi.single_eq_of_ne (ne_of_lt (hqa.trans hq)),
              Pi.single_eq_of_ne (ne_of_lt (halt.trans (hqa.trans hq))),
              Pi.single_eq_of_ne (ne_of_lt haorder),
              Pi.single_eq_of_ne (ne_of_lt (halt.trans haorder)), hvan]
        rw [hzv, ih (E.erase r) hm htail hf' w q (by simp) hw, sub_self]
      · have hz' : z ∈ q :: qs := (List.mem_cons.mp hz).resolve_left (Ne.symm hpz)
        have hzv := ih (E.erase r) hm htail hf' v z hz'
          (fun a ha => hv a (List.mem_cons_of_mem _ ha))
        have hwp : w p.1 + 1 = w p.2 := by
          have he : v p.1 = v p.2 := by simpa [hpz] using hpv
          simp [w, Pi.single_eq_of_ne (ne_of_gt hqp),
            Pi.single_eq_of_ne (ne_of_gt (hqp.trans hp.1)),
            Pi.single_eq_of_ne (ne_of_gt hp.1), he]
        rw [hzv, hp.eval_zero f w hwp, sub_self]

private def boundedWeight {n : ℕ} (k : ℕ) (v : Fin n → ℤ) : Prop :=
  Antitone v ∧ ∀ i, 0 ≤ v i ∧ v i ≤ k

private def weightRoots {n : ℕ} (k : ℕ) (v : Fin n → ℤ) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ (p.2.val : ℤ) + v p.1 ≤ p.1.val + k

private noncomputable def weightValue {n : ℕ} (k : ℕ) (v : Fin n → ℤ) : ℚ :=
  evalFiniteRoots reciprocalFactorial (weightRoots k v) v

private def weightBoundary {n : ℕ} (k : ℕ) (v : Fin n → ℤ) (a b : Fin n) :
    Finset (Fin n × Fin n) :=
  (weightRoots k v).filter fun p =>
    p.2 = a ∧ (b.val : ℤ) + v p.1 = p.1.val + (k : ℤ) + 1

private theorem weightRoots_twin_sdiff {n : ℕ} (v : Fin n → ℤ) {a b : Fin n}
    (hab : b.val = a.val + 1) (hv : v a + 1 = v b) (hb : v b ≤ k) :
    RootTwin (weightRoots k v \ weightBoundary k v a b) (a, b) := by
  have hn : a < b := Fin.lt_def.mpr (by omega)
  have mem (i j : Fin n) : (i, j) ∈ weightRoots k v \ weightBoundary k v a b ↔
      i.val < j.val ∧ (j.val : ℤ) + v i ≤ i.val + k ∧
        (j ≠ a ∨ (b.val : ℤ) + v i ≠ i.val + (k : ℤ) + 1) := by
    simp only [weightBoundary, Finset.mem_sdiff, Finset.mem_filter, weightRoots,
      Finset.mem_univ, true_and, Fin.lt_def]
    tauto
  apply rootTwin_of_incidence hn
  · rw [mem]
    exact ⟨by omega, by omega, Or.inl hn.ne'⟩
  · intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.1
  · intro i hia hib
    rw [mem, mem]
    have hia' : i.val ≠ a.val := fun h => hia (Fin.ext h)
    have hib' : i.val ≠ b.val := fun h => hib (Fin.ext h)
    simp [hn.ne']
    omega
  · intro j hja hjb
    rw [mem, mem]
    have hja' : j.val ≠ a.val := fun h => hja (Fin.ext h)
    have hjb' : j.val ≠ b.val := fun h => hjb (Fin.ext h)
    simp [hja]
    omega

private theorem weightValue_transfer_to_boundary {n : ℕ} (v : Fin n → ℤ)
    {a b c : Fin n} (hab : b.val = a.val + 1) (hv : v a + 1 = v b) (hb : v b ≤ k)
    (hS : weightBoundary k v a b = {(c, a)}) :
    evalFiniteRoots reciprocalFactorial (weightRoots k v) v =
      evalFiniteRoots reciprocalFactorial ((weightRoots k v).erase (c, a))
        (v + (Pi.single c 1 - Pi.single b 1)) := by
  have hc : (c, a) ∈ weightBoundary k v a b := by simp [hS]
  have hroot := (Finset.mem_filter.mp hc).1
  have hca : c < a := (Finset.mem_filter.mp hroot).2.1
  have hab' : a < b := Fin.lt_def.mpr (by omega)
  have h := weightRoots_twin_sdiff v hab hv hb
  rw [hS, Finset.sdiff_singleton_eq_erase] at h
  rw [evalFiniteRoots_erase _ hroot, h.eval_zero reciprocalFactorial v hv, zero_sub]
  let w := v + (Pi.single c 1 - Pi.single a 1)
  rw [← evalFiniteRoots_twin reciprocalFactorial _ a b (ne_of_lt hab') h.2.1 h.2.2 w]
  congr 1
  funext i
  by_cases hia : i = a
  · subst i
    simp [w, ne_of_gt hca, ne_of_lt hab', ne_of_gt (hca.trans hab'), ← hv]
  by_cases hib : i = b
  · subst i
    simp [w, ne_of_gt hca, ne_of_gt hab', ne_of_gt (hca.trans hab')]
    omega
  simp [w, Equiv.swap_apply_of_ne_of_ne hia hib, hia, hib]

private def cutoffRoots {n : ℕ} (cutoff : Fin n → ℤ) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ (p.2.val : ℤ) < cutoff p.1

private theorem mem_cutoffRoots {n : ℕ} (cutoff : Fin n → ℤ) (a b : Fin n) :
    (a, b) ∈ cutoffRoots cutoff ↔ a < b ∧ (b.val : ℤ) < cutoff a := by
  simp [cutoffRoots]

private theorem weightRoots_eq_cutoffRoots {n : ℕ} (v : Fin n → ℤ) :
    weightRoots k v = cutoffRoots (fun i => (i.val : ℤ) + k + 1 - v i) := by
  ext ⟨i, j⟩
  rw [mem_cutoffRoots]
  simp only [weightRoots, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private theorem cutoffRoots_erase_boundary {n : ℕ} (cutoff : Fin n → ℤ) (a b : Fin n)
    (hb : cutoff a = (b.val : ℤ) + 1) :
    cutoffRoots (Function.update cutoff a (b.val : ℤ)) =
      (cutoffRoots cutoff).erase (a, b) := by
  ext ⟨i, j⟩
  rw [Finset.mem_erase, mem_cutoffRoots, mem_cutoffRoots]
  by_cases hi : i = a
  · subst i
    by_cases hj : j = b
    · subst j
      simp
    · have hj' : j.val ≠ b.val := fun h => hj (Fin.ext h)
      simp [hj]
      omega
  · simp [hi]

private theorem cutoffRoots_twin {n : ℕ} (cutoff : Fin n → ℤ) (p : Fin n × Fin n)
    (hadj : p.2.val = p.1.val + 1) (heq : cutoff p.1 = cutoff p.2)
    (hroom : (p.2.val : ℤ) < cutoff p.1)
    (hceiling : ∀ i, i < p.1 → cutoff i ≠ p.2.val) :
    RootTwin (cutoffRoots cutoff) p := by
  obtain ⟨a, b⟩ := p
  have hab : a < b := Fin.lt_def.mpr (by change b.val = a.val + 1 at hadj; omega)
  apply rootTwin_of_incidence hab ((mem_cutoffRoots _ _ _).mpr ⟨hab, hroom⟩)
  · exact fun p hp => (Finset.mem_filter.mp hp).2.1
  · intro i hia hib
    rw [mem_cutoffRoots, mem_cutoffRoots]
    have hia' : i.val ≠ a.val := fun h => hia (Fin.ext h)
    have hib' : i.val ≠ b.val := fun h => hib (Fin.ext h)
    by_cases hi : i < a
    · have hne := hceiling i hi
      change cutoff i ≠ (b.val : ℤ) at hne
      change b.val = a.val + 1 at hadj
      simp only [Fin.lt_def] at *
      omega
    · change b.val = a.val + 1 at hadj
      simp only [Fin.lt_def] at *
      omega
  · intro j hja hjb
    rw [mem_cutoffRoots, mem_cutoffRoots]
    have hja' : j.val ≠ a.val := fun h => hja (Fin.ext h)
    have hjb' : j.val ≠ b.val := fun h => hjb (Fin.ext h)
    change b.val = a.val + 1 at hadj
    change cutoff a = cutoff b at heq
    simp only [Fin.lt_def] at *
    omega

private def MirrorColumns {n : ℕ} (cutoff : Fin n → ℤ) : List (Fin n × Fin n) → Prop
  | [] => False
  | [p] => ∀ i, i < p.1 → cutoff i ≠ p.2.val
  | p :: q :: qs => cutoff q.1 = p.1.val ∧ cutoff q.2 = p.2.val ∧
      (∀ i, i < p.1 → cutoff i = p.2.val → i = q.2) ∧ MirrorColumns cutoff (q :: qs)

private theorem MirrorColumns.of_eq_before {n : ℕ} {cutoff cutoff' : Fin n → ℤ}
    (p : Fin n × Fin n) (ps : List (Fin n × Fin n))
    (ho : (p :: ps).Pairwise (fun p q => q.2 < p.1))
    (hpairs : ∀ q ∈ ps, q.1 < q.2)
    (he : ∀ i, i < p.1 → cutoff' i = cutoff i)
    (hm : MirrorColumns cutoff (p :: ps)) : MirrorColumns cutoff' (p :: ps) := by
  induction ps generalizing p with
  | nil =>
    change ∀ i, i < p.1 → cutoff' i ≠ p.2.val
    exact fun i hi => he i hi ▸ hm i hi
  | cons q qs ih =>
    obtain ⟨hq1, hq2, huniq, htail⟩ := hm
    obtain ⟨ho, ho'⟩ := List.pairwise_cons.mp ho
    have hq := ho q (by simp)
    have hq' := hpairs q (by simp)
    refine ⟨(he q.1 (hq'.trans hq)).trans hq1, (he q.2 hq).trans hq2, ?_, ?_⟩
    · exact fun i hi hv => huniq i hi ((he i hi).symm.trans hv)
    · exact ih q ho' (fun i hi => hpairs i (List.mem_cons_of_mem _ hi))
        (fun i hi => he i (hi.trans (hq'.trans hq))) htail

/-- Convert a chain of adjacent boundary columns into the root sets used for mirror cancellation. -/
private theorem rootMirror_of_cutoff {n : ℕ} (cutoff : Fin n → ℤ) (p : Fin n × Fin n)
    (ps : List (Fin n × Fin n))
    (ho : (p :: ps).Pairwise (fun p q => q.2 < p.1))
    (hadj : ∀ q ∈ p :: ps, q.2.val = q.1.val + 1)
    (hwall : cutoff p.1 = cutoff p.2)
    (hroom : (p.2.val : ℤ) < cutoff p.1)
    (hm : MirrorColumns cutoff (p :: ps)) :
    RootMirror (cutoffRoots cutoff) (p :: ps) := by
  induction ps generalizing p cutoff with
  | nil => exact cutoffRoots_twin cutoff p (hadj p (by simp)) hwall hroom hm
  | cons q qs ih =>
    obtain ⟨hq1, hq2, huniq, htail⟩ := hm
    obtain ⟨ho, ho'⟩ := List.pairwise_cons.mp ho
    have hqp := ho q (by simp)
    have hqa := hadj q (by simp)
    have hq : q.1 < q.2 := Fin.lt_def.mpr (by omega)
    have hpa := hadj p (by simp)
    let next := Function.update cutoff q.2 (p.1.val : ℤ)
    have he : ∀ i, i ≠ q.2 → next i = cutoff i := fun i hi =>
      Function.update_of_ne hi _ _
    have hp1 := he p.1 hqp.ne'
    have hp2 := he p.2 (hqp.trans (Fin.lt_def.mpr (by omega))).ne'
    have hedge : (q.2, p.1) ∈ cutoffRoots cutoff :=
      (mem_cutoffRoots _ _ _).mpr ⟨hqp, by omega⟩
    have hE : cutoffRoots next = (cutoffRoots cutoff).erase (q.2, p.1) :=
      cutoffRoots_erase_boundary cutoff q.2 p.1 (by omega)
    have hceiling (i : Fin n) (hi : i < p.1) : next i ≠ p.2.val := by
      by_cases h : i = q.2
      · subst i
        simp [next]
        omega
      · rw [he i h]
        exact fun hc => h (huniq i hi hc)
    have hmirror := cutoffRoots_twin next p hpa
      (hp1.trans (hwall.trans hp2.symm)) (hp1.symm ▸ hroom) hceiling
    have hnext : next q.2 = p.1.val := Function.update_self _ _ _
    have hqnext := he q.1 hq.ne
    have ho'' : ∀ r ∈ q :: qs, r.2.val = r.1.val + 1 := fun r hr =>
      hadj r (List.mem_cons_of_mem _ hr)
    have htail' : MirrorColumns next (q :: qs) :=
      MirrorColumns.of_eq_before q qs ho'
        (fun r hr => Fin.lt_def.mpr (by have := ho'' r (List.mem_cons_of_mem _ hr); omega))
        (fun i hi => he i (hi.trans hq).ne) htail
    have hrec := ih next q ho' ho'' (hqnext.trans (hq1.trans hnext.symm))
      (by rw [hqnext, hq1]; exact_mod_cast hqp) htail'
    change (q.2, p.1) ∈ cutoffRoots cutoff ∧
      RootTwin ((cutoffRoots cutoff).erase (q.2, p.1)) p ∧
      RootMirror ((cutoffRoots cutoff).erase (q.2, p.1)) (q :: qs)
    exact ⟨hedge, hE ▸ hmirror, hE ▸ hrec⟩

private theorem weightValue_zero_of_mirror_columns {n : ℕ} (v : Fin n → ℤ)
    (p : Fin n × Fin n) (ps : List (Fin n × Fin n))
    (ho : (p :: ps).Pairwise (fun p q => q.2 < p.1))
    (hadj : ∀ q ∈ p :: ps, q.2.val = q.1.val + 1)
    (hdefect : v p.1 + 1 = v p.2) (hbound : v p.2 ≤ k)
    (hequal : ∀ q ∈ ps, v q.1 = v q.2)
    (hm : MirrorColumns (fun i => (i.val : ℤ) + k + 1 - v i) (p :: ps)) :
    weightValue k v = 0 := by
  let cutoff (i : Fin n) : ℤ := (i.val : ℤ) + k + 1 - v i
  have hp := hadj p (by simp)
  have ht := rootMirror_of_cutoff cutoff p ps ho hadj (by dsimp [cutoff]; omega)
    (by dsimp [cutoff]; omega) hm
  rw [weightValue, weightRoots_eq_cutoffRoots]
  apply ht.eval_zero reciprocalFactorial (p :: ps) (cutoffRoots cutoff) ho
    (fun q hq => Fin.lt_def.mpr (by have := hadj q hq; omega)) v p (by simp)
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · simpa using hdefect
  · have hpq := List.pairwise_cons.mp ho |>.1 q hq
    have hqa := hadj q (List.mem_cons_of_mem _ hq)
    have hne : q ≠ p := by intro h; subst q; rw [Fin.lt_def] at hpq; omega
    simpa [hne] using hequal q hq

private def ExitColumns {n : ℕ} (cutoff : Fin n → ℤ) (r : Fin n) :
    List (Fin n × Fin n) → Prop
  | [] => False
  | [p] => r < p.1 ∧ cutoff r = p.2.val ∧
      ∀ i, i.val + 1 = r.val → cutoff i < p.1.val
  | p :: q :: qs => cutoff q.1 = p.1.val ∧ cutoff q.2 = p.2.val ∧
      ExitColumns cutoff r (q :: qs)

private theorem cutoff_mirror_or_exit {n : ℕ} (cutoff : Fin n → ℤ)
    (p : Fin n × Fin n) (hadj : p.2.val = p.1.val + 1)
    (hstrict : StrictMonoOn cutoff {i | i < p.1}) :
    ∃ ps : List (Fin n × Fin n),
      (p :: ps).Pairwise (fun p q => q.2 < p.1) ∧
      (∀ q ∈ p :: ps, q.2.val = q.1.val + 1) ∧
      (MirrorColumns cutoff (p :: ps) ∨ ∃ r, ExitColumns cutoff r (p :: ps)) := by
  classical
  generalize hm : p.1.val = m
  induction m using Nat.strong_induction_on generalizing p with
  | h m ih =>
    by_cases hex : ∃ r : Fin n, r < p.1 ∧ cutoff r = p.2.val
    · obtain ⟨r, hr, hc⟩ := hex
      have exit (h : ∀ i : Fin n, i.val + 1 = r.val → cutoff i < p.1.val) :
          ∃ ps : List (Fin n × Fin n),
            (p :: ps).Pairwise (fun p q => q.2 < p.1) ∧
            (∀ q ∈ p :: ps, q.2.val = q.1.val + 1) ∧
            (MirrorColumns cutoff (p :: ps) ∨ ∃ r, ExitColumns cutoff r (p :: ps)) :=
        ⟨[], by simp, by simpa using hadj, Or.inr ⟨r, hr, hc, h⟩⟩
      by_cases hzero : r.val = 0
      · exact exit (fun i hi => by omega)
      let l : Fin n := ⟨r.val - 1, by have := r.isLt; omega⟩
      have hlr : l < r := Fin.lt_def.mpr (by dsimp [l]; omega)
      have hl : l < p.1 := hlr.trans hr
      have hlt := hstrict hl hr hlr
      by_cases hmirror : cutoff l = p.1.val
      · let q := (l, r)
        have hmq : l.val < m := by rw [← hm]; exact Fin.lt_def.mp hl
        have hqa : q.2.val = q.1.val + 1 := by dsimp [q, l]; omega
        obtain ⟨qs, ho, ha, hx⟩ := ih l.val hmq q hqa
          (hstrict.mono (fun i hi => hi.trans hl)) rfl
        have hone (i : Fin n) (hi : i < p.1) (hci : cutoff i = p.2.val) : i = r :=
          hstrict.injOn hi hr (hci.trans hc.symm)
        refine ⟨q :: qs, List.pairwise_cons.mpr ⟨?_, ho⟩, ?_, ?_⟩
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact hr
          · exact ((List.pairwise_cons.mp ho).1 t ht).trans hl
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact hadj
          · exact ha t ht
        · rcases hx with hz | ⟨x, hx⟩
          · exact Or.inl ⟨hmirror, hc, hone, hz⟩
          · exact Or.inr ⟨x, hmirror, hc, hx⟩
      · apply exit
        intro i hi
        have hil : i = l := Fin.ext (by dsimp [l]; omega)
        subst i
        omega
    · refine ⟨[], by simp, by simpa using hadj, Or.inl ?_⟩
      exact fun i hi hv => hex ⟨i, hi, hv⟩

private theorem evalFiniteRoots_powerset {R : Type*} [CommRing R] {n : ℕ}
    (f : ℤ → R) (E : Finset (Fin n × Fin n)) (v : Fin n → ℤ) :
    evalFiniteRoots f E v = ∑ U ∈ E.powerset, (-1 : R) ^ U.card *
      ∏ i, f (v i + (((U.filter fun p => p.1 = i).card : ℤ) - (U.filter fun p => p.2 = i).card)) := by
  let g : (Fin n → ℤ) → R := fun e => ∏ i, f (v i + e i)
  calc
    evalFiniteRoots f E v =
        Omega.RaisingOperatorDeterminant.exteriorEval g (finiteRootProduct E) := rfl
    _ = ∑ U ∈ E.powerset, (-1 : R) ^ U.card *
          g (fun i => ((U.filter fun p => p.1 = i).card : ℤ) -
            ((U.filter fun p => p.2 = i).card : ℤ)) :=
      Omega.RaisingOperatorDeterminant.eval_rootProduct g E
    _ = _ := by simp only [g]

private theorem weightValue_integerRows (m : Multiplicities k) :
    weightValue k (integerRows (rows m)) = sourceCoefficient m := by
  have hroots : weightRoots k (integerRows (rows m)) = raisingPairs k (rows m) := by
    ext ⟨a, b⟩
    simp only [weightRoots, raisingPairs, integerRows, Finset.mem_filter,
      Finset.mem_univ, true_and, ← Nat.cast_add, Nat.cast_le]
  rw [weightValue, hroots]
  rw [evalFiniteRoots_powerset]
  refine Finset.sum_congr rfl fun U _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [add_sub_assoc]
  rfl

private theorem reciprocalFactorial_mul_index (a : ℤ) :
    (a : ℚ) * reciprocalFactorial a = reciprocalFactorial (a - 1) := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · have h' : a - 1 < 0 := by omega
    simp [Omega.RaisingOperatorDeterminant.reciprocalFactorial, h, h']
  · norm_num [Omega.RaisingOperatorDeterminant.reciprocalFactorial]
  · have ha : 0 ≤ a := h.le
    have ha' : 0 ≤ a - 1 := by omega
    have hn : (a - 1).toNat + 1 = a.toNat := by omega
    have hc : (a.toNat : ℚ) = (a : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg ha
    have hfac : a.toNat.factorial = a.toNat * (a - 1).toNat.factorial := by
      conv_lhs => rw [← hn, Nat.factorial_succ, hn]
    simp only [Omega.RaisingOperatorDeterminant.reciprocalFactorial, ite_eq_right (not_lt.mpr ha),
      ite_eq_right (not_lt.mpr ha')]
    rw [hfac, Nat.cast_mul, hc]
    have hq : (a : ℚ) ≠ 0 := by exact_mod_cast h.ne'
    field_simp

private theorem reciprocalFactorial_prod_lower_sum {n : ℕ} (w : Fin n → ℤ) :
    ((∑ i, w i : ℤ) : ℚ) * (∏ i, reciprocalFactorial (w i)) =
      ∑ j : Fin n, ∏ i : Fin n,
        reciprocalFactorial (w i - (Pi.single j (1 : ℤ) : Fin n → ℤ) i) := by
  classical
  rw [Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  let t := Finset.univ.erase j
  let u : Fin n → ℤ := w - Pi.single j 1
  have hw : (∏ i, reciprocalFactorial (w i)) =
      reciprocalFactorial (w j) * ∏ i ∈ t, reciprocalFactorial (w i) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
  have hu : (∏ i, reciprocalFactorial (u i)) =
      reciprocalFactorial (u j) * ∏ i ∈ t, reciprocalFactorial (u i) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
  change _ = ∏ i, reciprocalFactorial (u i)
  rw [hw, hu, ← mul_assoc, reciprocalFactorial_mul_index]
  congr 1
  · simp [u]
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hne := (Finset.mem_erase.mp hi).1
    simp [u, Pi.single_eq_of_ne hne]

private theorem evalFiniteRoots_lower_sum {n : ℕ} (E : Finset (Fin n × Fin n))
    (v : Fin n → ℤ) :
    ((∑ i, v i : ℤ) : ℚ) * evalFiniteRoots reciprocalFactorial E v =
      ∑ i, evalFiniteRoots reciprocalFactorial E (v - Pi.single i 1) := by
  classical
  let x (U : Finset (Fin n × Fin n)) (i : Fin n) : ℤ :=
    ((U.filter fun p => p.1 = i).card : ℤ) - (U.filter fun p => p.2 = i).card
  let value (U : Finset (Fin n × Fin n)) (w : Fin n → ℤ) : ℚ :=
    (-1 : ℚ) ^ U.card * ∏ i, reciprocalFactorial (w i)
  have hexpand (w : Fin n → ℤ) :
      evalFiniteRoots reciprocalFactorial E w = ∑ U ∈ E.powerset, value U (w + x U) :=
    evalFiniteRoots_powerset reciprocalFactorial E w
  have hcard (U : Finset (Fin n × Fin n)) (p : Fin n × Fin n → Fin n) :
      ∑ i, ((U.filter fun r => p r = i).card : ℤ) = U.card := by
    rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise (fun r _ => Finset.mem_univ (p r))]
  have hsum (U : Finset (Fin n × Fin n)) : ∑ i, (v + x U) i = ∑ i, v i := by
    simp only [x, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      hcard U Prod.fst, hcard U Prod.snd, sub_self, add_zero]
  have hpoint (U : Finset (Fin n × Fin n)) :
      ((∑ i, v i : ℤ) : ℚ) * value U (v + x U) =
        ∑ j : Fin n, value U (v - Pi.single j 1 + x U) := by
    unfold value
    rw [← Finset.mul_sum, mul_left_comm, ← hsum U]
    apply congrArg ((-1 : ℚ) ^ U.card * ·)
    rw [reciprocalFactorial_prod_lower_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
    change reciprocalFactorial (v i + x U i - (Pi.single j (1 : ℤ) : Fin n → ℤ) i) =
      reciprocalFactorial (v i - (Pi.single j (1 : ℤ) : Fin n → ℤ) i + x U i)
    congr 1
    abel
  simp only [hexpand]
  rw [Finset.mul_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun U _ => hpoint U

private theorem weightRoots_lower {n : ℕ} (v : Fin n → ℤ) (i : Fin n) (hi : v i ≤ k)
    (d : Fin n) (hd : (d.val : ℤ) = i.val + (k : ℤ) + 1 - v i) :
    (i, d) ∈ weightRoots k (v - Pi.single i 1) ∧
    (weightRoots k (v - Pi.single i 1)).erase (i, d) = weightRoots k v := by
  have hid : i < d := by rw [Fin.lt_def]; omega
  constructor
  · simp [weightRoots, hid]
    omega
  · ext ⟨a, b⟩
    simp only [weightRoots, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
      true_and, Pi.sub_apply, Pi.single_apply]
    by_cases ha : a = i
    · subst a
      by_cases hb : b = d
      · subst b
        simp
        omega
      · simp [hb]
        have hval : b.val ≠ d.val := fun h => hb (Fin.ext h)
        omega
    · simp [ha]

private theorem weightRoots_lower_of_outside {n : ℕ} (v : Fin n → ℤ) (i : Fin n)
    (hd : (n : ℤ) ≤ i.val + (k : ℤ) + 1 - v i) :
    weightRoots k (v - Pi.single i 1) = weightRoots k v := by
  ext ⟨a, b⟩
  simp only [weightRoots, Finset.mem_filter, Finset.mem_univ, true_and,
    Pi.sub_apply, Pi.single_apply]
  by_cases ha : a = i
  · subst a
    simp
    have hb := b.isLt
    omega
  · simp [ha]

/-- One adjacent transfer in scalar straightening, corresponding to BMPS Lemma 7.4. -/
private theorem weightValue_straighten_adjacent {n : ℕ} (v : Fin n → ℤ)
    {a b c : Fin n} (hab : b.val = a.val + 1) (hv : v a + 1 = v b) (hb : v b ≤ k)
    (hS : weightBoundary k v a b = {(c, a)}) :
    weightValue k v = weightValue k (v + (Pi.single c 1 - Pi.single b 1)) := by
  have hc : (c, a) ∈ weightBoundary k v a b := by simp [hS]
  obtain ⟨hcroot, _, hcut⟩ := Finset.mem_filter.mp hc
  have hca : c < a := (Finset.mem_filter.mp hcroot).2.1
  have hcut' : (b.val : ℤ) + v c = c.val + (k : ℤ) + 1 := hcut
  have hab' : a < b := Fin.lt_def.mpr (by omega)
  let u : Fin n → ℤ := v + Pi.single c 1
  let w : Fin n → ℤ := u - Pi.single b 1
  have hw : v + (Pi.single c 1 - Pi.single b 1) = w := by dsimp [w, u]; abel
  have hua : u a = v a := by simp [u, hca.ne']
  have hub : u b = v b := by simp [u, (hca.trans hab').ne']
  have hE : weightRoots k u = (weightRoots k v).erase (c, a) := by
    ext ⟨i, j⟩
    by_cases hi : i = c
    · subst i
      by_cases hj : j = a
      · subst j
        simp [weightRoots, u, hca]
        omega
      · have hj' : j.val ≠ a.val := fun h => hj (Fin.ext h)
        simp [weightRoots, u, hj]
        omega
    · simp [weightRoots, u, hi]
  have ht := weightRoots_twin_sdiff v hab hv hb
  rw [hS, Finset.sdiff_singleton_eq_erase, ← hE] at ht
  rw [weightValue, weightValue, hw, weightValue_transfer_to_boundary v hab hv hb hS, ← hE, hw]
  let d : ℤ := b.val + (k : ℤ) + 1 - u b
  by_cases hd : d < n
  · have hd0 : 0 ≤ d := by dsimp [d]; omega
    let j : Fin n := ⟨d.toNat, by omega⟩
    have hj : (j.val : ℤ) = d := Int.toNat_of_nonneg hd0
    obtain ⟨hp, hr⟩ := weightRoots_lower u b (hub ▸ hb) j hj
    have hbj : b < j := (Finset.mem_filter.mp hp).2.1
    have hshift : w + (Pi.single b 1 - Pi.single j 1) = u - Pi.single j 1 := by
      dsimp [w]
      abel
    let t : Fin n → ℤ := u - Pi.single j 1
    have hvalue : t a + 1 = t b := by
      simpa [t, Pi.single_eq_of_ne (hab'.trans hbj).ne, Pi.single_eq_of_ne hbj.ne, hua, hub]
        using hv
    change evalFiniteRoots reciprocalFactorial (weightRoots k u) w =
      evalFiniteRoots reciprocalFactorial (weightRoots k w) w
    rw [show weightRoots k w = weightRoots k (u - Pi.single b 1) from rfl,
      evalFiniteRoots_erase _ hp, hr, hshift, ht.eval_zero reciprocalFactorial _ hvalue, sub_zero]
  · have he := weightRoots_lower_of_outside u b (not_lt.mp hd)
    change evalFiniteRoots reciprocalFactorial (weightRoots k u) w =
      evalFiniteRoots reciprocalFactorial (weightRoots k (u - Pi.single b 1)) w
    rw [he]

private def transferInterval {n : ℕ} (v : Fin n → ℤ) (c b t : ℕ) (i : Fin n) : ℤ :=
  v i + (if c ≤ i.val ∧ i.val < c + t then 1 else 0) -
    (if b ≤ i.val ∧ i.val < b + t then 1 else 0)

private theorem transferInterval_zero {n : ℕ} (v : Fin n → ℤ) (c b : ℕ) :
    transferInterval v c b 0 = v := by
  funext i
  have h (j : ℕ) : ¬ (j ≤ i.val ∧ i.val < j) := fun h => (Nat.not_lt_of_ge h.1) h.2
  simp only [transferInterval, ite_eq_right (h c), ite_eq_right (h b),
    add_zero, sub_zero]

private theorem transferInterval_succ {n : ℕ} (v : Fin n → ℤ) (c b : Fin n) (t : ℕ)
    (hc : c.val + t < n) (hb : b.val + t < n) :
    transferInterval v c.val b.val (t + 1) = transferInterval v c.val b.val t +
      (Pi.single (⟨c.val + t, hc⟩ : Fin n) 1 - Pi.single (⟨b.val + t, hb⟩ : Fin n) 1) := by
  funext i
  have interval (j : Fin n) (hj : j.val + t < n) :
      (if j.val ≤ i.val ∧ i.val < j.val + (t + 1) then (1 : ℤ) else 0) =
        (if j.val ≤ i.val ∧ i.val < j.val + t then 1 else 0) +
          (Pi.single (⟨j.val + t, hj⟩ : Fin n) (1 : ℤ) : Fin n → ℤ) i := by
    let q : Fin n := ⟨j.val + t, hj⟩
    by_cases he : i = q
    · subst i
      have hin : j.val ≤ q.val ∧ q.val < j.val + (t + 1) := by dsimp [q]; omega
      simp [hin, q]
    · have hne : i.val ≠ j.val + t := fun h => he (Fin.ext h)
      have hiff : (j.val ≤ i.val ∧ i.val < j.val + (t + 1)) ↔
          (j.val ≤ i.val ∧ i.val < j.val + t) := by omega
      change _ = _ + (Pi.single q (1 : ℤ) : Fin n → ℤ) i
      simp only [hiff, Pi.single_eq_of_ne he, add_zero]
  unfold transferInterval
  simp only [Pi.add_apply, Pi.sub_apply, interval c hc, interval b hb]
  abel

/-- Apply adjacent straightening across two constant intervals. The strict inequalities
on the original column thresholds isolate the raising root at each intermediate step. -/
private theorem weightValue_straighten_interval {n : ℕ} (v : Fin n → ℤ) (c b a : Fin n)
    (h : ℕ) (hab : b.val = a.val + 1) (hsep : c.val + h < b.val)
    (hfit : b.val + h ≤ n)
    (hdefect : v a + 1 = v b) (hbound : v b ≤ k)
    (hleft : ∀ i : Fin n, c.val ≤ i.val → i.val < c.val + h → v i = v c)
    (hright : ∀ i : Fin n, b.val ≤ i.val → i.val < b.val + h → v i = v b)
    (hcut : (b.val : ℤ) + v c = c.val + (k : ℤ) + 1)
    (hstrict : ∀ j : Fin n, c.val ≤ j.val → j.val < c.val + h →
      ∀ i : Fin n, i.val < b.val + h →
        (i < j → (i.val : ℤ) + (k : ℤ) + 1 - v i < j.val + k + 1 - v j) ∧
        (j < i → (j.val : ℤ) + (k : ℤ) + 1 - v j < i.val + k + 1 - v i)) :
    weightValue k v = weightValue k (transferInterval v c.val b.val h) := by
  have steps (t : ℕ) (ht : t ≤ h) :
      weightValue k v = weightValue k (transferInterval v c.val b.val t) := by
    induction t with
    | zero =>
      rw [transferInterval_zero]
    | succ t ih =>
      have ht' : t < h := by omega
      let q : Fin n := ⟨b.val + t, by omega⟩
      let p : Fin n := ⟨a.val + t, by omega⟩
      let r : Fin n := ⟨c.val + t, by omega⟩
      let w := transferInterval v c.val b.val t
      have hpq : q.val = p.val + 1 := by simp [p, q, hab, Nat.add_right_comm]
      have hrv : w r = v c := by
        rw [show v c = v r from (hleft r (by dsimp [r]; omega) (by dsimp [r]; omega)).symm]
        unfold w transferInterval
        rw [ite_eq_right (show ¬ (c.val ≤ r.val ∧ r.val < c.val + t) by dsimp [r]; omega),
          ite_eq_right (show ¬ (b.val ≤ r.val ∧ r.val < b.val + t) by dsimp [r]; omega)]
        simp
      have hqv : w q = v b := by
        rw [show v b = v q from (hright q (by dsimp [q]; omega) (by dsimp [q]; omega)).symm]
        unfold w transferInterval
        rw [ite_eq_right (show ¬ (c.val ≤ q.val ∧ q.val < c.val + t) by dsimp [q]; omega),
          ite_eq_right (show ¬ (b.val ≤ q.val ∧ q.val < b.val + t) by dsimp [q]; omega)]
        simp
      have hpv : w p + 1 = w q := by
        rw [hqv]
        by_cases ht0 : t = 0
        · subst t
          simpa [w, transferInterval_zero, p] using hdefect
        · have he := hright p (by dsimp [p]; omega) (by dsimp [p]; omega)
          unfold w transferInterval
          rw [ite_eq_right (show ¬ (c.val ≤ p.val ∧ p.val < c.val + t) by dsimp [p]; omega),
            ite_eq_left (show b.val ≤ p.val ∧ p.val < b.val + t by dsimp [p]; omega), he]
          omega
      have hmem (i : Fin n) : (i, p) ∈ weightBoundary k w p q ↔
          i < p ∧ (q.val : ℤ) + w i = i.val + (k : ℤ) + 1 := by
        simp only [weightBoundary, weightRoots, Finset.mem_filter, Finset.mem_univ,
          true_and, and_assoc, true_and]
        have hq := hpq
        constructor
        · intro x
          exact ⟨x.1, x.2.2⟩
        · rintro ⟨hi, he⟩
          exact ⟨hi, by omega, he⟩
      have hcutr : (q.val : ℤ) + w r = r.val + (k : ℤ) + 1 := by
        rw [hrv]
        dsimp [q, r]
        omega
      have hboundary : weightBoundary k w p q = {(r, p)} := by
        ext ⟨i, j⟩
        by_cases hj : j = p
        · subst j
          simp only [hmem, Finset.mem_singleton, Prod.mk.injEq, eq_self, and_true]
          constructor
          · rintro ⟨hi, he⟩
            by_contra hne
            have hi' : i.val < b.val + h := by rw [Fin.lt_def] at hi; dsimp [p] at hi; omega
            have hh := hstrict r (by dsimp [r]; omega) (by dsimp [r]; omega) i hi'
            have hre : v r = v c := hleft r (by dsimp [r]; omega) (by dsimp [r]; omega)
            rcases lt_or_gt_of_ne hne with hil | hri
            · have hc' := hh.1 hil
              have hnot : ¬ (b.val ≤ i.val ∧ i.val < b.val + t) := by
                rw [Fin.lt_def] at hil
                dsimp [r] at hil
                omega
              have hle : v i ≤ w i := by
                simp only [w, transferInterval, ite_eq_right hnot, sub_zero]
                split <;> omega
              omega
            · have hc' := hh.2 hri
              have hnot : ¬ (c.val ≤ i.val ∧ i.val < c.val + t) := by
                rw [Fin.lt_def] at hri
                dsimp [r] at hri
                omega
              have hle : w i ≤ v i := by
                simp only [w, transferInterval, ite_eq_right hnot, add_zero]
                split <;> omega
              omega
          · rintro rfl
            exact ⟨Fin.lt_def.mpr (by dsimp [r, p]; omega), hcutr⟩
        · simp [weightBoundary, hj]
      have he := weightValue_straighten_adjacent w hpq hpv (hqv ▸ hbound) hboundary
      rw [transferInterval_succ v c b t r.isLt q.isLt]
      exact (ih (by omega)).trans he
  exact steps h le_rfl

private theorem sum_transferInterval {n : ℕ} (v : Fin n → ℤ) (c b : Fin n) (h : ℕ)
    (hc : c.val + h ≤ n) (hb : b.val + h ≤ n) :
    ∑ i, transferInterval v c.val b.val h i = ∑ i, v i := by
  induction h with
  | zero => rw [transferInterval_zero]
  | succ h ih =>
    rw [transferInterval_succ v c b h (by omega) (by omega)]
    simpa [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib] using
      ih (by omega) (by omega)

private theorem transferInterval_cancel_middle {n : ℕ} (v : Fin n → ℤ) (a b c h : ℕ) :
    transferInterval (transferInterval v b c h) a b h = transferInterval v a c h := by
  funext i
  simp only [transferInterval]
  abel

private theorem boundedWeight_add_interval {n : ℕ} {v : Fin n → ℤ}
    (hv : boundedWeight k v) (c : Fin n) (h : ℕ) (hk : v c < k)
    (hstart : ∀ i, i < c → v c < v i) :
    boundedWeight k (fun i => v i + if c.val ≤ i.val ∧ i.val < c.val + h then 1 else 0) := by
  constructor
  · intro i j hij
    have hmono := hv.1 hij
    dsimp only
    split_ifs with hj hi <;> try omega
    have hi' : i < c := Fin.lt_def.mpr (by rw [Fin.le_def] at hij; omega)
    have hj' : c ≤ j := Fin.le_def.mpr hj.1
    have he := hstart i hi'
    have hle := hv.1 hj'
    omega
  · intro i
    have hi := hv.2 i
    dsimp only
    split_ifs with h
    · have hle := hv.1 (Fin.le_def.mpr h.1)
      omega
    · omega

private theorem boundedWeight_sub_interval {n : ℕ} {v : Fin n → ℤ}
    (hv : boundedWeight k v) (z : Fin n) (h : ℕ)
    (hpos : ∀ i : Fin n, z.val ≤ i.val → i.val < z.val + h → 0 < v i)
    (hend : ∀ i j : Fin n, z.val ≤ i.val → i.val < z.val + h → z.val + h ≤ j.val →
      v j < v i) :
    boundedWeight k (fun i => v i - if z.val ≤ i.val ∧ i.val < z.val + h then 1 else 0) := by
  constructor
  · intro i j hij
    have hmono := hv.1 hij
    by_cases hi : z.val ≤ i.val ∧ i.val < z.val + h
    · by_cases hj : z.val ≤ j.val ∧ j.val < z.val + h
      · simpa only [ite_eq_left hi, ite_eq_left hj, sub_le_sub_iff_right] using hmono
      have htop : z.val + h ≤ j.val := by rw [Fin.le_def] at hij; omega
      have he := hend i j hi.1 hi.2 htop
      simp only [ite_eq_left hi, ite_eq_right hj, sub_zero]
      omega
    · simp only [ite_eq_right hi, sub_zero]
      split <;> omega
  · intro i
    have hi := hv.2 i
    dsimp only
    split_ifs with h
    · have := hpos i h.1 h.2
      omega
    · omega

private theorem coverWeight_values {n : ℕ} (v : Fin n → ℤ) (z b c : Fin n)
    (hb : b.val = z.val + 1) (h : ℕ) :
    transferInterval (v - Pi.single z 1) c.val b.val h =
      fun i => v i + (if c.val ≤ i.val ∧ i.val < c.val + h then 1 else 0) -
        (if z.val ≤ i.val ∧ i.val < z.val + (h + 1) then 1 else 0) := by
  funext i
  simp only [transferInterval, Pi.sub_apply]
  by_cases hi : i = z
  · subst i
    have h1 : ¬ (b.val ≤ z.val ∧ z.val < b.val + h) := by omega
    have h2 : z.val ≤ z.val ∧ z.val < z.val + (h + 1) := by omega
    simp only [Pi.single_eq_same, ite_eq_right h1, ite_eq_left h2, sub_zero]
    abel
  · have hne : i.val ≠ z.val := fun h => hi (Fin.ext h)
    have he : (b.val ≤ i.val ∧ i.val < b.val + h) ↔
        (z.val ≤ i.val ∧ i.val < z.val + (h + 1)) := by omega
    simp only [Pi.single_eq_of_ne hi, sub_zero, he]

private theorem coverWeight_bounded {n : ℕ} {v : Fin n → ℤ} (hv : boundedWeight k v)
    (z b c : Fin n) (hb : b.val = z.val + 1) (h : ℕ) (hsep : c.val + h ≤ z.val)
    (hc : v c < k) (hstart : ∀ i, i < c → v c < v i)
    (hpos : ∀ i : Fin n, z.val ≤ i.val → i.val < z.val + (h + 1) → 0 < v i)
    (hend : ∀ i j : Fin n, z.val ≤ i.val → i.val < z.val + (h + 1) →
      z.val + (h + 1) ≤ j.val → v j < v i) :
    boundedWeight k (transferInterval (v - Pi.single z 1) c.val b.val h) := by
  rw [coverWeight_values v z b c hb h]
  let u (i : Fin n) : ℤ := v i + if c.val ≤ i.val ∧ i.val < c.val + h then 1 else 0
  have hu (i : Fin n) (hi : z.val ≤ i.val) : u i = v i := by
    simp only [u, ite_eq_right (show ¬ (c.val ≤ i.val ∧ i.val < c.val + h) by omega), add_zero]
  have hub : boundedWeight k u := boundedWeight_add_interval hv c h hc hstart
  apply boundedWeight_sub_interval (v := u) hub
  · intro i hi ht
    rw [hu i hi]
    exact hpos i hi ht
  · intro i j hi ht hj
    rw [hu i hi, hu j (by omega)]
    exact hend i j hi ht hj

private theorem transferInterval_self {n : ℕ} (v : Fin n → ℤ) (b h : ℕ) :
    transferInterval v b b h = v := by
  funext i
  simp [transferInterval]

/-- Transport the raised interval from a mirror pair to its preceding row block. -/
private theorem weightValue_cover_step {n : ℕ} {v : Fin n → ℤ}
    (hv : boundedWeight k v) (z b a s c : Fin n) (h : ℕ)
    (hb : b.val = z.val + 1) (hs : s.val = a.val + 1) (hsep : c.val + h < s.val)
    (hsize : s.val + h ≤ n) (hlower : s = b ∨ s.val + h ≤ z.val)
    (heq : v a = v s) (hsbound : s ≠ b → v s < k)
    (hleft : ∀ i : Fin n, c.val ≤ i.val → i.val < c.val + h → v i = v c)
    (hright : ∀ i : Fin n, s.val ≤ i.val → i.val < s.val + h → v i = v s)
    (hcut : (s.val : ℤ) + v c = c.val + (k : ℤ) + 1) :
    weightValue k (transferInterval (v - Pi.single z 1) s.val b.val h) =
      weightValue k (transferInterval (v - Pi.single z 1) c.val b.val h) := by
  let w := transferInterval (v - Pi.single z 1) s.val b.val h
  have hval (i : Fin n) :
      w i = v i + (if s.val ≤ i.val ∧ i.val < s.val + h then 1 else 0) -
        (if z.val ≤ i.val ∧ i.val < z.val + (h + 1) then 1 else 0) :=
    congrFun (coverWeight_values v z b s hb h) i
  by_cases hzero : h = 0
  · simp [hzero, transferInterval_zero]
  have hpos : 0 < h := Nat.pos_of_ne_zero hzero
  have hbefore (i : Fin n) (hi : i.val < s.val) (hiz : i < z) : w i = v i := by
    rw [hval, ite_eq_right (show ¬ (s.val ≤ i.val ∧ i.val < s.val + h) by omega),
      ite_eq_right (show ¬ (z.val ≤ i.val ∧ i.val < z.val + (h + 1)) by
        rw [Fin.lt_def] at hiz; omega), add_zero, sub_zero]
  have hleft' (i : Fin n) (hi : c.val ≤ i.val) (hip : i.val < c.val + h) :
      w i = w c := by
    have hsz : c.val + h ≤ z.val := by
      rcases hlower with he | hle
      · rw [he] at hsep
        omega
      · omega
    rw [hbefore i (by omega) (Fin.lt_def.mpr (by omega)),
      hbefore c (by omega) (Fin.lt_def.mpr (by omega))]
    exact hleft i hi hip
  have hrise (i : Fin n) (hi : s.val ≤ i.val) (hip : i.val < s.val + h) :
      w i = v i + if s = b then 0 else 1 := by
    rw [hval, ite_eq_left ⟨hi, hip⟩]
    by_cases he : s = b
    · rw [ite_eq_left he]
      rw [he] at hi hip
      rw [ite_eq_left (show z.val ≤ i.val ∧ i.val < z.val + (h + 1) by omega)]
      omega
    · rw [ite_eq_right he]
      have hsz := hlower.resolve_left he
      rw [ite_eq_right (show ¬ (z.val ≤ i.val ∧ i.val < z.val + (h + 1)) by omega)]
      omega
  have hsval := hrise s le_rfl (by omega)
  have hdefect : w a + 1 = w s := by
    by_cases he : s = b
    · have haz : a = z := Fin.ext (by rw [he] at hs; omega)
      subst a
      rw [hsval, hval, ite_eq_left he,
        ite_eq_right (show ¬ (s.val ≤ z.val ∧ z.val < s.val + h) by rw [he]; omega),
        ite_eq_left (show z.val ≤ z.val ∧ z.val < z.val + (h + 1) by omega)]
      omega
    · have hsz := hlower.resolve_left he
      rw [hsval, ite_eq_right he, hbefore a (by omega) (Fin.lt_def.mpr (by omega)), heq]
  have hbound : w s ≤ k := by
    rw [hsval]
    by_cases he : s = b
    · simpa [he] using (hv.2 s).2
    · rw [ite_eq_right he]
      have he' := hsbound he
      omega
  have hcval : w c = v c := by
    apply hbefore c (by omega)
    rcases hlower with he | hle
    · rw [he] at hsep
      exact Fin.lt_def.mpr (by omega)
    · exact Fin.lt_def.mpr (by omega)
  have hstrict (j : Fin n) (hj : c.val ≤ j.val) (hjt : j.val < c.val + h)
      (i : Fin n) (_hi : i.val < s.val + h) :
      (i < j → (i.val : ℤ) + (k : ℤ) + 1 - w i < j.val + k + 1 - w j) ∧
      (j < i → (j.val : ℤ) + (k : ℤ) + 1 - w j < i.val + k + 1 - w i) := by
    have hjval := (hleft' j hj hjt).trans hcval
    have hjv := hleft j hj hjt
    constructor
    · intro hij
      have hmono := hv.1 hij.le
      rw [Fin.lt_def] at hij
      have hiz : i < z := by
        apply Fin.lt_def.mpr
        rcases hlower with he | hle
        · rw [he] at hsep
          omega
        · omega
      rw [hjval, hbefore i (by omega) hiz]
      omega
    · intro hji
      have hmono := hv.1 hji.le
      rw [Fin.lt_def] at hji
      rw [hjval, hval]
      split_ifs with hp hn hn <;> omega
  have hstep := weightValue_straighten_interval w c s a h hs hsep hsize hdefect hbound hleft'
    (fun i hi ht => by rw [hrise i hi ht, hsval, hright i hi ht]) (by rwa [hcval]) hstrict
  rw [show w = transferInterval (v - Pi.single z 1) s.val b.val h from rfl,
    transferInterval_cancel_middle] at hstep
  exact hstep

private def ConstantRows {n : ℕ} (v : Fin n → ℤ) (a : Fin n) (h : ℕ) : Prop :=
  ∀ i : Fin n, a.val ≤ i.val → i.val < a.val + h → v i = v a

private theorem ExitColumns.of_eq_before {n : ℕ} {C C' : Fin n → ℤ}
    (c : Fin n) (p : Fin n × Fin n) (ps : List (Fin n × Fin n))
    (ho : (p :: ps).Pairwise (fun p q => q.2 < p.1))
    (hadj : ∀ q ∈ p :: ps, q.2.val = q.1.val + 1)
    (he : ∀ i, i < p.1 → C' i = C i)
    (hx : ExitColumns C c (p :: ps)) :
    ExitColumns C' c (p :: ps) := by
  induction ps generalizing p with
  | nil =>
    obtain ⟨hc, hc', hprev⟩ := hx
    refine ⟨hc, (he c hc).trans hc', ?_⟩
    intro i hi
    have hil : i < c := Fin.lt_def.mpr (by omega)
    simpa [he i (hil.trans hc)] using hprev i hi
  | cons q qs ih =>
    obtain ⟨hq1, hq2, htail⟩ := hx
    obtain ⟨ho, hot⟩ := List.pairwise_cons.mp ho
    have hq := ho q (by simp)
    have hqa := hadj q (by simp)
    have hqa' : q.1 < q.2 := Fin.lt_def.mpr (by omega)
    exact ⟨(he q.1 (hqa'.trans hq)).trans hq1, (he q.2 hq).trans hq2,
      ih q hot (fun r hr => hadj r (List.mem_cons_of_mem _ hr))
        (fun i hi => he i (hi.trans (hqa'.trans hq))) htail⟩

private theorem weightValue_eq_cover_on_exit {n : ℕ} {v : Fin n → ℤ}
    (hv : boundedWeight k v) (z b c : Fin n) (ps : List (Fin n × Fin n)) (h : ℕ)
    (hb : b.val = z.val + 1) (heq : v z = v b) (hpos : 0 < h)
    (hfit : b.val + h ≤ n) (hbase : ConstantRows v b h)
    (ho : ((z, b) :: ps).Pairwise (fun p q => q.2 < p.1))
    (ha : ∀ p ∈ (z, b) :: ps, p.2.val = p.1.val + 1)
    (hrows : ∀ p ∈ ps, p.2.val + h ≤ z.val ∧ ConstantRows v p.1 (h + 1))
    (hsrc : c.val + h ≤ z.val) (hc : ConstantRows v c h)
    (hx : ExitColumns (fun i => (i.val : ℤ) + k + 1 - v i) c ((z, b) :: ps)) :
    (weightValue k (v - Pi.single z 1) =
      weightValue k (transferInterval (v - Pi.single z 1) c.val b.val h)) ∧
      ∀ q ∈ (z, b) :: ps, c.val + h ≤ q.1.val := by
  let C (i : Fin n) : ℤ := (i.val : ℤ) + k + 1 - v i
  let u : Fin n → ℤ := v - Pi.single z 1
  let F (i : Fin n) := weightValue k (transferInterval u i.val b.val h)
  have step (p : Fin n × Fin n) (d : Fin n)
      (hpa : p.2.val = p.1.val + 1) (hpfit : p.2.val + h ≤ n)
      (hpe : v p.1 = v p.2) (hpr : ConstantRows v p.2 h)
      (hp0 : p.2 = b ∨ (p.2.val + h ≤ z.val ∧ (p.2.val : ℤ) + h < C p.2))
      (hd : d < p.1) (hcd : C d = p.2.val)
      (hd0 : d.val + h ≤ z.val) (hdr : ConstantRows v d h) : d.val + h < p.2.val ∧ F p.2 = F d := by
    have hsep : d.val + h < p.2.val := by
      rcases hp0 with he | ⟨_, hgap⟩
      · rw [he]
        omega
      by_contra hfail
      have hval : v p.1 = v d := hdr p.1 (by rw [Fin.lt_def] at hd; omega) (by omega)
      dsimp [C] at hcd hgap
      omega
    have hlower : p.2 = b ∨ p.2.val + h ≤ z.val :=
      hp0.imp_right And.left
    have hbound (hpb : p.2 ≠ b) : v p.2 < k := by
      have hgap := (hp0.resolve_left hpb).2
      dsimp [C] at hgap
      omega
    refine ⟨hsep, ?_⟩
    apply weightValue_cover_step hv z b p.1 p.2 d h hb hpa hsep hpfit hlower hpe hbound hdr hpr
    dsimp [C] at hcd
    omega
  have iter (p : Fin n × Fin n) (qs : List (Fin n × Fin n))
      (hpfit : p.2.val + h ≤ n) (hpe : v p.1 = v p.2) (hpr : ConstantRows v p.2 h)
      (hp0 : p.2 = b ∨ (p.2.val + h ≤ z.val ∧ (p.2.val : ℤ) + h < C p.2))
      (ho : (p :: qs).Pairwise (fun p q => q.2 < p.1))
      (ha : ∀ q ∈ p :: qs, q.2.val = q.1.val + 1)
      (hrows : ∀ q ∈ qs, q.2.val + h ≤ z.val ∧ ConstantRows v q.1 (h + 1))
      (hx : ExitColumns C c (p :: qs)) :
      F p.2 = F c ∧ ∀ q ∈ p :: qs, c.val + h ≤ q.1.val := by
    induction qs generalizing p with
    | nil =>
      obtain ⟨hh, hc', _⟩ := hx
      have hpa := ha p (by simp)
      obtain ⟨hs, hv⟩ := step p c hpa hpfit hpe hpr hp0 hh hc' hsrc hc
      exact ⟨hv, by simpa using (show c.val + h ≤ p.1.val by omega)⟩
    | cons q qs ih =>
      obtain ⟨hq1, hq2, htail⟩ := hx
      obtain ⟨hpq, ho'⟩ := List.pairwise_cons.mp ho
      have hqp := hpq q (by simp)
      have hqa := ha q (by simp)
      have hpa := ha p (by simp)
      obtain ⟨hqz, hqc⟩ := hrows q (by simp)
      have hqe : v q.1 = v q.2 := by
        dsimp [C] at hq1 hq2
        omega
      have hqr : ConstantRows v q.2 h := by
        intro i hi ht
        exact (hqc i (by omega) (by omega)).trans hqe
      obtain ⟨hsep, hs⟩ := step p q.2 hpa hpfit hpe hpr hp0 hqp hq2 hqz hqr
      have hgap : (q.2.val : ℤ) + h < C q.2 := by rw [hq2]; exact_mod_cast hsep
      obtain ⟨hvc, hsep'⟩ := ih q (by have := z.isLt; omega) hqe hqr
        (Or.inr ⟨hqz, hgap⟩) ho' (fun r hr => ha r (List.mem_cons_of_mem _ hr))
        (fun r hr => hrows r (List.mem_cons_of_mem _ hr)) htail
      refine ⟨hs.trans hvc, ?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · have hq := hsep' q (by simp)
        omega
      · exact hsep' r hr
  obtain ⟨hh, hs⟩ := iter (z, b) ps hfit heq hbase (Or.inl rfl) ho ha hrows hx
  change weightValue k (transferInterval u b.val b.val h) =
    weightValue k (transferInterval u c.val b.val h) at hh
  exact ⟨by simpa only [transferInterval_self] using hh, hs⟩

private structure CoverWidth {n : ℕ} (v : Fin n → ℤ) (z b c : Fin n)
    (ps : List (Fin n × Fin n)) (h : ℕ) : Prop where
  positive : 0 < h
  bottom_fit : b.val + h ≤ n
  bottom_rows : ConstantRows v b h
  mirror_rows : ∀ p ∈ ps, p.2.val + h ≤ z.val ∧ ConstantRows v p.1 (h + 1)
  source_fit : c.val + h ≤ z.val
  source_rows : ConstantRows v c h

private theorem ExitColumns.lt_head {n : ℕ} {C : Fin n → ℤ} {c : Fin n}
    (p : Fin n × Fin n) (ps : List (Fin n × Fin n))
    (ho : (p :: ps).Pairwise (fun p q => q.2 < p.1))
    (ha : ∀ q ∈ ps, q.2.val = q.1.val + 1)
    (hx : ExitColumns C c (p :: ps)) : c < p.1 := by
  induction ps generalizing p with
  | nil => exact hx.1
  | cons q qs ih =>
    have hqp := (List.pairwise_cons.mp ho).1 q (by simp)
    have hqa := ha q (by simp)
    have hq : q.1 < q.2 := Fin.lt_def.mpr (by omega)
    exact (ih q (List.pairwise_cons.mp ho).2 (fun r hr => ha r (List.mem_cons_of_mem _ hr))
      hx.2.2).trans (hq.trans hqp)

private theorem ExitColumns.eq_weights {n : ℕ} (v : Fin n → ℤ) {c : Fin n}
    (p : Fin n × Fin n) (ps : List (Fin n × Fin n))
    (ha : ∀ q ∈ p :: ps, q.2.val = q.1.val + 1)
    (hx : ExitColumns (fun i => (i.val : ℤ) + k + 1 - v i) c (p :: ps)) :
    ∀ q ∈ ps, v q.1 = v q.2 := by
  induction ps generalizing p with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨hq, hq', htail⟩ := hx
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · have hp := ha p (by simp)
      have ht := ha r (by simp)
      change (r.1.val : ℤ) + k + 1 - v r.1 = p.1.val at hq
      change (r.2.val : ℤ) + k + 1 - v r.2 = p.2.val at hq'
      omega
    · exact ih q (fun r hr => ha r (List.mem_cons_of_mem _ hr)) htail r hr

private theorem ExitColumns.source_raise {n : ℕ} {v : Fin n → ℤ} (hv : boundedWeight k v)
    (c : Fin n) (p : Fin n × Fin n) (ps : List (Fin n × Fin n))
    (ha : ∀ q ∈ p :: ps, q.2.val = q.1.val + 1)
    (hx : ExitColumns (fun i => (i.val : ℤ) + k + 1 - v i) c (p :: ps)) :
    v c < k ∧ ∀ i, i < c → v c < v i := by
  induction ps generalizing p with
  | nil =>
    obtain ⟨hc, hb, hp⟩ := hx
    have hpa := ha p (by simp)
    change (c.val : ℤ) + k + 1 - v c = p.2.val at hb
    rw [Fin.lt_def] at hc
    refine ⟨by omega, ?_⟩
    intro i hi
    have hi' := Fin.lt_def.mp hi
    let j : Fin n := ⟨c.val - 1, by have := c.isLt; omega⟩
    have hj : j.val + 1 = c.val := by dsimp [j]; omega
    have hj' := hp j hj
    change (j.val : ℤ) + k + 1 - v j < p.1.val at hj'
    have hmono := hv.1 (Fin.le_def.mpr (show i.val ≤ j.val by omega))
    omega
  | cons q qs ih =>
    exact ih q (fun r hr => ha r (List.mem_cons_of_mem _ hr)) hx.2.2

private theorem max_coverWidth {n : ℕ} (v : Fin n → ℤ)
    (z b c : Fin n) (ps : List (Fin n × Fin n))
    (ho : ((z, b) :: ps).Pairwise (fun p q => q.2 < p.1))
    (ha : ∀ p ∈ (z, b) :: ps, p.2.val = p.1.val + 1)
    (hx : ExitColumns (fun i => (i.val : ℤ) + k + 1 - v i) c ((z, b) :: ps)) :
    ∃ h, CoverWidth v z b c ps h ∧ ¬ CoverWidth v z b c ps (h + 1) := by
  classical
  have single (a : Fin n) : ConstantRows v a 1 := by
    intro i hi hj
    have eq : i = a := Fin.ext (by omega)
    simp [eq]
  have hone : CoverWidth v z b c ps 1 := by
    refine ⟨by omega, by have := b.isLt; omega, single b, ?_, ?_, single c⟩
    · intro p hp
      have hz := (List.pairwise_cons.mp ho).1 p hp
      have hp' := ha p (List.mem_cons_of_mem _ hp)
      have hvalue := ExitColumns.eq_weights v (z, b) ps ha hx p hp
      change p.2 < z at hz
      refine ⟨by rw [Fin.lt_def] at hz; omega, ?_⟩
      intro i hi ht
      have hval : i.val = p.1.val ∨ i.val = p.2.val := by omega
      rcases hval with hi' | hi'
      · rw [Fin.ext hi']
      · rw [Fin.ext hi', hvalue]
    · have hc := ExitColumns.lt_head (z, b) ps ho
        (fun p hp => ha p (List.mem_cons_of_mem _ hp)) hx
      exact Fin.lt_def.mp hc
  let S := (Finset.range (n + 1)).filter (CoverWidth v z b c ps)
  have hS : S.Nonempty := ⟨1, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := b.isLt; omega), hone⟩⟩
  let h := S.max' hS
  have hh := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  refine ⟨h, hh, fun he => ?_⟩
  have hm : h + 1 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := he.bottom_fit; omega), he⟩
  have hg : h + 1 ≤ h := Finset.le_max' S _ hm
  omega

/-- Scalar lowering recurrence along the increasing boundary paths of the root ideal. -/
private theorem evalFiniteRoots_lower_nonnegative {n : ℕ} (v : Fin n → ℤ)
    (hw : ∀ i, v i ≤ k) (hs : ∀ i, 0 ≤ weightValue k (v - Pi.single i 1)) (i : Fin n) :
    weightValue k (v - Pi.single i 1) ≤
      evalFiniteRoots reciprocalFactorial (weightRoots k v) (v - Pi.single i 1) := by
  classical
  induction i using WellFounded.induction (InvImage.wf (fun i : Fin n => n - i.val) Nat.lt_wfRel.wf) with
  | h i ih =>
    let b : ℤ := i.val + (k : ℤ) + 1 - v i
    by_cases hb : b < n
    · have hw' := hw i
      have hb0 : 0 ≤ b := by dsimp [b]; omega
      let d : Fin n := ⟨b.toNat, by omega⟩
      have hd : (d.val : ℤ) = b := Int.toNat_of_nonneg hb0
      obtain ⟨hp, hE⟩ := weightRoots_lower v i hw' d hd
      have hshift : v - Pi.single i 1 + (Pi.single i 1 - Pi.single d 1) =
          v - Pi.single d 1 := by abel
      have hrec : weightValue k (v - Pi.single i 1) =
          evalFiniteRoots reciprocalFactorial (weightRoots k v) (v - Pi.single i 1) -
          evalFiniteRoots reciprocalFactorial (weightRoots k v) (v - Pi.single d 1) := by
        unfold weightValue
        rw [evalFiniteRoots_erase _ hp, hE, hshift]
      have hlt : n - d.val < n - i.val := by
        have hdi := d.isLt
        dsimp [b] at hd
        omega
      have hdown := (hs d).trans (ih d hlt)
      linarith
    · have hE := weightRoots_lower_of_outside v i (not_lt.mp hb)
      rw [weightValue, hE]

/-- Forward roots can only decrease the total weight on a final interval. -/
private theorem evalFiniteRoots_zero_of_negative_suffix {n : ℕ}
    {E : Finset (Fin n × Fin n)} (hE : ∀ p ∈ E, p.1 < p.2) (v : Fin n → ℤ)
    (i : Fin n) (hv : ∑ j ∈ (Finset.univ.filter fun j => i ≤ j), v j < 0) :
    evalFiniteRoots reciprocalFactorial E v = 0 := by
  classical
  rw [evalFiniteRoots_powerset]
  apply Finset.sum_eq_zero
  intro U hU
  let S := Finset.univ.filter fun j => i ≤ j
  let x : Fin n → ℤ := fun j => v j +
    (((U.filter fun p => p.1 = j).card : ℤ) - (U.filter fun p => p.2 = j).card)
  have fiber (p : Fin n × Fin n → Fin n) :
      ∑ j ∈ S, ((U.filter fun r => p r = j).card : ℤ) =
        ((U.filter fun r => i ≤ p r).card : ℤ) := by
    let U' := U.filter fun r => i ≤ p r
    have hcard := Finset.card_eq_sum_card_fiberwise (s := U') (t := S)
      (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
    rw [← Nat.cast_sum, hcard]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    ext r
    simp only [U', Finset.mem_filter, and_assoc, and_congr_right_iff]
    intro _
    exact ⟨fun h => ⟨h ▸ (Finset.mem_filter.mp hj).2, h⟩, And.right⟩
  have hincl : (U.filter fun p => i ≤ p.1) ⊆ (U.filter fun p => i ≤ p.2) := by
    intro p hp
    obtain ⟨hp, hi⟩ := Finset.mem_filter.mp hp
    have h := hE p (Finset.mem_powerset.mp hU hp)
    exact Finset.mem_filter.mpr ⟨hp, hi.trans h.le⟩
  have hcard := Finset.card_le_card hincl
  have hs : ∑ j ∈ S, x j < 0 := by
    simp only [x, Finset.sum_add_distrib, Finset.sum_sub_distrib, fiber Prod.fst, fiber Prod.snd]
    change ∑ j ∈ S, v j < 0 at hv
    omega
  obtain ⟨j, hj, hneg⟩ : ∃ j ∈ S, x j < 0 := by
    by_contra! h
    exact hs.not_ge (Finset.sum_nonneg h)
  have hx : reciprocalFactorial (x j) = 0 := by
    simp [Omega.RaisingOperatorDeterminant.reciprocalFactorial, hneg]
  change (-1 : ℚ) ^ U.card * (∏ j, reciprocalFactorial (x j)) = 0
  rw [Finset.prod_eq_zero (Finset.mem_univ j) hx, mul_zero]

private theorem weightValue_lower_zero_row {n : ℕ} {v : Fin n → ℤ}
    (hv : boundedWeight k v) (i : Fin n) (hi : v i = 0) :
    weightValue k (v - Pi.single i 1) = 0 := by
  rw [weightValue]
  apply evalFiniteRoots_zero_of_negative_suffix (fun p hp => (Finset.mem_filter.mp hp).2.1) _ i
  simp only [Pi.sub_apply, Finset.sum_sub_distrib]
  have hz : ∑ j ∈ (Finset.univ.filter fun j => i ≤ j), v j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    exact le_antisymm ((hv.1 (Finset.mem_filter.mp hj).2).trans_eq hi) (hv.2 j).1
  rw [hz, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    exact Pi.single_eq_of_ne (M := fun _ : Fin n => ℤ) hj 1
  · simp

private theorem boundedWeight_lower_of_drop {n : ℕ} {v : Fin n → ℤ}
    (hv : boundedWeight k v) (z : Fin n) (hp : 0 < v z)
    (hdrop : ∀ j, z < j → v j < v z) : boundedWeight k (v - Pi.single z 1) := by
  have hvec : (v - Pi.single z 1) =
      fun i => v i - if z.val ≤ i.val ∧ i.val < z.val + 1 then 1 else 0 := by
    funext i
    by_cases hi : i = z
    · subst i
      simp
    · have hne : i.val ≠ z.val := fun h => hi (Fin.ext h)
      simp only [Pi.sub_apply, Pi.single_eq_of_ne hi,
        ite_eq_right (show ¬ (z.val ≤ i.val ∧ i.val < z.val + 1) by omega)]
  rw [hvec]
  apply boundedWeight_sub_interval hv
  · intro i hi ht
    have hiz : i = z := Fin.ext (by omega)
    simpa [hiz] using hp
  · intro i j hi ht hj
    have hiz : i = z := Fin.ext (by omega)
    simpa [hiz] using hdrop j (Fin.lt_def.mpr (by omega))

private theorem MirrorColumns.eq_weights {n : ℕ} (v : Fin n → ℤ)
    (p : Fin n × Fin n) (ps : List (Fin n × Fin n))
    (hadj : ∀ q ∈ p :: ps, q.2.val = q.1.val + 1)
    (hm : MirrorColumns (fun i => (i.val : ℤ) + k + 1 - v i) (p :: ps)) :
    ∀ q ∈ ps, v q.1 = v q.2 := by
  induction ps generalizing p with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨hq, hq', _, htail⟩ := hm
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · have hp := hadj p (by simp)
      have ht := hadj r (by simp)
      change (r.1.val : ℤ) + k + 1 - v r.1 = p.1.val at hq
      change (r.2.val : ℤ) + k + 1 - v r.2 = p.2.val at hq'
      omega
    · exact ih q (fun r hr => hadj r (List.mem_cons_of_mem _ hr)) htail r hr

private theorem lowered_weight_zero_bounded_or_exit {n : ℕ} {v : Fin n → ℤ}
    (hv : boundedWeight k v) (z : Fin n) :
    let u := v - Pi.single z 1
    let cutoff (i : Fin n) : ℤ := (i.val : ℤ) + k + 1 - u i
    weightValue k u = 0 ∨ boundedWeight k u ∨
      (0 < v z ∧ ∃ (b : Fin n) (ps : List (Fin n × Fin n)) (c : Fin n),
        b.val = z.val + 1 ∧ v z = v b ∧
        ((z, b) :: ps).Pairwise (fun p q => q.2 < p.1) ∧
        (∀ q ∈ (z, b) :: ps, q.2.val = q.1.val + 1) ∧
        ExitColumns cutoff c ((z, b) :: ps)) := by
  dsimp only
  by_cases hz : v z = 0
  · exact Or.inl (weightValue_lower_zero_row hv z hz)
  have hzpos : 0 < v z := lt_of_le_of_ne (hv.2 z).1 (Ne.symm hz)
  by_cases hdrop : ∀ j, z < j → v j < v z
  · exact Or.inr (Or.inl (boundedWeight_lower_of_drop hv z hzpos hdrop))
  push Not at hdrop
  obtain ⟨j, hzj, hge⟩ := hdrop
  let b : Fin n := ⟨z.val + 1, by have hj := j.isLt; rw [Fin.lt_def] at hzj; omega⟩
  have hzb : z < b := Fin.lt_def.mpr (by dsimp [b]; omega)
  have hbj : b ≤ j := Fin.le_def.mpr (by dsimp [b]; rw [Fin.lt_def] at hzj; omega)
  have heq : v z = v b := le_antisymm (hge.trans (hv.1 hbj)) (hv.1 hzb.le)
  let u : Fin n → ℤ := v - Pi.single z 1
  let cutoff (i : Fin n) : ℤ := (i.val : ℤ) + k + 1 - u i
  have hu (i : Fin n) (hi : i ≠ z) : u i = v i := by simp [u, hi]
  have hs : StrictMonoOn cutoff {i | i < z} := by
    intro a ha b hb hab
    have ha' : a < z := ha
    have hb' : b < z := hb
    have hm := hv.1 hab.le
    rw [Fin.lt_def] at hab
    dsimp [cutoff]
    rw [hu a ha'.ne, hu b hb'.ne]
    omega
  obtain ⟨ps, ho, ha, hzero | ⟨c, hc⟩⟩ :=
    cutoff_mirror_or_exit cutoff (z, b) rfl hs
  · left
    apply weightValue_zero_of_mirror_columns u (z, b) ps ho ha
    · change u z + 1 = u b
      rw [hu b hzb.ne']
      simp [u, heq]
    · simpa [hu b hzb.ne'] using (hv.2 b).2
    · exact MirrorColumns.eq_weights u (z, b) ps ha hzero
    · exact hzero
  · exact Or.inr (Or.inr ⟨hzpos, b, ps, c, rfl, heq, ho, ha, hc⟩)

private theorem ConstantRows.extend {n : ℕ} {v : Fin n → ℤ} {a : Fin n} {h : ℕ}
    (old : ConstantRows v a h) (j : Fin n) (hj : j.val = a.val + h) (he : v j = v a) :
    ConstantRows v a (h + 1) := by
  intro i hi ht
  by_cases hit : i.val < a.val + h
  · exact old i hi hit
  · have h := Fin.ext (show i.val = j.val by omega)
    exact h ▸ he

private theorem coverWeight_terminal_zero {n : ℕ} {v : Fin n → ℤ} (hv : boundedWeight k v)
    (z b c : Fin n) (ps : List (Fin n × Fin n)) (h : ℕ)
    (hb : b.val = z.val + 1)
    (ho : ((z, b) :: ps).Pairwise (fun p q => q.2 < p.1))
    (ha : ∀ p ∈ (z, b) :: ps, p.2.val = p.1.val + 1)
    (hx : ExitColumns (fun i => (i.val : ℤ) + k + 1 - v i) c ((z, b) :: ps))
    (hw : CoverWidth v z b c ps h) (hmax : ¬ CoverWidth v z b c ps (h + 1))
    (hsep : ∀ q ∈ (z, b) :: ps, c.val + h ≤ q.1.val)
    (d : Fin n) (hd : d.val = b.val + h) (hde : v d = v b) :
    weightValue k (transferInterval (v - Pi.single z 1) c.val b.val h) = 0 := by
  let w := transferInterval (v - Pi.single z 1) c.val b.val h
  let C (i : Fin n) : ℤ := (i.val : ℤ) + k + 1 - v i
  let D (i : Fin n) : ℤ := (i.val : ℤ) + k + 1 - w i
  let u (i : Fin n) : ℤ := v i + if c.val ≤ i.val ∧ i.val < c.val + h then 1 else 0
  have hwpos := hw.positive
  have hcfit := hw.source_fit
  have hpoint (i : Fin n) : w i =
      u i - if z.val ≤ i.val ∧ i.val < z.val + (h + 1) then 1 else 0 :=
    congrFun (coverWeight_values v z b c hb h) i
  obtain ⟨hck, hstart⟩ := ExitColumns.source_raise hv c (z, b) ps ha hx
  have hu : boundedWeight k u := boundedWeight_add_interval hv c h hck hstart
  have hstrict (i j : Fin n) (hij : i < j) (hj : j.val ≤ z.val + h) : D i < D j := by
    have hm := hu.1 hij.le
    rw [Fin.lt_def] at hij
    dsimp [D]
    rw [hpoint i, hpoint j]
    split_ifs <;> omega
  have hgap {i j : Fin n} (hadj : j.val = i.val + 1) {target : ℤ}
      (hj : j.val ≤ z.val + h) (hli : D i < target) (hrj : target < D j)
      (r : Fin n) (hr : r.val ≤ z.val + h) : D r ≠ target := by
    by_cases hri : r ≤ i
    · rcases hri.eq_or_lt with rfl | hri
      · exact hli.ne
      · exact ((hstrict r i hri (by omega)).trans hli).ne
    · have h : j ≤ r := Fin.le_def.mpr (by rw [not_le, Fin.lt_def] at hri; omega)
      rcases h.eq_or_lt with rfl | hjr
      · exact hrj.ne'
      · exact (hrj.trans (hstrict j r hjr hr)).ne'
  have same (i : Fin n) (hleft : c.val + h ≤ i.val) (hright : i < z) :
      w i = v i := by
    rw [hpoint]
    have h1 : ¬ (c.val ≤ i.val ∧ i.val < c.val + h) := by omega
    have h2 : ¬ (z.val ≤ i.val ∧ i.val < z.val + (h + 1)) := by
      rw [Fin.lt_def] at hright
      omega
    simp only [u, ite_eq_right h1, ite_eq_right h2, add_zero, sub_zero]
  have stop (P : Fin n × Fin n) (hPA : P.2.val = P.1.val + 1)
      (hlim : P.1.val ≤ z.val + h)
      {i j : Fin n} (hadj : j.val = i.val + 1) (hj : j.val ≤ z.val + h)
      (hli : D i < P.2.val) (hrj : (P.2.val : ℤ) < D j) :
      ∃ ts, (P :: ts).Pairwise (fun p q => q.2 < p.1) ∧
        (∀ t ∈ P :: ts, t.2.val = t.1.val + 1) ∧ MirrorColumns D (P :: ts) :=
    ⟨[], by simp, by simpa using hPA, fun r hr =>
      hgap hadj hj hli hrj r (by rw [Fin.lt_def] at hr; omega)⟩
  have right_value (i : Fin n) (hic : c.val + h ≤ i.val) (hiz : i.val ≤ z.val) :
      w i = v i - if i = z then 1 else 0 := by
    rw [hpoint]
    have he : (z.val ≤ i.val ∧ i.val < z.val + (h + 1)) ↔ i = z := by
      constructor
      · intro he
        exact Fin.ext (by omega)
      · intro he
        subst i
        omega
    simp only [u, ite_eq_right (show ¬ (c.val ≤ i.val ∧ i.val < c.val + h) by omega),
      add_zero, he]
  have shifted (p : Fin n × Fin n) (qs : List (Fin n × Fin n))
      (hp : p.2.val + h < n)
      (hplim : p.1.val + h ≤ z.val + h)
      (ho : (p :: qs).Pairwise (fun p q => q.2 < p.1))
      (ha : ∀ q ∈ p :: qs, q.2.val = q.1.val + 1)
      (hrows : ∀ q ∈ qs, q.2.val + h ≤ z.val ∧ ConstantRows v q.1 (h + 1))
      (hsep : ∀ q ∈ p :: qs, c.val + h ≤ q.1.val)
      (hx : ExitColumns C c (p :: qs)) :
      let P : Fin n × Fin n :=
        (⟨p.1.val + h, by have := ha p (by simp); omega⟩, ⟨p.2.val + h, hp⟩)
      (∃ ts : List (Fin n × Fin n),
        (P :: ts).Pairwise (fun p q => q.2 < p.1) ∧
        (∀ t ∈ P :: ts, t.2.val = t.1.val + 1) ∧ MirrorColumns D (P :: ts)) ∨
      ((c.val + (h + 1) ≤ z.val ∧ ConstantRows v c (h + 1)) ∧
        ∀ q ∈ qs, q.2.val + (h + 1) ≤ z.val ∧ ConstantRows v q.1 (h + 2)) := by
    induction qs generalizing p with
    | nil =>
      dsimp only
      have hpa := ha p (by simp)
      let P : Fin n × Fin n :=
        (⟨p.1.val + h, by omega⟩, ⟨p.2.val + h, hp⟩)
      have hPA : P.2.val = P.1.val + 1 := by dsimp [P]; omega
      change (∃ ts, (P :: ts).Pairwise (fun p q => q.2 < p.1) ∧
        (∀ t ∈ P :: ts, t.2.val = t.1.val + 1) ∧ MirrorColumns D (P :: ts)) ∨ _
      obtain ⟨hcp, hC, _⟩ := hx
      change (c.val : ℤ) + k + 1 - v c = p.2.val at hC
      let l : Fin n := ⟨c.val + h - 1, by have := z.isLt; omega⟩
      let r : Fin n := ⟨c.val + h, by have := z.isLt; omega⟩
      have hl : l.val + 1 = r.val := by dsimp [l, r]; omega
      have hvL : v l = v c := hw.source_rows l (by dsimp [l]; omega) (by dsimp [l]; omega)
      have hwL : w l = v c + 1 := by
        rw [hpoint, show u l = v l + 1 by
          simp only [u, ite_eq_left (show c.val ≤ l.val ∧ l.val < c.val + h by dsimp [l]; omega)],
          hvL, ite_eq_right (show ¬ (z.val ≤ l.val ∧ l.val < z.val + (h + 1)) by dsimp [l]; omega),
          sub_zero]
      have hDl : D l < P.2.val := by
        change (l.val : ℤ) + k + 1 - w l < ((p.2.val + h : ℕ) : ℤ)
        rw [hwL]
        have hlv : l.val = c.val + h - 1 := rfl
        omega
      have hvr := hv.1 (Fin.le_def.mpr (show c.val ≤ r.val by dsimp [r]; omega))
      have hwR := right_value r le_rfl (by dsimp [r]; omega)
      have hrv : r.val = c.val + h := rfl
      by_cases he : r = z
      · left
        apply stop P hPA hplim hl.symm (by dsimp [r]; omega) hDl
        change ((p.2.val + h : ℕ) : ℤ) < (r.val : ℤ) + k + 1 - w r
        rw [hwR, ite_eq_left he]
        omega
      · by_cases hvR : v r = v c
        · right
          refine ⟨⟨?_, hw.source_rows.extend r rfl hvR⟩, by simp⟩
          have hrz : r.val ≠ z.val := fun h => he (Fin.ext h)
          dsimp [r] at hrz
          omega
        · left
          apply stop P hPA hplim hl.symm (by dsimp [r]; omega) hDl
          change ((p.2.val + h : ℕ) : ℤ) < (r.val : ℤ) + k + 1 - w r
          rw [hwR, ite_eq_right he, sub_zero]
          omega
    | cons q qs ih =>
      dsimp only
      have hpa := ha p (by simp)
      have hqa := ha q (by simp)
      let P : Fin n × Fin n :=
        (⟨p.1.val + h, by omega⟩, ⟨p.2.val + h, hp⟩)
      have hPA : P.2.val = P.1.val + 1 := by dsimp [P]; omega
      change (∃ ts, (P :: ts).Pairwise (fun p q => q.2 < p.1) ∧
        (∀ t ∈ P :: ts, t.2.val = t.1.val + 1) ∧ MirrorColumns D (P :: ts)) ∨ _
      obtain ⟨hqp, hoo⟩ := List.pairwise_cons.mp ho
      have hqP := hqp q (by simp)
      have hqP' := Fin.lt_def.mp hqP
      obtain ⟨hqfit, hqc⟩ := hrows q (by simp)
      obtain ⟨hqL, hqR, htail⟩ := hx
      change (q.1.val : ℤ) + k + 1 - v q.1 = p.1.val at hqL
      change (q.2.val : ℤ) + k + 1 - v q.2 = p.2.val at hqR
      have hqe : v q.1 = v q.2 := by omega
      have hzlt := z.isLt
      let Q : Fin n × Fin n :=
        (⟨q.1.val + h, by omega⟩, ⟨q.2.val + h, by omega⟩)
      have hQA : Q.2.val = Q.1.val + 1 := by dsimp [Q]; omega
      have hQL : v Q.1 = v q.1 := hqc Q.1 (by dsimp [Q]; omega) (by dsimp [Q]; omega)
      have hQR : v Q.2 ≤ v q.2 := hv.1 (Fin.le_def.mpr (by dsimp [Q]; omega))
      have hQse := hsep q (by simp)
      have hQLv : Q.1.val = q.1.val + h := rfl
      have hQRv : Q.2.val = q.2.val + h := rfl
      have hPLv : P.1.val = p.1.val + h := rfl
      have hPRv : P.2.val = p.2.val + h := rfl
      have hQD : D Q.1 = P.1.val := by
        change (Q.1.val : ℤ) + k + 1 - w Q.1 = P.1.val
        rw [same Q.1 (by omega) (Fin.lt_def.mpr (by omega)), hQL]
        omega
      have hQWD := right_value Q.2 (by dsimp [Q]; omega) (by dsimp [Q]; omega)
      have hQle : (P.2.val : ℤ) ≤ D Q.2 := by
        change (P.2.val : ℤ) ≤ (Q.2.val : ℤ) + k + 1 - w Q.2
        rw [hQWD]
        split_ifs <;> omega
      by_cases hQeq : D Q.2 = P.2.val
      · have hqext : q.2.val + (h + 1) ≤ z.val ∧ ConstantRows v q.1 (h + 2) := by
          have hne : Q.2 ≠ z := by
            intro he
            have hdq := hQeq
            change (Q.2.val : ℤ) + k + 1 - w Q.2 = P.2.val at hdq
            rw [hQWD, ite_eq_left he] at hdq
            omega
          have hvals : v Q.2 = v q.1 := by
            have hdq := hQeq
            change (Q.2.val : ℤ) + k + 1 - w Q.2 = P.2.val at hdq
            rw [hQWD, ite_eq_right hne, sub_zero] at hdq
            omega
          have hvne : Q.2.val ≠ z.val := fun he => hne (Fin.ext he)
          refine ⟨by dsimp [Q] at hvne; omega, hqc.extend Q.2 ?_ hvals⟩
          dsimp [Q]
          omega
        have hfitQ : q.2.val + h < n := by omega
        have hlimQ : q.1.val + h ≤ z.val + h := by omega
        have hnext := ih q hfitQ hlimQ hoo
          (fun r hr => ha r (List.mem_cons_of_mem _ hr))
          (fun r hr => hrows r (List.mem_cons_of_mem _ hr))
          (fun r hr => hsep r (List.mem_cons_of_mem _ hr)) htail
        rcases hnext with ⟨ts, hot, hat, hmt⟩ | hext
        · have hQP : Q.2 < P.1 := Fin.lt_def.mpr (by dsimp [P, Q]; omega)
          have hone (i : Fin n) (hi : i < P.1) (he : D i = P.2.val) : i = Q.2 := by
            have hil := Fin.lt_def.mp hi
            have hiBound : i.val ≤ z.val + h := by omega
            have hqBound : Q.2.val ≤ z.val + h := by omega
            rcases lt_trichotomy i Q.2 with h | h | h
            · exact False.elim (((hstrict i Q.2 h hqBound).ne) (he.trans hQeq.symm))
            · exact h
            · exact False.elim (((hstrict Q.2 i h hiBound).ne) (hQeq.trans he.symm))
          refine Or.inl ⟨Q :: ts, List.pairwise_cons.mpr ⟨?_, hot⟩, ?_, ?_⟩
          · intro r hr
            rcases List.mem_cons.mp hr with rfl | hr
            · exact hQP
            · have ht := (List.pairwise_cons.mp hot).1 r hr
              exact ht.trans ((Fin.lt_def.mpr (by omega) : Q.1 < Q.2).trans hQP)
          · intro r hr
            rcases List.mem_cons.mp hr with rfl | hr
            · exact hPA
            · exact hat r hr
          · exact ⟨hQD, hQeq, hone, hmt⟩
        · exact Or.inr ⟨hext.1, fun r hr => by
            rcases List.mem_cons.mp hr with rfl | hr
            · exact hqext
            · exact hext.2 r hr⟩
      · have hqlt : D Q.1 < P.2.val := by rw [hQD]; omega
        exact Or.inl (stop P hPA hplim hQA (by dsimp [Q]; omega) hqlt
          (lt_of_le_of_ne hQle (Ne.symm hQeq)))
  have hfit : b.val + h < n := hd ▸ d.isLt
  obtain hm | hm := shifted (z, b) ps hfit (by simp) ho ha hw.mirror_rows hsep hx
  · let t : Fin n := ⟨z.val + h, by omega⟩
    have hta : d.val = t.val + 1 := by dsimp [t]; omega
    have htb : v t = v b := hw.bottom_rows t (by dsimp [t]; omega) (by dsimp [t]; omega)
    have hwt : w t = v t - 1 := by
      rw [hpoint]
      have hct : ¬ (c.val ≤ t.val ∧ t.val < c.val + h) := by dsimp [t]; omega
      have hzt : z.val ≤ t.val ∧ t.val < z.val + (h + 1) := by dsimp [t]; omega
      simp only [u, ite_eq_right hct, ite_eq_left hzt, add_zero]
    have hwd : w d = v d := by
      rw [hpoint]
      have hcd : ¬ (c.val ≤ d.val ∧ d.val < c.val + h) := by omega
      have hzd : ¬ (z.val ≤ d.val ∧ d.val < z.val + (h + 1)) := by omega
      simp only [u, ite_eq_right hcd, ite_eq_right hzd, add_zero, sub_zero]
    have hdef : w t + 1 = w d := by rw [hwt, hwd, htb, hde]; omega
    have hm' : ∃ ts, ((t, d) :: ts).Pairwise (fun p q => q.2 < p.1) ∧
        (∀ q ∈ (t, d) :: ts, q.2.val = q.1.val + 1) ∧ MirrorColumns D ((t, d) :: ts) := by
      have hd' : d = ⟨b.val + h, hfit⟩ := Fin.ext hd
      simpa only [hd'] using hm
    obtain ⟨ts, hot, hat, hmt⟩ := hm'
    exact weightValue_zero_of_mirror_columns w (t, d) ts hot hat hdef
      (by rw [hwd]; exact (hv.2 d).2) (MirrorColumns.eq_weights w (t, d) ts hat hmt) hmt
  · exact False.elim (hmax ⟨by omega, by omega, hw.bottom_rows.extend d hd hde, hm.2, hm.1.1, hm.1.2⟩)

/-- Scalar one-row straightening, including the zero branch of BMPS Theorem 7.12. -/
private theorem weightValue_one_row_straightening {k n : ℕ} (v : Fin n → ℤ)
    (hv : boundedWeight k v) (z : Fin n) :
    weightValue k (v - Pi.single z 1) = 0 ∨
      ∃ w : Fin n → ℤ, boundedWeight k w ∧ (∑ j, w j) = (∑ j, v j) - 1 ∧
        weightValue k (v - Pi.single z 1) = weightValue k w := by
  let u : Fin n → ℤ := v - Pi.single z 1
  have hu : (∑ j, u j) = (∑ j, v j) - 1 := by
    simp [u, Pi.sub_apply, Finset.sum_sub_distrib]
  rcases lowered_weight_zero_bounded_or_exit hv z with hz | hbounded | ⟨hp, b, ps, c, hb, heq, ho, ha, hx⟩
  · exact Or.inl hz
  · exact Or.inr ⟨u, hbounded, hu, rfl⟩
  have hx' : ExitColumns (fun i => (i.val : ℤ) + k + 1 - v i) c ((z, b) :: ps) := by
    apply ExitColumns.of_eq_before c (z, b) ps ho ha _ hx
    intro i hi
    change i < z at hi
    simp [Pi.single_eq_of_ne hi.ne]
  obtain ⟨h, hw, hmax⟩ := max_coverWidth v z b c ps ho ha hx'
  obtain ⟨hval, hsep⟩ := weightValue_eq_cover_on_exit hv z b c ps h hb heq hw.positive
    hw.bottom_fit hw.bottom_rows ho ha hw.mirror_rows hw.source_fit hw.source_rows hx'
  let w := transferInterval u c.val b.val h
  have hrow (i : Fin n) (hi : z.val ≤ i.val) (ht : i.val < z.val + (h + 1)) : v i = v b := by
    by_cases hiz : i = z
    · simpa [hiz] using heq
    · have hne : i.val ≠ z.val := fun h => hiz (Fin.ext h)
      exact hw.bottom_rows i (by omega) (by omega)
  by_cases hend : ∀ j : Fin n, b.val + h ≤ j.val → v j < v b
  · obtain ⟨hck, hc⟩ := ExitColumns.source_raise hv c (z, b) ps ha hx'
    have hbounded := coverWeight_bounded hv z b c hb h hw.source_fit hck hc
      (fun i hi ht => by rw [hrow i hi ht, ← heq]; exact hp)
      (fun i j hi ht hj => by rw [hrow i hi ht]; exact hend j (by omega))
    right
    refine ⟨w, hbounded, ?_, hval⟩
    have hfit := hw.source_fit
    have hzl := z.isLt
    rw [sum_transferInterval u c b h (by omega) hw.bottom_fit, hu]
  · push Not at hend
    obtain ⟨j, hj, hge⟩ := hend
    let d : Fin n := ⟨b.val + h, by have := j.isLt; omega⟩
    have hdb : b ≤ d := Fin.le_def.mpr (by dsimp [d]; omega)
    have hdj : d ≤ j := Fin.le_def.mpr hj
    have hdv : v d = v b := le_antisymm (hv.1 hdb) (hge.trans (hv.1 hdj))
    exact Or.inl (hval.trans (coverWeight_terminal_zero hv z b c ps h hb ho ha hx'
      hw hmax hsep d rfl hdv))

private theorem evalFiniteRoots_zero_weight {n : ℕ} (E : Finset (Fin n × Fin n))
    (hE : ∀ p ∈ E, p.1 < p.2) : evalFiniteRoots reciprocalFactorial E 0 = 1 := by
  classical
  rw [evalFiniteRoots_powerset,
    ← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset E)]
  have hrest :
      (∑ U ∈ (E.powerset.erase ∅), (-1 : ℚ) ^ U.card *
        ∏ i, reciprocalFactorial ((0 : Fin n → ℤ) i +
          (((U.filter fun p => p.1 = i).card : ℤ) - (U.filter fun p => p.2 = i).card))) = 0 := by
    apply Finset.sum_eq_zero
    intro U hU
    have hsub := Finset.mem_powerset.mp (Finset.mem_erase.mp hU).2
    obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hU).1
    let T := U.image Prod.snd
    have hn : T.Nonempty := ⟨p.2, Finset.mem_image_of_mem _ hp⟩
    let j := T.max' hn
    have hj := Finset.max'_mem T hn
    obtain ⟨q, hq, hqj⟩ := Finset.mem_image.mp hj
    have hno : U.filter (fun p => p.1 = j) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨hr, he⟩ := Finset.mem_filter.mp hr
      have hle : r.2 ≤ j := Finset.le_max' T _ (Finset.mem_image_of_mem _ hr)
      have hlt := hE r (hsub hr)
      exact (not_lt_of_ge hle) (he ▸ hlt)
    have hyes : 0 < (U.filter fun p => p.2 = j).card :=
      Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hqj⟩⟩
    have hz : reciprocalFactorial ((0 : Fin n → ℤ) j +
        (((U.filter fun p => p.1 = j).card : ℤ) - (U.filter fun p => p.2 = j).card)) = 0 := by
      rw [hno, Finset.card_empty]
      have hneg : 0 - ((U.filter fun p => p.2 = j).card : ℤ) < 0 := by omega
      simp only [Pi.zero_apply, Nat.cast_zero, zero_add,
        Omega.RaisingOperatorDeterminant.reciprocalFactorial, ite_eq_left hneg]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hz, mul_zero]
  change _ + _ = _
  rw [hrest, zero_add]
  simp [Omega.RaisingOperatorDeterminant.reciprocalFactorial]

private theorem weightValue_pos {n : ℕ} (v : Fin n → ℤ) (hv : boundedWeight k v) : 0 < weightValue k v := by
  classical
  have sum_nonnegative (w : Fin n → ℤ) (hw : boundedWeight k w) : 0 ≤ ∑ j, w j :=
    Finset.sum_nonneg fun j _ => (hw.2 j).1
  generalize hm : (∑ j, v j).toNat = m
  induction m using Nat.strong_induction_on generalizing v with
  | h m ih =>
    have hsum := sum_nonnegative v hv
    by_cases hzero : ∑ j, v j = 0
    · have hfun : v = 0 := funext fun j =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => (hv.2 a).1)).mp hzero j (Finset.mem_univ j)
      subst v
      rw [weightValue, evalFiniteRoots_zero_weight _ (fun p hp => (Finset.mem_filter.mp hp).2.1)]
      exact zero_lt_one
    have hsumpos : 0 < ∑ j, v j := lt_of_le_of_ne hsum (Ne.symm hzero)
    have smaller (w : Fin n → ℤ) (hw : boundedWeight k w)
        (hd : (∑ j, w j) = (∑ j, v j) - 1) : 0 < weightValue k w := by
      have hw' := sum_nonnegative w hw
      exact ih _ (by omega) w hw rfl
    have hs (j : Fin n) : 0 ≤ weightValue k (v - Pi.single j 1) := by
      rcases weightValue_one_row_straightening v hv j with hz | ⟨w, hw, hd, he⟩
      · rw [hz]
      · rw [he]
        exact (smaller w hw hd).le
    have hle := evalFiniteRoots_lower_nonnegative v (fun j => (hv.2 j).2) hs
    let S := Finset.univ.filter fun j => 0 < v j
    have hS : S.Nonempty := by
      by_contra h
      have hz : ∑ j, v j = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj : ¬ 0 < v j := fun hj => h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
        exact le_antisymm (le_of_not_gt hj) (hv.2 j).1
      exact hzero hz
    let i := S.max' hS
    have hi : 0 < v i := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    have hlast (j : Fin n) (hij : i < j) : v j = 0 := by
      apply le_antisymm _ (hv.2 j).1
      exact le_of_not_gt fun hj => (not_lt_of_ge
        (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))) hij
    have hsmall : 0 < weightValue k (v - Pi.single i 1) := by
      apply smaller _ (boundedWeight_lower_of_drop hv i hi (fun j hj => by rw [hlast j hj]; exact hi))
      simp [Finset.sum_sub_distrib]
    have hpos : 0 < ∑ j, evalFiniteRoots reciprocalFactorial (weightRoots k v)
        (v - Pi.single j 1) := by
      exact Finset.sum_pos' (fun j _ => (hs j).trans (hle j))
        ⟨i, Finset.mem_univ _, hsmall.trans_le (hle i)⟩
    rw [← evalFiniteRoots_lower_sum] at hpos
    exact pos_of_mul_pos_right hpos (by exact_mod_cast hsumpos.le)

private theorem sourceCoefficient_pos
    (m : Multiplicities k) : 0 < sourceCoefficient m := by
  rw [← weightValue_integerRows]
  apply weightValue_pos
  constructor
  · intro a b h
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · unfold integerRows
      exact_mod_cast (rows_sortedGE m).pairwise.rel_get_of_lt h
  · intro i
    unfold integerRows
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast
      (rows_mem_pos_le (List.get_mem (rows m) i)).2⟩

private theorem real_stationary_of_source_identities (hk : 0 < k)
    (positiveNonempty : ∀ m : Reduced k, rows (liftReduced m) ≠ [] →
      0 < sourceCoefficient (liftReduced m)) :
    let P := fun m μ : Reduced k => (sourceTransition m μ : ℝ)
    let H := fun m : Reduced k => (sourceCoefficient (liftReduced m) : ℝ)
    let w := fun m => H m * H (complement m)
    let π := fun m => w m / ∑ μ, w μ
    StationaryProbability P π ∧ (∀ ν, StationaryProbability P ν → ν = π) ∧
      (∀ m, π (complement m) = π m) := by
  classical
  have rectangleProduct (r : Reduced k) (i : Fin k) :
      sourceCoefficient (fun j => liftReduced r j + rectangle i j) =
        sourceCoefficient (liftReduced r) * sourceCoefficient (rectangle i) := by
    apply rectangleProduct_of_polynomial
    dsimp only
    rw [sourcePolynomial_rectangle]
    exact sourcePolynomial_add_rectangle _ (liftReduced r) i
  have pieri (r : Reduced k) :=
    pieri_of_polynomial hk (liftReduced r) (sourcePolynomial_oneBoxPieri hk r)
  have positive (r : Reduced k) : 0 < sourceCoefficient (liftReduced r) := by
    by_cases h : rows (liftReduced r) = []
    · have hz : rows (fun _ : Fin k => 0) = [] := by
        simp [rows, List.flatMap_eq_nil_iff]
      rw [rows_injective (h.trans hz.symm), sourceCoefficient_empty]
      exact zero_lt_one
    · exact positiveNonempty r h
  let : Nonempty (Reduced k) := ⟨fun i => ⟨0, Nat.sub_pos_of_lt i.isLt⟩⟩
  let c : Reduced k ≃ Reduced k :=
    ⟨complement, complement, complement_involutive, complement_involutive⟩
  let H := fun m : Reduced k => (sourceCoefficient (liftReduced m) : ℝ)
  let Q := fun m μ : Reduced k => (columnKernel m μ : ℝ)
  have P_eq : (fun m μ => (sourceTransition m μ : ℝ)) = doob Q H := by
    funext m μ
    rw [sourceTransition_eq_doob m μ rectangleProduct]
    simp only [doob, Function.comp_apply, Rat.cast_mul, Rat.cast_div, Q, H]
  have hQ (m μ : Reduced k) : 0 ≤ Q m μ := by
    apply Rat.cast_nonneg.mpr
    apply Finset.sum_nonneg
    intro i _
    unfold columnWeight
    split
    · exact (sourceCoefficient_rectangle_pos i).le
    · exact zero_le_one
  have hH (m : Reduced k) : 0 < H m := Rat.cast_pos.mpr (positive m)
  have harmonic (m : Reduced k) : ∑ μ, Q m μ * H μ = H m := by
    have h := congrArg (Rat.castHom ℝ) (columnKernel_harmonic m rectangleProduct (pieri m))
    simpa only [map_sum, map_mul, Rat.coe_castHom, Q, H] using h
  have reverses (m μ : Reduced k) : Q m μ = Q (c μ) (c m) := by
    change (columnKernel m μ : ℝ) = (columnKernel (complement μ) (complement m) : ℝ)
    rw [columnKernel_eq_labelledKernel m μ,
      columnKernel_eq_labelledKernel _ _, reducedCycle_complement,
      reducedCycle_complement, ← labelledKernel_reverse]
  have paths (m μ : Reduced k) : Relation.ReflTransGen (fun a b => 0 < doob Q H a b) m μ := by
    rw [← P_eq]
    induction sourceTransition_connected rectangleProduct positive sourceCoefficient_rectangle_pos m μ with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail (Rat.cast_pos.mpr h)
  dsimp only
  rw [P_eq]
  exact unique_normalized_product Q H c complement_involutive hQ hH harmonic reverses paths

end Source

end D5.S3.Combinatorics.Partitions.KPlancherelComplement
