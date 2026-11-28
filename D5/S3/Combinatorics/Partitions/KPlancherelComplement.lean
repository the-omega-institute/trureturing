/- GID: D5/S3/Combinatorics/Partitions/KPlancherelComplement
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/KPlancherelComplement
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Labelled cyclic reversal and the stationary product for harmonic kernels. -/

import OmegaBuild.Commands
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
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

private def reciprocalFactorial (z : ℤ) : ℚ :=
  if z < 0 then 0 else (z.toNat.factorial : ℚ)⁻¹

/-- The squarefree coefficient divided by degree factorial, expanded by the raising
operators of Linusson and Özdemir, Eq. (3). All shifts precede the factorial evaluation. -/
def sourceCoefficient (m : Multiplicities k) : ℚ :=
  let parts := rows m
  ∑ U ∈ (raisingPairs k parts).powerset, (-1 : ℚ) ^ U.card *
    ∏ a : Fin parts.length, reciprocalFactorial
      ((parts.get a : ℤ) + ((U.filter fun p => p.1 = a).card : ℤ) -
        ((U.filter fun p => p.2 = a).card : ℤ))

private def hookLength (κ : YoungDiagram) (c : ℕ × ℕ) : ℕ :=
  (κ.rowLen c.1 - (c.2 + 1)) + (κ.colLen c.2 - (c.1 + 1)) + 1

private def IsCore (k : ℕ) (κ : YoungDiagram) : Prop :=
  ∀ c ∈ κ.cells, hookLength κ c ≠ k + 1

private def boundedRows (k : ℕ) (κ : YoungDiagram) : List ℕ :=
  (((List.range (κ.colLen 0)).map fun i =>
    (κ.row i |>.filter fun c => hookLength κ c ≤ k).card).filter (0 < ·))

private def content (c : ℕ × ℕ) : ℤ := (c.2 : ℤ) - c.1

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
    (rectangleProduct : ∀ (n : Multiplicities k) (i : Fin k),
      sourceCoefficient (fun j => n j + rectangle i j) =
        sourceCoefficient n * sourceCoefficient (rectangle i))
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
    (rectangleProduct : ∀ (n : Multiplicities k) (i : Fin k),
      sourceCoefficient (fun j => n j + rectangle i j) =
        sourceCoefficient n * sourceCoefficient (rectangle i)) :
    sourceTransition m μ = doob columnKernel (sourceCoefficient ∘ liftReduced) m μ := by
  classical
  simp only [sourceTransition, doob, columnKernel, Function.comp_apply,
    Finset.sum_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [rawCoefficient_eq rectangleProduct m μ i (Finset.mem_filter.mp hi).2]

private theorem columnKernel_harmonic (m : Reduced k)
    (rectangleProduct : ∀ (n : Multiplicities k) (i : Fin k),
      sourceCoefficient (fun j => n j + rectangle i j) =
        sourceCoefficient n * sourceCoefficient (rectangle i))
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

private theorem columnKernel_eq_labelledKernel (m μ : Reduced k)
    (cover : ∀ i : Fin k, i ∈ projectedColumns m μ ↔
      LabelledMove (reducedCycle m) (reducedCycle μ)
        i.castSucc ((reducedCycle m).symm i.castSucc)) :
    columnKernel m μ =
      labelledKernel rectangleLabelWeight (reducedCycle m) (reducedCycle μ) := by
  classical
  unfold columnKernel labelledKernel
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => (i.castSucc, (reducedCycle m).symm i.castSucc)) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cover i).mp hi⟩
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
    refine ⟨col, (cover col).mpr ?_, ?_⟩
    · simpa only [hcol, hj] using hmove
    · rw [hcol, hj]
  · intro i hi
    have move := (cover i).mp hi
    have wrap := digit_max_iff_of_edge m i _ move.1 move.2.1
    simp only [columnWeight, rectangleLabelWeight, Fin.val_castSucc, dite_eq_left i.isLt,
      wrap, Fin.eta]

private theorem sourceTransition_connected
    (rectangleProduct : ∀ (n : Multiplicities k) (i : Fin k),
      sourceCoefficient (fun j => n j + rectangle i j) =
        sourceCoefficient n * sourceCoefficient (rectangle i))
    (cover : ∀ (m μ : Reduced k) (i : Fin k), i ∈ projectedColumns m μ ↔
      LabelledMove (reducedCycle m) (reducedCycle μ)
        i.castSucc ((reducedCycle m).symm i.castSucc))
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
    columnKernel_eq_labelledKernel a b (cover a b)]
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

private theorem real_stationary_of_source_identities
    (rectangleProduct : ∀ (n : Multiplicities k) (i : Fin k),
      sourceCoefficient (fun j => n j + rectangle i j) =
        sourceCoefficient n * sourceCoefficient (rectangle i))
    (pieri : ∀ m : Reduced k, ∑ i ∈ weakCoverColumns (liftReduced m),
      sourceCoefficient (rawColumnTarget (liftReduced m) i) = sourceCoefficient (liftReduced m))
    (cover : ∀ (m μ : Reduced k) (i : Fin k), i ∈ projectedColumns m μ ↔
      LabelledMove (reducedCycle m) (reducedCycle μ)
        i.castSucc ((reducedCycle m).symm i.castSucc))
    (positive : ∀ m : Reduced k, 0 < sourceCoefficient (liftReduced m))
    (rectanglePositive : ∀ i : Fin k, 0 < sourceCoefficient (rectangle i)) :
    let P := fun m μ : Reduced k => (sourceTransition m μ : ℝ)
    let H := fun m : Reduced k => (sourceCoefficient (liftReduced m) : ℝ)
    let w := fun m => H m * H (complement m)
    let π := fun m => w m / ∑ μ, w μ
    StationaryProbability P π ∧ (∀ ν, StationaryProbability P ν → ν = π) ∧
      (∀ m, π (complement m) = π m) := by
  classical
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
    · exact (rectanglePositive i).le
    · exact zero_le_one
  have hH (m : Reduced k) : 0 < H m := Rat.cast_pos.mpr (positive m)
  have harmonic (m : Reduced k) : ∑ μ, Q m μ * H μ = H m := by
    have h := congrArg (Rat.castHom ℝ) (columnKernel_harmonic m rectangleProduct (pieri m))
    simpa only [map_sum, map_mul, Rat.coe_castHom, Q, H] using h
  have reverses (m μ : Reduced k) : Q m μ = Q (c μ) (c m) := by
    change (columnKernel m μ : ℝ) = (columnKernel (complement μ) (complement m) : ℝ)
    rw [columnKernel_eq_labelledKernel m μ (cover m μ),
      columnKernel_eq_labelledKernel _ _ (cover _ _), reducedCycle_complement,
      reducedCycle_complement, ← labelledKernel_reverse]
  have paths (m μ : Reduced k) : Relation.ReflTransGen (fun a b => 0 < doob Q H a b) m μ := by
    rw [← P_eq]
    induction sourceTransition_connected rectangleProduct cover positive rectanglePositive m μ with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail (Rat.cast_pos.mpr h)
  dsimp only
  rw [P_eq]
  exact unique_normalized_product Q H c complement_involutive hQ hH harmonic reverses paths

end Source

end D5.S3.Combinatorics.Partitions.KPlancherelComplement
