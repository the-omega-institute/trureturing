/- GID: D5/S3/Combinatorics/FundamentalBijection/MaoFoatic
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FundamentalBijection/MaoFoatic
   mirror-E: none(waiver:pointwise-foatic-telescoping-identities)
   anchors: [mathlib/module/Mathlib.GroupTheory.Perm.Cycle.Concrete, mathlib/module/Mathlib.Data.Finset.Sort, mathlib/module/Mathlib.Data.Fin.Rev, mathlib/module/Mathlib.Data.List.OfFn]
   utility: none
   digest: The fixed-point differences in Mao's first two Foatic telescoping conjectures follow from the canonical Foata inverse. -/

import D5.S3.Combinatorics.ArrowThirtyTwoOneThreeDecomp
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Rev
import Mathlib.Data.List.OfFn

/-! Mao, *Foatic Homomesy*, arXiv:2610.40882v1, §7 Table 4, rows 1 and 2.
A letter or position of `Fin (n + 1)` represents the corresponding paper label via `x.val + 1`. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace D5.S3.Combinatorics.FundamentalBijection.MaoFoatic

open Equiv Equiv.Perm
open D5.S3.Combinatorics.ArrowWilfDefs (IsLtrMax hat)

section CanonicalCycles

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- The maximum of the cycle containing `x` is the representative of that cycle. -/
def IsCycleMax (p : Perm α) (x : α) : Prop :=
  ∀ y, p.SameCycle x y → y ≤ x

instance (p : Perm α) (x : α) : Decidable (IsCycleMax p x) := by
  unfold IsCycleMax
  infer_instance

/-- The cycle through `x`, starting at `x` and following the permutation. -/
def cycleWord (p : Perm α) (x : α) : List α :=
  if p x = x then [x] else p.toList x

theorem mem_cycleWord {p : Perm α} {x y : α} : y ∈ cycleWord p x ↔ p.SameCycle x y := by
  by_cases h : p x = x
  · simp only [cycleWord, h, ite_true, List.mem_singleton]
    exact ⟨fun e => e ▸ SameCycle.refl p x, fun e => (e.eq_of_left h).symm⟩
  · simp [cycleWord, h, mem_toList_iff, mem_support]

theorem cycleWord_nodup (p : Perm α) (x : α) : (cycleWord p x).Nodup := by
  by_cases h : p x = x
  · simp [cycleWord, h]
  · simpa [cycleWord, h] using p.nodup_toList x

theorem cycleWord_cons (p : Perm α) (x : α) : ∃ t, cycleWord p x = x :: t := by
  by_cases h : p x = x
  · exact ⟨[], by simp [cycleWord, h]⟩
  have hx := mem_support.mpr h
  have hpos := p.length_toList_pos_of_mem_support x hx
  have hhead := p.toList_getElem_zero x hx
  cases hw : p.toList x with
  | nil => simp [hw] at hpos
  | cons y ys =>
    have hy : (y :: ys)[0] = x := by
      simpa only [hw] using hhead
    exact ⟨ys, by simp [cycleWord, h, hw, show y = x from hy]⟩

theorem cycleWord_apply {p : Perm α} {x y : α} (h : y ∈ cycleWord p x) :
    (cycleWord p x).formPerm y = p y := by
  have hc := mem_cycleWord.mp h
  by_cases hx : p x = x
  · have e := hc.eq_of_left hx
    subst y
    simp [cycleWord, hx]
  · rw [cycleWord, ite_eq_right hx, formPerm_toList, hc.cycleOf_apply]

def cycleMaxima (p : Perm α) : List α :=
  (Finset.univ.filter (IsCycleMax p)).sort (· ≤ ·)

@[simp] theorem mem_cycleMaxima {p : Perm α} {x : α} :
    x ∈ cycleMaxima p ↔ IsCycleMax p x := by
  simp [cycleMaxima, Finset.mem_sort]

theorem cycleMaxima_sorted (p : Perm α) : (cycleMaxima p).Pairwise (· < ·) :=
  (Finset.sortedLT_sort _).pairwise

/-- The canonical cycle decomposition, in increasing order of cycle maxima. -/
def canonicalCycles (p : Perm α) : List (List α) :=
  (cycleMaxima p).map (cycleWord p)

/-- Foata's forward word, obtained by dropping the cycle parentheses. -/
def canonicalWord (p : Perm α) : List α :=
  (cycleMaxima p).flatMap (cycleWord p)

theorem canonicalWord_flatten (p : Perm α) :
    canonicalWord p = (canonicalCycles p).flatten := rfl

private theorem exists_cycleMax (p : Perm α) (x : α) :
    ∃ a, IsCycleMax p a ∧ p.SameCycle a x := by
  let s := Finset.univ.filter (p.SameCycle x)
  have hs : ∀ y, y ∈ s ↔ p.SameCycle x y := by
    intro y
    simp [s]
  have hs' : s.Nonempty := ⟨x, (hs x).mpr (SameCycle.refl p x)⟩
  have ha := (hs _).mp (s.max'_mem hs')
  exact ⟨s.max' hs', fun y hy => s.le_max' y ((hs y).mpr (ha.trans hy)), ha.symm⟩

theorem mem_canonicalWord (p : Perm α) (x : α) : x ∈ canonicalWord p := by
  obtain ⟨a, ha, hx⟩ := exists_cycleMax p x
  exact List.mem_flatMap.mpr ⟨a, mem_cycleMaxima.mpr ha, mem_cycleWord.mpr hx⟩

theorem canonicalWord_nodup (p : Perm α) : (canonicalWord p).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun a _ => cycleWord_nodup p a, ?_⟩
  apply (cycleMaxima_sorted p).imp_of_mem
  intro a b ha hb hab
  rw [Function.onFun, List.disjoint_left]
  intro x hxa hxb
  have h := (mem_cycleWord.mp hxa).trans (mem_cycleWord.mp hxb).symm
  exact (not_le_of_gt hab) (mem_cycleMaxima.mp ha b h)

theorem length_canonicalWord (p : Perm α) : (canonicalWord p).length = Fintype.card α := by
  have h : (canonicalWord p).toFinset = Finset.univ := by
    ext x
    simp [mem_canonicalWord]
  rw [← List.toFinset_card_of_nodup (canonicalWord_nodup p), h, Finset.card_univ]

end CanonicalCycles

section FinitePermutations

variable {n : ℕ}

/-- The paper uses one-based letters, while the index type `Fin (n + 1)` is zero-based. -/
def label (x : Fin (n + 1)) : ℕ := x.val + 1

theorem label_strictMono : StrictMono (@label n) :=
  fun _ _ h => Nat.add_lt_add_right h 1

theorem label_injective : Function.Injective (@label n) := label_strictMono.injective

/-- One-line notation with the paper's labels. -/
def oneLine (p : Perm (Fin (n + 1))) : List ℕ :=
  List.ofFn (fun i => label (p i))

/-- Package a bijection of `Fin` with a computable inverse, using the index of each value. -/
private def permutationOfBijection (f : Fin (n + 1) → Fin (n + 1))
    (hf : Function.Bijective f) : Perm (Fin (n + 1)) := by
  let entries := List.ofFn f
  have hpos (x : Fin (n + 1)) : entries.idxOf x < entries.length :=
    List.idxOf_lt_length_of_mem (List.mem_ofFn.mpr (hf.2 x))
  refine ⟨f, fun x => ⟨entries.idxOf x, by simpa [entries] using hpos x⟩, ?_, ?_⟩
  · intro i
    apply Fin.ext
    change entries.idxOf (f i) = i.val
    have hi : i.val < entries.length := by simpa [entries] using i.isLt
    have he : entries[i.val] = f i := by simp only [entries, List.getElem_ofFn]
    rw [← he]
    exact (List.nodup_ofFn.mpr hf.1).idxOf_getElem _ hi
  · intro x
    have he := List.getElem_idxOf (hpos x)
    simpa only [entries, List.getElem_ofFn] using he

/-- Interpret the canonical word as a permutation in one-line notation. -/
def foataForward (p : Perm (Fin (n + 1))) : Perm (Fin (n + 1)) :=
  let f : Fin (n + 1) → Fin (n + 1) :=
    fun i => (canonicalWord p)[i.val]'(by simpa [length_canonicalWord] using i.isLt)
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact (canonicalWord_nodup p).getElem_inj_iff.mp hij
  permutationOfBijection f ⟨hf, Finite.surjective_of_injective hf⟩

theorem oneLine_foataForward (p : Perm (Fin (n + 1))) :
    oneLine (foataForward p) = (canonicalCycles p).flatten.map label := by
  rw [← canonicalWord_flatten]
  apply List.ext_getElem
  · simp [oneLine, length_canonicalWord]
  · intro i hl hr
    simp only [oneLine, List.getElem_ofFn, List.getElem_map]
    rfl

private theorem getD_mem {w : List ℕ} {i : ℕ} (hi : i < w.length) : w.getD i 0 ∈ w := by
  rw [List.getD_eq_getElem _ 0 hi]
  exact List.getElem_mem hi

private theorem getD_ofFn (f : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    (List.ofFn f).getD i.val 0 = f i := by
  rw [List.getD_eq_getElem _ 0 (by simpa using i.isLt), List.getElem_ofFn]

theorem oneLine_nodup (p : Perm (Fin (n + 1))) : (oneLine p).Nodup :=
  List.nodup_ofFn.mpr (label_injective.comp p.injective)

theorem mem_oneLine {p : Perm (Fin (n + 1))} {x : ℕ} :
    x ∈ oneLine p ↔ 1 ≤ x ∧ x ≤ n + 1 := by
  rw [oneLine, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    have hi := (p i).isLt
    simp only [label]
    omega
  · rintro ⟨hpos, hbound⟩
    let x' : Fin (n + 1) := ⟨x - 1, by omega⟩
    refine ⟨p.symm x', ?_⟩
    rw [p.apply_symm_apply]
    simp only [label, x']
    omega

private theorem oneLine_perm_range (p : Perm (Fin (n + 1))) :
    (oneLine p).Perm (List.range' 1 (n + 1)) := by
  apply (List.perm_ext_iff_of_nodup (oneLine_nodup p) List.nodup_range').mpr
  intro x
  rw [mem_oneLine, List.mem_range']
  constructor
  · rintro ⟨hpos, hbound⟩
    exact ⟨x - 1, by omega, by omega⟩
  · rintro ⟨i, hi, rfl⟩
    omega

/-- Within a block starting with a record, the inverse follows the next letter and wraps to the
    record at the block's end. The suffix is either empty or starts with a larger record. -/
private theorem hat_record_block (pre t post : List ℕ) (a : ℕ)
    (hpre : ∀ b ∈ pre, b < a) (ht : ∀ b ∈ t, b < a)
    (hpost : post = [] ∨ ∃ b bs, post = b :: bs ∧ a < b)
    (hnd : (pre ++ (a :: t) ++ post).Nodup)
    (k : ℕ) (hk : k < (a :: t).length) :
    hat (pre ++ (a :: t) ++ post) ((a :: t).getD k 0) =
      if k + 1 < (a :: t).length then (a :: t).getD (k + 1) 0 else a := by
  let w := pre ++ (a :: t) ++ post
  have hprefix (j : ℕ) (hj : j < pre.length) : w.getD j 0 = pre.getD j 0 := by
    simp only [w, List.append_assoc]
    exact List.getD_append _ _ _ _ hj
  have hblock (j : ℕ) (hj : j < (a :: t).length) :
      w.getD (pre.length + j) 0 = (a :: t).getD j 0 := by
    simp only [w, List.append_assoc]
    rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
    exact List.getD_append _ _ _ _ hj
  have ha : w.getD pre.length 0 = a := by
    simpa using hblock 0 (by simp)
  have hrecord : IsLtrMax w pre.length := by
    intro j hj
    rw [hprefix j hj, ha]
    exact hpre _ (getD_mem hj)
  have hnot (j : ℕ) (hpos : 0 < j) (hj : j < (a :: t).length) :
      ¬ IsLtrMax w (pre.length + j) := by
    cases j with
    | zero => omega
    | succ j =>
      intro h
      have hlt := h pre.length (by omega)
      rw [ha, hblock (j + 1) hj, List.getD_cons_succ] at hlt
      exact (not_lt_of_ge (ht _ (getD_mem (by simpa using hj))).le) hlt
  have hi : pre.length + k < w.length := by
    simp only [w, List.length_append]
    omega
  have hi' : w.idxOf ((a :: t).getD k 0) = pre.length + k := by
    rw [← hblock k hk, List.getD_eq_getElem _ 0 hi]
    exact hnd.idxOf_getElem _ hi
  have hfind : Nat.findGreatest (IsLtrMax w) (pre.length + k) = pre.length := by
    refine Nat.findGreatest_eq_iff.mpr ⟨by omega, fun _ => hrecord, ?_⟩
    intro j hlow hhi
    have he : j = pre.length + (j - pre.length) := by omega
    rw [he]
    exact hnot _ (by omega) (by omega)
  change hat w ((a :: t).getD k 0) = _
  unfold hat
  rw [hi']
  by_cases hnext : k + 1 < (a :: t).length
  · have hstep : pre.length + k + 1 < w.length ∧ ¬ IsLtrMax w (pre.length + k + 1) := by
      refine ⟨?_, ?_⟩
      · simp only [w, List.length_append]
        omega
      · simpa only [Nat.add_assoc] using hnot (k + 1) (by omega) hnext
    rw [ite_eq_left hstep, ite_eq_left hnext, Nat.add_assoc, hblock _ hnext]
  · have he : pre.length + k + 1 = (pre ++ (a :: t)).length := by
      simp only [List.length_append]
      omega
    have hstop : ¬ (pre.length + k + 1 < w.length ∧
        ¬ IsLtrMax w (pre.length + k + 1)) := by
      rcases hpost with rfl | ⟨b, bs, rfl, hb⟩
      · simp [w, he]
      · rw [he]
        intro h
        apply h.2
        have hbval : w.getD (pre ++ (a :: t)).length 0 = b := by
          simp [w]
        intro j hj
        rw [hbval, List.getD_append _ _ _ _ hj]
        rcases List.mem_append.mp (getD_mem hj) with h | h
        · exact (hpre _ h).trans hb
        · rcases List.mem_cons.mp h with h | h
          · exact h.symm ▸ hb
          · exact (ht _ h).trans hb
    rw [ite_eq_right hstop, ite_eq_right hnext, hfind, ha]

private theorem hat_mem (w : List ℕ) {x : ℕ} (hx : x ∈ w) : hat w x ∈ w := by
  unfold hat
  dsimp only
  split
  · rename_i h
    exact getD_mem h.1
  · exact getD_mem ((Nat.findGreatest_le _).trans_lt (List.idxOf_lt_length_of_mem hx))

/-- The executable inverse on values, obtained by cutting the word at its records. -/
def inverseAt (w : Perm (Fin (n + 1))) (x : Fin (n + 1)) : Fin (n + 1) :=
  let a := hat (oneLine w) (label x)
  have hx : label x ∈ oneLine w := by
    apply mem_oneLine.mpr
    have := x.isLt
    simp only [label]
    omega
  have ha := mem_oneLine.mp (hat_mem _ hx)
  ⟨a - 1, by dsimp [a]; omega⟩

theorem label_inverseAt (w : Perm (Fin (n + 1))) (x : Fin (n + 1)) :
    label (inverseAt w x) = hat (oneLine w) (label x) := by
  have ha := mem_oneLine.mp (hat_mem (oneLine w) (x := label x) (mem_oneLine.mpr (by
    have := x.isLt
    simp only [label]
    omega)))
  change hat (oneLine w) (label x) - 1 + 1 = _
  omega

theorem inverseAt_foataForward (p : Perm (Fin (n + 1))) (x : Fin (n + 1)) :
    inverseAt (foataForward p) x = p x := by
  obtain ⟨a, ha, hx⟩ := exists_cycleMax p x
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (mem_cycleMaxima.mpr ha)
  obtain ⟨t, ht⟩ := cycleWord_cons p a
  let pieces := fun b => (cycleWord p b).map label
  rw [← label_injective.eq_iff, label_inverseAt, oneLine_foataForward, ← canonicalWord_flatten]
  have hw : (canonicalWord p).map label =
      pre.flatMap pieces ++ (label a :: t.map label) ++ post.flatMap pieces := by
    simp only [canonicalWord, hsplit, List.map_flatMap, List.flatMap_append, List.flatMap_cons,
      List.append_assoc, List.map_append, pieces, ht, List.map_cons]
  have hs := cycleMaxima_sorted p
  rw [hsplit, List.pairwise_append, List.pairwise_cons] at hs
  have hpre : ∀ y ∈ pre.flatMap pieces, y < label a := by
    intro y hy
    obtain ⟨b, hb, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    apply label_strictMono
    exact ((mem_cycleMaxima.mp (hsplit ▸ List.mem_append_left (a :: post) hb) z
      (mem_cycleWord.mp hz))).trans_lt (hs.2.2 b hb a (by simp))
  have htail : ∀ y ∈ t.map label, y < label a := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    have hnd := cycleWord_nodup p a
    rw [ht, List.nodup_cons] at hnd
    have hz' : z ∈ cycleWord p a := by rw [ht]; exact List.mem_cons_of_mem _ hz
    exact label_strictMono (lt_of_le_of_ne (ha _ (mem_cycleWord.mp hz')) (ne_of_mem_of_not_mem hz hnd.1))
  have hpost : post.flatMap pieces = [] ∨
      ∃ b bs, post.flatMap pieces = b :: bs ∧ label a < b := by
    cases hp : post with
    | nil => exact Or.inl rfl
    | cons b bs =>
      obtain ⟨u, hu⟩ := cycleWord_cons p b
      refine Or.inr ⟨label b, u.map label ++ bs.flatMap pieces, ?_, ?_⟩
      · simp only [List.flatMap_cons, pieces, hu, List.map_cons, List.cons_append]
      · exact label_strictMono (hs.2.1.1 b (by simp [hp]))
  have hd := oneLine_nodup (foataForward p)
  rw [oneLine_foataForward, ← canonicalWord_flatten, hw] at hd
  have hxa := mem_cycleWord.mpr hx
  obtain ⟨k, hk, hxk⟩ := List.getElem_of_mem hxa
  have hkn : k < (a :: t).length := by simpa only [ht] using hk
  have hxkn : (a :: t)[k]'hkn = x := by simpa only [ht] using hxk
  have hkm : k < (label a :: t.map label).length := by simpa using hkn
  have hget (j : ℕ) (hj : j < (a :: t).length) :
      (label a :: t.map label).getD j 0 = label ((a :: t)[j]'hj) := by
    have hj' : j < ((a :: t).map label).length := by simpa using hj
    change ((a :: t).map label).getD j 0 = _
    rw [List.getD_eq_getElem _ _ hj', List.getElem_map]
  rw [hw, ← hxkn, ← hget k hkn]
  rw [hat_record_block _ _ _ _ hpre htail hpost hd k hkm]
  have happ : (a :: t).formPerm ((a :: t)[k]'hkn) = p ((a :: t)[k]'hkn) := by
    rw [hxkn, ← ht]
    exact cycleWord_apply hxa
  by_cases hn : k + 1 < (a :: t).length
  · have hn' : k + 1 < (label a :: t.map label).length := by simpa using hn
    rw [ite_eq_left hn', hget _ hn, ← happ, List.formPerm_apply_lt_getElem]
    simpa [ht] using cycleWord_nodup p a
  · have hn' : ¬ k + 1 < (label a :: t.map label).length := by simpa using hn
    have hk' : k = t.length := by simp only [List.length_cons] at hn hkn; omega
    subst k
    rw [ite_eq_right hn', ← happ, List.formPerm_apply_getElem_length]

private theorem foataForward_bijective :
    Function.Bijective (@foataForward n) := by
  have hinj : Function.Injective (@foataForward n) := by
    intro p q h
    apply Equiv.ext
    intro x
    simpa only [inverseAt_foataForward] using
      congrArg (fun w : Perm (Fin (n + 1)) => inverseAt w x) h
  exact ⟨hinj, Finite.surjective_of_injective hinj⟩

/-- The inverse Foata permutation, obtained from the record cuts of its input word. -/
def foataInverse (w : Perm (Fin (n + 1))) : Perm (Fin (n + 1)) :=
  permutationOfBijection (inverseAt w) (by
    obtain ⟨p, rfl⟩ := foataForward_bijective.2 w
    have h : inverseAt (foataForward p) = p := funext (inverseAt_foataForward p)
    rw [h]
    exact p.bijective)

theorem foataInverse_apply (w : Perm (Fin (n + 1))) (x : Fin (n + 1)) :
    foataInverse w x = inverseAt w x := rfl

/-- The Foata bijection with its canonical-cycle and record-cut directions. -/
def foata : Perm (Fin (n + 1)) ≃ Perm (Fin (n + 1)) where
  toFun := foataForward
  invFun := foataInverse
  left_inv p := Equiv.ext (inverseAt_foataForward p)
  right_inv w := by
    obtain ⟨p, rfl⟩ := foataForward_bijective.2 w
    rw [show foataInverse (foataForward p) = p from Equiv.ext (inverseAt_foataForward p)]

@[simp] theorem foataInverse_foataForward (p : Perm (Fin (n + 1))) :
    foataInverse (foataForward p) = p :=
  foata.symm_apply_apply p

@[simp] theorem foataForward_foataInverse (w : Perm (Fin (n + 1))) :
    foataForward (foataInverse w) = w :=
  foata.apply_symm_apply w

/-- The final letter of every permutation word is the predecessor of its maximum
    under the inverse Foata map. -/
theorem foataInverse_last (w : Perm (Fin (n + 1))) :
    foataInverse w (w (Fin.last n)) = Fin.last n := by
  have h := D5.S3.Combinatorics.ArrowThirtyTwoOneThreeDecomp.hat_last_entry_eq_max n
    (oneLine w) (oneLine_perm_range w)
  have hlen : (oneLine w).length - 1 = (Fin.last n).val := by simp [oneLine]
  rw [hlen, show (oneLine w).getD (Fin.last n).val 0 = label (w (Fin.last n)) from
    getD_ofFn _ _] at h
  rw [← label_injective.eq_iff, foataInverse_apply, label_inverseAt]
  exact h

/-- For a fresh word, the inverse sends paper label 1 to the maximum exactly
    when that word ends in paper label 1. -/
theorem inverse_first_eq_max_iff_word_ends_first (w : Perm (Fin (n + 1))) :
    foataInverse w 0 = Fin.last n ↔ w (Fin.last n) = 0 := by
  calc
    _ ↔ foataInverse w 0 = foataInverse w (w (Fin.last n)) := by rw [foataInverse_last]
    _ ↔ _ := (foataInverse w).injective.eq_iff.trans eq_comm

private theorem inverse_fixes_first_iff_word_starts_first (w : Perm (Fin (n + 1))) :
    foataInverse w 0 = 0 ↔ w 0 = 0 := by
  let p := oneLine w
  let i := p.idxOf 1
  have hmem : 1 ∈ p := mem_oneLine.mpr (by omega)
  have hi : i < p.length := List.idxOf_lt_length_of_mem hmem
  have hidx : p.getD i 0 = 1 := by
    rw [List.getD_eq_getElem _ _ hi, List.getElem_idxOf hi]
  have hzero : i = 0 ↔ w 0 = 0 := by
    have hhead : p.getD 0 0 = label (w 0) := getD_ofFn _ (0 : Fin (n + 1))
    constructor
    · intro h
      have e : label (w 0) = label (0 : Fin (n + 1)) := by
        change label (w 0) = 1
        simpa only [h, hhead] using hidx
      exact label_injective e
    · intro h
      have e : p.getD 0 0 = 1 := by rw [hhead, h]; rfl
      have hz : 0 < p.length := by omega
      rw [List.getD_eq_getElem _ _ hz] at e
      change p.idxOf 1 = 0
      rw [← e]
      exact (oneLine_nodup w).idxOf_getElem 0 hz
  have hrecord : IsLtrMax p i ↔ i = 0 := by
    constructor
    · intro h
      by_contra! hne
      have hlt := h 0 (Nat.pos_of_ne_zero hne)
      rw [hidx] at hlt
      exact (not_lt_of_ge (mem_oneLine.mp (getD_mem (w := p) (i := 0) (by omega))).1) hlt
    · intro h j hj
      omega
  have hnext : i + 1 = p.length ∨ 1 < p.getD (i + 1) 0 := by
    rcases (Nat.succ_le_of_lt hi).eq_or_lt with h | h
    · exact Or.inl h
    · have hne : p.getD (i + 1) 0 ≠ 1 := by
        intro e
        have ee := e.trans hidx.symm
        rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ hi] at ee
        have h' := (oneLine_nodup w).getElem_inj_iff.mp ee
        omega
      exact Or.inr (lt_of_le_of_ne (mem_oneLine.mp (getD_mem h)).1 hne.symm)
  rw [← label_injective.eq_iff, foataInverse_apply, label_inverseAt]
  change hat p 1 = 1 ↔ _
  rw [D5.S3.Combinatorics.ArrowWilfCharacterization.hat_fixed_iff (oneLine_nodup w) hmem]
  change (IsLtrMax p i ∧ (i + 1 = p.length ∨ _)) ↔ _
  rw [and_iff_left hnext, hrecord, hzero]

/-- The canonical Foata word starts with 1 exactly when the original fixes 1. -/
theorem canonical_starts_first_iff_fixes_first (p : Perm (Fin (n + 1))) :
    foataForward p 0 = 0 ↔ p 0 = 0 := by
  rw [← inverse_fixes_first_iff_word_starts_first, foataInverse_foataForward]

/-- The canonical Foata word ends with the maximum exactly when the original fixes it. -/
theorem canonical_ends_max_iff_fixes_max (p : Perm (Fin (n + 1))) :
    foataForward p (Fin.last n) = Fin.last n ↔ p (Fin.last n) = Fin.last n := by
  have h := foataInverse_last (foataForward p)
  rw [foataInverse_foataForward] at h
  calc
    _ ↔ p (foataForward p (Fin.last n)) = p (Fin.last n) := p.injective.eq_iff.symm
    _ ↔ _ := by rw [h, eq_comm]

/-- One-line complement acts on values by `a ↦ n + 2 - a` at Lean size `n + 1`. -/
def complement (p : Perm (Fin (n + 1))) : Perm (Fin (n + 1)) :=
  p.trans Fin.revPerm

/-- One-line reversal reverses the positions. -/
def reversal (p : Perm (Fin (n + 1))) : Perm (Fin (n + 1)) :=
  Fin.revPerm.trans p

theorem oneLine_complement (p : Perm (Fin (n + 1))) :
    oneLine (complement p) = (oneLine p).map (fun a => (n + 2) - a) := by
  unfold oneLine
  rw [List.map_ofFn]
  congr 1
  funext i
  change label (p i).rev = (n + 2) - label (p i)
  have h := (p i).isLt
  simp only [label, Fin.val_rev]
  omega

theorem oneLine_reversal (p : Perm (Fin (n + 1))) :
    oneLine (reversal p) = (oneLine p).reverse := by
  apply List.ext_getElem
  · simp [oneLine]
  · intro i hi hj
    simp only [oneLine, List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
    change label (p (Fin.rev ⟨i, by simpa [oneLine] using hi⟩)) = _
    apply congrArg (fun x => label (p x))
    apply Fin.ext
    simp only [Fin.val_rev]
    omega

/-- The complement–complement Foatic action. -/
def complementComplement (p : Perm (Fin (n + 1))) : Perm (Fin (n + 1)) :=
  complement (foataInverse (complement (foataForward p)))

/-- The reversal–reversal Foatic action. -/
def reversalReversal (p : Perm (Fin (n + 1))) : Perm (Fin (n + 1)) :=
  reversal (foataInverse (reversal (foataForward p)))

private theorem rev_eq_first (i : Fin (n + 1)) : i.rev = 0 ↔ i = Fin.last n := by
  have h : i.rev = (Fin.last n).rev ↔ i = Fin.last n := Fin.rev_injective.eq_iff
  simpa only [Fin.rev_last] using h

theorem complementComplement_fixes_first (p : Perm (Fin (n + 1))) :
    complementComplement p 0 = 0 ↔ p (Fin.last n) = Fin.last n := by
  change (foataInverse (complement (foataForward p)) 0).rev = 0 ↔ _
  rw [rev_eq_first, inverse_first_eq_max_iff_word_ends_first]
  change (foataForward p (Fin.last n)).rev = 0 ↔ _
  rw [rev_eq_first, canonical_ends_max_iff_fixes_max]

theorem reversalReversal_fixes_max (p : Perm (Fin (n + 1))) :
    reversalReversal p (Fin.last n) = Fin.last n ↔ p 0 = 0 := by
  change foataInverse (reversal (foataForward p)) (Fin.last n).rev = Fin.last n ↔ _
  rw [Fin.rev_last, inverse_first_eq_max_iff_word_ends_first]
  change foataForward p (Fin.last n).rev = 0 ↔ _
  rw [Fin.rev_last, canonical_starts_first_iff_fixes_first]

/-- Integer-valued indicator for a fixed point. -/
def fix (p : Perm (Fin (n + 1))) (x : Fin (n + 1)) : ℤ :=
  if p x = x then 1 else 0

/-- Mao, §7 Table 4 row 1, with telescoping function `fix₁`. -/
theorem table4_row1 (p : Perm (Fin (n + 1))) :
    fix p 0 - fix p (Fin.last n) = fix p 0 - fix (complementComplement p) 0 := by
  simp only [fix, complementComplement_fixes_first]

/-- Mao, §7 Table 4 row 2, with telescoping function `-fixₙ`. -/
theorem table4_row2 (p : Perm (Fin (n + 1))) :
    fix p 0 - fix p (Fin.last n) = -fix p (Fin.last n) - (-fix (reversalReversal p) (Fin.last n)) := by
  have h : fix (reversalReversal p) (Fin.last n) = fix p 0 := by
    simp only [fix, reversalReversal_fixes_max]
  rw [h]
  omega

end FinitePermutations

end D5.S3.Combinatorics.FundamentalBijection.MaoFoatic
