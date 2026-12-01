/- GID: D5/S1/Words/Forbidden/NaimiDirectedOverlap
   generality: G
   mirror-B: D5/B/S1/Words/Forbidden/NaimiDirectedOverlap
   mirror-E: none(waiver:finite-word-combinatorics)
   anchors: [mathlib/module/Mathlib.Data.Fintype.Inv, mathlib/module/Mathlib.Data.Fintype.BigOperators, mathlib/module/Mathlib.Data.Fintype.EquivFin, mathlib/module/Mathlib.Data.Finset.Sort, mathlib/module/Mathlib.Data.List.Lex, mathlib/module/Mathlib.Data.List.OfFn, mathlib/module/Mathlib.Logic.Equiv.Fin.Rotate]
   utility: none
   digest: Directed border invariance characterizes positional cyclic replacement of finite words. -/

import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Lex
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Directed borders and cyclic replacement

We apply the same-position swap convention of §2.3 of Ramin Naimi's
*Swapping Compatible Words*, arXiv:2610.31967v2, to the cyclic question in §8.
The registered result assumes at least three distinct patterns of common
positive length and uses all finite linear hosts at each length, including zero.

An overlapping pair can be glued to detect its directed border. In the
other direction, the border table determines consistency of partial
records. Counting assignments to unforced positions and splitting on the
remaining events gives equal exact fiber sizes. Lexicographic ranks then
give forward and backward maps.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.Words.Forbidden.NaimiDirectedOverlap

variable {α ι : Type*} {m n c : ℕ}

abbrev Word (α : Type*) (n : ℕ) := Fin n → α
abbrev Start (m n : ℕ) := Fin (n + 1 - m)

private theorem start_iff {m n s : ℕ} : s < n + 1 - m ↔ s + m ≤ n := by omega

def position (s : Start m n) (j : Fin m) : Fin n :=
  ⟨s.val + j.val, by
    have := start_iff.mp s.isLt
    have := j.isLt
    omega⟩

/-- The pattern agrees with the entire length-\(m\) window at the specified start. -/
def Occurs (p : Word α m) (w : Word α n) (s : Start m n) : Prop :=
  ∀ j, w (position s j) = p j

instance [DecidableEq α] (p : Word α m) (w : Word α n) (s : Start m n) :
    Decidable (Occurs p w s) := by unfold Occurs; infer_instance

/-- Length of a suffix of the first pattern that equals a prefix of the second.
The empty border, and the full border when the patterns agree, are included. -/
def Border (p q : Word α m) (k : ℕ) : Prop :=
  if hk : k ≤ m then
    ∀ j : Fin k, p ⟨m - k + j.val, by omega⟩ = q ⟨j.val, by omega⟩
  else False

instance [DecidableEq α] (p q : Word α m) (k : ℕ) : Decidable (Border p q k) := by
  unfold Border
  infer_instance

/-- The directed border predicate for every ordered pair of labels. -/
def borderTable (p : ι → Word α m) (i j : ι) (k : ℕ) : Prop :=
  Border (p i) (p j) k

/-- Relabeling preserves every entry of the directed border table. -/
def DirectedInvariant (p : ι → Word α m) (σ : Equiv.Perm ι) : Prop :=
  ∀ i j k, borderTable p i j k ↔ borderTable p (σ i) (σ j) k

/-- A family of bijections on the length fibers of all finite words.
The biconditional also accounts for absent occurrences. -/
def CanReplace (p : ι → Word α m) (σ : Equiv.Perm ι) : Prop :=
  ∃ Φ : ∀ n, Equiv.Perm (Word α n),
    ∀ n w (s : Start m n) i, Occurs (p i) w s ↔ Occurs (p (σ i)) (Φ n w) s

private theorem border_of_occurs {p q : Word α m} {w : Word α n}
    {s t : Start m n} (hs : Occurs p w s) (ht : Occurs q w t)
    (hst : s.val ≤ t.val) {k : ℕ} (hk : k ≤ m) (hd : t.val - s.val = m - k) :
    Border p q k := by
  rw [Border, dite_eq_left hk]
  intro j
  rw [← hs, ← ht]
  congr 1
  apply Fin.ext
  change s.val + (m - k + j.val) = t.val + j.val
  omega

/-- Gluing realizes every border, including the empty border at abutting starts
and a full border at the same start. -/
private theorem glue_border {p q : Word α m} {k : ℕ} (hk : k ≤ m) (h : Border p q k) :
    ∃ w : Word α (m - k + m),
      Occurs p w ⟨0, start_iff.mpr (by omega)⟩ ∧
      Occurs q w ⟨m - k, start_iff.mpr (by omega)⟩ := by
  rw [Border, dite_eq_left hk] at h
  let w : Word α (m - k + m) := fun x =>
    if hx : x.val < m then p ⟨x.val, hx⟩ else q ⟨x.val - (m - k), by
      have := x.isLt
      omega⟩
  refine ⟨w, ?_, ?_⟩
  · intro j
    simp only [w, position, Nat.zero_add, dite_eq_left j.isLt]
  · intro j
    change (if hx : m - k + j.val < m then p ⟨m - k + j.val, hx⟩ else _) = q j
    split
    · rename_i hx
      have hj : j.val < k := by omega
      exact h ⟨j.val, hj⟩
    · congr 1
      apply Fin.ext
      change m - k + j.val - (m - k) = j.val
      omega

/-- The inverse bijections provide the reverse implication for every ordered pair. -/
private theorem directedInvariant_of_canReplace {p : ι → Word α m} {σ : Equiv.Perm ι}
    (h : CanReplace p σ) : DirectedInvariant p σ := by
  obtain ⟨Φ, hΦ⟩ := h
  intro i j k
  change Border (p i) (p j) k ↔ Border (p (σ i)) (p (σ j)) k
  constructor
  · intro hb
    by_cases hk : k ≤ m
    · obtain ⟨w, hp, hq⟩ := glue_border hk hb
      exact border_of_occurs ((hΦ _ w _ i).mp hp) ((hΦ _ w _ j).mp hq)
        (Nat.zero_le _) hk (Nat.sub_zero _)
    · simp [Border, hk] at hb
  · intro hb
    by_cases hk : k ≤ m
    · obtain ⟨w, hp, hq⟩ := glue_border hk hb
      let v := (Φ _).symm w
      have hv : Φ _ v = w := (Φ _).apply_symm_apply _
      rw [← hv] at hp hq
      exact border_of_occurs ((hΦ _ v _ i).mpr hp) ((hΦ _ v _ j).mpr hq)
        (Nat.zero_le _) hk (Nat.sub_zero _)
    · simp [Border, hk] at hb

abbrev Constraint (ι : Type*) (m n : ℕ) := Start m n × ι

def forces (p : ι → Word α m) (w : Word α n) (a : Constraint ι m n) : Prop :=
  Occurs (p a.2) w a.1

instance [DecidableEq α] (p : ι → Word α m) (w : Word α n) (a : Constraint ι m n) :
    Decidable (forces p w a) := by unfold forces; infer_instance

def Satisfies (p : ι → Word α m) (w : Word α n) (S : Finset (Constraint ι m n)) : Prop :=
  ∀ a ∈ S, forces p w a

instance [DecidableEq α] [DecidableEq ι] (p : ι → Word α m) (w : Word α n)
    (S : Finset (Constraint ι m n)) : Decidable (Satisfies p w S) := by
  unfold Satisfies
  infer_instance

def Consistent (p : ι → Word α m) (S : Finset (Constraint ι m n)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ j k, position a.1 j = position b.1 k → p a.2 j = p b.2 k

private theorem consistent_of_satisfies {p : ι → Word α m} {S : Finset (Constraint ι m n)}
    {w : Word α n} (hw : Satisfies p w S) : Consistent p S := by
  intro a ha b hb j k he
  rw [← hw a ha j, ← hw b hb k, he]

private theorem consistency_border {p : ι → Word α m} {S : Finset (Constraint ι m n)}
    (h : Consistent p S) {a b : Constraint ι m n} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a.1.val ≤ b.1.val) :
    Border (p a.2) (p b.2) (m - (b.1.val - a.1.val)) := by
  have hk : m - (b.1.val - a.1.val) ≤ m := Nat.sub_le _ _
  rw [Border, dite_eq_left hk]
  intro j
  have hj := j.isLt
  apply h a ha b hb
  apply Fin.ext
  change a.1.val + (m - (m - (b.1.val - a.1.val)) + j.val) = b.1.val + j.val
  omega

private theorem letters_of_border {p q : Word α m} {s t : Start m n} {j k : Fin m}
    (hst : s.val ≤ t.val) (he : position s j = position t k)
    (h : Border p q (m - (t.val - s.val))) : p j = q k := by
  have he' := congrArg Fin.val he
  change s.val + j.val = t.val + k.val at he'
  have hj := j.isLt
  have hk : k.val < m - (t.val - s.val) := by omega
  rw [Border, dite_eq_left (Nat.sub_le _ _)] at h
  have hindex : m - (m - (t.val - s.val)) + k.val = j.val := by omega
  simpa only [hindex] using h ⟨k.val, hk⟩

private theorem consistency_invariant {p : ι → Word α m} {σ : Equiv.Perm ι}
    (h : DirectedInvariant p σ) (S : Finset (Constraint ι m n)) :
    Consistent p S ↔ Consistent (p ∘ σ) S := by
  have transport {q r : ι → Word α m}
      (hqr : ∀ i j k, Border (q i) (q j) k → Border (r i) (r j) k)
      (hc : Consistent q S) : Consistent r S := by
    intro a ha b hb j k he
    rcases Nat.le_total a.1.val b.1.val with hab | hba
    · exact letters_of_border hab he (hqr _ _ _ (consistency_border hc ha hb hab))
    · exact (letters_of_border hba he.symm (hqr _ _ _ (consistency_border hc hb ha hba))).symm
  exact ⟨transport (fun i j k => (h i j k).mp), transport (fun i j k => (h i j k).mpr)⟩

section Counts

variable [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

def Covered (S : Finset (Constraint ι m n)) (x : Fin n) : Prop :=
  ∃ a ∈ S, ∃ j, position a.1 j = x

instance (S : Finset (Constraint ι m n)) (x : Fin n) :
    Decidable (Covered S x) := by unfold Covered; infer_instance

private def writes (p : ι → Word α m) (S : Finset (Constraint ι m n)) (x : Fin n)
    (y : α) : Prop :=
  ∃ a ∈ S, ∃ j, position a.1 j = x ∧ p a.2 j = y

private instance (p : ι → Word α m) (S : Finset (Constraint ι m n)) (x : Fin n) (y : α) :
    Decidable (writes p S x y) := by unfold writes; infer_instance

omit [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] in
private theorem writes_unique {p : ι → Word α m} {S : Finset (Constraint ι m n)} {x : Fin n}
    (hc : Consistent p S) (hx : Covered S x) : ∃! y, writes p S x y := by
  obtain ⟨a, ha, j, hj⟩ := hx
  refine ⟨p a.2 j, ⟨a, ha, j, hj, rfl⟩, ?_⟩
  rintro y ⟨b, hb, k, hk, rfl⟩
  exact hc b hb a ha k j (hk.trans hj.symm)

private def forcedLetter {p : ι → Word α m} {S : Finset (Constraint ι m n)} {x : Fin n}
    (hc : Consistent p S) (hx : Covered S x) : α :=
  Fintype.choose (writes p S x) (writes_unique hc hx)

omit [Fintype ι] [DecidableEq ι] in
private theorem forcedLetter_eq {p : ι → Word α m} {S : Finset (Constraint ι m n)}
    (hc : Consistent p S) {a : Constraint ι m n} (ha : a ∈ S) (j : Fin m)
    (hx : Covered S (position a.1 j)) : forcedLetter hc hx = p a.2 j := by
  obtain ⟨b, hb, k, hk, hv⟩ := Fintype.choose_spec (writes p S (position a.1 j))
    (writes_unique hc hx)
  exact hv.symm.trans (hc b hb a ha k j hk)

/-- Explicit forward and inverse maps between extensions of a consistent partial
record and assignments to the unforced positions. -/
def extensionEquiv {p : ι → Word α m} {S : Finset (Constraint ι m n)}
    (hc : Consistent p S) : {w : Word α n // Satisfies p w S} ≃ ({x // ¬ Covered S x} → α) where
  toFun w x := w.val x.val
  invFun free := ⟨fun x => if hx : Covered S x then forcedLetter hc hx else free ⟨x, hx⟩, by
    intro a ha j
    have hx : Covered S (position a.1 j) := ⟨a, ha, j, rfl⟩
    change (if hj : Covered S (position a.1 j) then forcedLetter hc hj else free _) = p a.2 j
    rw [dite_eq_left hx, forcedLetter_eq hc ha j]⟩
  left_inv w := by
    apply Subtype.ext
    funext x
    change (if hx : Covered S x then forcedLetter hc hx else w.val x) = w.val x
    split
    · rename_i hx
      obtain ⟨a, ha, j, rfl⟩ := hx
      exact (forcedLetter_eq hc ha j _).trans (w.property a ha j).symm
    · rfl
  right_inv free := by
    funext x
    change (if hx : Covered S x.val then forcedLetter hc hx else free _) = free x
    rw [dite_eq_right x.property]

def positiveWords (p : ι → Word α m) (S : Finset (Constraint ι m n)) :
    Finset (Word α n) :=
  Finset.univ.filter (fun w => Satisfies p w S)

omit [Fintype ι] in
private theorem partial_count_of_consistent {p : ι → Word α m} {S : Finset (Constraint ι m n)}
    (hc : Consistent p S) :
    (positiveWords p S).card = Fintype.card α ^ Fintype.card {x // ¬ Covered S x} := by
  unfold positiveWords
  rw [← Fintype.card_subtype (Satisfies p · S), Fintype.card_congr (extensionEquiv hc),
    Fintype.card_fun]

omit [Fintype ι] in
private theorem partial_count_invariant {p : ι → Word α m} {σ : Equiv.Perm ι}
    (h : DirectedInvariant p σ) (S : Finset (Constraint ι m n)) :
    (positiveWords p S).card = (positiveWords (p ∘ σ) S).card := by
  by_cases hc : Consistent p S
  · rw [partial_count_of_consistent hc, partial_count_of_consistent ((consistency_invariant h S).mp hc)]
  · have noExtensions {q : ι → Word α m} (hn : ¬ Consistent q S) : positiveWords q S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      exact hn (consistent_of_satisfies (Finset.mem_filter.mp hw).2)
    rw [noExtensions hc, noExtensions (fun hq => hc ((consistency_invariant h S).mpr hq))]

private def mixedWords (p : ι → Word α m) (S T : Finset (Constraint ι m n)) :
    Finset (Word α n) :=
  (positiveWords p S).filter (fun w => ∀ a ∈ T, ¬ forces p w a)

private theorem mixed_split (p : ι → Word α m) (S T : Finset (Constraint ι m n))
    (a : Constraint ι m n) :
    (mixedWords p (insert a S) T).card + (mixedWords p S (insert a T)).card =
      (mixedWords p S T).card := by
  have positive : (mixedWords p S T).filter (fun w => forces p w a) =
      mixedWords p (insert a S) T := by
    ext w
    simp [mixedWords, positiveWords, Satisfies, and_assoc, and_comm]
  have negative : (mixedWords p S T).filter (fun w => ¬ forces p w a) =
      mixedWords p S (insert a T) := by
    ext w
    simp [mixedWords, and_left_comm, and_comm]
  rw [← positive, ← negative]
  exact Finset.card_filter_add_card_filter_not _

/-- Finite inclusion–exclusion by splitting on each forbidden event. -/
private theorem mixed_count_invariant {p : ι → Word α m} {σ : Equiv.Perm ι}
    (h : DirectedInvariant p σ) (S T : Finset (Constraint ι m n)) :
    (mixedWords p S T).card = (mixedWords (p ∘ σ) S T).card := by
  induction T using Finset.induction_on generalizing S with
  | empty => simpa [mixedWords] using partial_count_invariant h S
  | insert a T _ ih =>
      have hp := mixed_split p S T a
      have hq := mixed_split (p ∘ σ) S T a
      rw [ih (insert a S), ih S] at hp
      omega

def record (p : ι → Word α m) (w : Word α n) : Finset (Constraint ι m n) :=
  Finset.univ.filter (forces p w)

omit [Fintype α] [DecidableEq ι] in
@[simp] private theorem mem_record {p : ι → Word α m} {w : Word α n} {a : Constraint ι m n} :
    a ∈ record p w ↔ forces p w a := by simp [record]

def fiber (p : ι → Word α m) (S : Finset (Constraint ι m n)) : Finset (Word α n) :=
  Finset.univ.filter (fun w => record p w = S)

private theorem fiber_eq_mixed (p : ι → Word α m) (S : Finset (Constraint ι m n)) :
    fiber p S = mixedWords p S (Finset.univ \ S) := by
  ext w
  simp only [fiber, mixedWords, positiveWords, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff]
  constructor
  · intro eq
    constructor
    · intro a ha
      exact mem_record.mp (eq ▸ ha)
    · intro a ha h
      exact ha (eq ▸ mem_record.mpr h)
  · rintro ⟨positive, negative⟩
    ext a
    rw [mem_record]
    exact ⟨fun h => by
      by_contra ha
      exact negative a ha h, positive a⟩

def relabel {m n : ℕ} (σ : Equiv.Perm ι) : Equiv.Perm (Constraint ι m n) :=
  Equiv.prodCongr (Equiv.refl _) σ

omit [Fintype α] [DecidableEq ι] in
private theorem record_relabel (p : ι → Word α m) (σ : Equiv.Perm ι) (w : Word α n) :
    (record (p ∘ σ) w).map (relabel σ).toEmbedding = record p w := by
  ext a
  simp only [Finset.mem_map_equiv, mem_record]
  change Occurs (p (σ (σ.symm a.2))) w a.1 ↔ Occurs (p a.2) w a.1
  rw [Equiv.apply_symm_apply]

/-- Exact occurrence fibers have equal cardinalities after relabeling. -/
private theorem exact_count_invariant {p : ι → Word α m} {σ : Equiv.Perm ι}
    (h : DirectedInvariant p σ) (S : Finset (Constraint ι m n)) :
    (fiber p S).card = (fiber p (S.map (relabel σ).toEmbedding)).card := by
  have eq : fiber (p ∘ σ) S = fiber p (S.map (relabel σ).toEmbedding) := by
    ext w
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, ← record_relabel p σ w,
      Finset.map_inj]
  rw [← eq, fiber_eq_mixed, fiber_eq_mixed]
  exact mixed_count_invariant h S _

private theorem record_mem_fiber (p : ι → Word α m) (w : Word α n) :
    w ∈ fiber p (record p w) := by simp [fiber]

private theorem record_eq_of_mem_fiber {p : ι → Word α m} {w : Word α n}
    {S : Finset (Constraint ι m n)} (h : w ∈ fiber p S) : record p w = S :=
  (Finset.mem_filter.mp h).2

/-- Lexicographic enumeration of each exact fiber makes the matching computable. -/
private def enumerateFiber [LinearOrder α] (p : ι → Word α m)
    (S : Finset (Constraint ι m n)) : Fin (fiber p S).card ≃ fiber p S :=
  letI : LinearOrder (Word α n) := LinearOrder.lift' List.ofFn List.ofFn_injective
  ((fiber p S).orderIsoOfFin rfl).toEquiv

/-- Match equal ranks in the two exact occurrence fibers. -/
def exactFiberEquiv [LinearOrder α] {p : ι → Word α m} {σ : Equiv.Perm ι}
    (h : DirectedInvariant p σ) (S : Finset (Constraint ι m n)) :
    fiber p S ≃ fiber p (S.map (relabel σ).toEmbedding) :=
  (enumerateFiber p S).symm.trans
    ((finCongr (exact_count_invariant h S)).trans (enumerateFiber p _))

private def rank [LinearOrder α] (p : ι → Word α m) (w : Word α n) : ℕ :=
  ((enumerateFiber p (record p w)).symm ⟨w, record_mem_fiber p w⟩).val

private theorem rank_of_mem [LinearOrder α] {p : ι → Word α m} {w : Word α n}
    {S : Finset (Constraint ι m n)} (hw : w ∈ fiber p S) :
    rank p w = ((enumerateFiber p S).symm ⟨w, hw⟩).val := by
  have he := record_eq_of_mem_fiber hw
  subst S
  rfl

private theorem eq_of_record_rank [LinearOrder α] {p : ι → Word α m} {w v : Word α n}
    (hr : record p w = record p v) (hk : rank p w = rank p v) : w = v := by
  have hw : w ∈ fiber p (record p v) := by simp [fiber, hr]
  rw [rank_of_mem hw, rank_of_mem (record_mem_fiber p v)] at hk
  exact congrArg Subtype.val ((enumerateFiber p (record p v)).symm.injective (Fin.ext hk))

private def move [LinearOrder α] {p : ι → Word α m} {σ : Equiv.Perm ι}
    (h : DirectedInvariant p σ) (w : Word α n) : Word α n :=
  (exactFiberEquiv h (record p w) ⟨w, record_mem_fiber p w⟩).val

private theorem move_record [LinearOrder α] {p : ι → Word α m} {σ : Equiv.Perm ι}
    (h : DirectedInvariant p σ) (w : Word α n) :
    record p (move h w) = (record p w).map (relabel σ).toEmbedding :=
  record_eq_of_mem_fiber (exactFiberEquiv h (record p w) ⟨w, record_mem_fiber p w⟩).property

private theorem move_rank [LinearOrder α] {p : ι → Word α m} {σ : Equiv.Perm ι}
    (h : DirectedInvariant p σ) (w : Word α n) : rank p (move h w) = rank p w := by
  let v := exactFiberEquiv h (record p w) ⟨w, record_mem_fiber p w⟩
  change rank p v.val = rank p w
  rw [rank_of_mem v.property]
  simp [v, exactFiberEquiv, rank]

omit [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] in
private theorem invariant_symm {p : ι → Word α m} {σ : Equiv.Perm ι}
    (h : DirectedInvariant p σ) : DirectedInvariant p σ.symm := by
  intro i j k
  simpa only [Equiv.apply_symm_apply] using (h (σ.symm i) (σ.symm j) k).symm

omit [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] in
private theorem relabel_symm_apply (σ : Equiv.Perm ι) (a : Constraint ι m n) :
    relabel σ.symm (relabel σ a) = a := by
  change (a.1, σ.symm (σ a.2)) = a
  rw [Equiv.symm_apply_apply]

private theorem move_cancel [LinearOrder α] {p : ι → Word α m} {σ : Equiv.Perm ι}
    (h : DirectedInvariant p σ) (w : Word α n) :
    move (invariant_symm h) (move h w) = w := by
  apply eq_of_record_rank (p := p)
  · rw [move_record, move_record, Finset.map_map]
    have he : (relabel (m := m) (n := n) σ).toEmbedding.trans (relabel σ.symm).toEmbedding = Function.Embedding.refl _ :=
      Function.Embedding.ext (relabel_symm_apply σ)
    rw [he, Finset.map_refl]
  · rw [move_rank, move_rank]

/-- Lengthwise word permutation. Its inverse shifts the records backward
while preserving the same lexicographic rank. -/
def wordPermutation [LinearOrder α] {p : ι → Word α m} {σ : Equiv.Perm ι}
    (h : DirectedInvariant p σ) (n : ℕ) : Equiv.Perm (Word α n) where
  toFun := move h
  invFun := move (invariant_symm h)
  left_inv := move_cancel h
  right_inv := move_cancel (invariant_symm h)

private theorem wordPermutation_occurs [LinearOrder α] {p : ι → Word α m} {σ : Equiv.Perm ι}
    (h : DirectedInvariant p σ) (w : Word α n) (s : Start m n) (i : ι) :
    Occurs (p i) w s ↔ Occurs (p (σ i)) (wordPermutation h n w) s := by
  change forces p w (s, i) ↔ forces p (move h w) (s, σ i)
  rw [← mem_record, ← mem_record, move_record, Finset.mem_map_equiv]
  change (s, i) ∈ record p w ↔ (s, σ.symm (σ i)) ∈ record p w
  rw [Equiv.symm_apply_apply]

end Counts

section Period

variable [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [LinearOrder α]

/-- Rank is retained even when a record returns to itself before the labels do. -/
private theorem wordPermutation_period {p : ι → Word α m} {σ : Equiv.Perm ι}
    (h : DirectedInvariant p σ) {t : ℕ} (ht : ∀ i, (σ : ι → ι)^[t] i = i)
    (w : Word α n) : (wordPermutation h n : Word α n → Word α n)^[t] w = w := by
  let Φ : Word α n → Word α n := wordPermutation h n
  have hrank (k : ℕ) : rank p (Φ^[k] w) = rank p w := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (move_rank h _).trans ih
  have hocc (k : ℕ) (s : Start m n) (i : ι) :
      Occurs (p i) w s ↔ Occurs (p ((σ : ι → ι)^[k] i)) (Φ^[k] w) s := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ih.trans (wordPermutation_occurs h _ s _)
  apply eq_of_record_rank (p := p) (hk := hrank t)
  ext ⟨s, i⟩
  simp only [mem_record, forces]
  exact ((ht i) ▸ hocc t s i).symm

end Period

private theorem finRotate_period (i : Fin c) : (finRotate c : Fin c → Fin c)^[c] i = i := by
  have := i.neZero
  have h (k : ℕ) : ((finRotate c : Fin c → Fin c)^[k] i).val = (i.val + k) % c := by
    induction k with
    | zero => simp [Nat.mod_eq_of_lt i.isLt]
    | succ k ih =>
      rw [Function.iterate_succ_apply', finRotate_apply, Fin.val_add, Fin.val_one', ih,
        Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  apply Fin.ext
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- The canonical cyclic permutation on each host length, with both the exact
occurrence rule and the cycle length as a period. The inverse is the underlying
equivalence's inverse, obtained by rotating the exact record backward. -/
def cyclicPermutation [Fintype α] [DecidableEq α] [LinearOrder α]
    {p : Fin c → Word α m} (h : DirectedInvariant p (finRotate c)) :
    {Φ : ∀ n, Equiv.Perm (Word α n) //
      (∀ n w (s : Start m n) i,
        Occurs (p i) w s ↔ Occurs (p (finRotate c i)) (Φ n w) s) ∧
      ∀ n w, (Φ n : Word α n → Word α n)^[c] w = w} :=
  ⟨wordPermutation h, fun _ w s i => wordPermutation_occurs h w s i,
    fun _ w => wordPermutation_period h finRotate_period w⟩

/-- For the registered scope of the cyclic question, the positional bijection exists
exactly when the full directed border table is invariant under rotation of both labels. -/
theorem result [Finite α] (p : Fin c → Word α m)
    (_cycleSize : 3 ≤ c) (_positiveLength : 0 < m) (_distinct : Function.Injective p) :
    CanReplace p (finRotate c) ↔
      ∀ i j k, borderTable p i j k ↔ borderTable p (finRotate c i) (finRotate c j) k := by
  constructor
  · exact directedInvariant_of_canReplace
  · intro h
    let : Fintype α := Fintype.ofFinite α
    let : DecidableEq α := Classical.decEq α
    let index := Fintype.equivFin α
    let : LinearOrder α := LinearOrder.lift' index index.injective
    exact ⟨(cyclicPermutation h).val, (cyclicPermutation h).property.1⟩

end D5.S1.Words.Forbidden.NaimiDirectedOverlap
