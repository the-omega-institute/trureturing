/- GID: D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/SequencePathStatistics
   generality: G
   mirror-B: D5/B/S3/Combinatorics/InversionSeq/KangKimKimSeo/SequencePathStatistics
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [lit/kang2026avoiding]
   utility: none
   digest: Removing the maximum preserves validity and exposes the recursion and the length, distinct count and rank bounds. -/

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Data.Finset.Dedup
import D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.PathWordFibres

/-! Removing the maximum preserves validity and exposes the recursion and the length, distinct count and rank bounds. -/

namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.Inversion

/-- One-based inversion bounds, starting with position k. -/
def Bounded (k : ℕ) : List ℕ → Prop
  | [] => True
  | a :: e => a < k ∧ Bounded (k+1) e

def Avoid102 (e : List ℕ) : Prop :=
  ∀ a b c : ℕ, b < a → a < c → ¬ List.Sublist [a,b,c] e

def Avoid000 (e : List ℕ) : Prop :=
  ∀ a : ℕ, e.count a ≤ 2

def Valid (e : List ℕ) : Prop := Bounded 1 e ∧ Avoid102 e ∧ Avoid000 e

def distinct (e : List ℕ) : ℕ := e.toFinset.card

/-- The first descent has a final sentinel of -1. The empty case is separate. -/
def firstDescent : List ℕ → ℕ
  | [] => 0
  | [_] => 1
  | a :: b :: e => if a > b then 1 else firstDescent (b :: e) + 1

def maximum (e : List ℕ) : ℕ := e.foldr max 0

def rank (e : List ℕ) : ℕ := firstDescent e - maximum e - 1

def removeMaximum (M : ℕ) (e : List ℕ) : List ℕ := e.filter (· != M)

private theorem bounded_append (k : ℕ) (a b : List ℕ) :
    Bounded k (a ++ b) ↔ Bounded k a ∧ Bounded (k+a.length) b := by
  induction a generalizing k with
  | nil => simp [Bounded]
  | cons x a ih => simp only [List.cons_append, Bounded, ih, List.length_cons]
                   rw [show k+1+a.length = k+(a.length+1) by omega]
                   exact and_assoc.symm

private theorem bounded_of_lt {M k : ℕ} {e : List ℕ}
    (hk : M ≤ k) (he : ∀ x ∈ e, x < M) : Bounded k e := by
  induction e generalizing k with
  | nil => trivial
  | cons x e ih =>
    exact ⟨lt_of_lt_of_le (he x (by simp)) hk,
      ih (by omega) (fun y hy => he y (by simp [hy]))⟩

private theorem removeMaximum_bounded {M k : ℕ} {e : List ℕ}
    (hb : Bounded k e) (hm : ∀ x ∈ e, x ≤ M) :
    Bounded k (removeMaximum M e) := by
  induction e generalizing k with
  | nil => trivial
  | cons x e ih =>
    have hle := hm x (by simp)
    have htail : ∀ y ∈ e, y ≤ M := fun y hy => hm y (by simp [hy])
    by_cases hx : x = M
    · subst x
      have hk : M < k := hb.1
      simpa [removeMaximum] using
        (bounded_of_lt (M := M) (e := removeMaximum M e) (Nat.le_of_lt hk)
          (by
            intro y hy
            simp only [removeMaximum, List.mem_filter, bne_iff_ne] at hy
            exact lt_of_le_of_ne (htail y hy.1) hy.2))
    · simpa [removeMaximum, hx, Bounded] using
        (show x < k ∧ Bounded (k+1) (removeMaximum M e) from
          ⟨hb.1, ih hb.2 htail⟩)

private theorem removeMaximum_valid {M : ℕ} {e : List ℕ}
    (he : Valid e) (hm : ∀ x ∈ e, x ≤ M) : Valid (removeMaximum M e) := by
  have hs : List.Sublist (removeMaximum M e) e := List.filter_sublist
  refine ⟨removeMaximum_bounded he.1 hm, ?_, ?_⟩
  · intro a b c hab hac h
    exact he.2.1 a b c hab hac (h.trans hs)
  · intro a
    exact (hs.count_le a).trans (he.2.2 a)

private theorem removeMaximum_distinct {M : ℕ} {e : List ℕ} (hM : M ∈ e) :
    distinct (removeMaximum M e) + 1 = distinct e := by
  have he : (removeMaximum M e).toFinset = e.toFinset.erase M := by
    ext x
    simp [removeMaximum, and_comm]
  rw [distinct, he, Finset.card_erase_of_mem (by simpa using hM), distinct]
  have hp : 0 < e.toFinset.card := Finset.card_pos.mpr ⟨M,by simpa using hM⟩
  omega

private theorem removeMaximum_length (M : ℕ) (e : List ℕ) :
    (removeMaximum M e).length + e.count M = e.length := by
  induction e with
  | nil => simp [removeMaximum]
  | cons x e ih =>
    by_cases hx : x = M
    · subst x
      simp [removeMaximum] at ih ⊢
      omega
    · simp [removeMaximum, hx] at ih ⊢
      omega

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.Inversion

namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.Inversion

/-- The three lists record what appears before, between and after the
copies of the maximum. An empty middle list means adjacent copies. -/
inductive MaximumSplit
  | single (before after : List ℕ)
  | double (before between after : List ℕ)

def MaximumSplit.insert (M : ℕ) : MaximumSplit → List ℕ
  | .single A C => A ++ M :: C
  | .double A B C => A ++ M :: (B ++ M :: C)

def MaximumSplit.older : MaximumSplit → List ℕ
  | .single A C => A ++ C
  | .double A B C => A ++ B ++ C

def MaximumSplit.firstSlot : MaximumSplit → ℕ
  | .single A _ | .double A _ _ => A.length+1

def MaximumSplit.beforeLast : MaximumSplit → List ℕ
  | .single A _ => A
  | .double A B _ => A ++ B

def MaximumSplit.copies : MaximumSplit → ℕ
  | .single .. => 1
  | .double .. => 2

def MaximumSplit.Below (M : ℕ) (s : MaximumSplit) : Prop :=
  ∀ x ∈ s.older, x < M

private theorem MaximumSplit.remove_insert {M : ℕ} (s : MaximumSplit) (hm : s.Below M) :
    removeMaximum M (s.insert M) = s.older := by
  have hfilter (l : List ℕ) (hl : ∀ x ∈ l, x < M) : l.filter (· != M) = l := by
    apply List.filter_eq_self.mpr
    intro x hx
    simpa using (ne_of_lt (hl x hx))
  cases s with
  | single A C =>
    have ha := hfilter A (fun x hx => hm x (by simp [MaximumSplit.older,hx]))
    have hc := hfilter C (fun x hx => hm x (by simp [MaximumSplit.older,hx]))
    simp only [MaximumSplit.insert, MaximumSplit.older, removeMaximum, List.filter_append,
      List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false, ha, hc]
  | double A B C =>
    have ha := hfilter A (fun x hx => hm x (by simp [MaximumSplit.older,hx]))
    have hb := hfilter B (fun x hx => hm x (by simp [MaximumSplit.older,hx]))
    have hc := hfilter C (fun x hx => hm x (by simp [MaximumSplit.older,hx]))
    simp only [MaximumSplit.insert, MaximumSplit.older, removeMaximum, List.filter_append,
      List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false, ha, hb, hc,
      List.append_assoc]

theorem MaximumSplit.insert_length (M : ℕ) (s : MaximumSplit) :
    (s.insert M).length = s.older.length + s.copies := by
  cases s <;> simp [MaximumSplit.insert, MaximumSplit.older, MaximumSplit.copies] <;> omega

theorem MaximumSplit.insert_distinct {M : ℕ} (s : MaximumSplit) (hm : s.Below M) :
    distinct (s.insert M) = distinct s.older + 1 := by
  have hmem : M ∈ s.insert M := by cases s <;> simp [MaximumSplit.insert]
  rw [← removeMaximum_distinct hmem, s.remove_insert hm]

private theorem firstDescent_cons_of_le {a b : ℕ} (e : List ℕ) (h : a ≤ b) :
    firstDescent (a :: b :: e) = firstDescent (b :: e) + 1 := by
  simp [firstDescent, Nat.not_lt.mpr h]

private theorem firstDescent_prepend {A : List ℕ} (M : ℕ) (C : List ℕ)
    (hs : A.Pairwise (· ≤ ·)) (hM : ∀ a ∈ A, a ≤ M) :
    firstDescent (A ++ M :: C) = A.length + firstDescent (M :: C) := by
  induction A with
  | nil => simp
  | cons a A ih =>
    have hpair := List.pairwise_cons.mp hs
    have htail := ih hpair.2 (fun b hb => hM b (by simp [hb]))
    cases A with
    | nil =>
      have h := firstDescent_cons_of_le C (hM a (by simp))
      simpa [Nat.add_comm] using h
    | cons b B =>
      have h := firstDescent_cons_of_le (B ++ M :: C) (hpair.1 b (by simp))
      simp only [List.cons_append, List.length_cons] at htail ⊢
      omega

private theorem firstDescent_single {M : ℕ} {C : List ℕ}
    (hC : ∀ x ∈ C, x < M) : firstDescent (M :: C) = 1 := by
  cases C with
  | nil => rfl
  | cons x C => simp [firstDescent, hC x (by simp)]

theorem MaximumSplit.firstDescent_insert {M : ℕ} (s : MaximumSplit)
    (hm : s.Below M) (hs : s.beforeLast.Pairwise (· ≤ ·)) :
    firstDescent (s.insert M) = s.firstSlot +
      (match s with | .double _ [] _ => 1 | _ => 0) := by
  cases s with
  | single A C =>
    simp only [MaximumSplit.insert, MaximumSplit.firstSlot, Nat.add_zero]
    change A.Pairwise (· ≤ ·) at hs
    rw [firstDescent_prepend M C hs (fun a ha => (hm a (by simp [MaximumSplit.older,ha])).le)]
    rw [firstDescent_single (fun a ha => hm a (by simp [MaximumSplit.older,ha]))]
  | double A B C =>
    have ha : A.Pairwise (· ≤ ·) :=
      (show (A ++ B).Pairwise (· ≤ ·) from hs).sublist (List.sublist_append_left _ _)
    change firstDescent (A ++ M :: (B ++ M :: C)) = _
    rw [firstDescent_prepend M (B ++ M :: C) ha
      (fun a ha => (hm a (by simp [MaximumSplit.older,ha])).le)]
    cases B with
    | nil =>
      simp only [List.nil_append, MaximumSplit.firstSlot]
      rw [firstDescent_cons_of_le C (le_refl M),
        firstDescent_single (fun a ha => hm a (by simp [MaximumSplit.older,ha]))]
    | cons b B =>
      have hb := hm b (by simp [MaximumSplit.older])
      simp [firstDescent, MaximumSplit.firstSlot, hb]

private def cutAt (M : ℕ) : List ℕ → Option (List ℕ × List ℕ)
  | [] => none
  | x :: e => if x = M then some ([],e) else
      (cutAt M e).map (fun (A,C) => (x :: A,C))

private theorem cutAt_none (M : ℕ) (e : List ℕ) :
    cutAt M e = none ↔ M ∉ e := by
  induction e with
  | nil => simp [cutAt]
  | cons x e ih =>
    by_cases hx : x = M
    · simp [cutAt, hx]
    · simp [cutAt, hx, Ne.symm hx, ih]

private theorem cutAt_some (M : ℕ) (e A C : List ℕ) :
    cutAt M e = some (A,C) ↔ e = A ++ M :: C ∧ M ∉ A := by
  induction e generalizing A C with
  | nil => cases A <;> simp [cutAt]
  | cons x e ih =>
    by_cases hx : x = M
    · subst x
      cases A with
      | nil => simp [cutAt]
      | cons a A => simp [cutAt]; tauto
    · cases A with
      | nil =>
        cases h : cutAt M e <;> simp [cutAt, hx, h]
      | cons a A =>
        constructor
        · intro h
          cases he : cutAt M e with
          | none => simp [cutAt, hx, he] at h
          | some q =>
            rcases q with ⟨P,Q⟩
            have hq : x :: P = a :: A ∧ Q = C := by simpa [cutAt, hx, he] using h
            obtain ⟨rfl,rfl⟩ := hq.1
            obtain rfl := hq.2
            obtain ⟨rfl,hA⟩ := (ih A Q).mp he
            simp [Ne.symm hx,hA]
        · rintro ⟨h,hA⟩
          have hh : x = a ∧ e = A ++ M :: C := by simpa using h
          obtain ⟨rfl,rfl⟩ := hh
          have he := (ih A C).mpr ⟨rfl,by simpa [Ne.symm hx] using hA⟩
          simp [cutAt,hx,he]

/-- Find both copies by reading the list in order. -/
def readMaximum (M : ℕ) (e : List ℕ) : Option MaximumSplit := do
  let (A,C) ← cutAt M e
  match cutAt M C with
  | none => pure (.single A C)
  | some (B,D) => if M ∈ D then none else pure (.double A B D)

theorem MaximumSplit.read_insert {M : ℕ} (s : MaximumSplit) (hm : s.Below M) :
    readMaximum M (s.insert M) = some s := by
  have hM : M ∉ s.older := fun h => (Nat.lt_irrefl M) (hm M h)
  cases s with
  | single A C =>
    have hA : M ∉ A := fun h => hM (by simp [MaximumSplit.older,h])
    have hC : M ∉ C := fun h => hM (by simp [MaximumSplit.older,h])
    have ha := (cutAt_some M (A ++ M :: C) A C).mpr ⟨rfl,hA⟩
    simp [readMaximum, MaximumSplit.insert, ha, (cutAt_none M C).mpr hC]
  | double A B C =>
    have hA : M ∉ A := fun h => hM (by simp [MaximumSplit.older,h])
    have hB : M ∉ B := fun h => hM (by simp [MaximumSplit.older,h])
    have hC : M ∉ C := fun h => hM (by simp [MaximumSplit.older,h])
    have ha := (cutAt_some M (A ++ M :: (B ++ M :: C)) A (B ++ M :: C)).mpr ⟨rfl,hA⟩
    have hb := (cutAt_some M (B ++ M :: C) B C).mpr ⟨rfl,hB⟩
    simp [readMaximum, MaximumSplit.insert, ha, hb, hC]

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.Inversion

namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.Inversion
open PathBlock

structure SequenceOK (n m : ℕ) (t : Option ℕ) (e : List ℕ) : Prop where
  valid : Valid e
  length : e.length = n
  dist : distinct e = m
  ranked : ∀ r ∈ t, rank e = r

abbrev Sequences (n m : ℕ) (r : Option ℕ) := {e : List ℕ // SequenceOK n m r e}

theorem le_maximum {x : ℕ} {e : List ℕ} (hx : x ∈ e) : x ≤ maximum e := by
  induction e with
  | nil => simp at hx
  | cons y e ih =>
    change x ≤ max y (maximum e)
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

private theorem maximum_le {M : ℕ} {e : List ℕ} (h : ∀ x ∈ e, x ≤ M) : maximum e ≤ M := by
  induction e with
  | nil => exact Nat.zero_le _
  | cons y e ih =>
    exact max_le (h y (List.mem_cons_self)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem maximum_mem {e : List ℕ} (hne : e ≠ []) : maximum e ∈ e := by
  induction e with
  | nil => exact False.elim (hne rfl)
  | cons y e ih =>
    change max y (maximum e) ∈ y :: e
    cases e with
    | nil => simp [maximum]
    | cons a e =>
      rcases le_total (maximum (a :: e)) y with h | h
      · simp [max_eq_left h]
      · rw [max_eq_right h]
        exact List.mem_cons_of_mem _ (ih (by simp))

theorem MaximumSplit.maximum_insert {M : ℕ} (s : MaximumSplit) (hm : s.Below M) :
    maximum (s.insert M) = M := by
  apply le_antisymm
  · apply maximum_le
    intro x hx
    by_cases he : x = M
    · exact he.le
    · apply (hm x ?_).le
      rw [← s.remove_insert hm]
      exact List.mem_filter.mpr ⟨hx, by simpa using he⟩
  · apply le_maximum
    cases s <;> simp [MaximumSplit.insert]

private theorem MaximumSplit.rank_insert {M : ℕ} (s : MaximumSplit)
    (hm : s.Below M) (hs : s.beforeLast.Pairwise (· ≤ ·)) :
    rank (s.insert M) =
      s.firstSlot + (match s with | .double _ [] _ => 1 | _ => 0) - M - 1 := by
  rw [rank, s.maximum_insert hm, s.firstDescent_insert hm hs]

theorem MaximumSplit.firstSlot_bound {M : ℕ} (s : MaximumSplit)
    (h : Bounded 1 (s.insert M)) : M < s.firstSlot := by
  cases s with
  | single A C =>
    have hb := ((bounded_append 1 A (M::C)).mp h).2.1
    simpa [MaximumSplit.firstSlot, Nat.add_comm] using hb
  | double A B C =>
    have hb := ((bounded_append 1 A (M::(B ++ M::C))).mp h).2.1
    simpa [MaximumSplit.firstSlot, Nat.add_comm] using hb

theorem MaximumSplit.sorted_beforeLast {M : ℕ} (s : MaximumSplit)
    (hm : s.Below M) (hs : Avoid102 (s.insert M)) :
    s.beforeLast.Pairwise (· ≤ ·) := by
  apply List.pairwise_iff_forall_sublist.mpr
  intro a b hab
  have ha : a < M := hm a (by
    have h := List.mem_of_cons_sublist hab
    cases s with
    | single A C => exact List.mem_append_left _ h
    | double A B C => exact List.mem_append_left _ h)
  have hf : List.Sublist (s.beforeLast ++ [M]) (s.insert M) := by
    cases s with
    | single A C =>
      exact List.Sublist.append (List.Sublist.refl A) (List.Sublist.cons_cons _ (List.nil_sublist _))
    | double A B C =>
      rw [MaximumSplit.beforeLast, List.append_assoc]
      exact List.Sublist.append (List.Sublist.refl A)
        (List.Sublist.cons _ (List.Sublist.append (List.Sublist.refl B)
          (List.Sublist.cons_cons _ (List.nil_sublist _))))
  exact Nat.le_of_not_gt (fun h => hs a b M h ha ((hab.append (List.Sublist.refl _)).trans hf))

private theorem empty_valid : Valid [] := by
  refine ⟨trivial, ?_, ?_⟩
  · intro a b c _ _ h
    have bad := h.length_le
    simp at bad
  · intro a
    simp

/-- The paper's empty sequence convention, including the empty rank fibre. -/
def emptySequenceEquiv (r : Option ℕ) (hr : r = none ∨ r = some 0) :
    Unit ≃ Sequences 0 0 r where
  toFun _ := ⟨[],empty_valid,rfl,rfl,by rcases hr with rfl | rfl <;> simp [rank, firstDescent, maximum]⟩
  invFun _ := ()
  left_inv | () => rfl
  right_inv e := Subtype.ext (List.length_eq_zero_iff.mp e.property.length).symm

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.Inversion

namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.Inversion

private theorem sublist_before_marker {M : ℕ} {A C l : List ℕ}
    (hC : M ∉ C) (hl : M ∉ l)
    (hs : List.Sublist (l ++ [M]) (A ++ M :: C)) : List.Sublist l A := by
  induction A generalizing l with
  | nil =>
    cases l with
    | nil => exact List.nil_sublist _
    | cons x l =>
      change List.Sublist (x :: (l ++ [M])) (M :: C) at hs
      cases hs with
      | cons _ h =>
        exact False.elim (hC (h.subset (by simp)))
      | cons_cons _ _ =>
        exact False.elim (hl (by simp))
  | cons x A ih =>
    cases l with
    | nil => exact List.nil_sublist _
    | cons y l =>
      change List.Sublist (y :: (l ++ [M])) (x :: (A ++ M :: C)) at hs
      cases hs with
      | cons _ h => exact (ih hl h).cons _
      | cons_cons _ h =>
        exact (ih (fun hm => hl (List.mem_cons_of_mem _ hm)) h).cons_cons _

private theorem MaximumSplit.bounded_insert {M : ℕ} (s : MaximumSplit)
    (hm : s.Below M) (h : Bounded 1 s.older) (hb : M < s.firstSlot) :
    Bounded 1 (s.insert M) := by
  cases s with
  | single A C =>
    have ha := ((bounded_append 1 A C).mp h).1
    apply (bounded_append 1 A (M::C)).mpr
    have hb' : M < 1+A.length := by simpa [MaximumSplit.firstSlot,Nat.add_comm] using hb
    exact ⟨ha, hb', bounded_of_lt (M := M) (by omega)
      (fun x hx => hm x (by simp [MaximumSplit.older,hx]))⟩
  | double A B C =>
    have ha := ((bounded_append 1 (A++B) C).mp h).1
      |> (bounded_append 1 A B).mp |> And.left
    have hb' : M < 1+A.length := by simpa [MaximumSplit.firstSlot,Nat.add_comm] using hb
    apply (bounded_append 1 A (M :: (B++M::C))).mpr
    refine ⟨ha,hb',?_⟩
    apply (bounded_append _ B (M::C)).mpr
    refine ⟨bounded_of_lt (M := M) (by omega) (fun x hx => hm x (by simp [MaximumSplit.older,hx])),
      by omega, bounded_of_lt (M := M) (by omega) (fun x hx => hm x (by simp [MaximumSplit.older,hx]))⟩

private theorem MaximumSplit.avoid102_insert {M : ℕ} (s : MaximumSplit)
    (hm : s.Below M) (h : Avoid102 s.older) (hs : s.beforeLast.Pairwise (· ≤ ·)) :
    Avoid102 (s.insert M) := by
  intro a b c hba hac hsub
  have hc : c ≤ M := by
    rw [← s.maximum_insert hm]
    exact le_maximum (hsub.subset (by simp))
  by_cases he : c = M
  · subst c
    have haM := ne_of_lt hac
    have hbM := ne_of_lt (hba.trans hac)
    have hab : List.Sublist [a,b] s.beforeLast := by
      cases s with
      | single A C =>
        exact sublist_before_marker (A := A) (C := C)
          (fun hC => (Nat.lt_irrefl M) (hm M (by simp [MaximumSplit.older,hC])))
          (by simp [Ne.symm haM, Ne.symm hbM]) hsub
      | double A B C =>
        have hsub' : List.Sublist ([a,b] ++ [M]) ((A ++ M :: B) ++ M :: C) := by
          simpa only [MaximumSplit.insert, List.append_assoc, List.cons_append, List.nil_append] using hsub
        have hh := sublist_before_marker (l := [a,b])
          (fun hC => (Nat.lt_irrefl M) (hm M (by simp [MaximumSplit.older,hC])))
          (by simp [Ne.symm haM, Ne.symm hbM]) hsub'
        have filt (l : List ℕ) (hl : ∀ x ∈ l, x < M) : l.filter (· != M) = l :=
          List.filter_eq_self.mpr (fun x hx => by simpa using (ne_of_lt (hl x hx)))
        have fa := filt A (fun x hx => hm x (by simp [MaximumSplit.older,hx]))
        have fb := filt B (fun x hx => hm x (by simp [MaximumSplit.older,hx]))
        simpa [haM,hbM,fa,fb,MaximumSplit.beforeLast] using hh.filter (· != M)
    exact (Nat.not_le_of_gt hba) (hs.forall_sublist hab)
  · have hcm : c < M := lt_of_le_of_ne hc he
    have ham : a ≠ M := ne_of_lt (hac.trans hcm)
    have hbm : b ≠ M := ne_of_lt (hba.trans (hac.trans hcm))
    have hf := hsub.filter (· != M)
    change List.Sublist ([a,b,c].filter (· != M)) (removeMaximum M (s.insert M)) at hf
    rw [s.remove_insert hm] at hf
    exact h a b c hba hac (by simpa [ham,hbm,he] using hf)

private theorem MaximumSplit.avoid000_insert {M : ℕ} (s : MaximumSplit)
    (hm : s.Below M) (h : Avoid000 s.older) : Avoid000 (s.insert M) := by
  intro a
  by_cases ha : a = M
  · subst a
    have hlen := removeMaximum_length M (s.insert M)
    rw [s.remove_insert hm, s.insert_length] at hlen
    have hcopies : s.copies ≤ 2 := by cases s <;> simp [MaximumSplit.copies]
    omega
  · have hcount : (s.insert M).count a = s.older.count a := by
      cases s <;> simp [MaximumSplit.insert, MaximumSplit.older, Ne.symm ha, List.count_append]
    rw [hcount]
    exact h a

/-- A single maximum-insertion transition is valid exactly when the parent
is valid, the first new copy meets its inversion bound, and older values
before the last new copy are weakly increasing. -/
theorem MaximumSplit.valid_iff {M : ℕ} (s : MaximumSplit) (hm : s.Below M) :
    Valid (s.insert M) ↔ Valid s.older ∧ M < s.firstSlot ∧ s.beforeLast.Pairwise (· ≤ ·) := by
  constructor
  · intro h
    have hp := removeMaximum_valid (M := M) h (by
      intro x hx
      rw [← s.maximum_insert hm]
      exact le_maximum hx)
    rw [s.remove_insert hm] at hp
    exact ⟨hp,s.firstSlot_bound h.1,s.sorted_beforeLast hm h.2.1⟩
  · rintro ⟨hp,hslot,hord⟩
    exact ⟨s.bounded_insert hm hp.1 hslot, s.avoid102_insert hm hp.2.1 hord,
      s.avoid000_insert hm hp.2.2⟩

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.Inversion

namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.Inversion
open PathBlock

/-- The final packet of Lemma 2.1, recovered from the positions of the
maximum and the first descent of the parent. -/
def MaximumSplit.steps (M : ℕ) (s : MaximumSplit) : List Step :=
  let x := M - maximum s.older - 1
  let y := firstDescent s.older - s.beforeLast.length
  match s with
  | .single .. => [.ud x y]
  | .double _ [] _ => [.ud x y, .north]
  | .double _ (_ :: B) _ => [.ud x y, .south B.length]

theorem MaximumSplit.steps_length (M : ℕ) (s : MaximumSplit) :
    (s.steps M).length = s.copies := by
  cases s with
  | single A C => rfl
  | double A B C => cases B <;> rfl

theorem MaximumSplit.steps_udCount (M : ℕ) (s : MaximumSplit) :
    udCount (s.steps M) = 1 := by
  cases s with
  | single A C => rfl
  | double A B C => cases B <;> rfl

private theorem height_correct (M old p a : ℕ)
    (ha : a ≤ p) (ho : old < M) (hp : old < p) :
    ((p-old-1 : ℕ) : ℤ) - (M-old-1 : ℕ) - (p-a : ℕ) = (a : ℤ)-M := by
  omega

/-- Every intermediate vertex of the recovered packet has nonnegative
height, and the final height is the child's rank. -/
theorem MaximumSplit.steps_rank {M : ℕ} (s : MaximumSplit) (hm : s.Below M)
    (hv : Valid (s.insert M))
    (ho : maximum s.older < M)
    (hp : maximum s.older < firstDescent s.older)
    (ha : s.beforeLast.length ≤ firstDescent s.older) :
    Walk 0 (rank s.older) (s.steps M) ∧
      (rank s.older : ℤ) + PathBlock.height (s.steps M) = rank (s.insert M) := by
  have hs := s.firstSlot_bound hv.1
  have hr := s.rank_insert hm (s.sorted_beforeLast hm hv.2.1)
  have he := height_correct M (maximum s.older) (firstDescent s.older) s.beforeLast.length ha ho hp
  rw [hr]
  cases s with
  | single A C =>
    simp [MaximumSplit.steps, Walk, Step.delta, PathBlock.height, MaximumSplit.beforeLast,
      MaximumSplit.firstSlot, rank] at hs he ⊢
    omega
  | double A B C =>
    cases B <;>
      (simp [MaximumSplit.steps, Walk, Step.delta, PathBlock.height, MaximumSplit.beforeLast,
        MaximumSplit.firstSlot, rank] at hs he ⊢
       omega)

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.Inversion

namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.Inversion
open PathBlock

/-- Read the insertion slots of the final UD packet. The maximum itself is
recovered from the parent's maximum and the UD horizontal coordinate. -/
def recoverSplit (parent : List ℕ) : List Step → Option (ℕ × MaximumSplit)
  | [.ud x y] =>
      let p := firstDescent parent - y
      some (maximum parent + x + 1, .single (parent.take p) (parent.drop p))
  | [.ud x y, .north] =>
      let p := firstDescent parent - y
      some (maximum parent + x + 1, .double (parent.take p) [] (parent.drop p))
  | [.ud x y, .south z] =>
      let p := firstDescent parent - y - (z+1)
      let rest := parent.drop p
      some (maximum parent + x + 1, .double (parent.take p) (rest.take (z+1)) (rest.drop (z+1)))
  | _ => none

/-- The slot decoder recovers all three maximum-insertion shapes. -/
theorem MaximumSplit.recover_steps {M : ℕ} (s : MaximumSplit)
    (ho : maximum s.older < M) (ha : s.beforeLast.length ≤ firstDescent s.older) :
    recoverSplit s.older (s.steps M) = some (M,s) := by
  have hm : maximum s.older + (M-maximum s.older-1) + 1 = M := by omega
  have hp : firstDescent s.older - (firstDescent s.older - s.beforeLast.length) =
      s.beforeLast.length := Nat.sub_sub_self ha
  cases s with
  | single A C =>
    change firstDescent (A++C) - (firstDescent (A++C) - A.length) = A.length at hp
    simp [MaximumSplit.steps, recoverSplit, MaximumSplit.older, MaximumSplit.beforeLast,
      hp] at hm ⊢
    exact hm
  | double A B C =>
    cases B with
    | nil =>
      simp [MaximumSplit.older, MaximumSplit.beforeLast] at hm hp
      simp [MaximumSplit.steps, recoverSplit, MaximumSplit.older, MaximumSplit.beforeLast,
        hm, hp]
    | cons b B =>
      have hslot : (A ++ b :: B).length - (B.length+1) = A.length := by simp
      change firstDescent ((A ++ b :: B) ++ C) -
        (firstDescent ((A ++ b :: B) ++ C) - (A ++ b :: B).length) = _ at hp
      rw [List.append_assoc] at hp
      rw [MaximumSplit.older, List.append_assoc] at hm
      simp only [MaximumSplit.steps, MaximumSplit.beforeLast, MaximumSplit.older, recoverSplit,
        List.append_assoc, hm, hp, hslot, List.take_left, List.drop_left]
      have ht := List.take_left (l₁ := b :: B) (l₂ := C)
      have hd := List.drop_left (l₁ := b :: B) (l₂ := C)
      simp only [List.length_cons] at ht hd
      rw [ht, hd]

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.Inversion

namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.Inversion
open Finset

private theorem firstDescent_le_length (e : List ℕ) : firstDescent e ≤ e.length := by
  induction e with
  | nil => simp [firstDescent]
  | cons a tail ih =>
    cases tail with
    | nil => simp [firstDescent]
    | cons b tail =>
      by_cases h : b < a <;> simp [firstDescent,h] at *; omega

private theorem distinct_le_maximum (e : List ℕ) : distinct e ≤ maximum e + 1 := by
  rw [distinct, ← card_range (maximum e+1)]
  apply card_le_card
  intro x hx
  exact mem_range.mpr (Nat.lt_succ_of_le (le_maximum (List.mem_toFinset.mp hx)))

private theorem length_le_twice_distinct (e : List ℕ) (hv : Valid e) :
    e.length ≤ 2 * distinct e := by
  by_cases he : e = []
  · simp [he, distinct]
  · let M := maximum e
    have hm : M ∈ e := maximum_mem he
    have hc : 0 < e.count M := List.count_pos_iff.mpr hm
    have hn := removeMaximum_length M e
    have hd := removeMaximum_distinct hm
    have hl : (removeMaximum M e).length < e.length := by omega
    have hrec := length_le_twice_distinct (removeMaximum M e)
      (removeMaximum_valid hv (fun _ hx => le_maximum hx))
    have hmax := hv.2.2 M
    omega
termination_by e.length

theorem sequenceBounds {n m : ℕ} {r : Option ℕ} (e : Sequences n m r) :
    m ≤ n ∧ n ≤ 2*m ∧ ∀ t ∈ r, t ≤ n-m := by
  have h1 := List.toFinset_card_le (l := e.val)
  change distinct e.val ≤ e.val.length at h1
  have h2 := length_le_twice_distinct e.val e.property.valid
  have h3 := firstDescent_le_length e.val
  have h4 := distinct_le_maximum e.val
  rw [e.property.length,e.property.dist] at h1 h2
  rw [e.property.length] at h3
  rw [e.property.dist] at h4
  refine ⟨h1,h2,fun t ht => ?_⟩
  have hr := e.property.ranked t ht
  unfold rank at hr
  omega

theorem impossibleSequences {n m : ℕ} {r : Option ℕ}
    (h : ¬(m ≤ n ∧ n ≤ 2*m ∧ ∀ t ∈ r, t ≤ n-m)) :
    IsEmpty (Sequences n m r) :=
  ⟨fun e => h (sequenceBounds e)⟩

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.Inversion
