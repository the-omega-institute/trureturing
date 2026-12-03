/- GID: D5/S1/Words/DoubleOccurrence/FiniteEnumeration
   generality: G
   mirror-B: D5/B/S1/Words/DoubleOccurrence/FiniteEnumeration
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Recursive typed mate enumeration is exhaustive and has no duplicates. -/

import D5.S1.Words.DoubleOccurrence.TemplateCriterion
import Mathlib.Logic.Equiv.Fin.Basic

namespace DoubleOccurrence
namespace FiniteCount

inductive Kind where
  | singleton
  | forward
  | reverse
  deriving DecidableEq, Inhabited, Repr

def Kind.length : Kind → ℕ
  | .singleton => 1
  | _ => 2

def Kind.reversed : Kind → Bool
  | .reverse => true
  | _ => false

structure TypedMate (n : ℕ) extends Mate n where
  kind : Fin n → Kind
  kind_mate : ∀ i, kind (toMate i) = kind i

@[ext] theorem TypedMate.ext {a b : TypedMate n}
    (mate : ∀ i, a.toMate i = b.toMate i) (kind : ∀ i, a.kind i = b.kind i) : a = b := by
  cases a with
  | mk a ak ah =>
    cases b with
    | mk b bk bh =>
      cases a
      cases b
      cases funext mate
      cases funext kind
      rfl

def TypedMate.expansion (t : TypedMate n) : t.toMate.Expansion where
  length i := (t.kind i).length
  length_pos i := by cases t.kind i <;> decide
  length_mate i := congrArg Kind.length (t.kind_mate i)
  reversed i := (t.kind i).reversed
  reversed_mate i := congrArg Kind.reversed (t.kind_mate i)
  singleton_forward i h := by
    change (t.kind i).length = 1 at h
    cases hkind : t.kind i <;> simp [hkind, Kind.length, Kind.reversed] at h ⊢

/-- Slot zero and its chosen mate become the two distinguished slots.
The other slots keep their induced linear order. -/
def peel {n : ℕ} (j : Fin (n + 1)) : Fin (n + 2) ≃ Option (Option (Fin n)) :=
  (finSuccEquiv (n + 1)).trans ((finSuccEquiv' j).optionCongr)

@[simp] theorem peel_zero (j : Fin (n + 1)) : peel j 0 = none := by
  simp [peel, finSuccEquiv]

@[simp] theorem peel_partner (j : Fin (n + 1)) : peel j j.succ = some none := by
  simp only [peel, Equiv.trans_apply, finSuccEquiv]
  rw [← Fin.succAbove_zero_apply, finSuccEquiv'_succAbove]
  simp

def nextMate (q : Mate n) : Option (Option (Fin n)) → Option (Option (Fin n))
  | none => some none
  | some none => none
  | some (some i) => some (some (q i))

def nextKind (a : Kind) (t : TypedMate n) : Option (Option (Fin n)) → Kind
  | some (some i) => t.kind i
  | _ => a

def TypedMate.insert (j : Fin (n + 1)) (a : Kind) (t : TypedMate n) : TypedMate (n + 2) where
  toFun i := (peel j).symm (nextMate t.toMate (peel j i))
  involutive := by
    intro i
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_eq]
    rcases h : peel j i with _ | (_ | x) <;> simp [nextMate]
  ne_self := by
    intro i h
    have eq : nextMate t.toMate (peel j i) = peel j i :=
      (Equiv.symm_apply_eq _).mp h
    rcases h : peel j i with _ | (_ | x)
    · simp [nextMate, h] at eq
    · simp [nextMate, h] at eq
    · exact t.toMate.ne_self x (by simpa [nextMate, h] using eq)
  kind i := nextKind a t (peel j i)
  kind_mate := by
    intro i
    rw [Equiv.apply_symm_apply]
    rcases h : peel j i with _ | (_ | x) <;> simp [nextKind, nextMate, t.kind_mate]

def TypedMate.partner (t : TypedMate (n + 2)) : Fin (n + 1) :=
  (t.toMate 0).pred (t.toMate.ne_self 0)

@[simp] theorem TypedMate.partner_succ (t : TypedMate (n + 2)) :
    t.partner.succ = t.toMate 0 := Fin.succ_pred _ _

@[simp] theorem TypedMate.insert_partner (j : Fin (n + 1)) (a : Kind) (t : TypedMate n) :
    (t.insert j a).partner = j := by
  apply Fin.succ_injective
  rw [TypedMate.partner_succ]
  change (peel j).symm (nextMate t.toMate (peel j 0)) = j.succ
  rw [peel_zero, nextMate]
  exact (Equiv.symm_apply_eq _).mpr (peel_partner j).symm

@[simp] theorem TypedMate.insert_kind_zero (j : Fin (n + 1)) (a : Kind) (t : TypedMate n) :
    (t.insert j a).kind 0 = a := by simp [TypedMate.insert, nextKind]

private def liftSlot (j : Fin (n + 1)) (i : Fin n) : Fin (n + 2) :=
  (peel j).symm (some (some i))

private theorem lift_injective (j : Fin (n + 1)) : Function.Injective (liftSlot j) :=
  fun _ _ h => Option.some.inj (Option.some.inj ((peel j).symm.injective h))

private theorem lift_ne_zero (j : Fin (n + 1)) (i : Fin n) : liftSlot j i ≠ 0 := by
  intro h
  simpa [liftSlot] using congrArg (peel j) h

private theorem lift_ne_partner (j : Fin (n + 1)) (i : Fin n) : liftSlot j i ≠ j.succ := by
  intro h
  simpa [liftSlot] using congrArg (peel j) h

private theorem TypedMate.exists_lift (t : TypedMate (n + 2)) (i : Fin n) :
    ∃ l, liftSlot t.partner l = t.toMate (liftSlot t.partner i) := by
  generalize hx : t.toMate (liftSlot t.partner i) = x
  rcases h : peel t.partner x with _ | (_ | l)
  · have ex : x = 0 := (peel t.partner).injective (h.trans (peel_zero _).symm)
    have e : liftSlot t.partner i = t.toMate 0 := by
      rw [← ex, ← hx, Mate.apply_apply]
    exact False.elim (lift_ne_partner _ _ (e.trans t.partner_succ.symm))
  · have ex : x = t.partner.succ :=
      (peel t.partner).injective (h.trans (peel_partner _).symm)
    have e : liftSlot t.partner i = 0 := by
      rw [← t.toMate.apply_apply (0 : Fin (n + 2)), ← t.partner_succ, ← ex, ← hx,
        Mate.apply_apply]
    exact False.elim (lift_ne_zero _ _ e)
  · exact ⟨l, (Equiv.symm_apply_eq _).mpr h.symm⟩

private def TypedMate.residualFun (t : TypedMate (n + 2)) (i : Fin n) : Fin n :=
  ((peel t.partner (t.toMate (liftSlot t.partner i))).getD none).getD i

private theorem TypedMate.lift_residual (t : TypedMate (n + 2)) (i : Fin n) :
    liftSlot t.partner (t.residualFun i) = t.toMate (liftSlot t.partner i) := by
  obtain ⟨l, hl⟩ := t.exists_lift i
  have hl' : peel t.partner (t.toMate (liftSlot t.partner i)) = some (some l) :=
    ((Equiv.symm_apply_eq _).mp hl).symm
  unfold residualFun
  rw [hl']
  exact hl

def TypedMate.residual (t : TypedMate (n + 2)) : TypedMate n where
  toFun := t.residualFun
  involutive i := by
    apply lift_injective t.partner
    rw [t.lift_residual, t.lift_residual, Mate.apply_apply]
  ne_self i h := t.toMate.ne_self _ (t.lift_residual i ▸ congrArg (liftSlot t.partner) h)
  kind i := t.kind (liftSlot t.partner i)
  kind_mate i := by
    rw [t.lift_residual, t.kind_mate]

@[simp] theorem TypedMate.insert_residual (j : Fin (n + 1)) (a : Kind) (t : TypedMate n) :
    (t.insert j a).residual = t := by
  apply TypedMate.ext
  · intro i
    change (t.insert j a).residualFun i = t.toMate i
    unfold residualFun
    rw [insert_partner]
    simp [liftSlot, insert, nextMate]
  · intro i
    change (t.insert j a).kind (liftSlot (t.insert j a).partner i) = t.kind i
    rw [insert_partner]
    simp [liftSlot, insert, nextKind]

@[simp] theorem TypedMate.residual_insert (t : TypedMate (n + 2)) :
    t.residual.insert t.partner (t.kind 0) = t := by
  apply TypedMate.ext
  · intro i
    apply (peel t.partner).injective
    change peel t.partner ((peel t.partner).symm (nextMate t.residual.toMate (peel t.partner i))) =
      peel t.partner (t.toMate i)
    rw [Equiv.apply_symm_apply]
    rcases h : peel t.partner i with _ | (_ | x)
    · have hi : i = 0 := (peel t.partner).injective (h.trans (peel_zero _).symm)
      rw [hi, ← t.partner_succ, peel_partner]
      rfl
    · have hi : i = t.partner.succ :=
        (peel t.partner).injective (h.trans (peel_partner _).symm)
      rw [hi, t.partner_succ, Mate.apply_apply, peel_zero]
      rfl
    · have hi : liftSlot t.partner x = i := (Equiv.symm_apply_eq _).mpr h.symm
      rw [← hi, ← t.lift_residual]
      simp [liftSlot, nextMate, residual]
  · intro i
    change nextKind (t.kind 0) t.residual (peel t.partner i) = t.kind i
    rcases h : peel t.partner i with _ | (_ | x)
    · have hi : i = 0 := (peel t.partner).injective (h.trans (peel_zero _).symm)
      rw [hi]
      rfl
    · have hi : i = t.partner.succ :=
        (peel t.partner).injective (h.trans (peel_partner _).symm)
      rw [hi, t.partner_succ, t.kind_mate]
      rfl
    · have hi : liftSlot t.partner x = i := (Equiv.symm_apply_eq _).mpr h.symm
      exact congrArg t.kind hi

def TypedMate.step : (Fin (n + 1) × Kind × TypedMate n) ≃ TypedMate (n + 2) where
  toFun x := x.2.2.insert x.1 x.2.1
  invFun t := (t.partner, t.kind 0, t.residual)
  left_inv := by rintro ⟨j, a, t⟩; simp
  right_inv := TypedMate.residual_insert

def emptyTypedMate : TypedMate 0 where
  toFun := Fin.elim0
  involutive i := Fin.elim0 i
  ne_self i := Fin.elim0 i
  kind := Fin.elim0
  kind_mate i := Fin.elim0 i

def kinds : List Kind := [.singleton, .forward, .reverse]

theorem mem_kinds (a : Kind) : a ∈ kinds := by cases a <;> simp [kinds]

theorem kinds_nodup : kinds.Nodup := by decide

/-- Enumerate by the mate of the least remaining slot, then by that pair's type. -/
def enumerate : (b : ℕ) → List (TypedMate (2 * b))
  | 0 => [emptyTypedMate]
  | b + 1 =>
    (List.finRange (2 * b + 1)).flatMap fun j =>
      kinds.flatMap fun a => (enumerate b).map fun t => t.insert j a

theorem mem_enumerate (b : ℕ) (t : TypedMate (2 * b)) : t ∈ enumerate b := by
  induction b with
  | zero =>
    have e : t = emptyTypedMate := TypedMate.ext (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    simp [enumerate, e]
  | succ b ih =>
    simp only [enumerate, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
    exact ⟨t.partner, t.kind 0, mem_kinds _, t.residual, ih _, t.residual_insert⟩

theorem enumerate_nodup (b : ℕ) : (enumerate b).Nodup := by
  induction b with
  | zero => simp [enumerate]
  | succ b ih =>
    rw [enumerate, List.nodup_flatMap]
    refine ⟨fun j _ => ?_, (List.nodup_finRange _).imp ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun a _ => ih.map ?_, kinds_nodup.imp ?_⟩
      · intro t u h
        simpa only [TypedMate.insert_residual] using congrArg TypedMate.residual h
      · intro a c ne t ha hc
        obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
        obtain ⟨y, -, e⟩ := List.mem_map.mp hc
        exact ne (by simpa using congrArg (fun w : TypedMate (2 * b + 2) => w.kind 0) e.symm)
    · intro j l ne t hj hl
      obtain ⟨a, -, x, -, rfl⟩ := by
        simpa only [List.mem_flatMap, List.mem_map] using hj
      obtain ⟨c, -, y, -, e⟩ := by
        simpa only [List.mem_flatMap, List.mem_map] using hl
      exact ne (by simpa using congrArg TypedMate.partner e.symm)

def kindOf {q : Mate n} (d : q.Expansion) (i : Fin n) : Kind :=
  if d.length i = 1 then .singleton else if d.reversed i then .reverse else .forward

def typedOf {q : Mate n} (d : q.Expansion) : TypedMate n where
  toMate := q
  kind := kindOf d
  kind_mate i := by simp [kindOf, d.length_mate, d.reversed_mate]

@[ext] theorem expansion_ext {q : Mate n} {d e : q.Expansion}
    (len : d.length = e.length) (rev : d.reversed = e.reversed) : d = e := by
  cases d
  cases e
  cases len
  cases rev
  rfl

@[simp] theorem typedOf_expansion (t : TypedMate n) : typedOf t.expansion = t := by
  refine TypedMate.ext ?_ ?_
  · intro i
    rfl
  · intro i
    change (if (t.kind i).length = 1 then Kind.singleton else
      if (t.kind i).reversed then Kind.reverse else Kind.forward) = t.kind i
    cases t.kind i <;> decide

theorem expansion_typedOf {q : Mate n} (d : q.Expansion) :
    (typedOf d).expansion = d.normalizeLengths := by
  apply expansion_ext <;> funext i
  · change (kindOf d i).length = if d.length i = 1 then 1 else 2
    by_cases h : d.length i = 1
    · simp [kindOf, h, Kind.length]
    · cases r : d.reversed i <;> simp [kindOf, h, r, Kind.length]
  · change (kindOf d i).reversed = d.reversed i
    by_cases h : d.length i = 1
    · simp [kindOf, h, Kind.reversed, d.singleton_forward i h]
    · cases r : d.reversed i <;> simp [kindOf, h, r, Kind.reversed]

theorem normalized_expansion (t : TypedMate n) : t.expansion.normalizeLengths = t.expansion := by
  refine expansion_ext (funext fun i => ?_) ?_
  swap
  · rfl
  change (if (t.kind i).length = 1 then 1 else 2) = (t.kind i).length
  cases t.kind i <;> decide

/-- Surviving slots in increasing order, computed by filtering the ordinal range. -/
def survivorList (q : Mate n) (drop : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun i => decide (i ≠ drop ∧ i ≠ q drop)

theorem survivorList_eq_sort (q : Mate n) (drop : Fin n) :
    survivorList q drop = (q.surviving drop).sort := by
  apply List.SortedLT.eq_of_mem_iff
  · exact (List.pairwise_lt_finRange n).filter _ |>.sortedLT
  · exact (q.surviving drop).sortedLT_sort
  · simp [survivorList]

theorem survivorList_length (q : Mate n) (drop : Fin n) :
    (survivorList q drop).length = (q.surviving drop).card := by
  rw [survivorList_eq_sort, Finset.length_sort]

def survivorAt (q : Mate n) (drop : Fin n) (i : Fin (q.surviving drop).card) : Fin n :=
  (survivorList q drop)[i.val]'(by rw [survivorList_length]; exact i.isLt)

private theorem getElem_eq_of_list_eq {a b : List α} (e : a = b) {i : ℕ}
    (ha : i < a.length) (hb : i < b.length) : a[i] = b[i] := by
  cases e
  rfl

theorem survivorAt_eq (q : Mate n) (drop : Fin n) (i : Fin (q.surviving drop).card) :
    survivorAt q drop i = q.survivor drop i := by
  unfold survivorAt Mate.survivor
  rw [Finset.orderEmbOfFin_apply]
  exact getElem_eq_of_list_eq (survivorList_eq_sort q drop) _ _

def deleteAt (q : Mate n) (drop : Fin n) (i : Fin (q.surviving drop).card) :
    Fin (q.surviving drop).card :=
  ⟨(survivorList q drop).idxOf (q (survivorAt q drop i)), by
    rw [← survivorList_length]
    apply List.idxOf_lt_length_of_mem
    rw [survivorList_eq_sort, survivorAt_eq, Finset.mem_sort]
    exact Mate.mate_mem_surviving (q.survivor_mem drop i)⟩

theorem deleteAt_eq (q : Mate n) (drop : Fin n) (i : Fin (q.surviving drop).card) :
    deleteAt q drop i = q.delete drop i := by
  apply Fin.ext
  change (survivorList q drop).idxOf (q (survivorAt q drop i)) =
    (((q.surviving drop).orderIsoOfFin rfl).symm ⟨q (q.survivor drop i), _⟩).val
  rw [Finset.orderIsoOfFin_symm_apply, survivorList_eq_sort, survivorAt_eq]

def deleteMate (q : Mate n) (drop : Fin n) : Mate (q.surviving drop).card where
  toFun := deleteAt q drop
  involutive i := by simp only [deleteAt_eq, Mate.apply_apply]
  ne_self i := by rw [deleteAt_eq]; exact (q.delete drop).ne_self i

def deleteExpansion {q : Mate n} (d : q.Expansion) (drop : Fin n) :
    (deleteMate q drop).Expansion where
  length i := d.length (survivorAt q drop i)
  length_pos i := d.length_pos _
  length_mate i := by
    change d.length (survivorAt q drop (deleteAt q drop i)) = _
    simp only [deleteAt_eq, survivorAt_eq, Mate.survivor_delete, d.length_mate]
  reversed i := d.reversed (survivorAt q drop i)
  reversed_mate i := by
    change d.reversed (survivorAt q drop (deleteAt q drop i)) = _
    simp only [deleteAt_eq, survivorAt_eq, Mate.survivor_delete, d.reversed_mate]
  singleton_forward i := d.singleton_forward _

theorem deleteExpansion_join_count {q : Mate n} (d : q.Expansion) (drop : Fin n) :
    (deleteExpansion d drop).joinedBoundaries.card = (d.delete drop).joinedBoundaries.card := by
  congr 1
  ext j
  simp only [Mate.Expansion.joinedBoundaries, Finset.mem_filter, Finset.mem_univ, true_and]
  apply exists_congr
  intro i
  simp only [Mate.Expansion.BoundaryJoins, deleteExpansion, deleteMate, Mate.Expansion.delete,
    deleteAt_eq, survivorAt_eq]

/-- Check each boundary using its unique predecessor. -/
def joinCount {q : Mate n} (d : q.Expansion) : ℕ :=
  ((List.finRange n).filter fun j =>
    if h : 0 < j.val then
      decide (d.BoundaryJoins ⟨j.val - 1, by have := j.isLt; omega⟩ j)
    else false).length

theorem joinCount_eq {q : Mate n} (d : q.Expansion) :
    joinCount d = d.joinedBoundaries.card := by
  unfold joinCount
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1
  ext j
  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
    Mate.Expansion.joinedBoundaries, Finset.mem_filter, Finset.mem_univ]
  by_cases h : 0 < j.val
  · simp only [dite_eq_left h, decide_eq_true_eq]
    constructor
    · intro join
      exact ⟨_, by change j.val - 1 + 1 = j.val; omega, join⟩
    · rintro ⟨i, hi, join⟩
      have eq : i = (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin n) := Fin.ext (by change i.val = j.val - 1; omega)
      exact eq ▸ join
  · simp only [dite_eq_right h, Bool.false_eq_true, false_iff]
    rintro ⟨i, hi, -⟩
    omega

def TypedMate.accepted (t : TypedMate n) : Bool :=
  decide (joinCount t.expansion = 0) &&
  (List.finRange n).any fun i =>
    decide (i < t.toMate i) &&
    decide (joinCount (deleteExpansion t.expansion i) = n - 4)

theorem TypedMate.accepted_iff (t : TypedMate n) (hn : 4 ≤ n) :
    t.accepted = true ↔ t.expansion.Accepts := by
  rw [t.expansion.accepts_iff_join_counts hn]
  simp [TypedMate.accepted, joinCount_eq, deleteExpansion_join_count]

def TypedMate.longCount (t : TypedMate n) : ℕ :=
  ((List.finRange n).filter fun i =>
    decide (i < t.toMate i) && decide (t.kind i ≠ Kind.singleton)).length

theorem TypedMate.longCount_eq (t : TypedMate n) :
    t.longCount = (t.toMate.firsts.filter fun i => t.kind i ≠ Kind.singleton).card := by
  classical
  have h : ((List.finRange n).filter fun i =>
      decide (i < t.toMate i) && decide (t.kind i ≠ Kind.singleton)).Nodup :=
    (List.nodup_finRange _).filter _
  rw [TypedMate.longCount, ← List.toFinset_card_of_nodup h]
  congr 1
  ext i
  simp [t.toMate.mem_firsts_iff]

/-- The list behind the coefficient for b pairs and l long pairs. -/
def acceptedOf (b l : ℕ) : List (TypedMate (2 * b)) :=
  (enumerate b).filter fun t => t.accepted && decide (t.longCount = l)

def coefficient (b l : ℕ) : ℕ := (acceptedOf b l).length

theorem mem_acceptedOf {b l : ℕ} (hb : 2 ≤ b) (t : TypedMate (2 * b)) :
    t ∈ acceptedOf b l ↔ t.expansion.Accepts ∧ t.longCount = l := by
  simp [acceptedOf, mem_enumerate, t.accepted_iff (show 4 ≤ 2 * b by omega)]

theorem acceptedOf_nodup (b l : ℕ) : (acceptedOf b l).Nodup :=
  (enumerate_nodup b).filter _

/-- The computed list represents exactly the accepted normalized codes with
the advertised number of long pairs. -/
def normalizedEquiv (b l : ℕ) (hb : 2 ≤ b) :
    {t : TypedMate (2 * b) // t ∈ acceptedOf b l} ≃
    {c : (q : Mate (2 * b)) × q.Expansion //
      c.2.normalizeLengths = c.2 ∧ c.2.Accepts ∧ (typedOf c.2).longCount = l} where
  toFun t := ⟨⟨t.val.toMate, t.val.expansion⟩, normalized_expansion t.val,
    (mem_acceptedOf hb t.val).mp t.property |>.1,
    by simpa using ((mem_acceptedOf hb t.val).mp t.property).2⟩
  invFun c := ⟨typedOf c.val.2, (mem_acceptedOf hb _).mpr
    ⟨by rw [expansion_typedOf, c.property.1]; exact c.property.2.1, c.property.2.2⟩⟩
  left_inv t := Subtype.ext (typedOf_expansion t.val)
  right_inv c := by
    apply Subtype.ext
    rcases c with ⟨⟨q, d⟩, hd, -, -⟩
    change (⟨q, (typedOf d).expansion⟩ : (q : Mate (2 * b)) × q.Expansion) = ⟨q, d⟩
    rw [expansion_typedOf, hd]

end FiniteCount
end DoubleOccurrence
