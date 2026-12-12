/- GID: D5/S1/Words/Episturmian/PalindromicCutAddresses
   generality: G
   mirror-B: D5/B/S1/Words/Episturmian/PalindromicCutAddresses
   mirror-E: none(waiver:pure-word-combinatorics)
   anchors: []
   utility: none
   digest: Directive cut addresses and symmetric central slices -/

/-
Released under the Apache 2.0 license as described in the repository LICENSE.
-/
import D5.S1.Words.Episturmian.PalindromicOccurrenceLifts

/-! The address of a cut through all directive levels of a standard episturmian
word and the composition of marked palindrome lifts at that cut. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.Words.Episturmian.PalindromicCutAddresses

open D5.S1.Words.AbelianBorders.AbelianBorderQuestionDefs (factor)
open D5.S1.Words.Episturmian.MorphicDecomposition
open D5.S1.Words.Episturmian.BoundedPowers
open D5.S1.Words.Episturmian.PalindromicOccurrenceLifts

variable {d : Nat}

/-- The length of the first image block at level `n`. -/
def weight (Delta : Nat → Fin d) (n : Nat) : Nat :=
  (mu Delta n (Delta n)).length

private theorem weight_pos (Delta : Nat → Fin d) (n : Nat) : 0 < weight Delta n :=
  mu_length_pos Delta n (Delta n)

private theorem weight_succ (Delta : Nat → Fin d) (n : Nat) :
    weight Delta (n+1) = weight Delta n +
      if Delta (n+1) = Delta n then 0 else (mu Delta n (Delta (n+1))).length := by
  unfold weight
  rw [mu_length_step]
  split_ifs with h
  · rw [h, Nat.add_zero]
  · rfl

private theorem weight_monotone (Delta : Nat → Fin d) : Monotone (weight Delta) :=
  monotone_nat_of_le_succ (fun n => by rw [weight_succ]; exact Nat.le_add_right ..)

private theorem weight_lt_at_change (Delta : Nat → Fin d) (n : Nat)
    (h : Delta (n+1) ≠ Delta n) : weight Delta n < weight Delta (n+1) := by
  rw [weight_succ, ite_eq_right h]
  have := mu_length_pos Delta n (Delta (n+1))
  omega

@[simp] theorem tailWord_zero (Delta : Nat → Fin d) : tailWord Delta 0 = cDelta Delta := by
  simp [tailWord]

private theorem tailWord_first (Delta : Nat → Fin d) (n : Nat) : tailWord Delta n 0 = Delta n := by
  let dir := fun j => Delta (n+j)
  have h : central dir 1 = [Delta n] := by
    simp only [central, List.nil_append, dir, Nat.add_zero]
    exact palClosure_of_palindrome _ (List.Palindrome.singleton _)
  have hfirst := central_get_eq_cDelta dir 1 0 (by rw [h]; simp)
  change cDelta dir 0 = Delta n
  simpa [h] using hfirst.symm

private theorem cDelta_const (a : Fin d) (j : Nat) : cDelta (fun _ => a) j = a := by
  have hcentral (m : Nat) : central (fun _ => a) m = List.replicate m a := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [central, ih, ← List.replicate_succ']
      exact palClosure_of_palindrome _ (by
        apply List.Palindrome.iff_reverse_eq.mpr
        rw [List.reverse_replicate])
  have hget := central_get_eq_cDelta (fun _ => a) (j+1) j
    (by rw [hcentral]; simp)
  simpa only [hcentral, List.getElem_replicate] using hget.symm

/-- An eventually constant directive gives a positive period from the start
of the standard word. -/
private theorem periodic_of_constant_directive_tail (Delta : Nat → Fin d) (n : Nat)
    (h : ∀ j, Delta (n+j) = Delta n) :
    ∃ p, 0 < p ∧ ∀ i, cDelta Delta (i+p) = cDelta Delta i := by
  have htail : ∀ j, tailWord Delta n j = Delta n := by
    have hdir : (fun j => Delta (n+j)) = (fun _ : Nat => Delta n) := funext h
    intro j
    rw [tailWord, hdir]
    exact cDelta_const _ _
  have himage : MorphicImage (tailWord Delta n) (cDelta Delta) (mu Delta n) :=
    cDelta_morphicImage Delta n
  refine ⟨weight Delta n, weight_pos Delta n, ?_⟩
  intro i
  obtain ⟨j, r, hr, hi, hget⟩ := morphicImage_block_position _ _ _ himage
    (mu_length_pos Delta n) i
  have hletters : tailWord Delta n (j+1) = tailWord Delta n j :=
    (htail (j+1)).trans (htail j).symm
  have hr' : r < (mu Delta n (tailWord Delta n (j+1))).length := hletters.symm ▸ hr
  have hnext := morphicImage_block_get _ _ _ himage (j+1) r hr'
  have hblock : cDelta Delta ((imagePrefix (tailWord Delta n) (mu Delta n) (j+1)).length+r) =
      (mu Delta n (tailWord Delta n j))[r] := by
    simpa only [hletters] using hnext
  have hstep : (imagePrefix (tailWord Delta n) (mu Delta n) (j+1)).length =
      (imagePrefix (tailWord Delta n) (mu Delta n) j).length + weight Delta n := by
    rw [imagePrefix_succ, List.length_append, htail j]
    rfl
  rw [hstep] at hblock
  rw [hi, Nat.add_right_comm]
  rw [hi] at hget
  exact hblock.trans hget.symm

/-- Aperiodicity is the absence of a positive eventual period. -/
private theorem directive_changes_of_aperiodic (Delta : Nat → Fin d)
    (haperiodic : ¬ ∃ N p, 0 < p ∧ ∀ i ≥ N, cDelta Delta (i+p) = cDelta Delta i)
    (n : Nat) : ∃ m ≥ n, Delta (m+1) ≠ Delta m := by
  by_contra h
  push Not at h
  have htail (j : Nat) : Delta (n+j) = Delta n := by
    induction j with
    | zero => rfl
    | succ j ih => exact (h (n+j) (Nat.le_add_right ..)).trans ih
  obtain ⟨p, hp, hperiod⟩ := periodic_of_constant_directive_tail Delta n htail
  exact haperiodic ⟨0, p, hp, fun i _ => hperiod i⟩

/-- Infinitely many adjacent directive changes suffice, with no bound on run
length and no recurrence assumption on any particular letter. -/
theorem weight_unbounded_of_directive_changes (Delta : Nat → Fin d)
    (hchanges : ∀ n, ∃ m ≥ n, Delta (m+1) ≠ Delta m) (i : Nat) :
    ∃ n, i < weight Delta n := by
  induction i with
  | zero => exact ⟨0, weight_pos Delta 0⟩
  | succ i ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hnm, hm⟩ := hchanges n
    have hmono := weight_monotone Delta hnm
    have hgrowth := weight_lt_at_change Delta m hm
    exact ⟨m+1, by omega⟩

theorem weight_unbounded_of_aperiodic (Delta : Nat → Fin d)
    (haperiodic : ¬ ∃ N p, 0 < p ∧ ∀ i ≥ N, cDelta Delta (i+p) = cDelta Delta i)
    (i : Nat) : ∃ n, i < weight Delta n :=
  weight_unbounded_of_directive_changes Delta (directive_changes_of_aperiodic Delta haperiodic) i

/-- Least level whose first block contains the cut. -/
noncomputable def leastLevel (Delta : Nat → Fin d) (i : Nat)
    (hex : ∃ n, i < weight Delta n) : Nat := by
  classical
  exact Nat.find hex

theorem leastLevel_le_iff (Delta : Nat → Fin d) (i n : Nat)
    (hex : ∃ n, i < weight Delta n) :
    leastLevel Delta i hex ≤ n ↔ i < weight Delta n := by
  classical
  change Nat.find hex ≤ n ↔ _
  exact ⟨fun hn => (Nat.find_spec hex).trans_le (weight_monotone Delta hn),
    Nat.find_min' hex⟩

@[simp] theorem address_zero (Delta : Nat → Fin d) (n : Nat) : address Delta n 0 = 0 := by
  simp [address, imagePrefix, factor]

private theorem address_succ (Delta : Nat → Fin d) (n j : Nat) :
    address Delta n (j+1) =
      address Delta n j + (mu Delta n (tailWord Delta n j)).length := by
  simp only [address, imagePrefix_succ, List.length_append]

private theorem address_one (Delta : Nat → Fin d) (n : Nat) :
    address Delta n 1 = weight Delta n := by
  rw [address_succ, address_zero, tailWord_first, Nat.zero_add]
  rfl

@[simp] theorem address_level_zero (Delta : Nat → Fin d) (j : Nat) :
    address Delta 0 j = j := by
  induction j with
  | zero => exact address_zero Delta 0
  | succ j ih => rw [address_succ, ih]; rfl

private theorem address_strictMono (Delta : Nat → Fin d) (n : Nat) : StrictMono (address Delta n) :=
  imagePrefix_length_strictMono (tailWord Delta n) (mu Delta n) (mu_length_pos Delta n)

/-- The cut belongs to a unique half-open block at every directive level. -/
theorem cut_address_existsUnique (Delta : Nat → Fin d) (i n : Nat) :
    ∃! j, address Delta n j ≤ i ∧ i < address Delta n (j+1) := by
  have himage : MorphicImage (tailWord Delta n) (cDelta Delta) (mu Delta n) :=
    cDelta_morphicImage Delta n
  obtain ⟨j, r, hr, hi, _⟩ := morphicImage_block_position _ _ _ himage
    (mu_length_pos Delta n) i
  change i = address Delta n j + r at hi
  have hspec : address Delta n j ≤ i ∧ i < address Delta n (j+1) := by
    rw [address_succ]
    omega
  refine ⟨j, hspec, ?_⟩
  intro l hl
  have hmono := (address_strictMono Delta n).monotone
  rcases lt_trichotomy l j with hlt | heq | hgt
  · have h : address Delta n (l+1) ≤ address Delta n j := hmono (Nat.succ_le_of_lt hlt)
    omega
  · exact heq
  · have h : address Delta n (j+1) ≤ address Delta n l := hmono (Nat.succ_le_of_lt hgt)
    omega

/-- The tail index of the unique block containing the cut. -/
noncomputable def cutIndex (Delta : Nat → Fin d) (i n : Nat) : Nat :=
  (cut_address_existsUnique Delta i n).exists.choose

/-- The number of letters from that block's start to the cut. -/
noncomputable def cutOffset (Delta : Nat → Fin d) (i n : Nat) : Nat :=
  i - address Delta n (cutIndex Delta i n)

theorem cutIndex_spec (Delta : Nat → Fin d) (i n : Nat) :
    address Delta n (cutIndex Delta i n) ≤ i ∧ i < address Delta n (cutIndex Delta i n + 1) :=
  (cut_address_existsUnique Delta i n).exists.choose_spec

theorem cutIndex_eq_of_bounds (Delta : Nat → Fin d) (i n j : Nat)
    (hlo : address Delta n j ≤ i) (hhi : i < address Delta n (j+1)) :
    cutIndex Delta i n = j :=
  (cut_address_existsUnique Delta i n).unique (cutIndex_spec Delta i n) ⟨hlo, hhi⟩

@[simp] theorem cutIndex_zero (Delta : Nat → Fin d) (i : Nat) : cutIndex Delta i 0 = i := by
  apply cutIndex_eq_of_bounds <;> simp

@[simp] theorem cutOffset_zero (Delta : Nat → Fin d) (i : Nat) : cutOffset Delta i 0 = 0 := by
  simp [cutOffset]

private theorem cutIndex_eq_zero_iff (Delta : Nat → Fin d) (i n : Nat) :
    cutIndex Delta i n = 0 ↔ i < weight Delta n := by
  constructor
  · intro h
    simpa only [h, Nat.zero_add, address_one] using (cutIndex_spec Delta i n).2
  · intro h
    exact cutIndex_eq_of_bounds Delta i n 0 (by simp) (by simpa only [Nat.zero_add, address_one])

private theorem cutOffset_eq_cut_iff (Delta : Nat → Fin d) (i n : Nat) :
    cutOffset Delta i n = i ↔ i < weight Delta n := by
  rw [← cutIndex_eq_zero_iff]
  constructor
  · intro h
    by_contra hn
    have hp := address_strictMono Delta n (Nat.pos_of_ne_zero hn)
    rw [address_zero] at hp
    unfold cutOffset at h
    have hlo := (cutIndex_spec Delta i n).1
    omega
  · intro h
    simp [cutOffset, h]

theorem cut_first_block_iff (Delta : Nat → Fin d) (i n : Nat)
    (hex : ∃ n, i < weight Delta n) :
    (cutIndex Delta i n = 0 ∧ cutOffset Delta i n = i) ↔ leastLevel Delta i hex ≤ n := by
  rw [cutIndex_eq_zero_iff, cutOffset_eq_cut_iff, and_self, leastLevel_le_iff]

theorem cutOffset_lt_of_lt_leastLevel (Delta : Nat → Fin d) (i n : Nat)
    (hex : ∃ n, i < weight Delta n) (hn : n < leastLevel Delta i hex) :
    cutOffset Delta i n < i := by
  have hne : cutOffset Delta i n ≠ i := fun h =>
    (Nat.not_le_of_lt hn) ((leastLevel_le_iff Delta i n hex).mpr ((cutOffset_eq_cut_iff Delta i n).mp h))
  unfold cutOffset at *
  omega

/-- Zero for the first child and one for the second child. -/
noncomputable def secondChild (Delta : Nat → Fin d) (i n : Nat) : Nat :=
  if cutOffset Delta i (n+1) < weight Delta n then 0 else 1

theorem cut_child (Delta : Nat → Fin d) (i n : Nat) :
    let j := cutIndex Delta i (n+1)
    let b := markedStart (tailWord Delta (n+1)) (Delta n) j
    let e := secondChild Delta i n
    cutIndex Delta i n = b+e ∧
      cutOffset Delta i n = cutOffset Delta i (n+1) - e * weight Delta n ∧
      (e = 1 → tailWord Delta (n+1) j ≠ Delta n ∧
        tailWord Delta n (cutIndex Delta i n) = tailWord Delta (n+1) j) := by
  let j := cutIndex Delta i (n+1)
  let b := markedStart (tailWord Delta (n+1)) (Delta n) j
  let e := secondChild Delta i n
  have hi := cutIndex_spec Delta i (n+1)
  have h := address_child_at_cut Delta n j i hi.1 hi.2
  change address Delta n (b+e) ≤ i ∧ i < address Delta n (b+e+1) ∧
    i - address Delta n (b+e) = cutOffset Delta i (n+1) - e * weight Delta n ∧
    (e = 1 → tailWord Delta (n+1) j ≠ Delta n ∧
      tailWord Delta n (b+1) = tailWord Delta (n+1) j) at h
  have hj := cutIndex_eq_of_bounds Delta i n (b+e) h.1 h.2.1
  refine ⟨hj, ?_, fun he => ⟨(h.2.2.2 he).1, ?_⟩⟩
  · simpa only [cutOffset, hj] using h.2.2.1
  · rw [hj]
    change tailWord Delta n (b+e) = tailWord Delta (n+1) j
    change e = 1 at he
    rw [he]
    exact (h.2.2.2 he).2

private theorem cutOffset_add_child_weight (Delta : Nat → Fin d) (i n : Nat) :
    cutOffset Delta i (n+1) =
      cutOffset Delta i n + secondChild Delta i n * weight Delta n := by
  have h := (cut_child Delta i n).2.1
  have hle : secondChild Delta i n * weight Delta n ≤ cutOffset Delta i (n+1) := by
    unfold secondChild
    split <;> simp_all
  omega

theorem secondChild_eq_zero_of_leastLevel_le (Delta : Nat → Fin d) (i n : Nat)
    (hex : ∃ n, i < weight Delta n) (hn : leastLevel Delta i hex ≤ n) :
    secondChild Delta i n = 0 := by
  have hr := ((cut_first_block_iff Delta i (n+1) hex).mpr (by omega)).2
  have hw := (leastLevel_le_iff Delta i n hex).mp hn
  simp [secondChild, hr, hw]

theorem secondChild_eq_one_before_leastLevel (Delta : Nat → Fin d) (i n : Nat)
    (hex : ∃ n, i < weight Delta n) (hn : n+1 = leastLevel Delta i hex) :
    secondChild Delta i n = 1 := by
  have hr := ((cut_first_block_iff Delta i (n+1) hex).mpr hn.ge).2
  have hw : ¬ i < weight Delta n := by
    rw [← leastLevel_le_iff Delta i n hex, ← hn]
    omega
  simp [secondChild, hr, hw]

/-- The block start moves right by the first child's weight only when the cut
takes the second child. -/
private theorem cut_address_add_child_weight (Delta : Nat → Fin d) (i n : Nat) :
    address Delta n (cutIndex Delta i n) =
      address Delta (n+1) (cutIndex Delta i (n+1)) + secondChild Delta i n * weight Delta n := by
  have hlo := (cutIndex_spec Delta i n).1
  have hhi := (cutIndex_spec Delta i (n+1)).1
  have h := cutOffset_add_child_weight Delta i n
  unfold cutOffset at h
  omega

/-- A legal one-level lift for the specified child. -/
inductive MarkedLift (a : Fin d) : Nat → List (Fin d) → List (Fin d) → Prop
  | boundary (p : List (Fin d)) : MarkedLift a 0 p (Hword a p)
  | interior (b : Fin d) (r : List (Fin d)) (hb : b ≠ a) :
    MarkedLift a 1 (b :: r) (interiorLift a (b :: r))

private theorem MarkedLift.palindrome {a : Fin d} {e : Nat} {p q : List (Fin d)}
    (h : MarkedLift a e p q) (hp : p.Palindrome) : q.Palindrome := by
  cases h with
  | boundary => exact (Hword_palindrome_iff _ _).mpr hp
  | interior _ _ hb => exact (interior_palindrome_iff _ _ _ hb).mpr hp

theorem MarkedLift.ne_nil {a : Fin d} {e : Nat} {p q : List (Fin d)}
    (h : MarkedLift a e p q) : q ≠ [] := by
  cases h with
  | boundary => simp [Hword]
  | interior b r hb =>
    have hword : Hword a (b :: r) = a :: ((b :: Lword a r) ++ [a]) := by
      simp [Hword, Lword, letterImage, hb]
    rw [interiorLift, hword, List.tail_cons, List.dropLast_concat]
    exact List.cons_ne_nil _ _

/-- A tail occurrence recorded in original-word coordinates. -/
def AddressOccurrence (Delta : Nat → Fin d) (n : Nat) (p : List (Fin d)) (x : Nat) : Prop :=
  ∃ j, x = address Delta n j ∧ Occurrence (tailWord Delta n) p j

/-- Record every occurrence start, including those before the selected cut. -/
private theorem MarkedLift.addressOccurrence_iff_exists (Delta : Nat → Fin d) (n : Nat)
    {e : Nat} {p q : List (Fin d)} (h : MarkedLift (Delta n) e p q)
    (hp : p.Palindrome) (x : Nat) :
    AddressOccurrence Delta n q x ↔
      ∃ y, x = y + e * weight Delta n ∧ AddressOccurrence Delta (n+1) p y := by
  cases h with
  | boundary p =>
    simp only [Nat.zero_mul, Nat.add_zero, exists_eq_left']
    exact (address_occurrence_step Delta n p).1 x
  | interior b r hb =>
    simp only [Nat.one_mul]
    refine ((address_occurrence_step Delta n (b :: r)).2 b r hb hp x).trans ?_
    constructor
    · rintro ⟨j, hx, hj⟩
      exact ⟨address Delta (n+1) j, hx, j, rfl, hj⟩
    · rintro ⟨_, hx, j, rfl, hj⟩
      exact ⟨j, hx, hj⟩

private theorem MarkedLift.addressOccurrence_iff (Delta : Nat → Fin d) (n : Nat)
    {e : Nat} {p q : List (Fin d)} (h : MarkedLift (Delta n) e p q)
    (hp : p.Palindrome) (x : Nat) :
    AddressOccurrence Delta n q (x + e * weight Delta n) ↔
      AddressOccurrence Delta (n+1) p x := by
  rw [h.addressOccurrence_iff_exists Delta n hp]
  simp only [Nat.add_right_cancel_iff, exists_eq_left']

private theorem addressOccurrence_at_address (Delta : Nat → Fin d) (n j : Nat)
    (p : List (Fin d)) :
    AddressOccurrence Delta n p (address Delta n j) ↔ Occurrence (tailWord Delta n) p j := by
  constructor
  · rintro ⟨l, hl, ho⟩
    exact (address_strictMono Delta n).injective hl ▸ ho
  · intro ho
    exact ⟨j, rfl, ho⟩

private theorem occurrence_head {w : Nat → Fin d} {b : Fin d} {r : List (Fin d)} {j : Nat}
    (h : Occurrence w (b :: r) j) : w j = b := by
  have hhead := congrArg (fun p : List (Fin d) => p[0]?) h
  have hlen : 0 < (factor w j (b :: r).length).length := by
    simp [factor]
  simpa [factor, List.getElem?_eq_getElem hlen, List.getElem_range] using hhead

private theorem exists_markedLift_at_cut (Delta : Nat → Fin d) (i n : Nat)
    (p : List (Fin d)) (hp : p.Palindrome)
    (ho : Occurrence (tailWord Delta (n+1)) p (cutIndex Delta i (n+1)))
    (hn : p ≠ [] ∨ secondChild Delta i n = 0) :
    ∃ q, MarkedLift (Delta n) (secondChild Delta i n) p q ∧
      Occurrence (tailWord Delta n) q (cutIndex Delta i n) := by
  suffices hex : ∃ q, MarkedLift (Delta n) (secondChild Delta i n) p q by
    obtain ⟨q, hq⟩ := hex
    refine ⟨q, hq, (addressOccurrence_at_address Delta n _ q).mp ?_⟩
    rw [cut_address_add_child_weight]
    exact (hq.addressOccurrence_iff Delta n hp _).mpr
      ((addressOccurrence_at_address Delta (n+1) _ p).mpr ho)
  by_cases he : secondChild Delta i n = 0
  · rw [he]
    exact ⟨_, .boundary p⟩
  · have h1 : secondChild Delta i n = 1 := by
      unfold secondChild at he ⊢
      split at he <;> simp_all
    have hletter := ((cut_child Delta i n).2.2 h1).1
    rw [h1]
    cases p with
    | nil => exact False.elim (he (hn.resolve_left (fun h => h rfl)))
    | cons b r =>
      have hb := occurrence_head ho
      exact ⟨_, .interior b r (hb ▸ hletter)⟩

private theorem MarkedLift.expansion_trim (Delta : Nat → Fin d) (n : Nat)
    {e : Nat} {p q : List (Fin d)} (h : MarkedLift (Delta n) e p q) :
    let shift := e * weight Delta n
    let before := extendedMu Delta (n+1) p
    let after := extendedMu Delta n q
    before.length = after.length + 2 * shift ∧
      (before.drop shift).take after.length = after := by
  cases h with
  | boundary p =>
    simp [extendedMu_boundary_step Delta n p]
  | interior b r hb =>
    simpa only [weight, Nat.one_mul] using extendedMu_interior_trim Delta n b r hb

/-- A finite sequence of legal lifts from level `m + steps` to level `m`,
following the address of the same cut at every step. -/
inductive LiftPath (Delta : Nat → Fin d) (i : Nat) :
    Nat → Nat → List (Fin d) → List (Fin d) → Prop
  | zero (m : Nat) (p : List (Fin d)) : LiftPath Delta i m 0 p p
  | succ {m steps : Nat} {p q r : List (Fin d)} :
    LiftPath Delta i (m+1) steps p q →
    MarkedLift (Delta m) (secondChild Delta i m) q r →
    LiftPath Delta i m (steps+1) p r

private theorem LiftPath.palindrome {Delta : Nat → Fin d} {i m steps : Nat} {p q : List (Fin d)}
    (h : LiftPath Delta i m steps p q) (hp : p.Palindrome) : q.Palindrome := by
  induction h with
  | zero => exact hp
  | succ _ hstep ih => exact hstep.palindrome (ih hp)

private theorem trim_trans {p q r : List (Fin d)} {a b : Nat}
    (hlen : q.length = r.length + 2*b) (h₁ : (p.drop a).take q.length = q)
    (h₂ : (q.drop b).take r.length = r) :
    (p.drop (a+b)).take r.length = r := by
  rw [← h₁, List.drop_take, List.drop_drop, List.take_take,
    Nat.min_eq_left (by omega)] at h₂
  exact h₂

private theorem cutOffset_monotone (Delta : Nat → Fin d) (i : Nat) : Monotone (cutOffset Delta i) :=
  monotone_nat_of_le_succ (fun n => by
    rw [cutOffset_add_child_weight Delta i n]
    exact Nat.le_add_right ..)

private theorem cutOffset_sub_succ (Delta : Nat → Fin d) (i m steps : Nat) :
    cutOffset Delta i (m+1+steps) - cutOffset Delta i m =
      cutOffset Delta i (m+1+steps) - cutOffset Delta i (m+1) +
        secondChild Delta i m * weight Delta m := by
  have hmono := cutOffset_monotone Delta i (Nat.le_add_right (m+1) steps)
  have hm := cutOffset_add_child_weight Delta i m
  omega

/-- The change of offset is the number of letters trimmed from each end of
the expanded word along a finite path. -/
private theorem LiftPath.expansion_trim {Delta : Nat → Fin d} {i m steps : Nat} {p q : List (Fin d)}
    (h : LiftPath Delta i m steps p q) :
    let shift := cutOffset Delta i (m+steps) - cutOffset Delta i m
    let before := extendedMu Delta (m+steps) p
    let after := extendedMu Delta m q
    before.length = after.length + 2 * shift ∧
      (before.drop shift).take after.length = after := by
  induction h with
  | zero m p => simp
  | @succ m steps p q r _ hstep ih =>
    let e := secondChild Delta i m * weight Delta m
    let delta := cutOffset Delta i (m+1+steps) - cutOffset Delta i (m+1)
    have hlevel : m+(steps+1) = m+1+steps := by omega
    have hoffset : cutOffset Delta i (m+(steps+1)) - cutOffset Delta i m = delta + e := by
      rw [hlevel]
      exact cutOffset_sub_succ Delta i m steps
    dsimp only
    rw [hoffset, hlevel]
    have hs := hstep.expansion_trim Delta m
    exact ⟨by have h₁ := ih.1; have h₂ := hs.1; dsimp [delta, e] at *; omega,
      trim_trans hs.1 ih.2 hs.2⟩

/-- The change in offset translates the entire set of starts of the source
pattern onto the set of starts of its lifted pattern. -/
private theorem LiftPath.addressOccurrence_iff_exists {Delta : Nat → Fin d} {i m steps : Nat}
    {p q : List (Fin d)} (h : LiftPath Delta i m steps p q) (hp : p.Palindrome) (x : Nat) :
    AddressOccurrence Delta m q x ↔
      ∃ y, x = y + (cutOffset Delta i (m+steps) - cutOffset Delta i m) ∧
        AddressOccurrence Delta (m+steps) p y := by
  induction h generalizing x with
  | zero m p => simp
  | @succ m steps p q r hpath hstep ih =>
    rw [show m+(steps+1) = m+1+steps by omega, cutOffset_sub_succ]
    refine (hstep.addressOccurrence_iff_exists Delta m (hpath.palindrome hp) x).trans ?_
    simp only [ih hp]
    constructor
    · rintro ⟨_, rfl, y, rfl, hy⟩
      exact ⟨y, Nat.add_assoc .., hy⟩
    · rintro ⟨y, rfl, hy⟩
      exact ⟨_, (Nat.add_assoc ..).symm, y, rfl, hy⟩

/-- The half-open slice `[r, N-r)` of the central palindrome of length `N`. -/
noncomputable def centralSlice (Delta : Nat → Fin d) (n r : Nat) : List (Fin d) :=
  ((central Delta n).drop r).take ((central Delta n).length - 2*r)

private theorem extendedMu_zero (Delta : Nat → Fin d) (p : List (Fin d)) :
    extendedMu Delta 0 p = p := by
  simp [extendedMu, central, muWord, mu]

private theorem extendedMu_nil (Delta : Nat → Fin d) (n : Nat) :
    extendedMu Delta n [] = central Delta n := by
  simp [extendedMu, muWord]

/-- An empty source at level `n` lifts to precisely the central slice with
both ends trimmed by the cut's level-`n` offset. -/
theorem LiftPath.centralSlice_eq {Delta : Nat → Fin d} {i n : Nat} {q : List (Fin d)}
    (h : LiftPath Delta i 0 n [] q) :
    (central Delta n).length = q.length + 2 * cutOffset Delta i n ∧
      centralSlice Delta n (cutOffset Delta i n) = q := by
  have ht := h.expansion_trim
  simp only [Nat.zero_add, cutOffset_zero, Nat.sub_zero, extendedMu_nil, extendedMu_zero] at ht
  refine ⟨ht.1, ?_⟩
  change ((central Delta n).drop (cutOffset Delta i n)).take _ = q
  rw [show (central Delta n).length - 2 * cutOffset Delta i n = q.length by omega]
  exact ht.2

private theorem occurrence_nil (w : Nat → Fin d) (q : Nat) : Occurrence w [] q := by
  simp [Occurrence, factor]

/-- Lifting the empty pattern from level `n) gives every start as a level
`n` block boundary plus the cut's offset at that level. -/
private theorem LiftPath.occurrence_iff_of_nil {Delta : Nat → Fin d} {i n : Nat} {q : List (Fin d)}
    (h : LiftPath Delta i 0 n [] q) (x : Nat) :
    Occurrence (cDelta Delta) q x ↔ ∃ j, x = address Delta n j + cutOffset Delta i n := by
  have hmap := h.addressOccurrence_iff_exists List.Palindrome.nil x
  simp only [Nat.zero_add, cutOffset_zero, Nat.sub_zero] at hmap
  have hbase := addressOccurrence_at_address Delta 0 x q
  rw [address_level_zero, tailWord_zero] at hbase
  refine hbase.symm.trans (hmap.trans ?_)
  simp [AddressOccurrence, occurrence_nil]

/-- A zero child just below the top level permits the empty source at that
level. Every subsequent lift follows the cut and stays nonempty. -/
theorem exists_liftPath_from_empty (Delta : Nat → Fin d) (i m steps : Nat)
    (he : secondChild Delta i (m+steps) = 0) :
    ∃ q, LiftPath Delta i m (steps+1) [] q ∧ q.Palindrome ∧ q ≠ [] ∧
      Occurrence (tailWord Delta m) q (cutIndex Delta i m) := by
  induction steps generalizing m with
  | zero =>
    obtain ⟨q, hlift, hq⟩ := exists_markedLift_at_cut Delta i m [] List.Palindrome.nil
      (occurrence_nil _ _) (.inr he)
    exact ⟨q, .succ (.zero (m+1) []) hlift, hlift.palindrome .nil, hlift.ne_nil, hq⟩
  | succ steps ih =>
    have hlevel : m+1+steps = m+(steps+1) := by omega
    obtain ⟨q, hpath, hp, hn, hq⟩ := ih (m+1) (by rwa [hlevel])
    obtain ⟨r, hlift, hr⟩ := exists_markedLift_at_cut Delta i m q hp hq (.inl hn)
    exact ⟨r, .succ hpath hlift, hlift.palindrome hp, hlift.ne_nil, hr⟩

/-- At every level preceded by a first-child step, the exact central slice
is a nonempty palindrome at the cut. Its first occurrence is the offset. -/
theorem centralSlice_at_first_child (Delta : Nat → Fin d) (i n : Nat)
    (he : secondChild Delta i n = 0) :
    let r := cutOffset Delta i (n+1)
    let p := centralSlice Delta (n+1) r
    p.Palindrome ∧ p ≠ [] ∧ Occurrence (cDelta Delta) p i ∧
      (central Delta (n+1)).length = p.length + 2*r ∧
      (∀ x, Occurrence (cDelta Delta) p x ↔ ∃ j, x = address Delta (n+1) j + r) ∧
      IsLeast {x | Occurrence (cDelta Delta) p x} r := by
  obtain ⟨q, hpath, hpal, hne, ho⟩ := exists_liftPath_from_empty Delta i 0 n (by simpa using he)
  have hslice := hpath.centralSlice_eq
  have hocc := hpath.occurrence_iff_of_nil
  dsimp only
  rw [hslice.2]
  refine ⟨hpal, hne, by simpa using ho, hslice.1, hocc, ?_⟩
  refine ⟨(hocc _).mpr ⟨0, by simp⟩, ?_⟩
  intro x hx
  obtain ⟨j, rfl⟩ := (hocc x).mp hx
  exact Nat.le_add_left ..

/-- The least larger weight yields a nonempty palindrome at the cut whose
first occurrence is at that cut. -/
theorem centralSlice_at_leastLevel_succ (Delta : Nat → Fin d) (i : Nat)
    (hex : ∃ n, i < weight Delta n) :
    let k := leastLevel Delta i hex
    let p := centralSlice Delta (k+1) i
    p.Palindrome ∧ p ≠ [] ∧ Occurrence (cDelta Delta) p i ∧
      (central Delta (k+1)).length = p.length + 2*i ∧
      IsLeast {x | Occurrence (cDelta Delta) p x} i := by
  let k := leastLevel Delta i hex
  have he := secondChild_eq_zero_of_leastLevel_le Delta i k hex le_rfl
  have h := centralSlice_at_first_child Delta i k he
  have hr := ((cut_first_block_iff Delta i (k+1) hex).mpr (Nat.le_succ k)).2
  dsimp only at h
  rw [hr] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

/-- Taking the second child at every intervening level preserves the tail
letter labeling the cut's block. -/
private theorem cut_letter_eq_of_all_second (Delta : Nat → Fin d) (i m steps : Nat)
    (h : ∀ n, m ≤ n → n < m+steps → secondChild Delta i n = 1) :
    tailWord Delta m (cutIndex Delta i m) =
      tailWord Delta (m+steps) (cutIndex Delta i (m+steps)) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    have hprev := ih (fun n hlo hhi => h n hlo (by omega))
    have hstep := ((cut_child Delta i (m+steps)).2.2 (h (m+steps) (by omega) (by omega))).2
    exact hprev.trans hstep

/-- If every descending subtraction from the least level succeeds, the
letter at the original cut is the directive letter at that level. -/
theorem cut_letter_of_all_subtractions (Delta : Nat → Fin d) (i : Nat)
    (hex : ∃ n, i < weight Delta n)
    (h : ∀ n < leastLevel Delta i hex, secondChild Delta i n = 1) :
    cDelta Delta i = Delta (leastLevel Delta i hex) := by
  let k := leastLevel Delta i hex
  have hletter := cut_letter_eq_of_all_second Delta i 0 k (by simpa using h)
  have hj := ((cut_first_block_iff Delta i k hex).mpr le_rfl).1
  simpa only [Nat.zero_add, cutIndex_zero, tailWord_zero, hj, tailWord_first] using hletter

end D5.S1.Words.Episturmian.PalindromicCutAddresses
