/- GID: D5/S1/Words/Episturmian/GreedyPalindromicFactors
   generality: G
   mirror-B: D5/B/S1/Words/Episturmian/GreedyPalindromicFactors
   mirror-E: none(waiver:pure-word-combinatorics)
   anchors: []
   utility: none
   digest: Palindromic Ziv–Lempel and Crochemore factorizations -/

/-
Released under the Apache 2.0 license as described in the repository LICENSE.
-/
import D5.S1.Words.Episturmian.PalindromicCutAddresses

/-! The palindromic Ziv–Lempel and Crochemore steps for standard episturmian
words, with occurrence starts allowed to overlap the current cut. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.Words.Episturmian.GreedyPalindromicFactors

open D5.S1.Words.AbelianBorders.AbelianBorderQuestionDefs (factor)
open D5.S1.Words.MBonacciSentinelDesubstitution (factor_add factor_len)
open D5.S1.Words.Episturmian.MorphicDecomposition
open D5.S1.Words.Episturmian.BoundedPowers
open D5.S1.Words.Episturmian.PalindromicOccurrenceLifts
open D5.S1.Words.Episturmian.PalindromicCutAddresses

variable {d : Nat}

private theorem occurrence_head {w : Nat → Fin d} {b : Fin d} {r : List (Fin d)} {j : Nat}
    (h : Occurrence w (b :: r) j) : w j = b := by
  have hhead := congrArg (fun p : List (Fin d) => p[0]?) h
  have hlen : 0 < (factor w j (b :: r).length).length := by simp [factor]
  simpa [factor, List.getElem?_eq_getElem hlen, List.getElem_range] using hhead

private theorem child_cases (Delta : Nat → Fin d) (i n : Nat) :
    secondChild Delta i n = 0 ∨ secondChild Delta i n = 1 := by
  unfold secondChild
  split <;> simp

private theorem marked_parent_at_cut (Delta : Nat → Fin d) (i n j s : Nat)
    (hj : cutIndex Delta i n = markedStart (tailWord Delta (n+1)) (Delta n) j + s)
    (hs : s < (letterImage (Delta n) (tailWord Delta (n+1) j)).length) :
    j = cutIndex Delta i (n+1) ∧ s = secondChild Delta i n := by
  let y := tailWord Delta (n+1)
  let a := Delta n
  let k := cutIndex Delta i (n+1)
  let e := secondChild Delta i n
  let B := markedStart y a
  have hchild : cutIndex Delta i n = B k + e := (cut_child Delta i n).1
  have hk : e < (letterImage a (y k)).length := by
    rcases child_cases Delta i n with he | he
    · change e = 0 at he
      rw [he]
      by_cases hb : y k = a <;> simp [letterImage, hb]
    · change e = 1 at he
      have hb : y k ≠ a := ((cut_child Delta i n).2.2 he).1
      simp [he, letterImage, hb]
  have hmono : StrictMono B :=
    imagePrefix_length_strictMono y (letterImage a) (fun z => by
      by_cases h : z = a <;> simp [letterImage, h])
  have hB (l : Nat) : B (l+1) = B l + (letterImage a (y l)).length := by
    simp only [B, markedStart, imagePrefix_succ, List.length_append]
  change cutIndex Delta i n = B j + s at hj
  change s < (letterImage a (y j)).length at hs
  have hparent : j = k := by
    rcases lt_trichotomy j k with hlt | heq | hgt
    · have h := hmono.monotone (Nat.succ_le_of_lt hlt)
      rw [hB] at h
      omega
    · exact heq
    · have h := hmono.monotone (Nat.succ_le_of_lt hgt)
      rw [hB] at h
      omega
  refine ⟨hparent, ?_⟩
  rw [hparent] at hj
  omega

/-- Reverse descent decodes a nonempty palindrome at the actual parent cut. -/
private theorem palindrome_descent_at_cut (Delta : Nat → Fin d) (i n : Nat)
    {q : List (Fin d)} (hn : q ≠ []) (hp : q.Palindrome)
    (ho : Occurrence (tailWord Delta n) q (cutIndex Delta i n)) :
    ∃ p, MarkedLift (Delta n) (secondChild Delta i n) p q ∧ p.Palindrome ∧
      Occurrence (tailWord Delta (n+1)) p (cutIndex Delta i (n+1)) := by
  cases q with
  | nil => exact (hn rfl).elim
  | cons b r =>
    have himage : MorphicImage (tailWord Delta (n+1)) (tailWord Delta n)
        (letterImage (Delta n)) := by
      simpa [tailWord, mu, Nat.add_assoc] using
        cDelta_morphicImage (fun j => Delta (n+j)) 1
    rcases palindrome_occurrence_descent himage hp ho with
      ⟨_, j, p, hj, hq, hpal, hocc⟩ | ⟨hb, j, s, hj, hq, hpal, hocc⟩
    · obtain ⟨hparent, he⟩ := marked_parent_at_cut Delta i n j 0 (by simpa using hj)
        (by by_cases h : tailWord Delta (n+1) j = Delta n <;> simp [letterImage, h])
      rw [hparent] at hocc
      rw [← he, hq]
      exact ⟨p, .boundary p, hpal, hocc⟩
    · have hletter := occurrence_head hocc
      obtain ⟨hparent, he⟩ := marked_parent_at_cut Delta i n j 1 hj
        (by simp [letterImage, hletter, hb])
      rw [hparent] at hocc
      rw [← he, hq]
      exact ⟨b :: s, .interior b s hb, hpal, hocc⟩

private theorem length_le_Lword (a : Fin d) (p : List (Fin d)) :
    p.length ≤ (Lword a p).length := by
  induction p with
  | nil => simp [Lword]
  | cons b r ih =>
    have hb : 0 < (letterImage a b).length := by
      by_cases h : b = a <;> simp [letterImage, h]
    change r.length + 1 ≤ (letterImage a b ++ Lword a r).length
    rw [List.length_append]
    omega

/-- Reverse lifts never increase length. They strictly shorten boundary
palindromes and interior palindromes of length greater than one. -/
private theorem reverse_lift_length {a : Fin d} {e : Nat} {p q : List (Fin d)}
    (h : MarkedLift a e p q) (hp : p.Palindrome) :
    p.length ≤ q.length ∧ (e = 0 ∨ 1 < q.length → p.length < q.length) := by
  cases h with
  | boundary p =>
    have hle := length_le_Lword a p
    simp only [Hword, List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    omega
  | interior b r hb =>
    have hword : Hword a (b :: r) = a :: ((b :: Lword a r) ++ [a]) := by
      simp [Hword, Lword, letterImage, hb]
    have hlift : interiorLift a (b :: r) = b :: Lword a r := by
      rw [interiorLift, hword, List.tail_cons, List.dropLast_concat]
    have hle := length_le_Lword a r
    rw [hlift]
    simp only [List.length_cons]
    refine ⟨by omega, ?_⟩
    rintro (he | hlen)
    · omega
    · rcases List.eq_nil_or_concat' r with hr | ⟨s, c, hr⟩
      · simp [hr, Lword] at hlen
      · have hhead := congrArg List.head? hp.reverse_eq
        have hcb : c = b := by simpa [hr, List.reverse_append] using hhead
        have hs := length_le_Lword a s
        rw [hr, hcb, Lword_append]
        have hlast : (Lword a [b]).length = 2 := by simp [Lword, letterImage, hb]
        rw [List.length_append, List.length_append, hlast]
        simp only [List.length_cons, List.length_nil]
        omega

private theorem empty_lift_child {a : Fin d} {e : Nat} {q : List (Fin d)}
    (h : MarkedLift a e [] q) : e = 0 := by
  cases h
  rfl

private theorem liftPath_from_first_empty (Delta : Nat → Fin d) (i k : Nat)
    (hboundary : ∀ n ≥ k, secondChild Delta i n = 0) :
    ∀ fuel n (p : List (Fin d)), p.length + (k-n) < fuel → p.Palindrome →
      Occurrence (tailWord Delta n) p (cutIndex Delta i n) →
      ∃ steps, LiftPath Delta i n steps [] p ∧
        (steps = 0 ∨ ∃ t, steps = t+1 ∧ secondChild Delta i (n+t) = 0) := by
  intro fuel
  induction fuel with
  | zero => intro n p hf; omega
  | succ fuel ih =>
    intro n p hf hp ho
    by_cases hn : p = []
    · subst p
      exact ⟨0, .zero n [], .inl rfl⟩
    obtain ⟨q, hlift, hpal, hocc⟩ := palindrome_descent_at_cut Delta i n hn hp ho
    obtain ⟨hle, hlt⟩ := reverse_lift_length hlift hpal
    have hmeasure : q.length + (k-(n+1)) < fuel := by
      by_cases hnk : k ≤ n
      · have := hlt (.inl (hboundary n hnk))
        omega
      · omega
    obtain ⟨steps, hpath, htop⟩ := ih (n+1) q hmeasure hpal hocc
    refine ⟨steps+1, .succ hpath hlift, .inr ⟨steps, rfl, ?_⟩⟩
    rcases htop with hzero | ⟨t, ht, he⟩
    · subst steps
      cases hpath
      exact empty_lift_child hlift
    · rwa [show n+steps = n+1+t by omega]

private theorem MarkedLift.strict_prefix {a : Fin d} {e : Nat} {p q p' q' : List (Fin d)}
    (h : MarkedLift a e p q) (h' : MarkedLift a e p' q')
    (hpre : p <+: p') (hlen : p.length < p'.length) :
    q <+: q' ∧ q.length < q'.length := by
  cases h with
  | boundary p =>
    cases h'
    exact boundary_strict_prefix a hpre hlen
  | interior b r hb =>
    cases h' with
    | interior c s hc =>
      obtain ⟨rfl, htail⟩ := List.cons_prefix_cons.mp hpre
      exact interior_strict_prefix a b hb htail (by simpa using hlen)

private theorem LiftPath.strict_prefix_from_empty {Delta : Nat → Fin d} {i m n l : Nat}
    {p q : List (Fin d)} (h : LiftPath Delta i m n [] p)
    (h' : LiftPath Delta i m l [] q) (hlt : n < l) :
    p <+: q ∧ p.length < q.length := by
  induction n generalizing m l p q with
  | zero =>
    cases h
    cases h' with
    | zero => omega
    | succ _ hs =>
      exact ⟨List.nil_prefix, List.length_pos_iff.mpr hs.ne_nil⟩
  | succ n ih =>
    cases h with
    | succ hs hs' =>
      cases h' with
      | zero => omega
      | succ ht ht' =>
        have hpre := ih hs ht (Nat.lt_of_succ_lt_succ hlt)
        exact MarkedLift.strict_prefix hs' ht' hpre.1 hpre.2

/-- Descent from a nonempty palindrome reaches a first empty preimage,
whose final reverse step takes the first child. -/
private theorem palindrome_first_empty_path (Delta : Nat → Fin d) (i : Nat)
    (hex : ∃ n, i < weight Delta n) {p : List (Fin d)}
    (hp : p.Palindrome) (hn : p ≠ []) (ho : Occurrence (cDelta Delta) p i) :
    ∃ n, secondChild Delta i n = 0 ∧ LiftPath Delta i 0 (n+1) [] p := by
  let k := leastLevel Delta i hex
  obtain ⟨steps, hpath, htop⟩ :=
    liftPath_from_first_empty Delta i k
      (fun n hkn => secondChild_eq_zero_of_leastLevel_le Delta i n hex hkn)
      (p.length+k+1) 0 p (by omega) hp (by simpa using ho)
  rcases htop with hzero | ⟨n, hnstep, he⟩
  · subst steps
    cases hpath
    exact (hn rfl).elim
  · subst steps
    exact ⟨n, by simpa using he, hpath⟩

/-- A positive palindrome at the cut is precisely an empty lift from a level
whose last reverse step takes the first child. -/
theorem palindromic_prefix_iff_centralSlice (Delta : Nat → Fin d) (i : Nat)
    (hex : ∃ n, i < weight Delta n) (p : List (Fin d)) :
    p.Palindrome ∧ p ≠ [] ∧ Occurrence (cDelta Delta) p i ↔
      ∃ n, secondChild Delta i n = 0 ∧
        p = centralSlice Delta (n+1) (cutOffset Delta i (n+1)) := by
  constructor
  · rintro ⟨hp, hn, ho⟩
    obtain ⟨n, he, hpath⟩ := palindrome_first_empty_path Delta i hex hp hn ho
    exact ⟨n, he, hpath.centralSlice_eq.2.symm⟩
  · rintro ⟨n, he, rfl⟩
    have h := centralSlice_at_first_child Delta i n he
    exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Feasible slices are strictly ordered by prefix and length as the first
empty level increases. -/
private theorem centralSlice_strict_prefix (Delta : Nat → Fin d) (i m n : Nat)
    (hm : secondChild Delta i m = 0) (hn : secondChild Delta i n = 0) (hlt : m < n) :
    let p := centralSlice Delta (m+1) (cutOffset Delta i (m+1))
    let q := centralSlice Delta (n+1) (cutOffset Delta i (n+1))
    p <+: q ∧ p.length < q.length := by
  obtain ⟨p, hp, _⟩ := exists_liftPath_from_empty Delta i 0 m (by simpa using hm)
  obtain ⟨q, hq, _⟩ := exists_liftPath_from_empty Delta i 0 n (by simpa using hn)
  dsimp only
  rw [hp.centralSlice_eq.2, hq.centralSlice_eq.2]
  exact LiftPath.strict_prefix_from_empty hp hq (Nat.succ_lt_succ hlt)

/-- A nonempty palindromic prefix of the suffix at cut `i`. -/
def PalindromicPrefix (w : Nat → Fin d) (i : Nat) (p : List (Fin d)) : Prop :=
  p.Palindrome ∧ p ≠ [] ∧ Occurrence w p i

/-- An earlier start is allowed even when the earlier copy crosses the cut. -/
def OccursEarlier (w : Nat → Fin d) (i : Nat) (p : List (Fin d)) : Prop :=
  ∃ j < i, Occurrence w p j

/-- The shortest nonempty palindromic prefix without an earlier start. -/
def IsZivLempelFactor (w : Nat → Fin d) (i : Nat) (p : List (Fin d)) : Prop :=
  PalindromicPrefix w i p ∧ ¬ OccursEarlier w i p ∧
    ∀ q, PalindromicPrefix w i q → ¬ OccursEarlier w i q → p.length ≤ q.length

/-- The longest earlier palindromic prefix, or the letter at the cut when
there is no earlier palindromic prefix. -/
def IsCrochemoreFactor (w : Nat → Fin d) (i : Nat) (p : List (Fin d)) : Prop :=
  PalindromicPrefix w i p ∧
    ((OccursEarlier w i p ∧
      ∀ q, PalindromicPrefix w i q → OccursEarlier w i q → q.length ≤ p.length) ∨
      (p = [w i] ∧ ∀ q, PalindromicPrefix w i q → ¬ OccursEarlier w i q))

/-- On feasible levels, earlier occurrence is equivalent to lying below the
least level whose first block contains the cut. -/
private theorem centralSlice_earlier_iff (Delta : Nat → Fin d) (i n : Nat)
    (hex : ∃ m, i < weight Delta m) (he : secondChild Delta i n = 0) :
    OccursEarlier (cDelta Delta) i (centralSlice Delta (n+1) (cutOffset Delta i (n+1))) ↔
      n < leastLevel Delta i hex := by
  have hfirst := (centralSlice_at_first_child Delta i n he).2.2.2.2.2
  constructor
  · rintro ⟨j, hj, ho⟩
    by_contra h
    have hr := ((cut_first_block_iff Delta i (n+1) hex).mpr (by omega)).2
    have hle := hfirst.2 ho
    change cutOffset Delta i (n+1) ≤ j at hle
    omega
  · intro hn
    have hne : n+1 ≠ leastLevel Delta i hex := by
      intro hlast
      have hone := secondChild_eq_one_before_leastLevel Delta i n hex hlast
      omega
    exact ⟨_, cutOffset_lt_of_lt_leastLevel Delta i (n+1) hex (by omega), hfirst.1⟩

/-- Examine each lower directive position in descending order. Return the
first failed subtraction together with the residual at failure. -/
def firstFailedSubtraction (Delta : Nat → Fin d) : Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | n+1, r =>
    if r < weight Delta n then some (n, r)
    else firstFailedSubtraction Delta n (r - weight Delta n)

/-- The descending scan either finds the largest feasible step below its
starting level or takes the second child at every lower step. -/
private theorem firstFailedSubtraction_spec (Delta : Nat → Fin d) (i n : Nat) :
    match firstFailedSubtraction Delta n (cutOffset Delta i n) with
    | none => ∀ m < n, secondChild Delta i m = 1
    | some (t, r) =>
      t < n ∧ secondChild Delta i t = 0 ∧ r = cutOffset Delta i (t+1) ∧
        ∀ m, t < m → m < n → secondChild Delta i m = 1 := by
  induction n with
  | zero => simp [firstFailedSubtraction]
  | succ n ih =>
    by_cases hr : cutOffset Delta i (n+1) < weight Delta n
    · have hzero : secondChild Delta i n = 0 := by simp [secondChild, hr]
      simp only [firstFailedSubtraction, ite_eq_left hr]
      exact ⟨Nat.lt_succ_self n, hzero, trivial, fun m hlo hhi => by omega⟩
    · have hone : secondChild Delta i n = 1 := by simp [secondChild, hr]
      have hoff : cutOffset Delta i n = cutOffset Delta i (n+1) - weight Delta n := by
        simpa only [hone, Nat.one_mul] using (cut_child Delta i n).2.1
      simp only [firstFailedSubtraction, ite_eq_right hr, ← hoff]
      cases hs : firstFailedSubtraction Delta n (cutOffset Delta i n) with
      | none =>
        simp only [hs] at ih
        intro m hm
        by_cases hmn : m = n
        · exact hmn ▸ hone
        · exact ih m (by omega)
      | some x =>
        obtain ⟨t, r⟩ := x
        simp only [hs] at ih
        refine ⟨by omega, ih.2.1, ih.2.2.1, ?_⟩
        intro m hlo hhi
        by_cases hmn : m = n
        · exact hmn ▸ hone
        · exact ih.2.2.2 m hlo (by omega)

/-- The Ziv–Lempel factor and the next cut, in original-word coordinates. -/
noncomputable def zivLempelStep (Delta : Nat → Fin d) (i : Nat)
    (hex : ∃ n, i < weight Delta n) : List (Fin d) × Nat :=
  let k := leastLevel Delta i hex
  (centralSlice Delta (k+1) i, (central Delta (k+1)).length - i)

/-- The Crochemore factor and next cut computed by the descending scan. -/
noncomputable def crochemoreStep (Delta : Nat → Fin d) (i : Nat)
    (hex : ∃ n, i < weight Delta n) : List (Fin d) × Nat :=
  let k := leastLevel Delta i hex
  match firstFailedSubtraction Delta k i with
  | none => ([Delta k], i+1)
  | some (t, r) =>
    (centralSlice Delta (t+1) r, i + ((central Delta (t+1)).length - 2*r))

/-- The slice at the least larger weight is the shortest new palindrome,
and its right endpoint is the Ziv–Lempel next cut. -/
theorem zivLempelStep_spec (Delta : Nat → Fin d) (i : Nat)
    (hex : ∃ n, i < weight Delta n) :
    let step := zivLempelStep Delta i hex
    IsZivLempelFactor (cDelta Delta) i step.1 ∧ step.2 = i + step.1.length := by
  let k := leastLevel Delta i hex
  let p := centralSlice Delta (k+1) i
  have h := centralSlice_at_leastLevel_succ Delta i hex
  change IsZivLempelFactor (cDelta Delta) i p ∧
    (central Delta (k+1)).length - i = i + p.length
  refine ⟨⟨⟨h.1, h.2.1, h.2.2.1⟩, ?_, ?_⟩, ?_⟩
  · rintro ⟨j, hj, ho⟩
    have hle := h.2.2.2.2.2 ho
    exact (Nat.not_le_of_lt hj) hle
  · intro q hpal hnew
    obtain ⟨n, he, rfl⟩ := (palindromic_prefix_iff_centralSlice Delta i hex q).mp hpal
    have hkn : k ≤ n := by
      by_contra hlt
      exact hnew ((centralSlice_earlier_iff Delta i n hex he).mpr (by omega))
    have hr := ((cut_first_block_iff Delta i (k+1) hex).mpr (Nat.le_succ k)).2
    change p.length ≤ (centralSlice Delta (n+1) (cutOffset Delta i (n+1))).length
    rw [show p = centralSlice Delta (k+1) (cutOffset Delta i (k+1)) from
      congrArg (centralSlice Delta (k+1)) hr.symm]
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · exact le_rfl
    · exact (centralSlice_strict_prefix Delta i k n
        (secondChild_eq_zero_of_leastLevel_le Delta i k hex le_rfl) he hlt).2.le
  · have hlen : (central Delta (k+1)).length = p.length + 2*i := h.2.2.2.1
    omega

/-- The scan gives the longest earlier palindrome and its first occurrence,
or the fallback letter when the scan succeeds throughout. In both cases
the computed next cut is the end of the chosen factor. -/
theorem crochemoreStep_spec (Delta : Nat → Fin d) (i : Nat)
    (hex : ∃ n, i < weight Delta n) :
    let k := leastLevel Delta i hex
    let step := crochemoreStep Delta i hex
    IsCrochemoreFactor (cDelta Delta) i step.1 ∧ step.2 = i + step.1.length ∧
      match firstFailedSubtraction Delta k i with
      | none => step.1 = [cDelta Delta i] ∧ step.2 = i+1
      | some (t, r) =>
        step.1 = centralSlice Delta (t+1) r ∧ r < i ∧
          IsLeast {j | Occurrence (cDelta Delta) step.1 j} r ∧
          step.2 = i + ((central Delta (t+1)).length - 2*r) := by
  let k := leastLevel Delta i hex
  have hr := ((cut_first_block_iff Delta i k hex).mpr le_rfl).2
  have hscan := firstFailedSubtraction_spec Delta i k
  rw [hr] at hscan
  dsimp only
  change IsCrochemoreFactor (cDelta Delta) i (crochemoreStep Delta i hex).1 ∧
    (crochemoreStep Delta i hex).2 = i + (crochemoreStep Delta i hex).1.length ∧ _
  cases hs : firstFailedSubtraction Delta k i with
  | none =>
    rw [hs] at hscan
    have hletter := cut_letter_of_all_subtractions Delta i hex hscan
    have hnone (q : List (Fin d)) (hq : PalindromicPrefix (cDelta Delta) i q) :
        ¬ OccursEarlier (cDelta Delta) i q := by
      obtain ⟨n, he, rfl⟩ := (palindromic_prefix_iff_centralSlice Delta i hex q).mp hq
      intro hocc
      have hone := hscan n ((centralSlice_earlier_iff Delta i n hex he).mp hocc)
      omega
    have hpair : crochemoreStep Delta i hex = ([Delta k], i+1) := by
      simp only [crochemoreStep, show firstFailedSubtraction Delta (leastLevel Delta i hex) i =
        none from hs, k]
    rw [hpair, ← hletter]
    exact ⟨⟨⟨List.Palindrome.singleton _, by simp, by simp [Occurrence, factor]⟩,
      .inr ⟨rfl, hnone⟩⟩, rfl, rfl, rfl⟩
  | some x =>
    obtain ⟨t, r⟩ := x
    rw [hs] at hscan
    obtain ⟨ht, he, hr, hmax⟩ := hscan
    let p := centralSlice Delta (t+1) r
    have hpair : crochemoreStep Delta i hex = (p, i + ((central Delta (t+1)).length - 2*r)) := by
      simp only [crochemoreStep, show firstFailedSubtraction Delta (leastLevel Delta i hex) i =
        some (t, r) from hs, p]
    rw [hpair]
    have hp := centralSlice_at_first_child Delta i t he
    rw [← hr] at hp
    have hlevel : t+1 < k := by
      have hne : t+1 ≠ k := fun h =>
        (by simpa [he] using secondChild_eq_one_before_leastLevel Delta i t hex h)
      omega
    have hfirst : r < i := hr.symm ▸ cutOffset_lt_of_lt_leastLevel Delta i (t+1) hex hlevel
    refine ⟨⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, .inl ⟨?_, ?_⟩⟩, ?_, rfl, hfirst, hp.2.2.2.2.2, rfl⟩
    · change OccursEarlier (cDelta Delta) i (centralSlice Delta (t+1) r)
      rw [hr]
      exact (centralSlice_earlier_iff Delta i t hex he).mpr ht
    · intro q hpal hocc
      obtain ⟨n, hn, rfl⟩ := (palindromic_prefix_iff_centralSlice Delta i hex q).mp hpal
      have hnk := (centralSlice_earlier_iff Delta i n hex hn).mp hocc
      have hnt : n ≤ t := by
        by_contra hlt
        have hone := hmax n (by omega) hnk
        omega
      change (centralSlice Delta (n+1) (cutOffset Delta i (n+1))).length ≤ p.length
      dsimp only [p]
      rw [hr]
      rcases eq_or_lt_of_le hnt with rfl | hlt
      · exact le_rfl
      · exact (centralSlice_strict_prefix Delta i n t hn he hlt).2.le
    · have hlen : (central Delta (t+1)).length = p.length + 2*r := hp.2.2.2.1
      change i + ((central Delta (t+1)).length - 2*r) = i + p.length
      omega

/-- At cut zero both rules take the first letter and advance by one. -/
theorem greedy_steps_at_zero (Delta : Nat → Fin d) (hex : ∃ n, 0 < weight Delta n) :
    zivLempelStep Delta 0 hex = ([Delta 0], 1) ∧
      crochemoreStep Delta 0 hex = ([Delta 0], 1) := by
  have hweight : 0 < weight Delta 0 := mu_length_pos Delta 0 (Delta 0)
  have hk : leastLevel Delta 0 hex = 0 :=
    Nat.eq_zero_of_le_zero ((leastLevel_le_iff Delta 0 0 hex).mpr hweight)
  have hcentral : central Delta 1 = [Delta 0] := by
    simpa only [central, List.nil_append] using
      palClosure_of_palindrome [Delta 0] (List.Palindrome.singleton (Delta 0))
  simp [zivLempelStep, crochemoreStep, hk, firstFailedSubtraction, centralSlice, hcentral]

/-- Two candidate factors at the same cut and of the same length are equal. -/
private theorem occurrence_eq_of_length {w : Nat → Fin d} {i : Nat} {p q : List (Fin d)}
    (hp : Occurrence w p i) (hq : Occurrence w q i) (hlen : p.length = q.length) :
    p = q := by
  unfold Occurrence at hp hq
  rw [hlen] at hp
  exact hp.symm.trans hq

theorem zivLempelFactor_unique {w : Nat → Fin d} {i : Nat} {p q : List (Fin d)}
    (hp : IsZivLempelFactor w i p) (hq : IsZivLempelFactor w i q) : p = q := by
  exact occurrence_eq_of_length hp.1.2.2 hq.1.2.2
    (Nat.le_antisymm (hp.2.2 q hq.1 hq.2.1) (hq.2.2 p hp.1 hp.2.1))

theorem crochemoreFactor_unique {w : Nat → Fin d} {i : Nat} {p q : List (Fin d)}
    (hp : IsCrochemoreFactor w i p) (hq : IsCrochemoreFactor w i q) : p = q := by
  rcases hp.2 with ⟨hep, hmaxp⟩ | ⟨hep, hnonep⟩
  · rcases hq.2 with ⟨heq, hmaxq⟩ | ⟨_, hnoneq⟩
    · exact occurrence_eq_of_length hp.1.2.2 hq.1.2.2
        (Nat.le_antisymm (hmaxq p hp.1 hep) (hmaxp q hq.1 heq))
    · exact (hnoneq p hp.1 hep).elim
  · rcases hq.2 with ⟨heq, _⟩ | ⟨heq, _⟩
    · exact (hnonep q hq.1 heq).elim
    · exact hep.trans heq.symm

/-- Iterate a factor rule by starting at cut zero and taking the next cut. -/
def factorCuts {α : Type} (step : Nat → List α × Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (step (factorCuts step n)).2

/-- The chosen factors have their prescribed positions and endpoints, cover
every position exactly once, and concatenate to the corresponding prefixes. -/
def PartitionsWord (w : Nat → Fin d) (step : Nat → List (Fin d) × Nat) : Prop :=
  (∀ n, let i := factorCuts step n
    let p := (step i).1
    0 < p.length ∧ Occurrence w p i ∧ factorCuts step (n+1) = i + p.length) ∧
  (∀ j, ∃! n, factorCuts step n ≤ j ∧ j < factorCuts step (n+1)) ∧
  (∀ n, (List.range n).flatMap (fun m => (step (factorCuts step m)).1) =
    factor w 0 (factorCuts step n))

private theorem partitionsWord_of_steps (w : Nat → Fin d) (step : Nat → List (Fin d) × Nat)
    (h : ∀ i, PalindromicPrefix w i (step i).1 ∧ (step i).2 = i + (step i).1.length) :
    PartitionsWord w step := by
  have hinc (n : Nat) : factorCuts step n < factorCuts step (n+1) := by
    have hp := h (factorCuts step n)
    rw [factorCuts, hp.2]
    exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr hp.1.2.1)
  have hmono : StrictMono (factorCuts step) := strictMono_nat_of_lt_succ hinc
  refine ⟨?_, ?_, ?_⟩
  · intro n
    have hp := h (factorCuts step n)
    exact ⟨List.length_pos_iff.mpr hp.1.2.1, hp.1.2.2, hp.2⟩
  · have total (j : Nat) : ∃ n, factorCuts step n ≤ j ∧ j < factorCuts step (n+1) := by
      induction j with
      | zero => exact ⟨0, Nat.le_refl 0, hinc 0⟩
      | succ j ih =>
        obtain ⟨n, hlo, hhi⟩ := ih
        by_cases hj : j+1 < factorCuts step (n+1)
        · exact ⟨n, by omega, hj⟩
        · exact ⟨n+1, by omega, by have := hinc (n+1); omega⟩
    intro j
    obtain ⟨n, hn⟩ := total j
    refine ⟨n, hn, ?_⟩
    intro m hm
    rcases lt_trichotomy m n with hlt | heq | hgt
    · have hle : factorCuts step (m+1) ≤ factorCuts step n :=
        hmono.monotone (Nat.succ_le_of_lt hlt)
      exact False.elim (Nat.not_lt_of_ge (hle.trans hn.1) hm.2)
    · exact heq
    · have hle : factorCuts step (n+1) ≤ factorCuts step m :=
        hmono.monotone (Nat.succ_le_of_lt hgt)
      exact False.elim (Nat.not_lt_of_ge (hle.trans hm.1) hn.2)
  · intro n
    induction n with
    | zero => simp [factorCuts, factor]
    | succ n ih =>
      have ⟨hp, hnext⟩ := h (factorCuts step n)
      rw [List.range_succ, List.flatMap_append, ih]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [factorCuts, hnext, factor_add, Nat.zero_add, hp.2.2]

/-- With unbounded directive weights, both exact greedy step maps apply
at every cut and give factorizations of the entire standard word. -/
theorem greedy_factorizations_of_unbounded_weights (Delta : Nat → Fin d)
    (hw : ∀ i, ∃ n, i < weight Delta n) :
    let z := fun i => zivLempelStep Delta i (hw i)
    let c := fun i => crochemoreStep Delta i (hw i)
    (∀ i, IsZivLempelFactor (cDelta Delta) i (z i).1 ∧ (z i).2 = i + (z i).1.length) ∧
    (∀ i, IsCrochemoreFactor (cDelta Delta) i (c i).1 ∧ (c i).2 = i + (c i).1.length) ∧
    PartitionsWord (cDelta Delta) z ∧ PartitionsWord (cDelta Delta) c := by
  let z := fun i => zivLempelStep Delta i (hw i)
  let c := fun i => crochemoreStep Delta i (hw i)
  have hz (i : Nat) := zivLempelStep_spec Delta i (hw i)
  have hc (i : Nat) : IsCrochemoreFactor (cDelta Delta) i (c i).1 ∧
      (c i).2 = i + (c i).1.length := by
    have h := crochemoreStep_spec Delta i (hw i)
    exact ⟨h.1, h.2.1⟩
  exact ⟨hz, hc, partitionsWord_of_steps _ z (fun i => ⟨(hz i).1.1, (hz i).2⟩),
    partitionsWord_of_steps _ c (fun i => ⟨(hc i).1.1, (hc i).2⟩)⟩

/-- Infinitely many adjacent directive changes suffice for both greedy
palindromic factorizations, including directives with unbounded runs. -/
theorem greedy_factorizations_of_directive_changes (Delta : Nat → Fin d)
    (hchanges : ∀ n, ∃ m ≥ n, Delta (m+1) ≠ Delta m) :
    let hw := weight_unbounded_of_directive_changes Delta hchanges
    let z := fun i => zivLempelStep Delta i (hw i)
    let c := fun i => crochemoreStep Delta i (hw i)
    (∀ i, IsZivLempelFactor (cDelta Delta) i (z i).1 ∧ (z i).2 = i + (z i).1.length) ∧
    (∀ i, IsCrochemoreFactor (cDelta Delta) i (c i).1 ∧ (c i).2 = i + (c i).1.length) ∧
    PartitionsWord (cDelta Delta) z ∧ PartitionsWord (cDelta Delta) c :=
  greedy_factorizations_of_unbounded_weights Delta _

/-- Jahannia et al., Problem 49, for aperiodic standard episturmian words
on a finite alphabet. The standard word is built by iterated palindromic
closure of the directive. -/
theorem greedy_factorizations_of_aperiodic (Delta : Nat → Fin d)
    (haperiodic : ¬ ∃ N p, 0 < p ∧ ∀ i ≥ N, cDelta Delta (i+p) = cDelta Delta i) :
    let hw := weight_unbounded_of_aperiodic Delta haperiodic
    let z := fun i => zivLempelStep Delta i (hw i)
    let c := fun i => crochemoreStep Delta i (hw i)
    (∀ i, IsZivLempelFactor (cDelta Delta) i (z i).1 ∧ (z i).2 = i + (z i).1.length) ∧
    (∀ i, IsCrochemoreFactor (cDelta Delta) i (c i).1 ∧ (c i).2 = i + (c i).1.length) ∧
    PartitionsWord (cDelta Delta) z ∧ PartitionsWord (cDelta Delta) c :=
  greedy_factorizations_of_unbounded_weights Delta _

end D5.S1.Words.Episturmian.GreedyPalindromicFactors
