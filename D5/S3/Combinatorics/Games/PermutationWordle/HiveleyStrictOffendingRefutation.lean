/- GID: D5/S3/Combinatorics/Games/PermutationWordle/HiveleyStrictOffendingRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Games/PermutationWordle/HiveleyStrictOffendingRefutation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Combinatorics/Games/PermutationWordle/HiveleyStrictOffendingRefutation.claim; result=D5/S3/Combinatorics/Games/PermutationWordle/HiveleyStrictOffendingRefutation.result; claim=D5/S3/Combinatorics/Games/PermutationWordle/HiveleyStrictOffendingRefutation.claim
   digest: At length four, CSL and the top component (12)(34) each have four offending secrets. -/
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Logic.Equiv.Fin.Rotate

namespace D5.S3.Combinatorics.Games.PermutationWordle.HiveleyStrictOffendingRefutation

attribute [local instance] fintypePerm

private abbrev LegalTop (n : ℕ) := {p : Equiv.Perm (Fin n) // ∀ i, p i ≠ i}

private def csl (n : ℕ) (hn : 4 ≤ n) : LegalTop n :=
  ⟨(finRotate n).symm, by
    let : NeZero n := ⟨by omega⟩
    intro i h
    have hfix : finRotate n i = i := (Equiv.symm_apply_eq _).mp h |>.symm
    have hadd : i + 1 = i := (finRotate_apply i).symm.trans hfix
    have hzero : (1 : Fin n) = 0 := add_left_cancel (by simpa only [add_zero] using hadd)
    have hval := congrArg Fin.val hzero
    change 1 % n = 0 at hval
    rw [Nat.mod_eq_of_lt (by omega : 1 < n)] at hval
    exact Nat.one_ne_zero hval⟩

/-- The increasing list of positions whose current entries are incorrect. -/
private def wrong {n : ℕ} (secret current : Equiv.Perm (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun i => current i ≠ secret i

private def component {n : ℕ} (top : LegalTop n) (k : ℕ) : Equiv.Perm (Fin k) :=
  if h : k = n then (finCongr h.symm).permCongr top.val else finRotate k

/-- A component sends each item to its destination. A new position therefore reads from the
inverse component on the wrong positions. The complement is fixed. -/
private def next {n : ℕ} (top : LegalTop n) (secret current : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) :=
  let positions := wrong secret current
  let ranks := (List.nodup_finRange n).filter _ |>.getEquiv positions
  let sources := ranks.permCongr (component top positions.length).symm
  (sources.subtypeCongr (Equiv.refl _)).trans current

private theorem next_apply_of_correct {n : ℕ} (top : LegalTop n)
    {secret current : Equiv.Perm (Fin n)} {i : Fin n} (hi : current i = secret i) :
    next top secret current i = secret i := by
  have hmem : i ∉ wrong secret current := by simp [wrong, hi]
  unfold next
  rw [Equiv.trans_apply, Equiv.Perm.subtypeCongr.right_apply _ _ hmem]
  exact hi

/-- Time zero is the identity guess, numbered one in the paper. -/
private def guess {n : ℕ} (top : LegalTop n) (secret : Equiv.Perm (Fin n)) :
    ℕ → Equiv.Perm (Fin n)
  | 0 => Equiv.refl _
  | t + 1 => next top secret (guess top secret t)

private theorem guess_stationary {n : ℕ} {top : LegalTop n} {secret : Equiv.Perm (Fin n)}
    {s t : ℕ} (solved : guess top secret s = secret) (hst : s ≤ t) :
    guess top secret t = secret := by
  induction hst with
  | refl => exact solved
  | step _ ih =>
    rw [guess, ih]
    exact Equiv.ext fun i => next_apply_of_correct top (i := i) rfl

private abbrev repeatsAt {n : ℕ} (top : LegalTop n) (secret : Equiv.Perm (Fin n))
    (s t : ℕ) : Prop :=
  ∃ i : Fin n, guess top secret s i ≠ secret i ∧ guess top secret s i = guess top secret t i

private def offending {n : ℕ} (top : LegalTop n) (secret : Equiv.Perm (Fin n)) : Prop :=
  ∃ s t : ℕ, s < t ∧ repeatsAt top secret s t

private noncomputable def offenders {n : ℕ} (top : LegalTop n) : Finset (Equiv.Perm (Fin n)) :=
  open Classical in Finset.univ.filter (offending top)

/-- The strict comparison in Hiveley's conclusion for every length at least four and every
other fixed inductive strategy with a legal top component. -/
def claim : Prop :=
  ∀ (n : ℕ) (hn : 4 ≤ n) (top : LegalTop n), top ≠ csl n hn →
    (offenders top).card < (offenders (csl n hn)).card

private abbrev repeatsWithin {n : ℕ} (top : LegalTop n) (secret : Equiv.Perm (Fin n))
    (guesses : ℕ) : Prop :=
  ∃ s t : Fin guesses, s < t ∧ repeatsAt top secret s t

private def oneBased {n : ℕ} (secret : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn fun i => (secret i).val + 1

/-- Every listed secret repeats by guess three. Every other secret is solved by guess four
with no incorrect repetition among the first four guesses. -/
private abbrev certificate {n : ℕ} (top : LegalTop n) (listed : List (List ℕ)) : Prop :=
  ∀ secret : Equiv.Perm (Fin n), if oneBased secret ∈ listed then repeatsWithin top secret 3
    else guess top secret 3 = secret ∧ ¬ repeatsWithin top secret 4

private theorem offenders_eq {n : ℕ} {top : LegalTop n} {listed : List (List ℕ)}
    (checked : certificate top listed) :
    offenders top = Finset.univ.filter (fun secret => oneBased secret ∈ listed) := by
  ext secret
  simp only [offenders, Finset.mem_filter, Finset.mem_univ, true_and]
  have verdict := checked secret
  by_cases listedSecret : oneBased secret ∈ listed
  · rw [ite_eq_left listedSecret] at verdict
    obtain ⟨s, t, hst, repetition⟩ := verdict
    exact ⟨fun _ => listedSecret, fun _ => ⟨s, t, hst, repetition⟩⟩
  · rw [ite_eq_right listedSecret] at verdict
    obtain ⟨solved, noRepeat⟩ := verdict
    constructor
    · rintro ⟨s, t, hst, i, incorrect, same⟩
      by_cases ht : 3 ≤ t
      · have stationary := guess_stationary solved ht
        exact (incorrect (same.trans (congrArg (fun p : Equiv.Perm (Fin n) => p i) stationary))).elim
      · exact (noRepeat ⟨⟨s, by omega⟩, ⟨t, by omega⟩, hst, i, incorrect, same⟩).elim
    · exact fun h => (listedSecret h).elim

private def swapPairs : LegalTop 4 :=
  ⟨(Equiv.swap 0 1).trans (Equiv.swap 2 3), by decide⟩

private def cslSecrets : List (List ℕ) :=
  [[2, 4, 1, 3], [3, 1, 4, 2], [3, 4, 2, 1], [4, 3, 1, 2]]

private def swapPairsSecrets : List (List ℕ) :=
  [[3, 4, 1, 2], [3, 4, 2, 1], [4, 3, 1, 2], [4, 3, 2, 1]]

/-- At length four both strategies have exactly four offending permutations. -/
theorem result : ¬ claim := by
  intro conjecture
  have hcsl : (offenders (csl 4 (by decide))).card = 4 := by
    rw [offenders_eq (listed := cslSecrets) (by decide)]
    decide
  have hswap : (offenders swapPairs).card = 4 := by
    rw [offenders_eq (listed := swapPairsSecrets) (by decide)]
    decide
  have strict := conjecture 4 (by decide) swapPairs (by decide)
  rw [hswap, hcsl] at strict
  exact (Nat.lt_irrefl 4) strict

end D5.S3.Combinatorics.Games.PermutationWordle.HiveleyStrictOffendingRefutation
