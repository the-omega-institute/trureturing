/- GID: D5/S3/Combinatorics/Permutation/Cayley/MaximumAvoidanceRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/Cayley/MaximumAvoidanceRefutation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Combinatorics/Permutation/Cayley/MaximumAvoidanceRefutation.claim; result=D5/S3/Combinatorics/Permutation/Cayley/MaximumAvoidanceRefutation.result; claim=D5/S3/Combinatorics/Permutation/Cayley/MaximumAvoidanceRefutation.claim
   digest: Two equal-maximum Cayley patterns reverse both finite avoidance comparisons. -/

module

import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The weak maximum comparison in Conjecture 8.8

Cerbai, Claesson, Ernst and Golab, Australas. J. Combin. 94(2), pp. 267–299.
Section 4 defines a pattern occurrence by strictly increasing positions and
matching the order and ties of their letters. Section 8 defines `Cay_k(p)[n]`
using exact maximum `k` and length `n`. Conjecture 8.8 prints `Cay_n(p)`
without an explicit length argument. We give the exact-maximum comparison
with both indices supplied and the unrestricted length-by-length comparison.
-/

namespace D5.S3.Combinatorics.Permutation.Cayley.MaximumAvoidanceRefutation

set_option autoImplicit false

/-- A word of length `n` on the exact positive alphabet `[k]`.
The paper's letter `a + 1` has value `a` in `Fin k`. -/
public abbrev RankedWord (n k : ℕ) := {w : Fin n → Fin k // Function.Surjective w}

public abbrev CayleyWord (n : ℕ) := Σ k : ℕ, RankedWord n k

/-- The maximum in the positive-letter convention, with zero for the empty word. -/
def maxLetter {n : ℕ} (w : CayleyWord n) : ℕ := w.1

private theorem maxLetter_le_length {n : ℕ} (w : CayleyWord n) : maxLetter w ≤ n := by
  simpa [maxLetter] using Fintype.card_le_of_surjective w.2.1 w.2.2

@[expose] public def SameOrder {m n a k : ℕ} (p : Fin m → Fin a) (w : Fin n → Fin k)
    (positions : Fin m → Fin n) : Prop :=
  ∀ i j : Fin m, i < j →
    ((w (positions i) < w (positions j) ↔ p i < p j) ∧
     (w (positions i) = w (positions j) ↔ p i = p j))

/-- Strictly increasing scattered positions with the same order and ties. -/
@[expose] public def Contains {m n a k : ℕ} (p : Fin m → Fin a) (w : Fin n → Fin k) : Prop :=
  ∃ positions : Fin m → Fin n, StrictMono positions ∧ SameOrder p w positions

/-- A finite set of all Cayley words of length `n` avoiding `p` at exact maximum `k`. -/
@[expose] public noncomputable def rankAvoiders {m : ℕ} (n k : ℕ) (p : CayleyWord m) :
    Finset (Fin n → Fin k) := by
  classical
  exact Finset.univ.filter fun w => Function.Surjective w ∧ ¬ Contains p.2.1 w

@[expose] public noncomputable def rankAvoiderCount {m : ℕ} (n k : ℕ) (p : CayleyWord m) : ℕ :=
  (rankAvoiders n k p).card

/-- The finite set of all length-`n` avoiders, partitioned by exact maximum. -/
noncomputable def avoiders {m : ℕ} (n : ℕ) (p : CayleyWord m) :
    Finset (Σ k : ℕ, Fin n → Fin k) :=
  (Finset.range (n + 1)).sigma fun k => rankAvoiders n k p

/-- The rank bound discards no surjective words. -/
private theorem mem_avoiders {m n : ℕ} (p : CayleyWord m) (w : Σ k : ℕ, Fin n → Fin k) :
    w ∈ avoiders n p ↔ Function.Surjective w.2 ∧ ¬ Contains p.2.1 w.2 := by
  classical
  simp only [avoiders, Finset.mem_sigma, Finset.mem_range, rankAvoiders, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ⟨And.right, fun hw => ⟨Nat.lt_succ_of_le
    (maxLetter_le_length (⟨w.1, w.2, hw.1⟩ : CayleyWord n)), hw⟩⟩

/-- The cardinality of `Cay(p)[n]`. -/
noncomputable def avoiderCount {m : ℕ} (n : ℕ) (p : CayleyWord m) : ℕ :=
  Nat.card {w : Σ k : ℕ, Fin n → Fin k // Function.Surjective w.2 ∧ ¬ Contains p.2.1 w.2}

/-- Conjecture 8.8 with the exact-maximum notation of Section 8 and length supplied. -/
def exactMaximumClaim : Prop :=
  ∀ (m : ℕ) (p q : CayleyWord m), maxLetter p ≤ maxLetter q →
    ∀ (n k : ℕ), rankAvoiderCount n k q ≤ rankAvoiderCount n k p

/-- The unrestricted length-by-length comparison described in the prose of Conjecture 8.8. -/
def unrestrictedClaim : Prop :=
  ∀ (m : ℕ) (p q : CayleyWord m), maxLetter p ≤ maxLetter q →
    ∀ n : ℕ, avoiderCount n q ≤ avoiderCount n p

/-- At least one of the two finite readings of the weak maximum comparison holds. -/
public def claim : Prop := exactMaximumClaim ∨ unrestrictedClaim

private def p1122 : CayleyWord 4 :=
  ⟨2, ![0, 0, 1, 1], by decide⟩

private def q1112 : CayleyWord 4 :=
  ⟨2, ![0, 0, 0, 1], by decide⟩

/-- An increasing selection of `m` positions out of `m + 1` deletes one position. -/
private theorem contains_iff_delete {m a k : ℕ} (p : Fin m → Fin a)
    (w : Fin (m + 1) → Fin k) :
    Contains p w ↔ ∃ omitted : Fin (m + 1), SameOrder p w omitted.succAbove := by
  classical
  constructor
  · rintro ⟨positions, hmono, horder⟩
    have hnot : ¬ Function.Surjective positions := by
      intro hs
      have hle : m + 1 ≤ m := by simpa using Fintype.card_le_of_surjective positions hs
      omega
    obtain ⟨omitted, homitted⟩ := not_forall.mp hnot
    have hcard : ({omitted}ᶜ : Finset (Fin (m + 1))).card = m := by
      simp [Finset.card_compl]
    have hpositions : positions = omitted.succAbove := by
      calc
        positions = (({omitted}ᶜ : Finset (Fin (m + 1))).orderEmbOfFin hcard : Fin m → _) := by
          apply Finset.orderEmbOfFin_unique hcard _ hmono
          intro i
          simpa using fun h => homitted ⟨i, h⟩
        _ = omitted.succAbove := by
          rw [Finset.orderEmbOfFin_compl_singleton_eq_succAboveOrderEmb]
          rfl
    exact ⟨omitted, hpositions ▸ horder⟩
  · rintro ⟨omitted, horder⟩
    exact ⟨omitted.succAbove, Fin.strictMono_succAbove omitted, horder⟩

private def words (k : ℕ) : (n : ℕ) → List (Fin n → Fin k)
  | 0 => [Fin.elim0]
  | n + 1 => (List.finRange k).flatMap fun a => (words k n).map (Fin.cons a)

private theorem mem_words {n k : ℕ} (w : Fin n → Fin k) : w ∈ words k n := by
  induction n with
  | zero =>
      have h : w = Fin.elim0 := funext fun i => i.elim0
      simp [words, h]
  | succ n ih =>
      exact List.mem_flatMap.mpr ⟨w 0, List.mem_finRange _, List.mem_map.mpr
        ⟨Fin.tail w, ih _, Fin.cons_self_tail _⟩⟩

private theorem words_nodup (k n : ℕ) : (words k n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
      apply List.nodup_flatMap.mpr
      refine ⟨fun a _ => ih.map (fun _ _ h => (Fin.cons_inj.mp h).2), ?_⟩
      apply (List.nodup_finRange k).imp
      intro a b hab w hw₁ hw₂
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw₁
      obtain ⟨v, _, heq⟩ := List.mem_map.mp hw₂
      exact hab (Fin.cons_inj.mp heq).1.symm

private def onto {n k : ℕ} (w : Fin n → Fin k) : Bool :=
  (List.finRange k).all fun a => (List.finRange n).any fun i => w i == a

private theorem onto_iff {n k : ℕ} (w : Fin n → Fin k) :
    onto w = true ↔ Function.Surjective w := by
  simp [onto, Function.Surjective]

private def containsAfterDeletion {m a k : ℕ} (p : Fin m → Fin a) (w : Fin (m + 1) → Fin k) : Bool :=
  (List.finRange (m + 1)).any fun omitted =>
    (List.finRange m).all fun i =>
      (List.finRange m).all fun j =>
        !decide (i < j) ||
          ((decide (w (omitted.succAbove i) < w (omitted.succAbove j)) == decide (p i < p j)) &&
           (decide (w (omitted.succAbove i) = w (omitted.succAbove j)) == decide (p i = p j)))

private theorem containsAfterDeletion_iff {m a k : ℕ} (p : Fin m → Fin a) (w : Fin (m + 1) → Fin k) :
    containsAfterDeletion p w = true ↔ Contains p w := by
  rw [contains_iff_delete]
  simp only [containsAfterDeletion, List.any_eq_true, List.all_eq_true, List.mem_finRange, true_and,
    forall_true_left, SameOrder]
  apply exists_congr
  intro omitted
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  by_cases hij : i < j <;> simp [hij, decide_eq_decide]

private def countPattern {m : ℕ} (k : ℕ) (p : CayleyWord m) : ℕ :=
  (words k (m + 1)).countP fun w => onto w && !containsAfterDeletion p.2.1 w

private theorem card_filter_eq_countP {n k : ℕ} (test : (Fin n → Fin k) → Bool)
    (P : (Fin n → Fin k) → Prop) [DecidablePred P]
    (htest : ∀ w, test w = true ↔ P w) :
    (Finset.univ.filter P).card = (words k n).countP test := by
  classical
  have hfilter : (Finset.univ.filter P) =
      (words k n).toFinset.filter (fun w => test w = true) := by
    ext w
    simp [mem_words, htest]
  rw [hfilter, (words_nodup k n).card_eq_countP]
  rfl

private theorem rankAvoiderCount_succ {m : ℕ} (k : ℕ) (p : CayleyWord m) :
    rankAvoiderCount (m + 1) k p = countPattern k p := by
  classical
  unfold rankAvoiderCount rankAvoiders countPattern
  apply card_filter_eq_countP
  intro w
  simp [onto_iff, ← containsAfterDeletion_iff]

private theorem avoiders_by_rank :
    (List.range 6).map (fun k => rankAvoiderCount 5 k p1122) =
      [0, 1, 24, 135, 240, 120] ∧
    (List.range 6).map (fun k => rankAvoiderCount 5 k q1112) =
      [0, 1, 24, 137, 240, 120] := by
  simp only [rankAvoiderCount_succ]
  constructor <;> decide +kernel

private theorem witness_rank_three :
    rankAvoiderCount 5 3 p1122 = 135 ∧ rankAvoiderCount 5 3 q1112 = 137 :=
  ⟨congrArg (fun counts : List ℕ => counts[3]!) avoiders_by_rank.1,
   congrArg (fun counts : List ℕ => counts[3]!) avoiders_by_rank.2⟩

private theorem avoiderCount_eq_sum {m : ℕ} (n : ℕ) (p : CayleyWord m) :
    avoiderCount n p = ((List.range (n + 1)).map fun k => rankAvoiderCount n k p).sum := by
  classical
  let enumeration := avoiders n p
  have enumerationEquiv :
      {w : Σ k : ℕ, Fin n → Fin k // Function.Surjective w.2 ∧ ¬ Contains p.2.1 w.2} ≃
        ↥enumeration :=
    Equiv.subtypeEquivRight fun w => (mem_avoiders p w).symm
  calc
    avoiderCount n p = enumeration.card := (Nat.card_congr enumerationEquiv).trans (Nat.card_eq_finsetCard _)
    _ = ((List.range (n + 1)).map fun k => rankAvoiderCount n k p).sum := by
      change (avoiders n p).card = _
      rw [avoiders, Finset.card_sigma]
      rfl

private theorem witness_unrestricted :
    avoiderCount 5 p1122 = 520 ∧ avoiderCount 5 q1112 = 522 := by
  simp only [avoiderCount_eq_sum, avoiders_by_rank.1, avoiders_by_rank.2]
  decide

/-- At length five, the patterns 1122 and 1112 reverse both comparisons. -/
public theorem result : ¬ claim := by
  rintro (exactMaximum | unrestricted)
  · have h := exactMaximum 4 p1122 q1112 (Nat.le_refl 2) 5 3
    rw [witness_rank_three.1, witness_rank_three.2] at h
    omega
  · have h := unrestricted 4 p1122 q1112 (Nat.le_refl 2) 5
    rw [witness_unrestricted.1, witness_unrestricted.2] at h
    omega

end D5.S3.Combinatorics.Permutation.Cayley.MaximumAvoidanceRefutation
