/- GID: D5/S3/Arith/NumericalSemigroups/CasabellaIdealLengthIntervalRefutation
   generality: I
   mirror-B: D5/B/S3/Arith/NumericalSemigroups/CasabellaIdealLengthIntervalRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Arith/NumericalSemigroups/CasabellaIdealLengthIntervalRefutation.claim; result=D5/S3/Arith/NumericalSemigroups/CasabellaIdealLengthIntervalRefutation.result; claim=D5/S3/Arith/NumericalSemigroups/CasabellaIdealLengthIntervalRefutation.claim
   digest: Factorization lengths of a normalized numerical semigroup ideal can omit an interior length. -/

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Data.Set.Finite.Basic

namespace D5.S3.Arith.NumericalSemigroups.CasabellaIdealLengthIntervalRefutation

open scoped Pointwise
set_option autoImplicit false

/-- Normalized ideals in the paper's monoid of ideals of a numerical semigroup. -/
def Normalized (S : AddSubmonoid ℕ) (I : Set ℕ) : Prop :=
  0 ∈ I ∧ I + (S : Set ℕ) = I

/-- Irreducibility in the sense of Lemma 5.4 of Casabella, D'Anna and García-Sánchez. -/
def IsIrreducible (S : AddSubmonoid ℕ) (I : Set ℕ) : Prop :=
  Normalized S I ∧ I ≠ (S : Set ℕ) ∧
    ∀ J K : Set ℕ, Normalized S J → Normalized S K →
      J ≠ (S : Set ℕ) → K ≠ (S : Set ℕ) → J ≠ I → K ≠ I → J + K ≠ I

/-- Lengths of finite sums of irreducible normalized ideals, with repetitions allowed. -/
def lengths (S : AddSubmonoid ℕ) (I : Set ℕ) : Set ℕ :=
  {n | ∃ factors : List (Set ℕ),
    factors.length = n ∧ factors.foldr (· + ·) (S : Set ℕ) = I ∧
      ∀ J ∈ factors, IsIrreducible S J}

/-- The interval clause of Question 6.4, quantified over all numerical semigroups and ideals. -/
def claim : Prop :=
  ∀ (S : AddSubmonoid ℕ), ((S : Set ℕ)ᶜ).Finite →
    ∀ I : Set ℕ, Normalized S I →
    ∀ a b c : ℕ, a ∈ lengths S I → c ∈ lengths S I → a ≤ b → b ≤ c → b ∈ lengths S I

/-- The ordinary numerical semigroup with cutoff `N`. -/
private def ordinary (N : ℕ) : AddSubmonoid ℕ where
  carrier := {n | n = 0 ∨ N ≤ n}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro a b ha hb
    change a = 0 ∨ N ≤ a at ha
    change b = 0 ∨ N ≤ b at hb
    change a + b = 0 ∨ N ≤ a + b
    rcases ha with rfl | ha
    · simpa using hb
    · exact Or.inr (ha.trans (Nat.le_add_right a b))

/-- A finite set completed by adjoining every natural number from `N` onward. -/
private def lift (N : ℕ) (A : Finset ℕ) : Set ℕ :=
  (A : Set ℕ) ∪ Set.Ici N

/-- The elements of a set strictly below the cutoff. -/
private noncomputable def finitePrefix (N : ℕ) (I : Set ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter (· ∈ I)

/-- Irreducibility in the finite power monoid of sets containing zero. -/
private def FinIrreducible (A : Finset ℕ) : Prop :=
  0 ∈ A ∧ A ≠ 0 ∧
    ∀ B C : Finset ℕ, 0 ∈ B → 0 ∈ C →
      B ≠ 0 → C ≠ 0 → B ≠ A → C ≠ A → B + C ≠ A

/-- The Minkowski sum of a list of normalized ideals, with the ordinary
semigroup as the empty sum. -/
private def idealSum (N : ℕ) (L : List (Set ℕ)) : Set ℕ :=
  L.foldr (· + ·) (ordinary N : Set ℕ)

private theorem mem_ordinary {N n : ℕ} : n ∈ (ordinary N : Set ℕ) ↔ n = 0 ∨ N ≤ n :=
  Iff.rfl

private theorem ordinary_cofinite (N : ℕ) : ((ordinary N : Set ℕ)ᶜ).Finite := by
  refine (Finset.range N).finite_toSet.subset ?_
  intro n hn
  exact Finset.mem_range.mpr (Nat.lt_of_not_ge fun h => hn (mem_ordinary.mpr (Or.inr h)))

private theorem mem_lift {N n : ℕ} {A : Finset ℕ} : n ∈ lift N A ↔ n ∈ A ∨ N ≤ n :=
  Iff.rfl

@[simp] private theorem mem_prefix {N n : ℕ} {I : Set ℕ} :
    n ∈ finitePrefix N I ↔ n < N ∧ n ∈ I := by
  classical
  simp [finitePrefix]

@[simp] private theorem lift_zero (N : ℕ) : lift N 0 = (ordinary N : Set ℕ) := by
  ext n
  rw [mem_lift, mem_ordinary, Finset.mem_zero]

private theorem isNormalized_iff {N : ℕ} {I : Set ℕ} :
    Normalized (ordinary N) I ↔ 0 ∈ I ∧ Set.Ici N ⊆ I := by
  constructor
  · rintro ⟨hzero, hadd⟩
    refine ⟨hzero, ?_⟩
    intro n hn
    rw [← hadd]
    exact Set.mem_add.mpr ⟨0, hzero, n, mem_ordinary.mpr (Or.inr hn), Nat.zero_add n⟩
  · rintro ⟨hzero, htail⟩
    refine ⟨hzero, Set.Subset.antisymm ?_ ?_⟩
    · intro n hn
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hn
      rcases mem_ordinary.mp hb with rfl | hb
      · simpa using ha
      · exact htail (hb.trans (Nat.le_add_left b a))
    · intro n hn
      exact Set.mem_add.mpr ⟨n, hn, 0, mem_ordinary.mpr (Or.inl rfl), Nat.add_zero n⟩

private theorem lift_normalized {N : ℕ} {A : Finset ℕ} (hA : 0 ∈ A) :
    Normalized (ordinary N) (lift N A) :=
  isNormalized_iff.mpr ⟨mem_lift.mpr (Or.inl hA), fun _ hn => mem_lift.mpr (Or.inr hn)⟩

private theorem lift_prefix {N : ℕ} {I : Set ℕ} (hI : Normalized (ordinary N) I) :
    lift N (finitePrefix N I) = I := by
  ext n
  rw [mem_lift, mem_prefix]
  exact ⟨fun h => h.elim And.right (fun hn => (isNormalized_iff.mp hI).2 hn),
    fun hn => (lt_or_ge n N).elim (fun h => Or.inl ⟨h, hn⟩) Or.inr⟩

private theorem prefix_lift {N : ℕ} {A : Finset ℕ} (hA : ∀ a ∈ A, a < N) :
    finitePrefix N (lift N A) = A := by
  ext a
  rw [mem_prefix, mem_lift]
  exact ⟨fun ⟨hlt, h⟩ => h.resolve_right (Nat.not_le_of_lt hlt),
    fun ha => ⟨hA a ha, Or.inl ha⟩⟩

private theorem below_of_double_lt {a N : ℕ} (h : 2 * a < N) : a < N := by
  omega

private theorem add_lt_of_double_lt {a b N : ℕ} (ha : 2 * a < N) (hb : 2 * b < N) :
    a + b < N := by
  omega

private theorem fin_subset_add_left {A B : Finset ℕ} (hB : 0 ∈ B) : A ⊆ A + B := by
  intro a ha
  exact Finset.mem_add.mpr ⟨a, ha, 0, hB, Nat.add_zero a⟩

private theorem fin_subset_add_right {A B : Finset ℕ} (hA : 0 ∈ A) : B ⊆ A + B := by
  intro b hb
  exact Finset.mem_add.mpr ⟨0, hA, b, hb, Nat.zero_add b⟩

private theorem ideal_subset_add_left {I J : Set ℕ} (hJ : 0 ∈ J) : I ⊆ I + J := by
  intro n hn
  exact Set.mem_add.mpr ⟨n, hn, 0, hJ, Nat.add_zero n⟩

private theorem ideal_subset_add_right {I J : Set ℕ} (hI : 0 ∈ I) : J ⊆ I + J := by
  intro n hn
  exact Set.mem_add.mpr ⟨0, hI, n, hn, Nat.zero_add n⟩

private theorem lift_add {N : ℕ} {A B : Finset ℕ} (hB : 0 ∈ B) :
    lift N (A + B) = lift N A + lift N B := by
  ext n
  constructor
  · intro hn
    rcases mem_lift.mp hn with hn | hn
    · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hn
      exact Set.mem_add.mpr ⟨a, mem_lift.mpr (Or.inl ha), b, mem_lift.mpr (Or.inl hb), rfl⟩
    · exact ideal_subset_add_left (mem_lift.mpr (Or.inl hB)) (mem_lift.mpr (Or.inr hn))
  · intro hn
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hn
    apply mem_lift.mpr
    rcases mem_lift.mp ha with ha | ha
    · rcases mem_lift.mp hb with hb | hb
      · exact Or.inl (Finset.mem_add.mpr ⟨a, ha, b, hb, rfl⟩)
      · exact Or.inr (hb.trans (Nat.le_add_left b a))
    · exact Or.inr (ha.trans (Nat.le_add_right a b))

/-- Taking prefixes commutes with a two-factor decomposition of the target
when twice each element of the target prefix lies below the cutoff. -/
private theorem decomposition_iff {N : ℕ} {A : Finset ℕ} {I J : Set ℕ}
    (hI : Normalized (ordinary N) I) (hJ : Normalized (ordinary N) J)
    (hb : ∀ a ∈ A, 2 * a < N) :
    I + J = lift N A ↔ finitePrefix N I + finitePrefix N J = A := by
  constructor
  · intro heq
    have pref_subset (K : Set ℕ) (hK : K ⊆ I + J) : finitePrefix N K ⊆ A := by
      intro n hn
      obtain ⟨hlt, hn⟩ := mem_prefix.mp hn
      have htarget := hK hn
      rw [heq] at htarget
      exact (mem_lift.mp htarget).resolve_right (Nat.not_le_of_lt hlt)
    have hIA := pref_subset I (ideal_subset_add_left hJ.1)
    have hJA := pref_subset J (ideal_subset_add_right hI.1)
    apply Finset.Subset.antisymm
    · intro n hn
      obtain ⟨a, ha, b, hb', rfl⟩ := Finset.mem_add.mp hn
      have hlt := add_lt_of_double_lt (hb a (hIA ha)) (hb b (hJA hb'))
      have hmem : a + b ∈ I + J :=
        Set.mem_add.mpr ⟨a, (mem_prefix.mp ha).2, b, (mem_prefix.mp hb').2, rfl⟩
      rw [heq] at hmem
      exact (mem_lift.mp hmem).resolve_right (Nat.not_le_of_lt hlt)
    · intro n hn
      have hmem : n ∈ I + J := heq ▸ mem_lift.mpr (Or.inl hn)
      obtain ⟨a, ha, b, hb', rfl⟩ := Set.mem_add.mp hmem
      have hlt := below_of_double_lt (hb (a + b) hn)
      exact Finset.mem_add.mpr ⟨a, mem_prefix.mpr ⟨by omega, ha⟩,
        b, mem_prefix.mpr ⟨by omega, hb'⟩, rfl⟩
  · intro heq
    by_cases hN : 0 < N
    · calc
        I + J = lift N (finitePrefix N I) + lift N (finitePrefix N J) := by
          rw [lift_prefix hI, lift_prefix hJ]
        _ = lift N (finitePrefix N I + finitePrefix N J) :=
          (lift_add (mem_prefix.mpr ⟨hN, hJ.1⟩)).symm
        _ = lift N A := congrArg (lift N) heq
    · have hn : N = 0 := Nat.eq_zero_of_not_pos hN
      subst N
      ext a
      exact ⟨fun _ => mem_lift.mpr (Or.inr (Nat.zero_le a)),
        fun _ => ideal_subset_add_left hJ.1 ((isNormalized_iff.mp hI).2 (Nat.zero_le a))⟩

private theorem lift_inj_of_below {N : ℕ} {A B : Finset ℕ}
    (hA : ∀ a ∈ A, a < N) (hB : ∀ b ∈ B, b < N)
    (h : lift N A = lift N B) : A = B := by
  simpa only [prefix_lift hA, prefix_lift hB] using congrArg (finitePrefix N) h

/-- In the finite power monoid a nonzero factor cannot be absorbed by a target. -/
private theorem fin_eq_zero_of_add_eq_left {A B : Finset ℕ} (hA : 0 ∈ A) (hB : 0 ∈ B)
    (h : A + B = A) : B = 0 := by
  ext b
  rw [Finset.mem_zero]
  refine ⟨?_, fun hb => hb ▸ hB⟩
  intro hb
  let m := A.max' ⟨0, hA⟩
  have hm : m + b ∈ A := h ▸ Finset.add_mem_add (Finset.max'_mem A ⟨0, hA⟩) hb
  have hle : m + b ≤ m := Finset.le_max' A (m + b) hm
  omega

/-- The strict-factor definition agrees with the atom convention on finite
zero-containing subsets of the naturals. -/
private theorem finIrreducible_iff_atom {A : Finset ℕ} :
    FinIrreducible A ↔
      0 ∈ A ∧ A ≠ 0 ∧ ∀ B C : Finset ℕ, 0 ∈ B → 0 ∈ C → B + C = A → B = 0 ∨ C = 0 := by
  constructor
  · rintro ⟨hA, hne, hirr⟩
    refine ⟨hA, hne, ?_⟩
    intro B C hB hC hsum
    by_contra! h
    obtain ⟨hB0, hC0⟩ := h
    have hBA : B ≠ A := by
      rintro rfl
      exact hC0 (fin_eq_zero_of_add_eq_left hA hC hsum)
    have hCA : C ≠ A := by
      rintro rfl
      exact hB0 (fin_eq_zero_of_add_eq_left hA hB ((add_comm _ B).trans hsum))
    exact hirr B C hB hC hB0 hC0 hBA hCA hsum
  · rintro ⟨hA, hne, hatom⟩
    exact ⟨hA, hne, fun B C hB hC hB0 hC0 _ _ h => (hatom B C hB hC h).elim hB0 hC0⟩

/-- Irreducibility is preserved and reflected on a bounded target. -/
private theorem irreducible_iff {N : ℕ} {A : Finset ℕ} (hA : 0 ∈ A)
    (hb : ∀ a ∈ A, 2 * a < N) :
    IsIrreducible (ordinary N) (lift N A) ↔ FinIrreducible A := by
  have hN : 0 < N := below_of_double_lt (hb 0 hA)
  have hAbelow : ∀ a ∈ A, a < N := fun a ha => below_of_double_lt (hb a ha)
  have hzero : ∀ a ∈ (0 : Finset ℕ), a < N := by
    intro a ha
    simpa only [Finset.mem_zero.mp ha] using hN
  constructor
  · rintro ⟨_, hne, hirr⟩
    refine ⟨hA, fun h => hne (h ▸ lift_zero N), ?_⟩
    intro B C hB hC hB0 hC0 hBA hCA hsum
    have hBbelow : ∀ b ∈ B, b < N := by
      rw [← hsum] at hAbelow
      exact fun b hb => hAbelow b (fin_subset_add_left hC hb)
    have hCbelow : ∀ c ∈ C, c < N := by
      rw [← hsum] at hAbelow
      exact fun c hc => hAbelow c (fin_subset_add_right hB hc)
    have hunit {D : Finset ℕ} (hD : ∀ d ∈ D, d < N) (hne : D ≠ 0) :
        lift N D ≠ (ordinary N : Set ℕ) := by
      rw [← lift_zero]
      exact fun h => hne (lift_inj_of_below hD hzero h)
    exact hirr _ _ (lift_normalized hB) (lift_normalized hC)
      (hunit hBbelow hB0) (hunit hCbelow hC0)
      (fun h => hBA (lift_inj_of_below hBbelow hAbelow h))
      (fun h => hCA (lift_inj_of_below hCbelow hAbelow h))
      ((lift_add hC).symm.trans (congrArg (lift N) hsum))
  · rintro ⟨_, hne, hirr⟩
    refine ⟨lift_normalized hA, ?_, ?_⟩
    · rw [← lift_zero]
      exact fun h => hne (lift_inj_of_below hAbelow hzero h)
    · intro J K hJ hK hJ0 hK0 hJA hKA hsum
      have havoid {I : Set ℕ} (hI : Normalized (ordinary N) I) {D : Finset ℕ}
          (hne : I ≠ lift N D) : finitePrefix N I ≠ D := by
        exact fun h => hne ((lift_prefix hI).symm.trans (congrArg (lift N) h))
      rw [← lift_zero] at hJ0 hK0
      exact hirr _ _ (mem_prefix.mpr ⟨hN, hJ.1⟩) (mem_prefix.mpr ⟨hN, hK.1⟩)
        (havoid hJ hJ0) (havoid hK hK0) (havoid hJ hJA) (havoid hK hKA)
        ((decomposition_iff hJ hK hb).mp hsum)

private theorem fin_zero_mem_sum {L : List (Finset ℕ)} (hL : ∀ B ∈ L, 0 ∈ B) :
    0 ∈ L.sum := by
  induction L with
  | nil => exact Finset.mem_zero.mpr rfl
  | cons B L ih =>
    rw [List.sum_cons]
    exact Finset.mem_add.mpr ⟨0, hL B (List.mem_cons_self ..),
      0, ih (fun C hC => hL C (List.mem_cons_of_mem _ hC)), rfl⟩

private theorem fin_subset_sum {L : List (Finset ℕ)} (hL : ∀ B ∈ L, 0 ∈ B)
    {B : Finset ℕ} (hB : B ∈ L) : B ⊆ L.sum := by
  induction L with
  | nil => simp at hB
  | cons C L ih =>
    rw [List.sum_cons]
    have htail : ∀ D ∈ L, 0 ∈ D := fun D hD => hL D (List.mem_cons_of_mem _ hD)
    rcases List.mem_cons.mp hB with rfl | hB
    · exact fin_subset_add_left (fin_zero_mem_sum htail)
    · exact (ih htail hB).trans (fin_subset_add_right (hL C (List.mem_cons_self ..)))

private theorem idealSum_normalized {N : ℕ} {L : List (Set ℕ)}
    (hL : ∀ I ∈ L, Normalized (ordinary N) I) : Normalized (ordinary N) (idealSum N L) := by
  induction L with
  | nil =>
    change Normalized (ordinary N) (ordinary N : Set ℕ)
    rw [← lift_zero]
    exact lift_normalized (Finset.mem_zero.mpr rfl)
  | cons I L ih =>
    change Normalized (ordinary N) (I + idealSum N L)
    have hI := hL I (List.mem_cons_self ..)
    have htail := ih (fun J hJ => hL J (List.mem_cons_of_mem _ hJ))
    apply isNormalized_iff.mpr
    exact ⟨Set.mem_add.mpr ⟨0, hI.1, 0, htail.1, rfl⟩,
      (isNormalized_iff.mp hI).2.trans (ideal_subset_add_left htail.1)⟩

private theorem idealSum_map_lift {N : ℕ} {L : List (Finset ℕ)} (hL : ∀ B ∈ L, 0 ∈ B) :
    idealSum N (L.map (lift N)) = lift N L.sum := by
  induction L with
  | nil => exact (lift_zero N).symm
  | cons B L ih =>
    have htail : ∀ C ∈ L, 0 ∈ C := fun C hC => hL C (List.mem_cons_of_mem _ hC)
    change lift N B + idealSum N (L.map (lift N)) = lift N (B :: L).sum
    rw [ih htail, List.sum_cons, lift_add (fin_zero_mem_sum htail)]

/-- Taking prefixes commutes with a list sum when its finite target is bounded. -/
private theorem prefix_idealSum {N : ℕ} (hN : 0 < N) {A : Finset ℕ}
    (hb : ∀ a ∈ A, 2 * a < N) {L : List (Set ℕ)} (hL : ∀ I ∈ L, Normalized (ordinary N) I)
    (hsum : idealSum N L = lift N A) :
    (L.map (finitePrefix N)).sum = A := by
  induction L generalizing A with
  | nil =>
    change (ordinary N : Set ℕ) = lift N A at hsum
    have hAbelow : ∀ a ∈ A, a < N := fun a ha => below_of_double_lt (hb a ha)
    have hzero : ∀ a ∈ (0 : Finset ℕ), a < N := by
      intro a ha
      simpa only [Finset.mem_zero.mp ha] using hN
    exact lift_inj_of_below hzero hAbelow ((lift_zero N).trans hsum)
  | cons I L ih =>
    change I + idealSum N L = lift N A at hsum
    have hI := hL I (List.mem_cons_self ..)
    have htail : ∀ J ∈ L, Normalized (ordinary N) J := fun J hJ => hL J (List.mem_cons_of_mem _ hJ)
    have htailNorm := idealSum_normalized htail
    have hsplit := (decomposition_iff hI htailNorm hb).mp hsum
    have htailBound : ∀ a ∈ finitePrefix N (idealSum N L), 2 * a < N := by
      intro a ha
      apply hb a
      rw [← hsplit]
      exact fin_subset_add_right (mem_prefix.mpr ⟨hN, hI.1⟩) ha
    change (finitePrefix N I :: L.map (finitePrefix N)).sum = A
    rw [List.sum_cons, ih htailBound htail (lift_prefix htailNorm).symm]
    exact hsplit

private theorem factorization_map {N : ℕ} {A : Finset ℕ} (hb : ∀ a ∈ A, 2 * a < N)
    {L : List (Finset ℕ)} (hL : ∀ B ∈ L, FinIrreducible B) (hsum : L.sum = A) :
    (∀ I ∈ L.map (lift N), IsIrreducible (ordinary N) I) ∧
      idealSum N (L.map (lift N)) = lift N A := by
  have hzero : ∀ B ∈ L, 0 ∈ B := fun B hB => (hL B hB).1
  refine ⟨?_, (idealSum_map_lift hzero).trans (congrArg (lift N) hsum)⟩
  intro I hI
  obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hI
  have hsub : B ⊆ A := hsum ▸ fin_subset_sum hzero hB
  exact (irreducible_iff (hzero B hB) (fun b h => hb b (hsub h))).mpr (hL B hB)

private theorem factorization_prefix {N : ℕ} {A : Finset ℕ} (hb : ∀ a ∈ A, 2 * a < N)
    (hA : 0 ∈ A) {L : List (Set ℕ)} (hL : ∀ I ∈ L, IsIrreducible (ordinary N) I)
    (hsum : idealSum N L = lift N A) :
    (∀ B ∈ L.map (finitePrefix N), FinIrreducible B) ∧ (L.map (finitePrefix N)).sum = A := by
  have hN : 0 < N := below_of_double_lt (hb 0 hA)
  have hfinite := prefix_idealSum hN hb (fun I hI => (hL I hI).1) hsum
  have hzero : ∀ B ∈ L.map (finitePrefix N), 0 ∈ B := by
    intro B hB
    obtain ⟨I, hI, rfl⟩ := List.mem_map.mp hB
    exact mem_prefix.mpr ⟨hN, (hL I hI).1.1⟩
  refine ⟨?_, hfinite⟩
  intro B hB
  have hsub : B ⊆ A := hfinite ▸ fin_subset_sum hzero hB
  have hirr : IsIrreducible (ordinary N) (lift N B) := by
    obtain ⟨I, hI, rfl⟩ := List.mem_map.mp hB
    rw [lift_prefix (hL I hI).1]
    exact hL I hI
  exact (irreducible_iff (hzero B hB) (fun b h => hb b (hsub h))).mp hirr

/-- Existence of a factorization of each specified length agrees on both sides. -/
private theorem factorization_length_iff {N : ℕ} {A : Finset ℕ} (hb : ∀ a ∈ A, 2 * a < N)
    (hA : 0 ∈ A) (k : ℕ) :
    (∃ L : List (Set ℕ), L.length = k ∧
      (∀ I ∈ L, IsIrreducible (ordinary N) I) ∧ idealSum N L = lift N A) ↔
    (∃ L : List (Finset ℕ), L.length = k ∧
      (∀ B ∈ L, FinIrreducible B) ∧ L.sum = A) := by
  constructor
  · rintro ⟨L, hlen, hL, hsum⟩
    exact ⟨L.map (finitePrefix N), by simpa using hlen, factorization_prefix hb hA hL hsum⟩
  · rintro ⟨L, hlen, hL, hsum⟩
    exact ⟨L.map (lift N), by simpa using hlen, factorization_map hb hL hsum⟩


/-! ## The finite certificate for the support from Fan and Tringali, Proposition 4.10. -/

private def U : Finset Nat := {0, 1, 3, 4, 9, 10, 12, 13, 22, 23, 25, 26, 31, 32, 34, 35}

private def q₁ : Finset Nat := {0, 1}
private def q₃ : Finset Nat := {0, 3}
private def q₉ : Finset Nat := {0, 9}
private def q₂₂ : Finset Nat := {0, 22}
private def p : Finset Nat := {0, 1, 3, 4, 13, 22, 23, 25, 26}

/-- An atom of the additive monoid of zero-containing finite supports. -/
private def IsAtom (T : Finset Nat) : Prop :=
  0 ∈ T ∧ T ≠ 0 ∧ ∀ A B : Finset Nat, 0 ∈ A → 0 ∈ B → A + B = T → A = 0 ∨ B = 0

/-- Divisibility in the zero-containing power monoid. -/
private def Divides (A T : Finset Nat) : Prop :=
  0 ∈ A ∧ ∃ B : Finset Nat, 0 ∈ B ∧ A + B = T

private theorem zero_mem_add {A B : Finset Nat} (hA : 0 ∈ A) (hB : 0 ∈ B) :
    0 ∈ A + B := by
  simpa using Finset.add_mem_add hA hB

private theorem zero_of_max_zero {A : Finset Nat} (hA : 0 ∈ A)
    (h : A.max' ⟨0, hA⟩ = 0) : A = 0 := by
  ext a
  rw [Finset.mem_zero]
  exact ⟨fun ha => Nat.eq_zero_of_le_zero (h ▸ A.le_max' a ha), fun ha => ha ▸ hA⟩

private theorem max_add_eq {A B : Finset Nat} (hA : 0 ∈ A) (hB : 0 ∈ B)
    (h : A + B = U) : A.max' ⟨0, hA⟩ + B.max' ⟨0, hB⟩ = 35 := by
  have hm : ∀ x ∈ U, x ≤ 35 := by decide
  have h₁ : A.max' ⟨0, hA⟩ + B.max' ⟨0, hB⟩ ≤ 35 :=
    hm _ (h ▸ Finset.add_mem_add (A.max'_mem _) (B.max'_mem _))
  have h35 : 35 ∈ A + B := h.symm ▸ (show 35 ∈ U by decide)
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp h35
  have h₂ := Nat.add_le_add (A.le_max' a ha) (B.le_max' b hb)
  omega

/-- The smaller summand lies in this envelope when its maximum is `m`. -/
private def leftEnvelope (m : Nat) : Finset Nat :=
  U.filter fun a => a ≤ m ∧ a + (35 - m) ∈ U

/-- The largest possible partner of `A` whose addition produces no point outside `U`. -/
private def maxComplement (A : Finset Nat) : Finset Nat :=
  U.filter fun b => A + {b} ⊆ U

/-- List every nonunit divisor strictly below `U`. -/
private def properDivisors : Finset (Finset Nat) :=
  {q₁, q₃, {0, 1, 3, 4}, q₉, {0, 1, 9, 10}, {0, 3, 9, 12},
    {0, 1, 3, 4, 9, 10, 12, 13}, q₂₂, {0, 1, 22, 23}, {0, 3, 22, 25},
    {0, 1, 3, 4, 22, 23, 25, 26}, p, {0, 9, 22, 31},
    {0, 1, 9, 10, 22, 23, 31, 32}, {0, 3, 9, 12, 22, 25, 31, 34}}

private def divisors : Finset (Finset Nat) := insert 0 (insert U properDivisors)

private def smallMaxima : Finset Nat := U.filter fun m => 0 < m ∧ m + m ≤ 35

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem check_pairs :
    ∀ m ∈ smallMaxima, ∀ A ∈ (leftEnvelope m).powerset,
      0 ∈ A → m ∈ A → A + maxComplement A = U →
      ∀ B ∈ (maxComplement A).powerset, 0 ∈ B → 35 - m ∈ B →
        A + B = U → A ∈ properDivisors ∧ B ∈ properDivisors := by
  decide

private theorem proper_pair_ordered {A B : Finset Nat} (hA : 0 ∈ A) (hB : 0 ∈ B)
    (hAn : A ≠ 0) (h : A + B = U) (hle : A.max' ⟨0, hA⟩ ≤ B.max' ⟨0, hB⟩) :
    A ∈ properDivisors ∧ B ∈ properDivisors := by
  let m := A.max' ⟨0, hA⟩
  let n := B.max' ⟨0, hB⟩
  have hm : m ∈ A := A.max'_mem _
  have hn : n ∈ B := B.max'_mem _
  have hmn : m + n = 35 := max_add_eq hA hB h
  have hn' : 35 - m = n := by omega
  have hpos : 0 < m := Nat.pos_of_ne_zero fun he => hAn (zero_of_max_zero hA he)
  have hAU : A ⊆ U := h ▸ fin_subset_add_left hB
  have hBU : B ⊆ U := h ▸ fin_subset_add_right hA
  have hsmall : m ∈ smallMaxima := by
    change m ∈ U.filter _
    exact Finset.mem_filter.mpr ⟨hAU hm, hpos, by omega⟩
  have hleft : A ∈ (leftEnvelope m).powerset := by
    refine Finset.mem_powerset.mpr fun a ha => Finset.mem_filter.mpr ⟨hAU ha, ?_⟩
    exact ⟨A.le_max' a ha, hn'.symm ▸ (h ▸ Finset.add_mem_add ha hn)⟩
  have hright : B ⊆ maxComplement A := by
    refine fun b hb => Finset.mem_filter.mpr ⟨hBU hb, ?_⟩
    rw [← h]
    exact Finset.add_subset_add (fun _ ha => ha) (Finset.singleton_subset_iff.mpr hb)
  have hmax : A + maxComplement A = U := by
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
      exact (Finset.mem_filter.mp hb).2 (Finset.add_mem_add ha (Finset.mem_singleton_self b))
    · rw [← h]
      exact Finset.add_subset_add (fun _ ha => ha) hright
  exact check_pairs m hsmall A hleft hA hm hmax B (Finset.mem_powerset.mpr hright)
    hB (hn' ▸ hn) h

private theorem mem_properDivisors {A B : Finset Nat} (hA : 0 ∈ A) (hB : 0 ∈ B)
    (hAn : A ≠ 0) (hBn : B ≠ 0) (h : A + B = U) :
    A ∈ properDivisors ∧ B ∈ properDivisors := by
  rcases le_total (A.max' ⟨0, hA⟩) (B.max' ⟨0, hB⟩) with hle | hle
  · exact proper_pair_ordered hA hB hAn h hle
  · exact (proper_pair_ordered hB hA hBn ((add_comm B A).trans h) hle).symm

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem check_divisors :
    ∀ A ∈ divisors, 0 ∈ A ∧ ∃ B ∈ divisors, 0 ∈ B ∧ A + B = U := by
  decide

private theorem mem_divisors_iff {A : Finset Nat} : A ∈ divisors ↔ Divides A U := by
  constructor
  · intro h
    obtain ⟨hA, B, _, hB, h⟩ := check_divisors A h
    exact ⟨hA, B, hB, h⟩
  · rintro ⟨hA, B, hB, h⟩
    by_cases hAn : A = 0
    · simp [divisors, hAn]
    by_cases hBn : B = 0
    · have hAU : A = U := by simpa [hBn] using h
      simp [divisors, hAU]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (mem_properDivisors hA hB hAn hBn h).1)

private theorem divides_trans {A B C : Finset Nat} :
    Divides A B → Divides B C → Divides A C := by
  rintro ⟨hA, D, hD, rfl⟩ ⟨_, E, hE, rfl⟩
  exact ⟨hA, D + E, zero_mem_add hD hE, (add_assoc A D E).symm⟩

private def atoms : Finset (Finset Nat) := {q₁, q₃, q₉, q₂₂, p}

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem check_atom_products :
    ∀ T ∈ atoms, 0 ∈ T ∧ T ≠ 0 ∧
      ∀ A ∈ divisors, ∀ B ∈ divisors, A + B = T → A = 0 ∨ B = 0 := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem check_nonatom_divisors :
    ∀ T ∈ divisors, T ≠ 0 → T ∉ atoms →
      ∃ A ∈ divisors, ∃ B ∈ divisors, A ≠ 0 ∧ B ≠ 0 ∧ A + B = T := by
  decide

private theorem isAtom_of_mem_atoms {A : Finset Nat} (h : A ∈ atoms) : IsAtom A := by
  obtain ⟨h₀, hne, hh⟩ := check_atom_products A h
  have hd : Divides A U := mem_divisors_iff.mp
    ((show atoms ⊆ divisors by decide) h)
  refine ⟨h₀, hne, fun B C hB hC hsum => ?_⟩
  have hdB : Divides B A := ⟨hB, C, hC, hsum⟩
  have hdC : Divides C A := ⟨hC, B, hB, (add_comm C B).trans hsum⟩
  exact hh B (mem_divisors_iff.mpr (divides_trans hdB hd))
    C (mem_divisors_iff.mpr (divides_trans hdC hd)) hsum

private theorem mem_atoms_of_isAtom {A : Finset Nat} (hd : Divides A U) (h : IsAtom A) :
    A ∈ atoms := by
  by_contra hnot
  obtain ⟨B, hB, C, hC, hBn, hCn, hsum⟩ :=
    check_nonatom_divisors A (mem_divisors_iff.mpr hd) h.2.1 hnot
  exact (h.2.2 B C (mem_divisors_iff.mp hB).1 (mem_divisors_iff.mp hC).1 hsum).elim hBn hCn

private theorem two_factorization : q₉ + p = U := by decide

private theorem four_factorization : q₁ + q₃ + q₉ + q₂₂ = U := by decide

/-- Lengths of factorizations into atoms, with repetitions allowed. -/
private def HasLength (T : Finset Nat) (n : Nat) : Prop :=
  ∃ L : List (Finset Nat), (∀ A ∈ L, IsAtom A) ∧ L.sum = T ∧ L.length = n

private def lengthOptions (T : Finset Nat) : Finset Nat :=
  if T = U then {2, 4}
  else if T = p then {1}
  else if T.card = 8 then {3}
  else if T.card = 4 then {2}
  else if T.card = 2 then {1}
  else {0}

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
private theorem check_length_step :
    ∀ A ∈ atoms, ∀ B ∈ divisors, A + B ∈ divisors →
      ∀ n ∈ lengthOptions B, n + 1 ∈ lengthOptions (A + B) := by
  decide

private theorem length_mem_options (L : List (Finset Nat))
    (h : ∀ A ∈ L, IsAtom A) (hd : Divides L.sum U) :
    L.length ∈ lengthOptions L.sum := by
  induction L with
  | nil =>
    change 0 ∈ lengthOptions (0 : Finset Nat)
    decide
  | cons A L ih =>
    have hA : IsAtom A := h A (by simp)
    have hL : ∀ B ∈ L, IsAtom B := fun B hB => h B (by simp [hB])
    have h0 : 0 ∈ L.sum := fin_zero_mem_sum (fun B hB => (hL B hB).1)
    rw [List.sum_cons] at hd ⊢
    have hdA : Divides A U := divides_trans ⟨hA.1, L.sum, h0, rfl⟩ hd
    have hdL : Divides L.sum U :=
      divides_trans ⟨h0, A, hA.1, add_comm _ _⟩ hd
    exact check_length_step A (mem_atoms_of_isAtom hdA hA) L.sum
      (mem_divisors_iff.mpr hdL) (mem_divisors_iff.mpr hd) L.length (ih hL hdL)

private theorem hasLength_U_iff (n : Nat) : HasLength U n ↔ n = 2 ∨ n = 4 := by
  constructor
  · rintro ⟨L, h, hsum, rfl⟩
    have hd : Divides L.sum U := ⟨fin_zero_mem_sum (fun B hB => (h B hB).1), 0, by simp, by simpa using hsum⟩
    have hc := length_mem_options L h hd
    rw [hsum] at hc
    simpa [lengthOptions] using hc
  · rintro (rfl | rfl)
    · refine ⟨[q₉, p], ?_, by simpa using two_factorization, rfl⟩
      intro A h
      apply isAtom_of_mem_atoms
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> decide
    · refine ⟨[q₁, q₃, q₉, q₂₂], ?_, ?_, rfl⟩
      · intro A h
        apply isAtom_of_mem_atoms
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl <;> decide
      · simpa only [List.sum_cons, List.sum_nil, add_zero, add_assoc] using four_factorization

private theorem witness_lengths (n : ℕ) :
    n ∈ lengths (ordinary 71) (lift 71 U) ↔ n = 2 ∨ n = 4 := by
  have hB : ∀ a ∈ U, 2 * a < 71 := by decide
  have hZ : 0 ∈ U := by decide
  have h := factorization_length_iff hB hZ n
  rw [← hasLength_U_iff]
  constructor
  · rintro ⟨L, hlen, hsum, hL⟩
    obtain ⟨F, hlenF, hirrF, hsumF⟩ := h.mp ⟨L, hlen, hL, hsum⟩
    exact ⟨F, fun B hB => finIrreducible_iff_atom.mp (hirrF B hB), hsumF, hlenF⟩
  · rintro ⟨F, hatomF, hsumF, hlenF⟩
    obtain ⟨L, hlen, hL, hsum⟩ :=
      h.mpr ⟨F, hlenF, fun B hB => finIrreducible_iff_atom.mpr (hatomF B hB), hsumF⟩
    exact ⟨L, hlen, hsum, hL⟩

/-- Adjoining the tail at 71 to `U` gives a normalized ideal with length set `{2, 4}`. -/
theorem result : ¬ claim := by
  intro h
  have hI : Normalized (ordinary 71) (lift 71 U) := lift_normalized (by decide)
  have hgap := h (ordinary 71) (ordinary_cofinite 71) (lift 71 U) hI 2 3 4
    ((witness_lengths 2).mpr (Or.inl rfl)) ((witness_lengths 4).mpr (Or.inr rfl))
    (by decide) (by decide)
  exact (by decide : ¬ ((3 : ℕ) = 2 ∨ 3 = 4)) ((witness_lengths 3).mp hgap)

end D5.S3.Arith.NumericalSemigroups.CasabellaIdealLengthIntervalRefutation
