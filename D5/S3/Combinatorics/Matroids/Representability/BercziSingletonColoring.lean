/- GID: D5/S3/Combinatorics/Matroids/Representability/BercziSingletonColoring
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Matroids/Representability/BercziSingletonColoring
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Algebra.Field.ZMod]
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Combinatorics/Matroids/Representability/BercziSingletonColoring.claim; result=D5/S3/Combinatorics/Matroids/Representability/BercziSingletonColoring.result; claim=D5/S3/Combinatorics/Matroids/Representability/BercziSingletonColoring.claim
   digest: A rank-six simple binary matroid refutes the singleton-deletion coloring implication. -/

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Bérczi's coherent two-coloring implication for singleton deletions

A rank-six simple binary matroid admits a two-coloring after each of two distinct
singleton deletions. Exhaustive enumeration rules out a common coloring for both deletions.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Matroids.Representability.BercziSingletonColoring

private abbrev V := Fin 6 → ZMod 2

private instance : Std.Commutative Nat.xor := ⟨Nat.xor_comm⟩
private instance : Std.Associative Nat.xor := ⟨Nat.xor_assoc⟩

private def bits (n : ℕ) : V := fun i => if n.testBit i.val then 1 else 0

private theorem bits_xor (a b : ℕ) : bits (Nat.xor a b) = bits a + bits b := by
  funext i
  simp only [bits, Pi.add_apply]
  rw [show (Nat.xor a b).testBit i.val = (a.testBit i.val ^^ b.testBit i.val) from
    Nat.testBit_xor a b i.val]
  cases a.testBit i.val <;> cases b.testBit i.val <;> decide

private theorem bits_sum {ι : Type*} (v : ι → ℕ) (s : Finset ι) :
    bits (s.fold Nat.xor 0 v) = ∑ i ∈ s, bits (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.fold_empty, Finset.sum_empty] using (show bits 0 = 0 by decide)
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, bits_xor, ih, Finset.sum_insert ha]

private theorem bits_eq_zero {n : ℕ} (hn : n < 64) : bits n = 0 ↔ n = 0 := by
  have h : ∀ i : Fin 64, bits i.val = 0 ↔ i.val = 0 := by decide
  exact h ⟨n, hn⟩

private theorem xor_lt {a b : ℕ} (ha : a < 64) (hb : b < 64) : a ^^^ b < 64 := by
  exact Nat.xor_lt_two_pow (n := 6) ha hb

private theorem fold_lt {ι : Type*} (v : ι → ℕ) (hv : ∀ i, v i < 64) (s : Finset ι) :
    s.fold Nat.xor 0 v < 64 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.fold_insert ha]; exact xor_lt (hv a) ih

private def Independent {ι : Type*} {d : ℕ} (v : ι → Fin d → ZMod 2) (s : Finset ι) : Prop :=
  LinearIndependent (ZMod 2) (fun i : s => v i.val)

private def XorIndependent {ι : Type*} (v : ι → ℕ) (s : Finset ι) : Prop :=
  ∀ t ∈ s.powerset, t.Nonempty → t.fold Nat.xor 0 v ≠ 0

private instance {ι : Type*} [DecidableEq ι] (v : ι → ℕ) (s : Finset ι) :
    Decidable (XorIndependent v s) := by
  unfold XorIndependent
  infer_instance

private theorem zmod_two (a : ZMod 2) : a = 0 ∨ a = 1 := by
  exact (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) a

private theorem independent_iff_subset_sum {ι : Type*} (v : ι → V) (s : Finset ι) :
    Independent v s ↔ ∀ t ⊆ s, t.Nonempty → ∑ i ∈ t, v i ≠ 0 := by
  classical
  unfold Independent
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h t hts ht hsum
    let g : ι → ZMod 2 := fun i => if i ∈ t then 1 else 0
    have hcombine : (∑ i : s, g i.val • v i.val) = ∑ i ∈ t, v i := by
      rw [Finset.sum_coe_sort s (fun j => g j • v j)]
      simp only [g, ite_smul, one_smul, zero_smul, ← Finset.sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hi => ⟨hts hi, hi⟩⟩
    obtain ⟨i, hi⟩ := ht
    have hz := h (fun j => g j.val) (hcombine.trans hsum) ⟨i, hts hi⟩
    simp [g, hi] at hz
  · intro h g hg i
    let t' : Finset s := Finset.univ.filter fun j => g j ≠ 0
    let t : Finset ι := t'.map (Function.Embedding.subtype (· ∈ s))
    have hts : t ⊆ s := by
      intro j hj
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hj
      exact k.property
    have hcombine : (∑ j ∈ t, v j) = ∑ j : s, g j • v j.val := by
      rw [Finset.sum_map, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      rcases zmod_two (g j) with hj | hj <;> simp [hj]
    by_contra hi
    have ht : t.Nonempty := ⟨i.val, Finset.mem_map.mpr ⟨i, by simp [t', hi], rfl⟩⟩
    exact h t hts ht (hcombine.trans hg)

private theorem independent_iff_xor {ι : Type*} (v : ι → ℕ) (hv : ∀ i, v i < 64)
    (s : Finset ι) : Independent (bits ∘ v) s ↔ XorIndependent v s := by
  rw [independent_iff_subset_sum]
  simp only [XorIndependent, Finset.mem_powerset, Function.comp_apply, ← bits_sum]
  exact forall_congr' fun t => imp_congr_right fun _ => imp_congr_right fun _ =>
    not_congr (bits_eq_zero (fold_lt v hv t))

section Coloring

variable {E : Type} [Fintype E] [DecidableEq E] {d : ℕ}

private def TwoColorable (v : E → Fin d → ZMod 2) (x : E) : Prop :=
  ∃ s : Finset E, Independent v (s.erase x) ∧ Independent v (sᶜ.erase x)

private def CoherentTwoColorable (v : E → Fin d → ZMod 2) (x y : E) : Prop :=
  ∃ s : Finset E, (Independent v (s.erase x) ∧ Independent v (sᶜ.erase x)) ∧
    Independent v (s.erase y) ∧ Independent v (sᶜ.erase y)

/-- The simple binary case of the two-color implication for distinct singleton deletions. -/
def claim : Prop :=
  ∀ (E : Type) [Fintype E] [DecidableEq E] (d : ℕ) (v : E → Fin d → ZMod 2),
    (∀ e, v e ≠ 0) → Function.Injective v → ∀ x y : E,
    x ≠ y → TwoColorable v x → TwoColorable v y → CoherentTwoColorable v x y

end Coloring

-- Columns use the six least significant bits, with coordinate zero first.
private def labels : Fin 13 → ℕ := ![1, 2, 4, 7, 8, 11, 13, 15, 16, 17, 32, 33, 48]
private def cols : Fin 13 → V := bits ∘ labels
private def x : Fin 13 := 0
private def y : Fin 13 := 7
private theorem labels_lt : ∀ i, labels i < 64 := by decide
private theorem cols_nonzero : ∀ i, cols i ≠ 0 := by decide
private theorem cols_injective : Function.Injective cols := by
  unfold Function.Injective
  decide

private def deleteXLeft : Finset (Fin 13) := {1, 2, 4, 8, 9, 10}
private def deleteXRight : Finset (Fin 13) := {3, 5, 6, 7, 11, 12}
private def deleteYLeft : Finset (Fin 13) := {0, 1, 2, 6, 11, 12}
private def deleteYRight : Finset (Fin 13) := {3, 4, 5, 8, 9, 10}

private theorem fourBases :
    (deleteXLeft.card = 6 ∧ Independent cols deleteXLeft) ∧
    (deleteXRight.card = 6 ∧ Independent cols deleteXRight) ∧
    (deleteYLeft.card = 6 ∧ Independent cols deleteYLeft) ∧
    (deleteYRight.card = 6 ∧ Independent cols deleteYRight) := by
  simp only [cols, independent_iff_xor labels labels_lt]
  decide

private theorem deletionX : TwoColorable cols x := by
  refine ⟨deleteXLeft, ?_⟩
  rw [show deleteXLeft.erase x = deleteXLeft by decide,
    show deleteXLeftᶜ.erase x = deleteXRight by decide]
  exact ⟨fourBases.1.2, fourBases.2.1.2⟩

private theorem deletionY : TwoColorable cols y := by
  refine ⟨deleteYLeft, ?_⟩
  rw [show deleteYLeft.erase y = deleteYLeft by decide,
    show deleteYLeftᶜ.erase y = deleteYRight by decide]
  exact ⟨fourBases.2.2.1.2, fourBases.2.2.2.2⟩

private theorem card_le_six {s : Finset (Fin 13)} (h : Independent cols s) :
    s.card ≤ 6 := by
  simpa [Module.finrank_pi] using h.fintype_card_le_finrank

private theorem erase_card_le (s : Finset (Fin 13)) (z : Fin 13) :
    s.card ≤ (s.erase z).card + 1 := by
  by_cases hz : z ∈ s
  · rw [Finset.card_erase_add_one hz]
  · rw [Finset.erase_eq_of_notMem hz]
    omega

-- In either deletion, the two independent classes have six elements each.
-- The smaller original class must therefore avoid the deleted element.
private theorem smaller_avoids {s : Finset (Fin 13)} {z : Fin 13}
    (h : Independent cols (sᶜ.erase z))
    (hsmall : s.card ≤ 6) : s.card = 6 ∧ z ∉ s := by
  have hcompl : sᶜ.card = 13 - s.card := Finset.card_compl s
  have hlarge := (erase_card_le sᶜ z).trans (Nat.add_le_add_right (card_le_six h) 1)
  refine ⟨by omega, ?_⟩
  intro hz
  have hzc : z ∉ sᶜ := by simpa using hz
  rw [Finset.erase_eq_of_notMem hzc] at h
  have := card_le_six h
  omega

private def remaining : Finset (Fin 13) := (Finset.univ.erase x).erase y

private def candidates : Finset (Finset (Fin 13)) := remaining.powersetCard 6

private def coherentCandidates : Finset (Finset (Fin 13)) :=
  candidates.filter fun s =>
    XorIndependent labels s ∧
    XorIndependent labels (sᶜ.erase x) ∧ XorIndependent labels (sᶜ.erase y)

set_option maxHeartbeats 0 in
-- Kernel reduction exhaustively checks the six-element candidate classes for both deletions.
set_option maxRecDepth 20000 in
private theorem zeroCoherentCandidates : coherentCandidates = ∅ := by decide +kernel

private theorem smaller_impossible {s : Finset (Fin 13)} (hsmall : s.card ≤ 6)
    (hx₁ : Independent cols (s.erase x)) (hx₂ : Independent cols (sᶜ.erase x))
    (hy₂ : Independent cols (sᶜ.erase y)) : False := by
  obtain ⟨hcard, hx⟩ := smaller_avoids hx₂ hsmall
  obtain ⟨_, hy⟩ := smaller_avoids hy₂ hsmall
  rw [Finset.erase_eq_of_notMem hx] at hx₁
  have hs : s ∈ candidates := by
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_, hcard⟩
    intro i hi
    simp only [remaining, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun eq => hy (eq ▸ hi), fun eq => hx (eq ▸ hi)⟩
  have hcoherent : s ∈ coherentCandidates := Finset.mem_filter.mpr
    ⟨hs, (independent_iff_xor labels labels_lt s).mp hx₁,
      (independent_iff_xor labels labels_lt _).mp hx₂,
      (independent_iff_xor labels labels_lt _).mp hy₂⟩
  rw [zeroCoherentCandidates] at hcoherent
  exact Finset.notMem_empty _ hcoherent

private theorem noCoherentColoring : ¬ CoherentTwoColorable cols x y := by
  rintro ⟨s, ⟨hx₁, hx₂⟩, hy₁, hy₂⟩
  by_cases hs : s.card ≤ 6
  · exact smaller_impossible hs hx₁ hx₂ hy₂
  · have hcompl : sᶜ.card = 13 - s.card := Finset.card_compl s
    exact smaller_impossible (s := sᶜ) (by omega) hx₂ (by simpa using hx₁)
      (by simpa using hy₁)

/-- A rank-six simple binary representation rules out coherent two-coloring. -/
theorem result : ¬ claim := by
  intro h
  exact noCoherentColoring (h (Fin 13) 6 cols cols_nonzero cols_injective x y (by decide)
    deletionX deletionY)

end D5.S3.Combinatorics.Matroids.Representability.BercziSingletonColoring
