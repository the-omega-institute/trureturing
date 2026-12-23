/- GID: D5/S3/Quantum/AURICOmega/Priority/TwoControlPriority
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Priority/TwoControlPriority
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Mutual enabling detects all priority cycles in a finite two-coordinate guard table. -/

module

public import Mathlib.Logic.Relation
public import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin

/-! In a finite two-coordinate table, self-enabled rows force every priority
cycle to contain a two-edge obstruction somewhere in the table. -/

namespace D5.S3.Quantum.AURICOmega.Priority.TwoControlPriority

open Relation

/-- The rule used at row `i` must precede the competing rule at row `j`
when the source exponents of `i` meet both thresholds of `j`. -/
@[expose] public def precedes {ι : Type*} (source guard : ι → ℕ × ℕ) (i j : ι) : Prop :=
  i ≠ j ∧ (guard j).1 ≤ (source i).1 ∧ (guard j).2 ≤ (source i).2

private def restrict {ι : Type*} (s : Finset ι) (R : ι → ι → Prop) (i j : ι) : Prop :=
  i ∈ s ∧ j ∈ s ∧ R i j

/-- Removing an irreflexive vertex preserves a cycle if every two-edge passage
through the removed vertex can be shortened to a remaining edge. -/
private theorem cycle_after_removing {ι : Type*} {R S : ι → ι → Prop} {r : ι}
    (irr : ¬ R r r)
    (keep : ∀ {a b}, a ≠ r → b ≠ r → R a b → S a b)
    (skip : ∀ {a b}, R a r → R r b → S a b)
    {i : ι} (cycle : TransGen R i i) : ∃ j, TransGen S j j := by
  classical
  have shorten {a b : ι} (p : TransGen R a b) :
      a ≠ r → (b ≠ r ∧ TransGen S a b) ∨
        (b = r ∧ ∃ c, c ≠ r ∧ ReflTransGen S a c ∧ R c r) := by
    induction p with
    | @single b hab =>
      intro ha
      by_cases hb : b = r
      · subst b
        exact Or.inr ⟨rfl, a, ha, .refl, hab⟩
      · exact Or.inl ⟨hb, .single (keep ha hb hab)⟩
    | @tail b c _ hbc ih =>
      intro ha
      rcases ih ha with ⟨hb, hab⟩ | ⟨hbr, d, _, had, hdr⟩
      · by_cases hc : c = r
        · subst c
          exact Or.inr ⟨rfl, b, hb, hab.to_reflTransGen, hbc⟩
        · exact Or.inl ⟨hc, hab.tail (keep hb hc hbc)⟩
      · rw [hbr] at hbc
        have hc : c ≠ r := by
          intro e
          rw [e] at hbc
          exact irr hbc
        exact Or.inl ⟨hc, TransGen.tail' had (skip hdr hbc)⟩
  by_cases hi : i = r
  · subst i
    obtain ⟨b, hrb, p⟩ := TransGen.head'_iff.mp cycle
    have hb : b ≠ r := by
      intro e
      subst b
      exact irr hrb
    rcases p.cases_tail with e | ⟨c, hbc, hcr⟩
    · exact (hb e.symm).elim
    · rcases shorten (TransGen.tail' hbc hcr) hb with ⟨contra, _⟩ | ⟨_, d, _, hbd, hdr⟩
      · exact (contra rfl).elim
      · exact ⟨b, TransGen.tail' hbd (skip hdr hrb)⟩
  · rcases shorten cycle hi with ⟨_, p⟩ | ⟨e, _⟩
    · exact ⟨i, p⟩
    · exact (hi e).elim

/-- For a finite table with two valuation coordinates and self-enabled rules,
checking for mutual enabling is sufficient to detect every priority cycle. -/
public theorem acyclic_iff_no_mutual {ι : Type*} [Finite ι]
    (source guard : ι → ℕ × ℕ)
    (self : ∀ i, (guard i).1 ≤ (source i).1 ∧ (guard i).2 ≤ (source i).2) :
    (∀ i, ¬ TransGen (precedes source guard) i i) ↔
      (∀ i j, precedes source guard i j → ¬ precedes source guard j i) := by
  classical
  constructor
  · intro acyclic i j hij hji
    exact acyclic i ((TransGen.single hij).tail hji)
  · intro noMutual
    letI := Fintype.ofFinite ι
    let R := precedes source guard
    have acyclicIn (s : Finset ι) : ∀ i, ¬ TransGen (restrict s R) i i := by
      refine s.strongInductionOn ?_
      intro t ih i cycle
      obtain ⟨_, edge, _⟩ := TransGen.head'_iff.mp cycle
      obtain ⟨r, hr, least⟩ := t.exists_min_image (fun j => (source j).1) ⟨i, edge.1⟩
      have keep {a b} (ha : a ≠ r) (hb : b ≠ r) (h : restrict t R a b) :
          restrict (t.erase r) R a b :=
        ⟨Finset.mem_erase.mpr ⟨ha, h.1⟩, Finset.mem_erase.mpr ⟨hb, h.2.1⟩, h.2.2⟩
      have skip {a b} (har : restrict t R a r) (hrb : restrict t R r b) :
          restrict (t.erase r) R a b := by
        obtain ⟨ha, _, har⟩ := har
        obtain ⟨_, hb, hrb⟩ := hrb
        have hab : a ≠ b := by
          intro e
          subst b
          exact noMutual r a hrb har
        have hbFirst : (guard r).1 ≤ (source b).1 := (self r).1.trans (least b hb)
        have hbSecond : (source b).2 < (guard r).2 := lt_of_not_ge (fun h =>
          noMutual r b hrb ⟨hrb.1.symm, hbFirst, h⟩)
        exact ⟨Finset.mem_erase.mpr ⟨har.1, ha⟩,
          Finset.mem_erase.mpr ⟨hrb.1.symm, hb⟩, hab,
          hrb.2.1.trans (least a ha), (self b).2.trans (hbSecond.le.trans har.2.2)⟩
      have irr : ¬ restrict t R r r := fun h => h.2.2.1 rfl
      obtain ⟨j, smaller⟩ := cycle_after_removing irr keep skip cycle
      exact ih (t.erase r) (Finset.erase_ssubset hr) j smaller
    intro i cycle
    apply acyclicIn Finset.univ i
    have includeInUniv : R ≤ restrict Finset.univ R :=
      fun a b h => ⟨Finset.mem_univ a, Finset.mem_univ b, h⟩
    exact TransGen.mono includeInUniv i i cycle

end D5.S3.Quantum.AURICOmega.Priority.TwoControlPriority
