/- GID: D5/S3/Combinatorics/AdditiveTripleSpectrum/CollisionCount
   generality: G
   mirror-B: D5/B/S3/Combinatorics/AdditiveTripleSpectrum/CollisionCount
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Combinatorics.Enumerative.InclusionExclusion]
   utility: none
   digest: Ranks of difference rows determine the exact number of linear maps realizing a prescribed equality partition. -/

import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Order.Setoid.Basic

/-! # Counting realizations of a difference partition

A finite family of template differences is indexed by any finite type.
For a proposed partition, each block imposes difference rows that must vanish.
Distinct block representatives impose extra rows that must stay nonzero.
Counting after forcing any subset of those extra rows to vanish reduces to a
quotient dimension, so inclusion–exclusion gives the exact count from ranks.
-/

namespace D5.S3.Combinatorics.AdditiveTripleSpectrum

noncomputable section

open scoped BigOperators

variable {E : Type*} [AddCommGroup E] [Module (ZMod 3) E]

/-- The number of maps killing a set of equality rows is determined by the rank
of their span. -/
theorem natCard_annihilatingRows [Module.Finite (ZMod 3) E] (n : ℕ) (rows : Set E) :
    Nat.card {f : E →ₗ[ZMod 3] (Fin n → ZMod 3) // ∀ r ∈ rows, f r = 0} =
      3 ^ (n * (Module.finrank (ZMod 3) E -
        Module.finrank (ZMod 3) (Submodule.span (ZMod 3) rows))) := by
  let L := Submodule.span (ZMod 3) rows
  let e :
      {f : E →ₗ[ZMod 3] (Fin n → ZMod 3) // ∀ r ∈ rows, f r = 0} ≃
        ((E ⧸ L) →ₗ[ZMod 3] (Fin n → ZMod 3)) :=
    { toFun := fun f => L.liftQ f.1 (Submodule.span_le.mpr f.2)
      invFun := fun g => ⟨g.comp L.mkQ, fun r hr => by
        have hz : L.mkQ r = 0 := (Submodule.Quotient.mk_eq_zero L).2
          (Submodule.subset_span hr)
        simp [hz]⟩
      left_inv := fun f => Subtype.ext (L.liftQ_mkQ f.1 _)
      right_inv := fun g => by
        apply LinearMap.ext
        intro x
        obtain ⟨r, rfl⟩ := L.mkQ_surjective x
        rfl }
  have hdim : Module.finrank (ZMod 3) (E ⧸ L) =
      Module.finrank (ZMod 3) E - Module.finrank (ZMod 3) L := by
    rw [← L.finrank_quotient_add_finrank, Nat.add_sub_cancel]
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := ZMod 3),
    Module.finrank_linearMap (ZMod 3) (ZMod 3), Module.finrank_pi, Fintype.card_fin,
    Nat.card_zmod, mul_comm, hdim]

private theorem finite_collisionMaps [Module.Finite (ZMod 3) E] (n : ℕ) :
    Finite (E →ₗ[ZMod 3] (Fin n → ZMod 3)) := by
  refine (Nat.card_pos_iff.mp ?_).2
  rw [Module.natCard_eq_pow_finrank (K := ZMod 3), Nat.card_zmod]
  exact pow_pos (by decide) _

/-- Inclusion–exclusion for linear maps satisfying fixed equality rows and a
finite family of nonvanishing rows. Each summand uses only the rank of the
span of the fixed rows and the selected extra rows. -/
theorem natCard_annihilatingRows_avoiding [Module.Finite (ZMod 3) E]
    {β : Type*} (n : ℕ) (rows : Set E) (pairs : Finset β) (collisionRow : β → E) :
    (Nat.card {f : E →ₗ[ZMod 3] (Fin n → ZMod 3) //
       (∀ r ∈ rows, f r = 0) ∧ ∀ b ∈ pairs, f (collisionRow b) ≠ 0} : ℤ) =
      ∑ s ∈ pairs.powerset, (-1 : ℤ) ^ s.card *
        (3 : ℤ) ^ (n * (Module.finrank (ZMod 3) E -
          Module.finrank (ZMod 3) (Submodule.span (ZMod 3)
            (rows ∪ collisionRow '' (s : Set β))))) := by
  classical
  let : Finite (E →ₗ[ZMod 3] (Fin n → ZMod 3)) := finite_collisionMaps n
  let Allowed := {f : E →ₗ[ZMod 3] (Fin n → ZMod 3) // ∀ r ∈ rows, f r = 0}
  let : Fintype Allowed := Fintype.ofFinite _
  let bad (b : β) : Finset Allowed := Finset.univ.filter fun f => f.1 (collisionRow b) = 0
  have hAvoid :
      (pairs.inf fun b => (bad b)ᶜ).card =
        Nat.card {f : E →ₗ[ZMod 3] (Fin n → ZMod 3) //
          (∀ r ∈ rows, f r = 0) ∧ ∀ b ∈ pairs, f (collisionRow b) ≠ 0} := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    exact
      { toFun := fun f => ⟨f.1.1, f.1.2, by
          simpa only [Finset.mem_inf, Finset.mem_compl, bad, Finset.mem_filter,
            Finset.mem_univ, true_and] using f.2⟩
        invFun := fun f => ⟨⟨f.1, f.2.1⟩, by
          simpa only [Finset.mem_inf, Finset.mem_compl, bad, Finset.mem_filter,
            Finset.mem_univ, true_and] using f.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hForce (s : Finset β) :
      (s.inf bad).card =
        3 ^ (n * (Module.finrank (ZMod 3) E -
          Module.finrank (ZMod 3) (Submodule.span (ZMod 3)
            (rows ∪ collisionRow '' (s : Set β))))) := by
    rw [← natCard_annihilatingRows n, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    exact
      { toFun := fun f => ⟨f.1.1, by
          intro r hr
          rcases hr with hr | ⟨b, hb, rfl⟩
          · exact f.1.2 r hr
          · simpa [bad] using Finset.mem_inf.mp f.2 b hb⟩
        invFun := fun f => ⟨⟨f.1, fun r hr => f.2 r (Or.inl hr)⟩, by
          apply Finset.mem_inf.mpr
          intro b hb
          simpa [bad] using f.2 (collisionRow b) (Or.inr ⟨b, hb, rfl⟩)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [← hAvoid, Finset.inclusion_exclusion_card_inf_compl pairs bad]
  simp only [hForce, Nat.cast_pow, Nat.cast_ofNat]

variable {ι : Type*}

/-- The proposed partition agrees with the fibers of the linear map on the
indexed points. In the flat template, use the subtype of differences as the
index type and its inclusion as the point family. -/
def EqualityPattern (points : ι → E) (π : Setoid ι) {n : ℕ}
    (f : E →ₗ[ZMod 3] (Fin n → ZMod 3)) : Prop :=
  ∀ i j, f (points i) = f (points j) ↔ π.r i j

private def patternEqRows (points : ι → E) (π : Setoid ι) : Set E :=
  {r | ∃ i j, π.r i j ∧ points i - points j = r}

private def patternBlockPairs [Finite ι] (π : Setoid ι) :
    Finset (Quotient π × Quotient π) := by
  classical
  letI := Fintype.ofFinite (Quotient π)
  exact Finset.univ.offDiag

private theorem mem_patternBlockPairs [Finite ι] (π : Setoid ι)
    (b : Quotient π × Quotient π) : b ∈ patternBlockPairs π ↔ b.1 ≠ b.2 := by
  classical
  unfold patternBlockPairs
  simp [Finset.mem_offDiag]

private def patternCollisionRow (points : ι → E) {π : Setoid ι}
    (b : Quotient π × Quotient π) : E :=
  points b.1.out - points b.2.out

/-- The signed rank formula for a proposed partition. The sum ranges over
subsets of the ordered pairs of distinct blocks. Opposite orientations
describe the same equality event and inclusion–exclusion allows this. -/
def patternRankCount [Finite ι] (n : ℕ) (points : ι → E) (π : Setoid ι) : ℤ :=
  ∑ s ∈ (patternBlockPairs π).powerset, (-1 : ℤ) ^ s.card *
    (3 : ℤ) ^ (n * (Module.finrank (ZMod 3) E -
      Module.finrank (ZMod 3) (Submodule.span (ZMod 3)
        (patternEqRows points π ∪ patternCollisionRow points (π := π) '' (s : Set _)))))

private theorem equalityPattern_iff_rows [Finite ι] (points : ι → E) (π : Setoid ι)
    {n : ℕ} (f : E →ₗ[ZMod 3] (Fin n → ZMod 3)) :
    EqualityPattern points π f ↔
      (∀ r ∈ patternEqRows points π, f r = 0) ∧
        ∀ b ∈ patternBlockPairs π, f (patternCollisionRow points b) ≠ 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro _ ⟨i, j, hij, rfl⟩
      rw [map_sub, sub_eq_zero]
      exact (h i j).2 hij
    · intro b hb hzero
      apply (mem_patternBlockPairs π b).mp hb
      apply Quotient.out_equiv_out.mp
      apply (h b.1.out b.2.out).mp
      simpa only [patternCollisionRow, map_sub, sub_eq_zero] using hzero
  · rintro ⟨hEq, hNe⟩ i j
    have hWithin {u v : ι} (h : π.r u v) : f (points u) = f (points v) := by
      simpa only [map_sub, sub_eq_zero] using hEq _ ⟨u, v, h, rfl⟩
    refine ⟨?_, fun h => hWithin h⟩
    intro hij
    by_contra h
    let u : Quotient π := Quotient.mk π i
    let v : Quotient π := Quotient.mk π j
    have huv : u ≠ v := fun huv => h (Quotient.exact huv)
    apply hNe (u, v) ((mem_patternBlockPairs π (u, v)).2 huv)
    rw [patternCollisionRow, map_sub, sub_eq_zero]
    exact (hWithin (Quotient.mk_out i)).trans (hij.trans (hWithin (Quotient.mk_out j)).symm)

/-- The intrinsic formula counts exactly the maps inducing the proposed
partition on the indexed differences. -/
theorem natCard_equalityPattern [Finite ι] [Module.Finite (ZMod 3) E]
    (n : ℕ) (points : ι → E) (π : Setoid ι) :
    (Nat.card {f : E →ₗ[ZMod 3] (Fin n → ZMod 3) // EqualityPattern points π f} : ℤ) =
      patternRankCount n points π := by
  unfold patternRankCount
  rw [← natCard_annihilatingRows_avoiding n (patternEqRows points π) (patternBlockPairs π)]
  exact congrArg (fun k : ℕ => (k : ℤ))
    (Nat.card_congr (Equiv.subtypeEquivRight fun f => equalityPattern_iff_rows points π f))

/-- Positivity of the rank count is equivalent to feasibility of the
prescribed partition. -/
theorem patternRankCount_pos_iff [Finite ι] [Module.Finite (ZMod 3) E]
    (n : ℕ) (points : ι → E) (π : Setoid ι) :
    0 < patternRankCount n points π ↔
      ∃ f : E →ₗ[ZMod 3] (Fin n → ZMod 3), EqualityPattern points π f := by
  let : Finite (E →ₗ[ZMod 3] (Fin n → ZMod 3)) := finite_collisionMaps n
  rw [← natCard_equalityPattern, Int.natCast_pos, Nat.card_pos_iff]
  exact ⟨fun ⟨⟨⟨f, hf⟩⟩, _⟩ => ⟨f, hf⟩, fun ⟨f, hf⟩ => ⟨⟨⟨f, hf⟩⟩, inferInstance⟩⟩

end

end D5.S3.Combinatorics.AdditiveTripleSpectrum
