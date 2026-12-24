/- GID: D5/S0/Diagonal/Lawvere/UniversalDiagonalTable
   generality: G
   mirror-B: D5/B/S0/Diagonal/Lawvere/UniversalDiagonalTable
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One table catches every self-map with a fixed point exactly when its codes surject onto those maps. -/

import D5.S0.Diagonal.EscapeCount
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

universe u v

namespace D5.S0.Diagonal.Lawvere.UniversalDiagonalTable

open EscapeCount

/-- Some table on the codes `A` has, for every self-map `σ` of `B` with a fixed point, a row equal
to `σ` applied to the diagonal, if and only if `A` surjects onto the self-maps with a fixed point.
No finiteness or nonemptiness is assumed. -/
theorem exists_universal_table_iff_surjection {A : Type u} {B : Type v} :
    (∃ T : A → A → B, ∀ σ : B → B, (∃ y, σ y = y) → ∃ p, ∀ a, T p a = σ (T a a)) ↔
      ∃ f : A → {σ : B → B // ∃ y, σ y = y}, Function.Surjective f := by
  classical
  constructor
  · rintro ⟨T, hT⟩
    -- The constant maps force the diagonal to take every value.
    have hdiag : ∀ y, ∃ p, T p p = y := fun y => by
      obtain ⟨p, hp⟩ := hT (fun _ => y) ⟨y, rfl⟩
      exact ⟨p, hp p⟩
    -- Hence one row serves at most one map.
    have hrow : ∀ (p : A) (σ τ : B → B), (∀ a, T p a = σ (T a a)) →
        (∀ a, T p a = τ (T a a)) → σ = τ := by
      intro p σ τ hσ hτ
      funext y
      obtain ⟨a, rfl⟩ := hdiag y
      rw [← hσ a, hτ a]
    refine ⟨fun p => if h : ∃ σ : B → B, ∀ a, T p a = σ (T a a) then
        ⟨h.choose, T p p, diagonal_landing_fixed (funext h.choose_spec)⟩
      else ⟨id, T p p, rfl⟩, ?_⟩
    rintro ⟨σ, hσ⟩
    obtain ⟨p, hp⟩ := hT σ hσ
    have h : ∃ τ : B → B, ∀ a, T p a = τ (T a a) := ⟨σ, hp⟩
    refine ⟨p, Subtype.ext ?_⟩
    simpa only [dite_eq_left h] using hrow p h.choose σ h.choose_spec hp
  · rintro ⟨f, hf⟩
    refine ⟨fun p a => (f p).1 (f a).2.choose, fun σ hσ => ?_⟩
    obtain ⟨p, hp⟩ := hf ⟨σ, hσ⟩
    refine ⟨p, fun a => ?_⟩
    change (f p).1 _ = σ ((f a).1 _)
    rw [hp, (f a).2.choose_spec]

/-- Among the `b ^ b` self-maps of a finite set, `(b - 1) ^ b` move every point. -/
private theorem card_with_fixed_point {B : Type v} [Fintype B] [DecidableEq B] :
    Fintype.card {σ : B → B // ∃ y, σ y = y} =
      Fintype.card B ^ Fintype.card B - (Fintype.card B - 1) ^ Fintype.card B := by
  have hfree : Fintype.card {σ : B → B // ¬ ∃ y, σ y = y} =
      (Fintype.card B - 1) ^ Fintype.card B := by
    have e : {σ : B → B // ¬ ∃ y, σ y = y} ≃ ((y : B) → {z : B // z ≠ y}) :=
      (Equiv.subtypeEquivRight fun σ => not_exists).trans
        (Equiv.subtypePiEquivPi (p := fun y z : B => z ≠ y))
    rw [Fintype.card_congr e, Fintype.card_pi]
    simp [Fintype.card_subtype_compl]
  rw [← hfree, Fintype.card_subtype_compl, Fintype.card_fun]
  exact (Nat.sub_sub_self ((Fintype.card_subtype_le _).trans_eq Fintype.card_fun)).symm

/-- For a finite nonempty set of `b` values, a table catching every self-map with a fixed point
exists on the codes `A` if and only if `A` has at least `b ^ b - (b - 1) ^ b` elements. The code
set may be empty, finite or infinite. -/
theorem exists_universal_table_iff_card_le {A : Type u} {B : Type v} [Finite B] [Nonempty B] :
    (∃ T : A → A → B, ∀ σ : B → B, (∃ y, σ y = y) → ∃ p, ∀ a, T p a = σ (T a a)) ↔
      ((Nat.card B ^ Nat.card B - (Nat.card B - 1) ^ Nat.card B : ℕ) : ℕ∞) ≤ ENat.card A := by
  classical
  have := Fintype.ofFinite B
  have : Nonempty {σ : B → B // ∃ y, σ y = y} := ⟨⟨id, Classical.arbitrary B, rfl⟩⟩
  rw [exists_universal_table_iff_surjection, Nat.card_eq_fintype_card, ← card_with_fixed_point,
    ← ENat.card_eq_coe_fintype_card]
  constructor
  · rintro ⟨f, hf⟩
    exact ENat.card_le_card_of_injective (Function.injective_surjInv hf)
  · intro h
    obtain ⟨g⟩ : Nonempty ({σ : B → B // ∃ y, σ y = y} ↪ A) := by
      cases finite_or_infinite A with
      | inl _ =>
        have := Fintype.ofFinite A
        rw [ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card, Nat.cast_le] at h
        exact Function.Embedding.nonempty_of_card_le h
      | inr _ =>
        exact ⟨((Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding).trans
          (Infinite.natEmbedding A)⟩
    exact ⟨Function.invFun g, Function.invFun_surjective g.injective⟩

end D5.S0.Diagonal.Lawvere.UniversalDiagonalTable
