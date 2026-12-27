/- GID: D5/S1/Dynamics/Symbolic/SubshiftConjugacy
   generality: G
   mirror-B: D5/B/S1/Dynamics/Symbolic/SubshiftConjugacy
   mirror-E: none(waiver:no external mirror)
   anchors: []
   utility: none
   digest: Letterwise conjugacies of two-sided subshifts and their equal periodic-point counts. -/

import D5.S1.Dynamics.Symbolic.AlphabetFactor
import Mathlib.Data.Set.Card
import Mathlib.Dynamics.SymbolicDynamics.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Conjugacy of two-sided subshifts

Two subshifts `S ⊆ X^ℤ` and `T ⊆ Y^ℤ` are conjugate if some homeomorphism `S ≃ T` commutes with the
shift by one place.

* `exists_homeomorph_of_letter`: over a compact alphabet, a continuous letter map that induces a
  bijection `S → T` induces a conjugacy.
* `encard_periodic_of_conjugate`: conjugate subshifts have equally many points of every period.
-/

set_option autoImplicit false

namespace D5.S1.Dynamics.Symbolic.SubshiftConjugacy

open Set SymbolicDynamics SymbolicDynamics.FullShift
open D5.S1.Dynamics.Symbolic.AlphabetFactor

/-- Two two-sided subshifts are conjugate if some homeomorphism between them commutes with the
shift by one place. -/
def Conjugate {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (S : Subshift X ℤ)
    (T : Subshift Y ℤ) : Prop :=
  ∃ e : S.carrier ≃ₜ T.carrier, ∀ x : S.carrier,
    (e ⟨shift 1 (x : ℤ → X), S.mapsTo 1 x.2⟩ : ℤ → Y) = shift 1 (e x : ℤ → Y)

/-- **Letterwise conjugacies.** Over a compact alphabet, a continuous letter map `φ` whose action
`x ↦ (φ ∘ x)` maps `S` bijectively onto `T` is a homeomorphism `S ≃ T` that commutes with the
shift. -/
theorem exists_homeomorph_of_letter {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] {S : Subshift X ℤ} {T : Subshift Y ℤ} {φ : X → Y}
    (hφ : Continuous φ) (h : BijOn (fun x k => φ (x k)) S.carrier T.carrier) :
    ∃ e : S.carrier ≃ₜ T.carrier, (∀ x k, (e x : ℤ → Y) k = φ ((x : ℤ → X) k)) ∧
      ∀ x : S.carrier,
        (e ⟨shift 1 (x : ℤ → X), S.mapsTo 1 x.2⟩ : ℤ → Y) = shift 1 (e x : ℤ → Y) := by
  have : CompactSpace S.carrier := isCompact_iff_compactSpace.1 S.isClosed.isCompact
  let f : S.carrier → T.carrier := h.mapsTo.restrict _ _ _
  have hf : Continuous f :=
    ((continuous_alphabetMap (G := ℤ) hφ).comp continuous_subtype_val).subtype_mk _
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f h.bijective) hf,
    fun _ _ => rfl, fun _ => funext fun _ => rfl⟩

private theorem shift_natCast_succ {Z : Type*} (m : ℕ) (z : ℤ → Z) :
    shift ((m + 1 : ℕ) : ℤ) z = shift 1 (shift (m : ℤ) z) := by
  push_cast
  rw [shift_add]

private theorem periodic_iff_shift {Z : Type*} (n : ℕ) (z : ℤ → Z) :
    (∀ k, z (k + n) = z k) ↔ shift (n : ℤ) z = z := by
  simp only [funext_iff, shift_apply, add_comm (n : ℤ)]

/-- **Periodic points.** Conjugate subshifts have the same number of points of every period `n`,
that is, of points `x` with `x_{k+n} = x_k` for all `k`. -/
theorem encard_periodic_of_conjugate {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Subshift X ℤ} {T : Subshift Y ℤ} (h : Conjugate S T) (n : ℕ) :
    {x | x ∈ S.carrier ∧ ∀ k, x (k + n) = x k}.encard =
      {y | y ∈ T.carrier ∧ ∀ k, y (k + n) = y k}.encard := by
  obtain ⟨e, he⟩ := h
  have hshift : ∀ m : ℕ, ∀ x : S.carrier,
      (e ⟨shift (m : ℤ) (x : ℤ → X), S.mapsTo m x.2⟩ : ℤ → Y) = shift (m : ℤ) (e x : ℤ → Y) := by
    intro m
    induction m with
    | zero => intro x; simp [shift_zero]
    | succ m ih =>
      intro x
      have h2 : (⟨shift ((m + 1 : ℕ) : ℤ) (x : ℤ → X), S.mapsTo _ x.2⟩ : S.carrier) =
          ⟨shift 1 (shift (m : ℤ) (x : ℤ → X)), S.mapsTo 1 (S.mapsTo m x.2)⟩ :=
        Subtype.ext (shift_natCast_succ _ _)
      rw [h2, shift_natCast_succ, ← ih x]
      exact he ⟨shift (m : ℤ) (x : ℤ → X), S.mapsTo m x.2⟩
  have key : ∀ x : S.carrier, (∀ k, (x : ℤ → X) (k + n) = (x : ℤ → X) k) ↔
      ∀ k, (e x : ℤ → Y) (k + n) = (e x : ℤ → Y) k := by
    intro x
    rw [periodic_iff_shift, periodic_iff_shift, ← hshift]
    constructor
    · intro h
      congr 2
      exact Subtype.ext h
    · intro h
      exact congrArg Subtype.val (e.injective (Subtype.ext h))
  refine Set.encard_congr
    { toFun := fun x => ⟨e ⟨x.1, x.2.1⟩, (e ⟨x.1, x.2.1⟩).2, (key ⟨x.1, x.2.1⟩).1 x.2.2⟩
      invFun := fun y => ⟨e.symm ⟨y.1, y.2.1⟩, (e.symm ⟨y.1, y.2.1⟩).2,
        (key _).2 (by simpa using y.2.2)⟩
      left_inv := fun x => by simp
      right_inv := fun y => by simp }

end D5.S1.Dynamics.Symbolic.SubshiftConjugacy
