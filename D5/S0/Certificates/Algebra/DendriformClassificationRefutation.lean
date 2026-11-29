/- GID: D5/S0/Certificates/Algebra/DendriformClassificationRefutation
   generality: I
   mirror-B: D5/B/S0/Certificates/Algebra/DendriformClassificationRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S0/Certificates/Algebra/DendriformClassificationRefutation.claim; result=D5/S0/Certificates/Algebra/DendriformClassificationRefutation.result; claim=D5/S0/Certificates/Algebra/DendriformClassificationRefutation.claim
   digest: The two printed small-characteristic dendriform lists fail correctness. -/

/-
result
  proof_shape: content
  escape_witness: Every characteristic-two table entry has a nonzero left-square-zero
    vector, whereas the two nonzero operations of the dendriform model admit no such
    vector. In characteristic three the first identity at (e1, e2, e2) forces 0 = 2
    for the permitted fifth row at parameter 1.
  admission_basis: open-problem-resolution
  Direct frozen dependencies: none.
-/

import OmegaBuild.Commands
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Ring

/-! The two small-characteristic classification tables in Rakhimov and Bekbaev. -/

compile_only_with_mathlib

set_option autoImplicit false

namespace D5.S0.Certificates.Algebra.DendriformClassificationRefutation

universe u

variable {K : Type u} [Field K]

private abbrev Plane (K : Type u) := K × K
private abbrev Bilinear (K : Type u) [Field K] := Plane K →ₗ[K] Plane K →ₗ[K] Plane K
private abbrev Operations (K : Type u) [Field K] := Bilinear K × Bilinear K
private abbrev Coefficients (K : Type u) := K × K × K × K
private abbrev Table (K : Type u) :=
  Coefficients K × Coefficients K × Coefficients K × Coefficients K

private def e1 : Plane K := (1, 0)
private def e2 : Plane K := (0, 1)

private theorem e1_ne_zero : (e1 : Plane K) ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg Prod.fst h)

private theorem e2_ne_zero : (e2 : Plane K) ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg Prod.snd h)

private def evalRow (row : Coefficients K) (x y : Plane K) : K :=
  row.1 * (x.1 * y.1) + row.2.1 * (x.1 * y.2) +
    row.2.2.1 * (x.2 * y.1) + row.2.2.2 * (x.2 * y.2)

private def fromRows (first second : Coefficients K) : Bilinear K :=
  LinearMap.mk₂ K (fun x y => (evalRow first x y, evalRow second x y))
    (by
      intro x y z
      apply Prod.ext
      · change evalRow first (x.1 + y.1, x.2 + y.2) z = evalRow first x z + evalRow first y z
        dsimp [evalRow]
        ring
      · change evalRow second (x.1 + y.1, x.2 + y.2) z = evalRow second x z + evalRow second y z
        dsimp [evalRow]
        ring)
    (by
      intro c x y
      apply Prod.ext
      · change evalRow first (c * x.1, c * x.2) y = c * evalRow first x y
        dsimp [evalRow]
        ring
      · change evalRow second (c * x.1, c * x.2) y = c * evalRow second x y
        dsimp [evalRow]
        ring)
    (by
      intro x y z
      apply Prod.ext
      · change evalRow first x (y.1 + z.1, y.2 + z.2) = evalRow first x y + evalRow first x z
        dsimp [evalRow]
        ring
      · change evalRow second x (y.1 + z.1, y.2 + z.2) = evalRow second x y + evalRow second x z
        dsimp [evalRow]
        ring)
    (by
      intro c x y
      apply Prod.ext
      · change evalRow first x (c * y.1, c * y.2) = c * evalRow first x y
        dsimp [evalRow]
        ring
      · change evalRow second x (c * y.1, c * y.2) = c * evalRow second x y
        dsimp [evalRow]
        ring)

private def operations (table : Table K) : Operations K :=
  (fromRows table.1 table.2.1, fromRows table.2.2.1 table.2.2.2)

private def IsDendriform (p : Operations K) : Prop :=
  ∀ x y z : Plane K,
    p.1 (p.1 x y) z = p.1 x (p.1 y z) + p.1 x (p.2 y z) ∧
    p.1 (p.2 x y) z = p.2 x (p.1 y z) ∧
    p.2 (p.1 x y) z + p.2 (p.2 x y) z = p.2 x (p.2 y z)

private def Isomorphic (p q : Operations K) : Prop :=
  ∃ f : Plane K ≃ₗ[K] Plane K,
    (∀ x y : Plane K, f (p.1 x y) = q.1 (f x) (f y)) ∧
    (∀ x y : Plane K, f (p.2 x y) = q.2 (f x) (f y))

private inductive LabelTwo (K : Type u) [Field K] where
  | d1 (δ : K) (h : δ ≠ 0)
  | d2 (γ : K) (h : γ ≠ 0)
  | d3 | d4 | d5 | d6 | d7 | d8 | d9
  | d10 (δ : K) (h : δ = 0 ∨ δ = 1)
  | d11 | d12 | d13 | d14 | d15

-- Rows of A followed by rows of B, in journal order, pp. 916–917.
private def tableTwo : LabelTwo K → Table K
  | .d1 δ _ => ((0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 0, 0), (δ, 0, 0, 0))
  | .d2 γ _ => ((0, 0, 0, 1), (0, 0, 0, 0), (0, 0, 0, γ), (0, 0, 0, 0))
  | .d3 => ((0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0))
  | .d4 => ((1, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 0), (0, 0, 1, 0))
  | .d5 => ((1, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 0), (0, 1, 0, 0))
  | .d6 => ((1, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 0), (0, 1, 1, 0))
  | .d7 => ((1, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 0), (0, 0, 1, 0))
  | .d8 => ((1, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 0), (0, 1, 0, 0))
  | .d9 => ((1, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 0), (0, 0, 1, 1))
  | .d10 δ _ => ((0, 0, 0, 0), (0, 0, 1, 0), (1, 0, 0, 0), (0, 1, 0, δ))
  | .d11 => ((0, 0, 0, 0), (0, 0, 1, 0), (1, 0, 0, 0), (0, 0, 0, 0))
  | .d12 => ((0, 0, 0, 0), (0, 1, 1, 0), (1, 0, 0, 0), (0, 1, 0, 0))
  | .d13 => ((1, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 1))
  | .d14 => ((1, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 1, 0, 0))
  | .d15 => ((0, 0, 1, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 0, 1))

private inductive LabelThree (K : Type u) [Field K] where
  | d1 (δ : K) (h : δ ≠ 0)
  | d2 | d3 | d4
  | d5 (δ : K) (h : δ = 0 ∨ δ = 1)
  | d6 | d7 | d8 | d9 | d10 | d11 | d12 | d13 | d14 | d15

-- Rows of A followed by rows of B, in journal order, pp. 917–918.
private def tableThree : LabelThree K → Table K
  | .d1 δ _ => ((0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 0, 0), (δ, 0, 0, 0))
  | .d2 => ((0, 0, 0, 0), (0, 1, 0, 0), (2, 0, 0, 0), (0, 2, 0, 0))
  | .d3 => ((0, 0, 0, 0), (0, 0, 1, 0), (1, 0, 0, 0), (0, 1, 0, 1))
  | .d4 => ((0, 0, 0, 0), (0, 0, 1, 0), (1, 0, 0, 0), (0, 0, 0, 0))
  | .d5 δ _ => ((0, 0, 0, 0), (0, 2, 1, 0), (1, 0, 0, 0), (0, 1, 0, δ))
  | .d6 => ((1, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 1))
  | .d7 => ((1, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 1, 0, 0))
  | .d8 => ((2, 0, 0, 0), (0, 0, 2, 0), (0, 0, 0, 0), (0, 0, 1, 0))
  | .d9 => ((2, 0, 0, 0), (0, 0, 2, 0), (0, 0, 0, 0), (0, 2, 0, 1))
  | .d10 => ((2, 0, 0, 0), (0, 0, 2, 0), (0, 0, 0, 0), (0, 2, 1, 0))
  | .d11 => ((2, 0, 0, 0), (0, 0, 2, 0), (0, 0, 0, 0), (0, 0, 1, 1))
  | .d12 => ((2, 0, 0, 0), (0, 0, 2, 0), (0, 0, 0, 0), (1, 0, 1, 0))
  | .d13 => ((2, 0, 0, 0), (0, 0, 2, 0), (0, 0, 0, 0), (1, 2, 0, 0))
  | .d14 => ((0, 0, 1, 0), (0, 0, 1, 0), (1, 0, 2, 0), (0, 1, 0, 2))
  | .d15 => ((2, 0, 1, 1), (1, 1, 2, 0), (2, 2, 1, 1), (2, 2, 1, 1))

private def model (K : Type u) [Field K] : Operations K :=
  operations ((1, 0, 0, 0), (1, -1, 0, 1), (0, 0, 0, 0), (-1, 1, 0, 0))

private theorem model_prec (x y : Plane K) :
    (model K).1 x y = (x.1 * y.1, x.1 * y.1 - x.1 * y.2 + x.2 * y.2) := by
  apply Prod.ext <;> simp [model, operations, fromRows, LinearMap.mk₂_apply, evalRow, sub_eq_add_neg]

private theorem model_succ (x y : Plane K) :
    (model K).2 x y = (0, -(x.1 * y.1) + x.1 * y.2) := by
  apply Prod.ext <;> simp [model, operations, fromRows, LinearMap.mk₂_apply, evalRow]

private theorem model_dendriform : IsDendriform (model K) := by
  intro x y z
  refine ⟨?_, ?_, ?_⟩ <;> apply Prod.ext <;>
    simp only [model_prec, model_succ, Prod.fst_add, Prod.snd_add] <;> ring

private theorem model_prec_nonzero : (model K).1 ≠ 0 := by
  intro h
  have hv := congrArg (fun p : Bilinear K => (p e2 e2).2) h
  simp [model_prec, e2] at hv

private theorem model_succ_nonzero : (model K).2 ≠ 0 := by
  intro h
  have hv := congrArg (fun p : Bilinear K => (p e1 e2).2) h
  simp [model_succ, e1, e2] at hv

private theorem model_square_zero (v : Plane K) (h : (model K).1 v v = 0) : v = 0 := by
  have ha : v.1 = 0 := eq_zero_of_mul_self_eq_zero (by
    simpa [model_prec] using congrArg Prod.fst h)
  have hb : v.2 = 0 := eq_zero_of_mul_self_eq_zero (by
    simpa [model_prec, ha] using congrArg Prod.snd h)
  exact Prod.ext ha hb

private theorem displayed_two_has_square_zero (i : LabelTwo K) :
    ∃ v : Plane K, v ≠ 0 ∧ (operations (tableTwo i)).1 v v = 0 := by
  cases i
  case d2 =>
    exact ⟨e1, e1_ne_zero, by simp [operations, tableTwo, fromRows, LinearMap.mk₂_apply, evalRow, e1]⟩
  all_goals
    exact ⟨e2, e2_ne_zero, by simp [operations, tableTwo, fromRows, LinearMap.mk₂_apply, evalRow, e2]⟩

private theorem no_isomorphic_label_two (i : LabelTwo K) :
    ¬ Isomorphic (model K) (operations (tableTwo i)) := by
  rintro ⟨f, hprec, _⟩
  obtain ⟨w, hw, hsquare⟩ := displayed_two_has_square_zero i
  obtain ⟨v, rfl⟩ := f.surjective w
  have h : f ((model K).1 v v) = f 0 :=
    (hprec v v).trans (hsquare.trans f.map_zero.symm)
  exact hw (by rw [model_square_zero v (f.injective h), f.map_zero])

private def CompleteTwo (K : Type u) [Field K] : Prop :=
  ∀ p : Operations K, IsDendriform p → p.1 ≠ 0 → p.2 ≠ 0 →
    ∃ i : LabelTwo K, Isomorphic p (operations (tableTwo i))

private def SoundThree (K : Type u) [Field K] : Prop :=
  ∀ i : LabelThree K, IsDendriform (operations (tableThree i))

private theorem two_incomplete (K : Type u) [Field K] : ¬ CompleteTwo K := by
  intro h
  obtain ⟨i, hi⟩ := h (model K) model_dendriform model_prec_nonzero model_succ_nonzero
  exact no_isomorphic_label_two i hi

private theorem three_unsound (K : Type u) [Field K] [CharP K 3] : ¬ SoundThree K := by
  intro h
  have hleft := (h (.d5 1 (Or.inr rfl)) e1 e2 e2).1
  have hscalar : (0 : K) = 2 := by
    simpa [operations, tableThree, fromRows, LinearMap.mk₂_apply, evalRow, e1, e2] using
      congrArg Prod.snd hleft
  have htwo : (2 : K) ≠ 0 :=
    CharP.cast_ne_zero_of_ne_of_prime K (p := 3) (q := 2) Nat.prime_two (by decide)
  exact htwo hscalar.symm

/-- At least one of the two printed classification obligations holds over some
field in `Type 0` of the indicated characteristic. -/
def claim : Prop :=
  (∃ (F : Type) (field : Field F), letI := field; CharP F 2 ∧ CompleteTwo F) ∨
  (∃ (F : Type) (field : Field F), letI := field; CharP F 3 ∧ SoundThree F)

/-- Both printed obligations fail over every field of their respective characteristic. -/
theorem result : ¬ claim := by
  rintro (⟨F, field, _, complete⟩ | ⟨F, field, charThree, sound⟩)
  · exact @two_incomplete F field complete
  · exact @three_unsound F field charThree sound

end D5.S0.Certificates.Algebra.DendriformClassificationRefutation
