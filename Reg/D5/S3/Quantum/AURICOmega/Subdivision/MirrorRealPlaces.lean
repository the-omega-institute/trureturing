import D5.S3.Quantum.AURICOmega.Subdivision.MirrorRealPlaces
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate.Common

/-! Source-realized audit of the real-places module. The registration reads the degree of the
minimal polynomial of `lam` over `ℚ` in the hypothesis that it exceeds the number of real places
of `ℚ⟮lam⟯`. It is witnessed by `lam = 1`, whose field has one real place and passes the product
hypothesis because `x = g² (1 - g²)` is `0`, and by the start `28/13`, which reaches `2` in
seven steps and is not on the trivial list. -/

set_option autoImplicit false
set_option linter.style.longLine false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorRealPlaces
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorRealPlaces
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate
  (minpoly_lamS polyS_natDegree rhs_start)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit IntermediateField NumberField Polynomial
open scoped Real

/-! ### `mirrorStep_hits_iff_of_real_places`: the degree in `R < deg` -/

namespace Places

/-- No parameter. State: the number `lam`. Observation: the degree of its minimal polynomial over
`ℚ`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℕ)

/-- The degree of the minimal polynomial of `lam` over `ℚ`. -/
def actual : Realization family :=
  realize family (fun _ _ lam => (minpoly ℚ lam).natDegree) (fun e => nomatch e)

/-- The constant `2`, which replaces the degree in `R < n`; the hypotheses hold with it at
`lam = 1`. -/
private def rejected : Realization family :=
  realize family (fun _ _ _ => 2) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {lam : ℝ},
    Nat.card {w : InfinitePlace ℚ⟮lam⟯ // w.IsReal} < R.readout () () lam →
    (3011 / 96 + 581 * √249 / 288 : ℝ) ^
          ((minpoly ℚ lam).natDegree - Nat.card {w : InfinitePlace ℚ⟮lam⟯ // w.IsReal}) *
        (∏ᶠ w : {w : InfinitePlace ℚ⟮lam⟯ // w.IsReal},
          w.1 (AdjoinSimple.gen ℚ lam ^ 2 * (1 - AdjoinSimple.gen ℚ lam ^ 2))) ^ 2 ≤
        ((Algebra.norm ℚ
          (AdjoinSimple.gen ℚ lam ^ 2 * (1 - AdjoinSimple.gen ℚ lam ^ 2)) : ℚ) : ℝ) ^ 2 →
    ∀ (q : ℚ),
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2

/-- The generator of `ℚ⟮1⟯` is the element `1`. -/
private theorem gen_one : AdjoinSimple.gen ℚ (1 : ℝ) = 1 :=
  (ℚ⟮(1 : ℝ)⟯).val.injective (by rw [map_one]; exact AdjoinSimple.coe_gen ℚ (1 : ℝ))

/-- `ℚ⟮1⟯` has one real place: its degree is `1`, and `r₁ + 2 r₂` is the degree. -/
private theorem card_one : Nat.card {w : InfinitePlace ℚ⟮(1 : ℝ)⟯ // w.IsReal} = 1 := by
  classical
  have : FiniteDimensional ℚ ℚ⟮(1 : ℝ)⟯ := adjoin.finiteDimensional isIntegral_one
  have : NumberField ℚ⟮(1 : ℝ)⟯ := ⟨⟩
  have h := InfinitePlace.card_add_two_mul_card_eq_rank ℚ⟮(1 : ℝ)⟯
  rw [adjoin.finrank isIntegral_one, minpoly.one, ← C_1, natDegree_X_sub_C] at h
  have hR : Nat.card {w : InfinitePlace ℚ⟮(1 : ℝ)⟯ // w.IsReal} =
      InfinitePlace.nrRealPlaces ℚ⟮(1 : ℝ)⟯ := Nat.card_eq_fintype_card
  omega

/-- At `lam = 1` the element `g² (1 - g²)` is `0`; the field has a real place, so the product
over the real places is `0` and both sides of the product hypothesis are `0`. -/
private theorem prod_one :
    (3011 / 96 + 581 * √249 / 288 : ℝ) ^
          ((minpoly ℚ (1 : ℝ)).natDegree - Nat.card {w : InfinitePlace ℚ⟮(1 : ℝ)⟯ // w.IsReal}) *
        (∏ᶠ w : {w : InfinitePlace ℚ⟮(1 : ℝ)⟯ // w.IsReal},
          w.1 (AdjoinSimple.gen ℚ (1 : ℝ) ^ 2 * (1 - AdjoinSimple.gen ℚ (1 : ℝ) ^ 2))) ^ 2 ≤
        ((Algebra.norm ℚ
          (AdjoinSimple.gen ℚ (1 : ℝ) ^ 2 * (1 - AdjoinSimple.gen ℚ (1 : ℝ) ^ 2)) : ℚ) : ℝ) ^
            2 := by
  have : FiniteDimensional ℚ ℚ⟮(1 : ℝ)⟯ := adjoin.finiteDimensional isIntegral_one
  have : NumberField ℚ⟮(1 : ℝ)⟯ := ⟨⟩
  have hx : AdjoinSimple.gen ℚ (1 : ℝ) ^ 2 * (1 - AdjoinSimple.gen ℚ (1 : ℝ) ^ 2) = 0 := by
    rw [gen_one]; ring
  obtain ⟨⟨w⟩, -⟩ := Nat.card_pos_iff.mp
    (card_one ▸ Nat.one_pos : 0 < Nat.card {w : InfinitePlace ℚ⟮(1 : ℝ)⟯ // w.IsReal})
  have h0 : (∏ᶠ w : {w : InfinitePlace ℚ⟮(1 : ℝ)⟯ // w.IsReal}, w.1 0) = 0 := by
    classical
    rw [finprod_eq_prod_of_fintype]
    exact Finset.prod_eq_zero (Finset.mem_univ w) (by simp)
  rw [hx, Algebra.norm_zero, h0]
  simp

/-- Under `mirrorStep 1` the start `28/13` runs through `2/13, 12, 10, 8, 6, 4` to `2`. -/
private theorem orbit_one : (mirrorStep 1)^[7] ((28/13 : ℚ) : ℝ) = 2 := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
  norm_num [mirrorStep]

/-- With the constant `2`, the multiplier `1`, whose field has one real place and
`x = 0`, passes every hypothesis, and `28/13` reaches `2` in seven steps while it is not on the
trivial list. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hc : Nat.card {w : InfinitePlace ℚ⟮(1 : ℝ)⟯ // w.IsReal} < rejected.readout () () 1 := by
    simp only [rejected, realize]; rw [card_one]; norm_num
  exact rhs_start ((h hc prod_one (28/13)).1 ⟨7, Or.inr orbit_one⟩)

/-- `lam = 0` has degree `1` and `lam = 2 - √2` has degree `2`. -/
private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), 0, 2 - √2, ?_⟩
  change (minpoly ℚ (0 : ℝ)).natDegree ≠ (minpoly ℚ (2 - √2 : ℝ)).natDegree
  rw [minpoly.zero, minpoly_lamS, polyS_natDegree, natDegree_X]
  norm_num

def source : Registration arena (type_of% @mirrorStep_hits_iff_of_real_places) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using
      @mirrorStep_hits_iff_of_real_places,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_hits_iff_of_real_places) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorRealPlaces.mirrorStep_hits_iff_of_real_places.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorRealPlaces.Places.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorRealPlaces
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Places

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorRealPlaces

end
