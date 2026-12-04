/- GID: D5/S3/HomologicalAlgebra/CyclicBarClassification
   generality: G
   mirror-B: D5/B/S3/HomologicalAlgebra/CyclicBarClassification
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree, mathlib/module/Mathlib.GroupTheory.SpecificGroups.Cyclic]
   utility: none
   digest: The existing cyclic bar map identifies actual third cohomology with n-torsion. -/

module

public import D5.S3.HomologicalAlgebra.CyclicBarNaturality
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
Omega original.

The public comparison uses CyclicBarNaturality.cyclicH3Readout itself.
The inverse proof constructs a two-cochain by finite row prefixes after
an explicit normalization correction. Arbitrary additive coefficients,
degenerate bar terms, and cyclic groups of order one are retained.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open CategoryTheory groupCohomology
open D5.S3.HomologicalAlgebra.CentralInflationObstruction
open D5.S3.HomologicalAlgebra.CyclicBarNaturality

namespace D5.S3.HomologicalAlgebra.CyclicBarClassification

variable {G M : Type} [Group G] [AddCommGroup M] {n : ℕ}

/-- Internal bounded exponents, obtained from Mathlib's specified-generator
isomorphism. This is elementary coordinate data, not a cohomology assumption. -/
private structure CyclicCoordinates (G : Type) [Group G] (n : ℕ) where
  generator : G
  period : generator ^ n = 1
  index : G → ℕ
  index_lt : ∀ a, index a < n
  pow_index : ∀ a, generator ^ index a = a
  index_pow : ∀ j, j < n → index (generator ^ j) = j

private theorem coordinates_pos (C : CyclicCoordinates G n) : 0 < n :=
  lt_of_le_of_lt (Nat.zero_le _) (C.index_lt 1)

private theorem coordinates_index_one (C : CyclicCoordinates G n) : C.index 1 = 0 := by
  simpa only [pow_zero] using C.index_pow 0 (coordinates_pos C)

/-- Reuse the pinned equivalence and its generator lemma; no new public
coordinate structure or choice of generator is introduced. -/
private def coordinatesOfGenerator [NeZero n] (g : G)
    (hg : ∀ a : G, a ∈ Subgroup.zpowers g) (hn : Nat.card G = n) :
    CyclicCoordinates G n where
  generator := g
  period := hn ▸ (pow_card_eq_one' (x := g))
  index a := ((zmodMulEquivOfGenerator hg hn).symm a).toAdd.val
  index_lt a := ZMod.val_lt _
  pow_index a := by
    let e := zmodMulEquivOfGenerator hg hn
    have hgen : e (Multiplicative.ofAdd (1 : ZMod n)) = g :=
      zmodMulEquivOfGenerator_apply_ofAdd_one hg hn
    have hp : (Multiplicative.ofAdd (1 : ZMod n)) ^ (e.symm a).toAdd.val =
        e.symm a := by
      apply Multiplicative.toAdd.injective
      simpa only [toAdd_pow, toAdd_ofAdd, Nat.smul_one_eq_cast] using
        ZMod.natCast_zmod_val (e.symm a).toAdd
    change g ^ (e.symm a).toAdd.val = a
    rw [← hgen, ← map_pow, hp, e.apply_symm_apply]
  index_pow j hj := by
    let e := zmodMulEquivOfGenerator hg hn
    have hgen : e (Multiplicative.ofAdd (1 : ZMod n)) = g :=
      zmodMulEquivOfGenerator_apply_ofAdd_one hg hn
    change (e.symm (g ^ j)).toAdd.val = j
    rw [← hgen, ← map_pow, e.symm_apply_apply]
    simpa only [toAdd_pow, toAdd_ofAdd, Nat.smul_one_eq_cast] using
      (ZMod.val_natCast_of_lt hj : (j : ZMod n).val = j)

/-- Multiplication permutes a complete row. -/
private theorem coordinates_sum_mul_shift (C : CyclicCoordinates G n)
    (h : G → M) (b : G) :
    (∑ j ∈ Finset.range n, h (b * C.generator ^ j)) =
      ∑ j ∈ Finset.range n, h (C.generator ^ j) := by
  classical
  refine Finset.sum_bij (fun j _ => C.index (b * C.generator ^ j)) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_range.mpr (C.index_lt _)
  · intro i hi j hj hij
    have hp := congrArg (fun k => C.generator ^ k) hij
    rw [C.pow_index, C.pow_index] at hp
    have hpow : C.generator ^ i = C.generator ^ j := mul_left_cancel hp
    have hind := congrArg C.index hpow
    simpa only [C.index_pow i (Finset.mem_range.mp hi),
      C.index_pow j (Finset.mem_range.mp hj)] using hind
  · intro j hj
    refine ⟨C.index (b⁻¹ * C.generator ^ j), Finset.mem_range.mpr (C.index_lt _), ?_⟩
    rw [C.pow_index, mul_inv_cancel_left, C.index_pow j (Finset.mem_range.mp hj)]
  · intro j _
    rw [C.pow_index]

/-- The trivial-coefficient degree-three cocycle equation. -/
private def IsThreeCocycle (f : G → G → G → M) : Prop :=
  ∀ a b c d, f b c d - f (a * b) c d + f a (b * c) d -
    f a b (c * d) + f a b c = 0

/-- This finite telescoping identity uses no normalization. -/
private theorem sum_pow_succ_sub (h : G → M) (g : G) (N : ℕ) :
    (∑ j ∈ Finset.range N, (h (g ^ (j + 1)) - h (g ^ j))) =
      h (g ^ N) - h 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    abel

/-- The whole cyclic row with an arbitrary first argument. -/
private def row (C : CyclicCoordinates G n) (f : G → G → G → M) (a : G) : M :=
  ∑ j ∈ Finset.range n, f a (C.generator ^ j) C.generator

/-- Additivity of the row, including for unnormalized cocycles. -/
private theorem row_mul (C : CyclicCoordinates G n)
    (f : G → G → G → M) (hc : IsThreeCocycle f) (a b : G) :
    row C f (a * b) = row C f a + row C f b := by
  have hs : (∑ j ∈ Finset.range n,
      (f b (C.generator ^ j) C.generator - f (a * b) (C.generator ^ j) C.generator +
        f a (b * C.generator ^ j) C.generator -
        f a b (C.generator ^ j * C.generator) + f a b (C.generator ^ j))) = 0 := by
    calc
      _ = ∑ _j ∈ Finset.range n, (0 : M) :=
        Finset.sum_congr rfl (fun j _ => hc a b (C.generator ^ j) C.generator)
      _ = 0 := by simp
  simp only [← pow_succ, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hs
  rw [coordinates_sum_mul_shift C (fun z => f a z C.generator) b] at hs
  have ht := sum_pow_succ_sub (fun z => f a b z) C.generator n
  rw [Finset.sum_sub_distrib, C.period, sub_self] at ht
  dsimp only [row]
  linear_combination (norm := abel) -hs - ht

private theorem row_one (C : CyclicCoordinates G n)
    (f : G → G → G → M) (hc : IsThreeCocycle f) :
    row C f 1 = 0 := by
  have h := row_mul C f hc 1 1
  simp only [one_mul] at h
  linear_combination (norm := abel) -h

private theorem row_pow (C : CyclicCoordinates G n)
    (f : G → G → G → M) (hc : IsThreeCocycle f) (j : ℕ) :
    row C f (C.generator ^ j) = j • row C f C.generator := by
  induction j with
  | zero => simp only [pow_zero, row_one C f hc, zero_nsmul]
  | succ j ih =>
    rw [pow_succ, row_mul C f hc, ih, add_nsmul, one_nsmul]

/-- One zero generator evaluation kills every row. -/
private theorem rows_zero_of_evaluation_zero (C : CyclicCoordinates G n)
    (f : G → G → G → M)
    (hc : IsThreeCocycle f) (he : cyclicEvaluation f C.generator n = 0) :
    ∀ a, row C f a = 0 := by
  change row C f C.generator = 0 at he
  intro a
  rw [← C.pow_index a, row_pow C f hc, he, nsmul_zero]

/-- Prefixes of a row, before imposing periodicity. -/
private def «prefix» (C : CyclicCoordinates G n) (f : G → G → G → M)
    (a : G) (j : ℕ) : M :=
  ∑ k ∈ Finset.range j, f a (C.generator ^ k) C.generator

private theorem prefix_zero (C : CyclicCoordinates G n) (f : G → G → G → M) (a : G) :
    «prefix» C f a 0 = 0 := by
  simp [«prefix»]

private theorem prefix_succ (C : CyclicCoordinates G n)
    (f : G → G → G → M) (a : G) (j : ℕ) :
    «prefix» C f a (j + 1) = «prefix» C f a j + f a (C.generator ^ j) C.generator :=
  Finset.sum_range_succ _ _

/-- The explicit two-cochain, using the least nonnegative exponent. -/
private def primitive (C : CyclicCoordinates G n) (f : G → G → G → M) (a b : G) : M :=
  «prefix» C f a (C.index b)

private theorem primitive_one (C : CyclicCoordinates G n) (f : G → G → G → M) (a : G) :
    primitive C f a 1 = 0 := by
  rw [primitive, coordinates_index_one C, prefix_zero]

/-- Exact wrapping identity for an arbitrary cochain. A completed row is
subtracted precisely when the next power returns to the identity. -/
private theorem primitive_step_wrap (C : CyclicCoordinates G n)
    (f : G → G → G → M) (a b : G) :
    primitive C f a (b * C.generator) = primitive C f a b + f a b C.generator -
      (if C.index b + 1 = n then row C f a else 0) := by
  have hp : C.generator ^ (C.index b + 1) = b * C.generator := by
    rw [pow_succ, C.pow_index]
  by_cases hlt : C.index b + 1 < n
  · have hi : C.index (b * C.generator) = C.index b + 1 := by
      rw [← hp, C.index_pow _ hlt]
    have hne : C.index b + 1 ≠ n := ne_of_lt hlt
    simp only [ite_eq_right hne, sub_zero, primitive, hi, prefix_succ, C.pow_index]
  · have hb := C.index_lt b
    have hwrap : C.index b + 1 = n := by omega
    have hbg : b * C.generator = 1 := by rw [← hp, hwrap, C.period]
    have hs : primitive C f a b + f a b C.generator = row C f a := by
      calc
        _ = «prefix» C f a (C.index b + 1) := by
          change «prefix» C f a (C.index b) + f a b C.generator = _
          rw [prefix_succ, C.pow_index]
        _ = row C f a := by
          change «prefix» C f a (C.index b + 1) = «prefix» C f a n
          rw [hwrap]
    rw [hbg, primitive_one, ite_eq_left hwrap, hs, sub_self]

/-- Zero rows remove the wrap defect. No cocycle or normalization
hypothesis is needed for this recurrence. -/
private theorem primitive_step (C : CyclicCoordinates G n)
    (f : G → G → G → M) (hr : ∀ a, row C f a = 0) (a b : G) :
    primitive C f a (b * C.generator) = primitive C f a b + f a b C.generator := by
  simpa only [hr a, ite_self, sub_zero] using primitive_step_wrap C f a b

private theorem primitive_generator (C : CyclicCoordinates G n)
    (f : G → G → G → M) (hn : IsNormalized f)
    (hr : ∀ a, row C f a = 0) (a : G) : primitive C f a C.generator = 0 := by
  have h := primitive_step C f hr a 1
  simpa only [one_mul, primitive_one, (hn a C.generator).2.1, zero_add] using h

/-- The primitive already has the right coboundary on the generator slice. -/
private theorem primitive_slice (C : CyclicCoordinates G n)
    (f : G → G → G → M) (hn : IsNormalized f)
    (hr : ∀ a, row C f a = 0) (a b : G) :
    coboundary (primitive C f) a b C.generator = f a b C.generator := by
  unfold coboundary
  rw [primitive_generator C f hn hr, primitive_generator C f hn hr,
    primitive_step C f hr]
  abel

/-- The elementary `d² = 0` calculation, without commutativity of `G`. -/
private theorem coboundary_isThreeCocycle (B : G → G → M) : IsThreeCocycle (coboundary B) := by
  intro a b c d
  simp only [coboundary, mul_assoc]
  abel

private theorem coboundary_add (B B' : G → G → M) (a b c : G) :
    coboundary (fun x y => B x y + B' x y) a b c =
      coboundary B a b c + coboundary B' a b c := by
  simp only [coboundary, sub_eq_add_neg, neg_add]
  ac_rfl

/-- A normalized cocycle is determined by its generator slice.
This is induction along powers, not a comparison of resolutions. -/
private theorem zero_of_generator_slice (C : CyclicCoordinates G n)
    (W : G → G → G → M) (hc : IsThreeCocycle W)
    (hunit : ∀ a b, W a b 1 = 0) (hslice : ∀ a b, W a b C.generator = 0) :
    ∀ a b c, W a b c = 0 := by
  have hstep (a b c : G) : W a b (c * C.generator) = W a b c := by
    have h := hc a b c C.generator
    rw [hslice, hslice, hslice] at h
    linear_combination (norm := abel) -h
  have hp (a b : G) (j : ℕ) : W a b (C.generator ^ j) = 0 := by
    induction j with
    | zero => simpa only [pow_zero] using hunit a b
    | succ j ih => rw [pow_succ, hstep, ih]
  intro a b c
  rw [← C.pow_index c]
  exact hp a b (C.index c)

/-- Complete normalized zero-row primitive: every consumed lemma above
feeds this pointwise equality for the actual explicit `primitive`. -/
private theorem coboundary_primitive (C : CyclicCoordinates G n)
    (f : G → G → G → M) (hc : IsThreeCocycle f)
    (hn : IsNormalized f) (hr : ∀ a, row C f a = 0) :
    ∀ a b c, coboundary (primitive C f) a b c = f a b c := by
  let B := primitive C f
  let W := fun a b c => f a b c - coboundary B a b c
  have hWc : IsThreeCocycle W := by
    intro a b c d
    have hf := hc a b c d
    have hB := coboundary_isThreeCocycle B a b c d
    dsimp only [W]
    linear_combination (norm := abel) hf - hB
  have hWunit (a b : G) : W a b 1 = 0 := by
    dsimp only [W, coboundary, B]
    rw [(hn a b).2.2, mul_one, primitive_one, primitive_one]
    abel
  have hWslice (a b : G) : W a b C.generator = 0 := by
    dsimp only [W, B]
    rw [primitive_slice C f hn hr, sub_self]
  have hW := zero_of_generator_slice C W hWc hWunit hWslice
  intro a b c
  exact (sub_eq_zero.mp (hW a b c)).symm

/-- The substantive normalized converse from the single scalar readout. -/
private theorem normalized_zero_evaluation_is_coboundary
    (C : CyclicCoordinates G n)
    (f : G → G → G → M) (hc : IsThreeCocycle f) (hn : IsNormalized f)
    (he : cyclicEvaluation f C.generator n = 0) :
    ∀ a b c, coboundary (primitive C f) a b c = f a b c :=
  coboundary_primitive C f hc hn (rows_zero_of_evaluation_zero C f hc he)

/-- The normalization correction of ElementaryTwoThirdCohomologyDetection
uses only `[Group G]`. -/
private def normalizationCorrection (f : G → G → G → M) (a b : G) : M :=
  f 1 1 b - f a 1 1

private def normalize (f : G → G → G → M) (a b c : G) : M :=
  f a b c - coboundary (normalizationCorrection f) a b c

private theorem normalize_normalized (f : G → G → G → M) (hc : IsThreeCocycle f) :
    IsNormalized (normalize f) := by
  have h0 : f 1 1 1 = 0 := by simpa [IsThreeCocycle] using hc 1 1 1 1
  intro a b
  have h1 := hc 1 1 a b
  have h2 := hc a 1 1 b
  have h3 := hc a b 1 1
  simp only [one_mul, mul_one] at h1 h2 h3
  dsimp only [normalize, normalizationCorrection, coboundary]
  simp only [one_mul, mul_one, h0]
  constructor
  · linear_combination (norm := abel) h1
  constructor
  · linear_combination (norm := abel) -h2
  · linear_combination (norm := abel) h3

private theorem normalize_isThreeCocycle (f : G → G → G → M) (hc : IsThreeCocycle f) :
    IsThreeCocycle (normalize f) := by
  intro a b c d
  have h := coboundary_isThreeCocycle (normalizationCorrection f) a b c d
  dsimp only [normalize]
  linear_combination (norm := abel) hc a b c d - h

/-- The existing unnormalized telescoping theorem kills every boundary readout. -/
private theorem evaluation_coboundary (C : CyclicCoordinates G n) (B : G → G → M) :
    cyclicEvaluation (coboundary B) C.generator n = 0 := by
  rw [cyclicEvaluation, bar_sum_coboundary, C.period]
  unfold alternating
  abel

private theorem normalize_evaluation (C : CyclicCoordinates G n) (f : G → G → G → M) :
    cyclicEvaluation (normalize f) C.generator n = cyclicEvaluation f C.generator n := by
  unfold cyclicEvaluation normalize
  rw [Finset.sum_sub_distrib]
  change cyclicEvaluation f C.generator n -
    cyclicEvaluation (coboundary (normalizationCorrection f)) C.generator n = _
  rw [evaluation_coboundary C, sub_zero]
  rfl

/-- A concrete primitive for an arbitrary, possibly unnormalized, cocycle. -/
private def totalPrimitive (C : CyclicCoordinates G n) (f : G → G → G → M) (a b : G) : M :=
  normalizationCorrection f a b + primitive C (normalize f) a b

private theorem zero_evaluation_is_coboundary (C : CyclicCoordinates G n)
    (f : G → G → G → M)
    (hc : IsThreeCocycle f) (he : cyclicEvaluation f C.generator n = 0) :
    ∀ a b c, coboundary (totalPrimitive C f) a b c = f a b c := by
  have hn := normalize_normalized f hc
  have hnc := normalize_isThreeCocycle f hc
  have hne : cyclicEvaluation (normalize f) C.generator n = 0 := by
    rw [normalize_evaluation C f, he]
  have hB := normalized_zero_evaluation_is_coboundary C (normalize f) hnc hn hne
  intro a b c
  change coboundary (fun x y => normalizationCorrection f x y +
    primitive C (normalize f) x y) a b c = f a b c
  rw [coboundary_add, hB]
  dsimp only [normalize]
  abel

/-- The only new tuple expansion is degree three. Degree two below reuses
Mathlib's already implemented `comp_d₂₃_eq` and coordinate isomorphisms. -/
private theorem d_three_apply (F : (Fin 3 → G) → M) (a b c d : G) :
    inhomogeneousCochains.d (Rep.trivial ℤ G M) 3 F ![a, b, c, d] =
      F ![b, c, d] - F ![a * b, c, d] + F ![a, b * c, d] -
        F ![a, b, c * d] + F ![a, b, c] := by
  change F (fun i => ![a, b, c, d] i.succ) + ∑ j : Fin 4, (-1 : ℤ) ^ (j.val + 1) •
    F (Fin.contractNth j (· * ·) ![a, b, c, d]) = _
  have ht : (fun i : Fin 3 => ![a, b, c, d] i.succ) = ![b, c, d] := by
    funext i
    fin_cases i <;> rfl
  have h₀ : Fin.contractNth (0 : Fin 4) (· * ·) ![a, b, c, d] = ![a * b, c, d] := by
    funext i
    fin_cases i <;> rfl
  have h₁ : Fin.contractNth (1 : Fin 4) (· * ·) ![a, b, c, d] = ![a, b * c, d] := by
    funext i
    fin_cases i <;> rfl
  have h₂ : Fin.contractNth (2 : Fin 4) (· * ·) ![a, b, c, d] = ![a, b, c * d] := by
    funext i
    fin_cases i <;> rfl
  have h₃ : Fin.contractNth (3 : Fin 4) (· * ·) ![a, b, c, d] = ![a, b, c] := by
    funext i
    fin_cases i <;> rfl
  rw [Fin.sum_univ_four, ht, h₀, h₁, h₂, h₃]
  norm_num
  all_goals abel

private def cocycleFunction (z : cocycles (Rep.trivial ℤ G M) 3) (a b c : G) : M :=
  iCocycles (Rep.trivial ℤ G M) 3 z ![a, b, c]

private theorem cocycleFunction_isThreeCocycle (z : cocycles (Rep.trivial ℤ G M) 3) :
    IsThreeCocycle (cocycleFunction z) := by
  let A := Rep.trivial ℤ G M
  have hd : inhomogeneousCochains.d A 3 (iCocycles A 3 z) = 0 :=
    ConcreteCategory.congr_hom ((inhomogeneousCochains A).iCycles_d 3 4) z
  intro a b c d
  have h := congrFun hd ![a, b, c, d]
  rw [d_three_apply] at h
  exact h

/-- Send the explicit primitive into the actual incoming differential.
No auxiliary quotient, resolution comparison, or assumed exactness is used. -/
private theorem class_zero_of_pointwise_boundary (z : cocycles (Rep.trivial ℤ G M) 3)
    (B : G → G → M)
    (hB : ∀ a b c, coboundary B a b c = cocycleFunction z a b c) :
    π (Rep.trivial ℤ G M) 3 z = 0 := by
  let A := Rep.trivial ℤ G M
  let raw := iCocycles A 3 z
  let β : (Fin 2 → G) → M := fun p => B (p 0) (p 1)
  have hd : inhomogeneousCochains.d A 2 β = raw := by
    apply (ModuleCat.mono_iff_injective (cochainsIso₃ A).hom).mp inferInstance
    have hc := ConcreteCategory.congr_hom (groupCohomology.comp_d₂₃_eq A) β
    change d₂₃ A ((cochainsIso₂ A).hom β) =
      (cochainsIso₃ A).hom (inhomogeneousCochains.d A 2 β) at hc
    rw [← hc]
    funext p
    exact hB p.1 p.2.1 p.2.2
  have hb : toCocycles A 2 3 β = z := by
    apply (ModuleCat.mono_iff_injective (iCocycles A 3)).mp inferInstance
    have hi := ConcreteCategory.congr_hom ((inhomogeneousCochains A).toCycles_i 2 3) β
    change iCocycles A 3 (toCocycles A 2 3 β) = inhomogeneousCochains.d A 2 β at hi
    exact hi.trans hd
  rw [← hb]
  exact ConcreteCategory.congr_hom
    ((inhomogeneousCochains A).toCycles_comp_homologyπ 2 3) β

private theorem class_zero_of_readout_zero [NeZero n] (g : G)
    (hg : ∀ a : G, a ∈ Subgroup.zpowers g) (hn : Nat.card G = n)
    (c : groupCohomology (Rep.trivial ℤ G M) 3) :
    cyclicH3Readout g n (hn ▸ (pow_card_eq_one' (x := g))) c = 0 → c = 0 := by
  refine groupCohomology_induction_on c ?_
  intro z he
  rw [cyclicH3Readout_π] at he
  let C := coordinatesOfGenerator g hg hn
  have he' : cyclicEvaluation (cocycleFunction z) C.generator n = 0 := he
  exact class_zero_of_pointwise_boundary z (totalPrimitive C (cocycleFunction z))
    (zero_evaluation_is_coboundary C (cocycleFunction z)
      (cocycleFunction_isThreeCocycle z) he')

/-- The existing cyclic bar map on Mathlib's actual H³ is injective for a
specified finite cyclic generator. No normalization or divisibility is assumed.
`NeZero n` excludes the infinite-cardinality convention and allows `n = 1`. -/
theorem cyclicH3Readout_injective [NeZero n] (g : G)
    (hg : ∀ a : G, a ∈ Subgroup.zpowers g) (hn : Nat.card G = n) :
    Function.Injective
      (cyclicH3Readout (M := M) g n (hn ▸ (pow_card_eq_one' (x := g)))) := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply class_zero_of_readout_zero g hg hn (x - y)
  rw [map_sub, hxy, sub_self]

/-- A complete row is a homomorphism in its first variable, so the
readout lies in n-torsion even for unnormalized representatives. -/
private theorem readout_nsmul [NeZero n] (g : G)
    (hg : ∀ a : G, a ∈ Subgroup.zpowers g) (hn : Nat.card G = n)
    (c : groupCohomology (Rep.trivial ℤ G M) 3) :
    n • cyclicH3Readout g n (hn ▸ (pow_card_eq_one' (x := g))) c = 0 := by
  refine groupCohomology_induction_on c ?_
  intro z
  rw [cyclicH3Readout_π]
  let C := coordinatesOfGenerator g hg hn
  change n • row C (cocycleFunction z) C.generator = 0
  rw [← row_pow C (cocycleFunction z) (cocycleFunction_isThreeCocycle z),
    C.period, row_one C (cocycleFunction z) (cocycleFunction_isThreeCocycle z)]

/-- Reuse the compiled carry realization and its actual pullback map.
For n = 1 the only torsion value is zero, realized by the zero class. -/
private theorem readout_realizes [NeZero n] (g : G)
    (hg : ∀ a : G, a ∈ Subgroup.zpowers g) (hn : Nat.card G = n)
    (v : M) (hv : n • v = 0) :
    ∃ c : groupCohomology (Rep.trivial ℤ G M) 3,
      cyclicH3Readout g n (hn ▸ (pow_card_eq_one' (x := g))) c = v := by
  by_cases h1 : n = 1
  · have hv0 : v = 0 := by simpa only [h1, one_nsmul] using hv
    refine ⟨0, ?_⟩
    rw [map_zero, hv0]
  · have hgt : 1 < n := by
      have hpos := NeZero.pos n
      omega
    let e := zmodMulEquivOfGenerator hg hn
    let q := e.symm.toMonoidHom
    have hq : q g = Multiplicative.ofAdd (1 : ZMod n) :=
      zmodMulEquivOfGenerator_symm_apply_generator hg hn
    have hp : g ^ n = 1 := hn ▸ (pow_card_eq_one' (x := g))
    obtain ⟨z, _, _, he⟩ := cyclicH3Readout_realizes_torsion hgt v hv q g hq 1
      (by simpa only [one_mul] using hp)
    refine ⟨groupCohomology.map q (𝟙 (Rep.trivial ℤ G M)) 3
      (π (Rep.trivial ℤ (Multiplicative (ZMod n)) M) 3 z), ?_⟩
    simpa only [one_mul, one_nsmul] using he

/-- Codomain restriction of the existing map, consumed by the equivalence. -/
private def torsionReadout [NeZero n] (g : G)
    (hg : ∀ a : G, a ∈ Subgroup.zpowers g) (hn : Nat.card G = n) :
    groupCohomology (Rep.trivial ℤ G M) 3 →+ AddSubgroup.torsionBy M (n : ℤ) where
  toFun c := ⟨cyclicH3Readout g n (hn ▸ (pow_card_eq_one' (x := g))) c,
    AddSubgroup.torsionBy.nsmul_iff.mpr (readout_nsmul g hg hn c)⟩
  map_zero' := by
    apply Subtype.ext
    exact map_zero _
  map_add' x y := by
    apply Subtype.ext
    exact map_add _ x y

/-- The cyclic bar readout is the additive classification of actual third
cohomology by the n-torsion subgroup of arbitrary trivial additive coefficients.
Its forward map is exactly the readout already used for naturality. -/
def cyclicH3EquivTorsion [NeZero n] (g : G)
    (hg : ∀ a : G, a ∈ Subgroup.zpowers g) (hn : Nat.card G = n) :
    groupCohomology (Rep.trivial ℤ G M) 3 ≃+ AddSubgroup.torsionBy M (n : ℤ) :=
  AddEquiv.ofBijective
    (show groupCohomology (Rep.trivial ℤ G M) 3 →+ AddSubgroup.torsionBy M (n : ℤ) from
      { toFun c := ⟨cyclicH3Readout g n (hn ▸ (pow_card_eq_one' (x := g))) c, by
          exact AddSubgroup.torsionBy.nsmul_iff.mpr (readout_nsmul g hg hn c)⟩
        map_zero' := by
          apply Subtype.ext
          exact map_zero _
        map_add' x y := by
          apply Subtype.ext
          exact map_add _ x y }) (by
      change Function.Bijective (torsionReadout (M := M) g hg hn)
      refine ⟨fun _ _ h => cyclicH3Readout_injective g hg hn (congrArg Subtype.val h), ?_⟩
      intro v
      obtain ⟨c, hc⟩ := readout_realizes g hg hn (v : M)
        (AddSubgroup.torsionBy.nsmul_iff.mp v.property)
      exact ⟨c, Subtype.ext hc⟩)

/-- Compute the equivalence without unfolding any of its internal helpers. -/
@[simp] theorem cyclicH3EquivTorsion_apply [NeZero n] (g : G)
    (hg : ∀ a : G, a ∈ Subgroup.zpowers g) (hn : Nat.card G = n)
    (c : groupCohomology (Rep.trivial ℤ G M) 3) :
    (cyclicH3EquivTorsion g hg hn c : M) =
      cyclicH3Readout g n (hn ▸ (pow_card_eq_one' (x := g))) c := rfl

#print axioms cyclicH3Readout_injective
#print axioms cyclicH3EquivTorsion
#print axioms cyclicH3EquivTorsion_apply

end D5.S3.HomologicalAlgebra.CyclicBarClassification
