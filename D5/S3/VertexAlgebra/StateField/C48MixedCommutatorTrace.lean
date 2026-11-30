/- GID: D5/S3/VertexAlgebra/StateField/C48MixedCommutatorTrace
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/StateField/C48MixedCommutatorTrace
   mirror-E: none(waiver:registration-audit-pending)
   anchors: []
   utility: none
   digest: Ordinary mixed commutator traces for primary weights three, three and five. -/

import D5.S3.VertexAlgebra.StateField.C48LowerPairTrace
import D5.S3.VertexAlgebra.StateField.C48MixedPrimarySpectrum
import D5.S3.VertexAlgebra.StateField.C48PrimaryGradeThree
import Batteries.Tactic.OpenPrivate

/-! The cyclic cubic traces reduce to finite pair and one-point Ward readouts.
The weight-five raising mode kills the grade-two conformal line, and rectangular
trace cyclicity evaluates the lower-grade contribution to the second trace.
The scalar Ward evaluations and signed block expansions enter as hypotheses. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48MixedCommutatorTrace

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open GradeThreeTraceReduction.Grading (finsum_range)
open C48LowerPairTrace (LowerGrades OddPrimaryModes)
open C48MixedPrimaryOPE (exteriorAdjoint wedge wedge_ext)
open C48PrimaryGradeThree (VirasoroRelations primary split)
open BorcherdsPermutations (modesOfStateField)
open StateFieldResidueReconstruction (integerBinomial epsilon)
open LinearMap (BilinForm)
open scoped BigOperators

open private finite_borcherds_commutator modeBlock_apply from
  D5.S3.VertexAlgebra.StateField.GradeThreeTraceReduction
open private three_on_conformal five_on_conformal trace_of_span_singleton from
  D5.S3.VertexAlgebra.StateField.C48LowerPairTrace
open private vacuumDescendant from D5.S3.VertexAlgebra.StateField.C48PrimaryGradeThree
open private exteriorAdjoint_pairing from
  D5.S3.VertexAlgebra.StateField.C48MixedPrimarySpectrum

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {F : StateFieldVertexAlgebra V}
  {G : Grading F} {ω : V} {form : BilinForm ℂ V}
  {a b r : V} (ha : a ∈ G.grade 3) (hb : b ∈ G.grade 3) (hr : r ∈ G.grade 5)

local notation "μ" => modesOfStateField F.stateField
local notation "tr[" n "]" => LinearMap.trace ℂ (G.grade n)

private theorem product_mem {h k p : ℕ} {a b : V} (ha : a ∈ G.grade h) (hb : b ∈ G.grade k)
    (bound : p < h + k) (j : Fin (p + 1)) :
    μ j.val a b ∈ G.grade (↑(h + k - (j.val + 1) : ℕ) : ℤ) := by
  have idx : (h : ℤ) + k - j.val - 1 = ↑(h + k - (j.val + 1) : ℕ) := by omega
  rw [← idx]
  exact G.mode_mem ha hb j.val

private theorem binomial_nat (p j : ℕ) : integerBinomial (p : ℤ) j = (p.choose j : ℂ) := by
  rw [integerBinomial, Ring.choose_natCast, Int.cast_natCast]

/-- The grade-preserving commutators, truncated at the nonnegative left mode index. -/
private theorem zero_shift_bracket {h k p : ℕ} {a b : V}
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k) (bound : p < h + k) (n : ℤ) :
    G.modeProduct ha hb n (n + (p : ℤ) + 1 - h) -
      G.modeProduct hb ha n (n - ((p : ℤ) + 1 - h)) =
      ∑ j : Fin (p + 1), (p.choose j.val : ℂ) •
        G.modeBlock (product_mem ha hb bound j) n n := by
  let s : ℤ := (p : ℤ) + 1 - h
  have H := finite_borcherds_commutator G ha hb n s
  rw [show (h : ℤ) - 1 + s = p by dsimp [s]; omega] at H
  simp only [binomial_nat] at H
  rw [← Finset.sum_subset (Finset.range_mono (show p + 1 ≤ h + k by omega))
    (fun j _ hj => by
      rw [Nat.choose_eq_zero_of_lt (by simpa using hj : p < j), Nat.cast_zero, zero_smul])] at H
  rw [← Fin.sum_univ_eq_sum_range] at H
  rw [show n + (p : ℤ) + 1 - h = n + s by dsimp [s]; omega]
  rw [H]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [Grading.iterateBlock, modeBlock_apply, Nat.cast_add, Nat.cast_one]
  have idx : (↑(h + k - (j.val + 1) : ℕ) : ℤ) = (h : ℤ) + k - (j.val + 1 : ℕ) := by
    omega
  rw [idx, Nat.cast_add, Nat.cast_one, show (j.val : ℤ) + 1 - 1 = j.val by omega]

local notation "ar" j => product_mem ha hr (p := 3) (by decide) j
local notation "ba" j => product_mem hb ha (p := 3) (by decide) j
local notation "ra" j => product_mem hr ha (p := 4) (by decide) j

/-- The ordinary trace of `b₂ a₃ r₃` on grade three. -/
def firstTrace : ℂ :=
  tr[3] ((G.modeBlock hb 3 3).comp (G.modeProduct ha hr 3 4))

/-- Compress `b₂ a₃ r₃` to the primary summand of grade three. -/
def firstPrimaryTrace (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form) : ℂ :=
  let e := split vir grades
  let P := primary G ω form
  let incl := e.toLinearMap.comp (LinearMap.inl ℂ P ℂ)
  let proj := (LinearMap.fst ℂ P ℂ).comp e.symm.toLinearMap
  LinearMap.trace ℂ P (proj.comp (((G.modeBlock hb 3 3).comp
    (G.modeProduct ha hr 3 4)).comp incl))

/-- The ordinary trace of `r₄ a₁ b₃` on grade four. -/
def secondTrace : ℂ :=
  tr[4] ((G.modeBlock hr 4 4).comp (G.modeProduct ha hb 4 3))

/-- The weighted two-zero-mode readout for the `a_j r` states. -/
def mixedPairWard : ℂ :=
  ∑ j : Fin 4, (Nat.choose 3 j.val : ℂ) *
    ((∑ i ∈ Finset.range 3, (Nat.choose 2 i : ℂ) * tr[3] (G.iterateBlock hb (ar j) i 3)) -
      C48MixedPrimaryTrace.lowerPairTrace G hb (ar j) 2 -
      C48MixedPrimaryTrace.lowerPairTrace G hb (ar j) 0)

private def exchangedWardTerm (j : Fin 4) : ℂ :=
  (∑ i ∈ Finset.range 5, (Nat.choose 4 i : ℂ) * tr[3] (G.iterateBlock hr (ba j) i 3)) -
    ∑ m ∈ Finset.range 3, ∑ d ∈ Finset.range (3 / (m + 1)),
      ∑ k ∈ Finset.range (5 + (3 + 3 - (j.val + 1))),
        (integerBinomial (4 + (↑(m + 1 : ℕ) : ℤ)) k -
          integerBinomial (4 - (↑(m + 1 : ℕ) : ℤ)) k) *
        tr[↑(3 - (d + 1) * (m + 1) : ℕ)]
          (G.iterateBlock hr (ba j) (k + 1) (↑(3 - (d + 1) * (m + 1) : ℕ)))

/-- The weighted two-zero-mode readout for the `b_j a` states. -/
def exchangedPairWard : ℂ :=
  ∑ j : Fin 4, (Nat.choose 3 j.val : ℂ) * exchangedWardTerm ha hb hr j

/-- The weighted one-point readout of `b_k(r_j a)` on grades three and two. -/
def nestedWard : ℂ :=
  ∑ j : Fin 5, (Nat.choose 4 j.val : ℂ) * ∑ k : Fin 4, (Nat.choose 3 k.val : ℂ) *
    (tr[3] (G.iterateBlock hb (ra j) (k.val + 1) 3) +
      tr[2] (G.iterateBlock hb (ra j) (k.val + 1) 2))

variable [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)]

/-- The vacuum descendant contributes zero to the first trace because
`r₃ L₋₃𝟙 = 0`. The projection keeps the full diagonal on the primary summand. -/
theorem first_trace_eq_primary (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form)
    (rModes : OddPrimaryModes F ω form 5 r) :
    firstTrace ha hb hr = firstPrimaryTrace ha hb hr vir grades := by
  let e := split vir grades
  let P := primary G ω form
  let incl := e.toLinearMap.comp (LinearMap.inl ℂ P ℂ)
  let proj := (LinearMap.fst ℂ P ℂ).comp e.symm.toLinearMap
  let T := (G.modeBlock hb 3 3).comp (G.modeProduct ha hr 3 4)
  have vacuumZero : T (e (0, 1)) = 0 := by
    have kill : G.modeBlock hr 3 4 (e (0, 1)) = 0 := by
      apply Subtype.ext
      have descendant : (e (0, 1) : V) = μ (-2) ω F.vacuum := by
        change ((split vir grades).toLinearMap (0, 1) : V) = _
        simp [split, vacuumDescendant]
      have hc : μ 3 r F.vacuum = 0 := F.creativity r 3 (by decide)
      have h₀ : μ 0 r F.vacuum = 0 := F.creativity r 0 (by decide)
      rw [modeBlock_apply, Submodule.coe_zero, descendant]
      change μ 3 r (μ (-2) ω F.vacuum) = 0
      have h := rModes.commutator_vacuum (-3) 3
      norm_num [hc, h₀] at h
      exact h
    change G.modeBlock hb 3 3 (G.modeBlock ha 4 3 (G.modeBlock hr 3 4 (e (0, 1)))) = 0
    simp [kill]
  have factor : T = (T.comp incl).comp proj := by
    apply LinearMap.ext
    intro x
    let y := e.symm x
    have parts : (y.1, 0) + y.2 • ((0, 1) : P × ℂ) = y := by
      ext <;> simp
    change T x = T (e (y.1, 0))
    calc
      T x = T (e y) := congrArg T (e.apply_symm_apply x).symm
      _ = T (e ((y.1, 0) + y.2 • (0, 1))) := congrArg (T ∘ e) parts.symm
      _ = T (e (y.1, 0)) := by
        rw [map_add, map_smul, map_add, map_smul, vacuumZero, smul_zero, add_zero]
  have : FiniteDimensional ℂ P := by dsimp [P]; infer_instance
  change tr[3] T = LinearMap.trace ℂ P (proj.comp (T.comp incl))
  exact (congrArg (tr[3]) factor).trans (LinearMap.trace_comp_comm' _ _)

/-- The omitted order of `[a₃,r₃]` has the zero block `r₃ : V₂ → V₃`. -/
theorem first_trace_eq (grades : LowerGrades G ω form) (h₁ : G.grade 1 = ⊥)
    (rModes : OddPrimaryModes F ω form 5 r) :
    firstTrace ha hb hr = mixedPairWard ha hb hr := by
  have kill : G.modeBlock hr 2 3 = 0 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((le_of_eq grades.conformal_span) x.property)
    simp only [modeBlock_apply, LinearMap.zero_apply, Submodule.coe_zero]
    change μ 3 r (x : V) = 0
    rw [← hc, map_smul, five_on_conformal rModes, smul_zero]
  have bracket := zero_shift_bracket (h := 3) (k := 5) ha hr (p := 3) (by decide) 3
  change G.modeProduct ha hr 3 4 - G.modeProduct hr ha 3 2 = _ at bracket
  rw [show G.modeProduct hr ha 3 2 = 0 by rw [Grading.modeProduct, kill, LinearMap.zero_comp],
    sub_zero] at bracket
  rw [firstTrace, mixedPairWard, bracket, ← LinearMap.compRight_apply (S := ℂ), map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, LinearMap.compRight_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Grading.modeProduct, G.two_zero_mode_trace_grade_three (h := 3) (by decide) hb (ar j) h₁]
  rfl

omit [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)] in
/-- The raising commutator `[r₄,a₁]` as a map from grade three to grade four. -/
private theorem raising_bracket :
    (G.modeBlock hr 4 4).comp (G.modeBlock ha 3 4) -
      (G.modeBlock ha 3 4).comp (G.modeBlock hr 3 3) =
      ∑ j : Fin 5, (Nat.choose 4 j.val : ℂ) • G.modeBlock (ra j) 3 4 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have H := (F.borcherds r a x 4 1 0).2.2.2
  change (∑ᶠ j : ℕ, integerBinomial 4 j • μ (4 + 1 - j) (μ (0 + j) r a) x) =
    ∑ᶠ j : ℕ, ((-1 : ℂ) ^ j * integerBinomial 0 j) •
      (μ (4 + 0 - j) r (μ (1 + j) a x) -
        epsilon 0 • μ (1 + 0 - j) a (μ (4 + j) r x)) at H
  simp only [show (4 : ℤ) = (4 : ℕ) by rfl, binomial_nat] at H
  rw [finsum_range (n := 5) (fun j hj => by
    rw [Nat.choose_eq_zero_of_lt (by omega : 4 < j), Nat.cast_zero, zero_smul]),
    finsum_eq_single _ 0] at H
  · rw [← Fin.sum_univ_eq_sum_range] at H
    norm_num [integerBinomial, epsilon] at H
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul,
      modeBlock_apply]
    change μ 4 r (μ 1 a x) - μ 1 a (μ 4 r x) = _
    rw [← H]
    apply Finset.sum_congr rfl
    intro j _
    rw [show (↑(5 + 3 - (j.val + 1) : ℕ) : ℤ) + 3 - 4 - 1 = 5 - j.val by omega]
  · intro j hj
    simp [integerBinomial, Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hj)]

/-- Apply the lowering mode to a raising mode on grade three. The reverse term
cycles to grade two, where its next reverse order passes through grade one. -/
private theorem lowering_raising_trace {k : ℕ} {c : V}
    (hc : c ∈ G.grade k) (hk : 0 < k) (h₁ : G.grade 1 = ⊥) :
    tr[3] (G.modeProduct hb hc 3 4) =
      ∑ j : Fin 4, (Nat.choose 3 j.val : ℂ) *
        (tr[3] (G.iterateBlock hb hc (j.val + 1) 3) +
          tr[2] (G.iterateBlock hb hc (j.val + 1) 2)) := by
  have bracket (n : ℤ) :
      G.modeProduct hb hc n (n + 1) - G.modeProduct hc hb n (n - 1) =
        ∑ j : Fin 4, (Nat.choose 3 j.val : ℂ) • G.iterateBlock hb hc (j.val + 1) n := by
    have H := zero_shift_bracket (h := 3) (k := k) hb hc (p := 3) (by omega) n
    rw [show n + (↑(3 : ℕ) : ℤ) + 1 - ↑(3 : ℕ) = n + 1 by omega] at H
    change G.modeProduct hb hc n (n + 1) - G.modeProduct hc hb n (n - 1) = _ at H
    rw [H]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp only [Grading.iterateBlock, modeBlock_apply, Nat.cast_add, Nat.cast_one]
    rw [show (↑(3 + k - (j.val + 1) : ℕ) : ℤ) = 3 + k - (j.val + 1 : ℕ) by omega,
      Nat.cast_add, Nat.cast_one, show (j.val : ℤ) + 1 - 1 = j.val by omega]
  have kill : G.modeBlock hb 2 1 = 0 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have mem : (G.modeBlock hb 2 1 x : V) ∈ (⊥ : Submodule ℂ V) :=
      (le_of_eq h₁) (G.modeBlock hb 2 1 x).property
    simpa only [Submodule.mem_bot, LinearMap.zero_apply, Submodule.coe_zero] using mem
  have step₃ := congrArg (tr[3]) (bracket 3)
  have step₂ := congrArg (tr[2]) (bracket 2)
  change tr[3] (G.modeProduct hb hc 3 4 - G.modeProduct hc hb 3 2) = _ at step₃
  change tr[2] (G.modeProduct hb hc 2 3 - G.modeProduct hc hb 2 1) = _ at step₂
  rw [show G.modeProduct hc hb 2 1 = 0 by rw [Grading.modeProduct, kill, LinearMap.comp_zero],
    sub_zero] at step₂
  have cyclic : tr[3] (G.modeProduct hc hb 3 2) = tr[2] (G.modeProduct hb hc 2 3) :=
    LinearMap.trace_comp_comm' _ _
  simp only [map_sub, map_sum, map_smul, smul_eq_mul, cyclic] at step₃ step₂
  simp only [mul_add, Finset.sum_add_distrib]
  rw [← step₂, ← step₃]
  ring

omit [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)] in
private theorem conformal_return (grades : LowerGrades G ω form)
    (aModes : OddPrimaryModes F ω form 3 a) (bModes : OddPrimaryModes F ω form 3 b) :
    tr[2] ((G.modeBlock hb 3 2).comp
      ((G.modeBlock hr 3 3).comp (G.modeBlock ha 2 3))) = (-3 / 8 : ℂ) * form (μ 4 r a) b := by
  rw [trace_of_span_singleton grades.conformal_span form (by rw [grades.conformal_norm]; norm_num)]
  change form (μ 3 b (μ 4 r (μ 1 a ω))) ω / form ω ω = _
  rw [bModes.adjoint 3, show (2 * 3 - 2 - 3 : ℤ) = 1 by decide,
    three_on_conformal aModes, three_on_conformal bModes, grades.conformal_norm]
  rw [map_smul (μ 4 r), form.map_smul₂, map_smul (form (μ 4 r a))]
  change -((3 : ℂ) * (3 * form (μ 4 r a) b)) / 24 = _
  ring

/-- Cycle the grade-four word and commute first `r₄` and then `b₃` past the raising
operators. The conformal-line term uses the ordinary odd-primary adjoint. -/
theorem second_trace_eq (grades : LowerGrades G ω form) (h₁ : G.grade 1 = ⊥)
    (aModes : OddPrimaryModes F ω form 3 a) (bModes : OddPrimaryModes F ω form 3 b) :
    secondTrace ha hb hr = exchangedPairWard ha hb hr + nestedWard ha hb hr -
      (3 / 8 : ℂ) * form (μ 4 r a) b := by
  have cyclic : secondTrace ha hb hr =
      tr[3] ((G.modeBlock hb 4 3).comp ((G.modeBlock hr 4 4).comp (G.modeBlock ha 3 4))) := by
    rw [secondTrace, Grading.modeProduct, ← LinearMap.comp_assoc]
    exact LinearMap.trace_comp_comm' _ _
  have bracket := zero_shift_bracket (h := 3) (k := 3) hb ha (p := 3) (by decide) 3
  change G.modeProduct hb ha 3 4 - G.modeProduct ha hb 3 2 = _ at bracket
  have raise := eq_add_of_sub_eq (raising_bracket ha hr)
  have reorder := eq_add_of_sub_eq bracket
  have return_cycle :
      tr[3] ((G.modeProduct ha hb 3 2).comp (G.modeBlock hr 3 3)) =
        tr[2] ((G.modeBlock hb 3 2).comp ((G.modeBlock hr 3 3).comp (G.modeBlock ha 2 3))) := by
    rw [Grading.modeProduct, LinearMap.comp_assoc]
    exact LinearMap.trace_comp_comm' _ _
  rw [cyclic, raise, LinearMap.comp_add, ← LinearMap.comp_assoc]
  change tr[3] ((G.modeBlock hb 4 3).comp
      (∑ j : Fin 5, (Nat.choose 4 j.val : ℂ) • G.modeBlock (ra j) 3 4) +
    (G.modeProduct hb ha 3 4).comp (G.modeBlock hr 3 3)) = _
  rw [reorder, LinearMap.add_comp, map_add, map_add, return_cycle,
    conformal_return ha hb hr grades aModes bModes]
  rw [← LinearMap.compRight_apply (S := ℂ), ← LinearMap.lcomp_apply' (S := ℂ) (N := ↥(G.grade 3)),
    map_sum, map_sum, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, LinearMap.compRight_apply, LinearMap.lcomp_apply']
  have nested (j : Fin 5) :
      tr[3] ((G.modeBlock hb 4 3).comp (G.modeBlock (ra j) 3 4)) =
        ∑ k : Fin 4, (Nat.choose 3 k.val : ℂ) *
          (tr[3] (G.iterateBlock hb (ra j) (k.val + 1) 3) +
            tr[2] (G.iterateBlock hb (ra j) (k.val + 1) 2)) :=
    lowering_raising_trace hb (k := 5 + 3 - (j.val + 1)) (ra j)
      (by have := j.isLt; omega) h₁
  have exchange (j : Fin 4) :
      tr[3] ((G.modeBlock (ba j) 3 3).comp (G.modeBlock hr 3 3)) =
        exchangedWardTerm ha hb hr j := by
    rw [LinearMap.trace_comp_comm' (G.modeBlock hr 3 3) (G.modeBlock (ba j) 3 3)]
    exact G.two_zero_mode_trace_torus (h := 5) (k := 3 + 3 - (j.val + 1))
      (by decide) hr (ba j) 3
  simp_rw [nested, exchange]
  unfold exchangedPairWard nestedWard
  ring

/-- The coefficient readouts of the vacuum Ward calculation, normalized by the
three-point coupling `form (r₄ a) b`. -/
structure WardReadouts : Prop where
  mixed : mixedPairWard ha hb hr = (27175 / 12 : ℂ) * form (μ 4 r a) b
  exchanged : exchangedPairWard ha hb hr = (82 : ℂ) * form (μ 4 r a) b
  nested : nestedWard ha hb hr = (-2623459 / 24 : ℂ) * form (μ 4 r a) b

/-- The two signed block expansions and the finite Ward evaluations determine
the mixed contraction, with the normalization used by the exterior-square pairing. -/
private theorem overlap_coefficient (grades : LowerGrades G ω form) (h₁ : G.grade 1 = ⊥)
    (aModes : OddPrimaryModes F ω form 3 a) (bModes : OddPrimaryModes F ω form 3 b)
    (rModes : OddPrimaryModes F ω form 5 r)
    (ward : WardReadouts (form := form) ha hb hr) {Z overlap : ℂ}
    (gradeThreeBlocks : firstTrace ha hb hr = (825 / 8 : ℂ) * form (μ 4 r a) b - Z)
    (gradeFourBlocks : secondTrace ha hb hr =
      overlap / 2 + 4 * Z - (1625 / 6 : ℂ) * form (μ 4 r a) b) :
    overlap = -200625 * form (μ 4 r a) b := by
  have first := (first_trace_eq ha hb hr grades h₁ rModes).trans ward.mixed
  have second := second_trace_eq ha hb hr grades h₁ aModes bModes
  rw [ward.exchanged, ward.nested] at second
  rw [gradeThreeBlocks] at first
  rw [gradeFourBlocks] at second
  linear_combination 8 * first + 2 * second

/-- The pointwise overlap determines the map on the exterior square when the
three-point coupling and the block trace use its nondegenerate pairing. -/
theorem rhoCstar_comp_M {P R : Submodule ℂ V} {Q : Type*} [AddCommGroup Q] [Module ℂ Q]
    (hP : P ≤ G.grade 3) (hR : R ≤ G.grade 5)
    (grades : LowerGrades G ω form) (h₁ : G.grade 1 = ⊥)
    (pModes : ∀ x : P, OddPrimaryModes F ω form 3 (x : V))
    (rModes : ∀ x : R, OddPrimaryModes F ω form 5 (x : V))
    [FiniteDimensional ℂ P] {s : BilinForm ℂ P} (hs : s.Nondegenerate)
    (q : BilinForm ℂ Q) (t : BilinForm ℂ R)
    (rhoC : (⋀[ℂ]^2 P) →ₗ[ℂ] Q) (M : R →ₗ[ℂ] Q) (D : (⋀[ℂ]^2 P) →ₗ[ℂ] R)
    (Z : P → P → R → ℂ)
    (coupling : ∀ (a b : P) (r : R), form (μ 4 (r : V) (a : V)) (b : V) =
      t r (D (wedge a b)))
    (ward : ∀ (a b : P) (r : R),
      WardReadouts (form := form) (hP a.property) (hP b.property) (hR r.property))
    (gradeThreeBlocks : ∀ (a b : P) (r : R),
      firstTrace (hP a.property) (hP b.property) (hR r.property) =
        (825 / 8 : ℂ) * form (μ 4 (r : V) (a : V)) (b : V) - Z a b r)
    (gradeFourBlocks : ∀ (a b : P) (r : R),
      secondTrace (hP a.property) (hP b.property) (hR r.property) =
        q (M r) (rhoC (wedge a b)) / 2 +
          4 * Z a b r - (1625 / 6 : ℂ) * form (μ 4 (r : V) (a : V)) (b : V)) :
    (exteriorAdjoint hs q rhoC).comp M = (-200625 : ℂ) • exteriorAdjoint hs t D := by
  apply LinearMap.ext
  intro r
  apply (s.bijective_exteriorPower 2 (s.toDual hs).bijective).injective
  apply wedge_ext
  intro a b
  rw [LinearMap.comp_apply, LinearMap.smul_apply, (s.exteriorPower 2).map_smul₂,
    exteriorAdjoint_pairing, exteriorAdjoint_pairing, smul_eq_mul, ← coupling a b r]
  exact overlap_coefficient (hP a.property) (hP b.property) (hR r.property)
    grades h₁ (pModes a) (pModes b) (rModes r) (ward a b r)
    (gradeThreeBlocks a b r) (gradeFourBlocks a b r)

#print axioms first_trace_eq
#print axioms first_trace_eq_primary
#print axioms second_trace_eq
#print axioms overlap_coefficient
#print axioms rhoCstar_comp_M

end

end D5.S3.VertexAlgebra.StateField.C48MixedCommutatorTrace
