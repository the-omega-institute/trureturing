/- GID: D5/S3/VertexAlgebra/StateField/C48StrongGeneration
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The higher Casimir Gram forces spanning by negative modes above weight six. -/

import D5.S3.VertexAlgebra.StateField.C48HigherCasimir

/-! Grade spanning and negative-word generation from the higher ordinary Casimirs. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48StrongGeneration

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open BorcherdsPermutations (modesOfStateField)
open C48PrimaryGradeThree (VirasoroRelations primary splitOfRange)
open C48LowerPairTrace (LowerGrades)
open C48CasimirTrace (casimir projectedZeroModeAt combinedCrossingScalar_ne_zero)
open C48VacuumWard (descendantLevel)
open C48HigherCasimir (all_weight_ordinary_gram_combined_of_modular_vanishing)
open LinearMap (BilinForm)

noncomputable section

variable {V P : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
variable {F : StateFieldVertexAlgebra V} {G : Grading F} {ω : V}
variable {form : BilinForm ℂ V} {s : BilinForm ℂ P}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "μ" => modesOfStateField F.stateField
local notation "L" => fun (r : ℤ) => μ (r + 1) ω

/-- The grade-`p` span of the images of strictly negative Virasoro operators. -/
def virasoroSpan (G : Grading F) (ω : V) (p : ℕ) : Submodule ℂ V :=
  Submodule.span ℂ {x | ∃ (k : ℕ), k < p ∧ ∃ v : G.grade k,
    x = μ ((k : ℤ) - p + 1) ω v}

/-- The grade-`p` span of ordinary negative modes of weight-three primaries
on lower grades at least three. -/
def primaryModeSpan (G : Grading F) (iP : P →ₗ[ℂ] V) (p : ℕ) : Submodule ℂ V :=
  Submodule.span ℂ {x | ∃ (k : ℕ), 3 ≤ k ∧ k + 3 ≤ p ∧ ∃ (a : P) (v : G.grade k),
    x = μ ((k : ℤ) + 2 - p) (iP a) v}

variable (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form)
    (gradeOne : G.grade 1 = ⊥) (iP : P →ₗ[ℂ] V) (hi : Function.Injective iP)
    (primaryRange : iP.range = (primary G ω form).map (G.grade 3).subtype)
    (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate) (dim : Fintype.card ι = 42987519)
    (translate : F.translation = modesOfStateField F.stateField 0 ω)
    (weightThree : ∀ a : P, modesOfStateField F.stateField 1 ω (iP a) = (3 : ℂ) • iP a)
    (pairing : ∀ a d : P, form (iP a) (iP d) = s a d)
    (virAdj : ∀ (r : ℤ) (x y : V), form (modesOfStateField F.stateField (1 - r) ω x) y =
      form x (modesOfStateField F.stateField (r + 1) ω y))
    (adjP : ∀ (a : P) (j : ℤ) (x y : V),
      form (modesOfStateField F.stateField j (iP a) x) y =
        -form x (modesOfStateField F.stateField (4 - j) (iP a) y))
    (eleven : casimir F 11 iP b hs ∈ descendantLevel F ω F.vacuum 11)
    (primarySeparates : ∀ z ∈ G.grade 14,
      (∀ r > (0 : ℤ), modesOfStateField F.stateField (r + 1) ω z = 0) →
      (∀ v ∈ G.grade 14, (∀ r > (0 : ℤ), modesOfStateField F.stateField (r + 1) ω v = 0) →
        form z v = 0) → z = 0)
    (modularVanishing : ∀ {v : V} (hv : v ∈ G.grade 14),
      (∀ r > (0 : ℤ), modesOfStateField F.stateField (r + 1) ω v = 0) →
      LinearMap.trace ℂ P (projectedZeroModeAt
        (splitOfRange vir grades iP hi primaryRange).val hv) = 0)
    (energy : ∀ (n : ℕ) {x : V}, x ∈ G.grade n →
      modesOfStateField F.stateField 1 ω x = (n : ℂ) • x)

set_option maxHeartbeats 800000 in
-- The graded orthogonality proof compares several integer and natural mode indices.
include vir grades gradeOne iP hi primaryRange b hs dim translate weightThree pairing virAdj adjP
  eleven primarySeparates modularVanishing energy in
/-- Above weight six, the actual negative primary modes and negative Virasoro
operators span the whole grade. The primary splitting is required only for
the grade being spanned. Its primary pairing need not be assumed separately. -/
theorem grade_eq_virasoro_sup_primary_modes (p : ℕ) (hp : 7 ≤ p)
    [FiniteDimensional ℂ (G.grade p)]
    (nondegenerate : ∀ n : ℕ, n ≤ p → (form.restrict (G.grade n)).Nondegenerate)
    (split : ∀ x ∈ G.grade p, ∃ y ∈ G.grade p,
      (∀ r > (0 : ℤ), L r y = 0) ∧ x - y ∈ virasoroSpan G ω p) :
    G.grade p = virasoroSpan G ω p ⊔ primaryModeSpan G iP p := by
  let D := virasoroSpan G ω p
  let M := primaryModeSpan G iP p
  have hω : ω ∈ G.grade 2 := grades.conformal_span ▸ Submodule.mem_span_singleton_self ω
  have gradeP (a : P) : iP a ∈ G.grade 3 := by
    have mem : iP a ∈ LinearMap.range iP := ⟨a, rfl⟩
    rw [primaryRange] at mem
    exact Submodule.map_subtype_le (G.grade 3) _ mem
  have hD : D ≤ G.grade p := Submodule.span_le.mpr (by
    rintro _ ⟨k, _, v, rfl⟩
    change μ ((k : ℤ) - p + 1) ω (v : V) ∈ G.grade p
    simpa only [show (k : ℤ) - ((k : ℤ) - p) = p by omega] using
      G.virasoroMode_mem hω v.property ((k : ℤ) - p))
  have hM : M ≤ G.grade p := Submodule.span_le.mpr (by
    rintro _ ⟨k, _, _, a, v, rfl⟩
    change μ ((k : ℤ) + 2 - p) (iP a) (v : V) ∈ G.grade p
    simpa only [show 3 + (k : ℤ) - ((k : ℤ) + 2 - p) - 1 = p by omega] using
      G.mode_mem (gradeP a) v.property ((k : ℤ) + 2 - p))
  let S := D ⊔ M
  let E := G.grade p
  let Sₚ := S.comap E.subtype
  let B := form.restrict E
  have Bsymm : B.IsSymm := ⟨fun x y => grades.symmetric.eq x y⟩
  have orth : B.orthogonal Sₚ = ⊥ := by
    apply bot_unique
    intro u hu
    have annihilate (v : V) (hv : v ∈ S) (vg : v ∈ E) : form v (u : V) = 0 :=
      hu (⟨v, vg⟩ : E) hv
    have desc (v : V) (hv : v ∈ D) : form v (u : V) = 0 :=
      annihilate v ((show D ≤ S from le_sup_left) hv) (hD hv)
    have highest (r : ℤ) (hr : 0 < r) : L r (u : V) = 0 := by
      have target := G.virasoroMode_mem hω u.property r
      by_cases neg : (p : ℤ) - r < 0
      · rwa [G.negative _ neg, Submodule.mem_bot] at target
      · let k := ((p : ℤ) - r).toNat
        have hkCast : (k : ℤ) = (p : ℤ) - r := Int.toNat_of_nonneg (by omega)
        have hk : k < p := by omega
        let down : G.grade k := ⟨_, hkCast.symm ▸ target⟩
        have zero : down = 0 := (nondegenerate k (by omega)).2 _ (fun v => by
          change form (v : V) (L r (u : V)) = 0
          have index : (1 : ℤ) - r = (k : ℤ) - p + 1 := by omega
          have mem : μ (1 - r) ω (v : V) ∈ D := by
            rw [index]
            exact Submodule.subset_span ⟨k, hk, v, rfl⟩
          exact (virAdj r v u).symm.trans (desc _ mem))
        exact congrArg Subtype.val zero
    have lower (k : ℕ) (hk : 3 ≤ k) (hkp : k + 3 ≤ p) (a : P) :
        μ ((p : ℤ) + 2 - k) (iP a) (u : V) = 0 := by
      have target : μ ((p : ℤ) + 2 - k) (iP a) (u : V) ∈ G.grade k := by
        simpa only [show 3 + (p : ℤ) - ((p : ℤ) + 2 - k) - 1 = k by omega] using
          G.mode_mem (gradeP a) u.property ((p : ℤ) + 2 - k)
      have zero : (⟨_, target⟩ : G.grade k) = 0 := (nondegenerate k (by omega)).2 _ (fun v => by
        have mem : μ ((k : ℤ) + 2 - p) (iP a) (v : V) ∈ M :=
          Submodule.subset_span ⟨k, hk, hkp, a, v, rfl⟩
        have pair := annihilate _ ((show M ≤ S from le_sup_right) mem) (hM mem)
        have index : 4 - ((k : ℤ) + 2 - p) = (p : ℤ) + 2 - k := by omega
        have read := adjP a ((k : ℤ) + 2 - p) v u
        rw [index, pair] at read
        exact neg_eq_zero.mp read.symm)
      exact congrArg Subtype.val zero
    have primaryPair (y : V) (hy : ∀ r > (0 : ℤ), L r y = 0) :
        form (u : V) y = 0 := by
      have gram := all_weight_ordinary_gram_combined_of_modular_vanishing vir grades gradeOne
        iP primaryRange b hs dim translate weightThree pairing virAdj adjP hi eleven
        primarySeparates @modularVanishing p hp u.property (energy p u.property) highest hy
      have kill (j : ℕ) (hj : 2 ≤ j) :
          (∑ k ∈ Finset.Ico 3 (p - j),
            C48CrossingCoefficients.crossingDropWeight (j + 4) (p - k) *
            ∑ a, form (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (s.dualBasis hs b a)) (u : V))
              (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (b a)) y)) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        obtain ⟨hk, hkp⟩ := Finset.mem_Ico.mp hk
        rw [Finset.sum_eq_zero (fun a _ => by
          rw [lower k hk (by omega), form.map_zero₂]), mul_zero]
      rw [kill 2 (by decide), kill 3 (by decide), mul_zero, sub_zero] at gram
      exact (mul_eq_zero.mp gram.symm).resolve_left (combinedCrossingScalar_ne_zero p hp)
    have uz : u = 0 := (nondegenerate p le_rfl).1 _ (fun v => by
      obtain ⟨y, _, hy, hv⟩ := split v v.property
      change form (u : V) (v : V) = 0
      have hd : form (u : V) ((v : V) - y) = 0 :=
        (grades.symmetric.eq _ _).trans (desc _ hv)
      calc
        form (u : V) (v : V) = form (u : V) (((v : V) - y) + y) := by rw [sub_add_cancel]
        _ = 0 := by rw [map_add, hd, primaryPair y hy, add_zero])
    simpa only [Submodule.mem_bot] using uz
  have top : Sₚ = ⊤ := by
    rw [← B.orthogonal_orthogonal (nondegenerate p le_rfl) Bsymm.isRefl Sₚ, orth,
      B.orthogonal_bot]
  refine le_antisymm (fun v hv => ?_) (sup_le hD hM)
  have mem : (⟨v, hv⟩ : E) ∈ Sₚ := top ▸ Submodule.mem_top
  exact mem

/-- A right-nested word in strictly negative ordinary modes of the states in
`A`, applied to the vacuum. A natural index `j` means mode `-j-1`. -/
def negativeWord (F : StateFieldVertexAlgebra V) (A : Set V) :
    List (A × ℕ) → V
  | [] => F.vacuum
  | (a, j) :: word =>
    modesOfStateField F.stateField (-(j : ℤ) - 1) a (negativeWord F A word)

/-- The span of actual negative-mode words with insertions of grade at most six. -/
def lowWeightWordSpan (G : Grading F) : Submodule ℂ V :=
  Submodule.span ℂ (Set.range (negativeWord F {a | ∃ n : ℕ, n ≤ 6 ∧ a ∈ G.grade n}))

set_option maxHeartbeats 800000 in
-- The induction instantiates the full Casimir hypotheses at each grade.
include vir grades gradeOne iP hi primaryRange b hs dim translate weightThree pairing virAdj adjP
  eleven primarySeparates modularVanishing energy in
/-- If the grades exhaust the carrier, the grade spanning theorem gives strong
generation by all states of weights at most six. Translation supplies the
`L₋₁` step, which has ordinary mode index zero. -/
theorem lowWeightWordSpan_eq_top
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)]
    (nondegenerate : ∀ n : ℕ, (form.restrict (G.grade n)).Nondegenerate)
    (split : ∀ p : ℕ, 7 ≤ p → ∀ x ∈ G.grade p, ∃ y ∈ G.grade p,
      (∀ r > (0 : ℤ), L r y = 0) ∧ x - y ∈ virasoroSpan G ω p)
    (exhaustive : (⨆ k : ℤ, G.grade k) = ⊤) :
    lowWeightWordSpan G = ⊤ := by
  let A : Set V := {a | ∃ n : ℕ, n ≤ 6 ∧ a ∈ G.grade n}
  let S := lowWeightWordSpan G
  have wordMem (word : List (A × ℕ)) : negativeWord F A word ∈ S := by
    change negativeWord F A word ∈ Submodule.span ℂ (Set.range (negativeWord F A))
    exact Submodule.subset_span ⟨word, rfl⟩
  have closed (a : A) (j : ℤ) (hj : j < 0) : S ≤ S.comap (μ j a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨word, rfl⟩
    let t := (-j - 1).toNat
    have index : -(t : ℤ) - 1 = j := by
      dsimp only [t]
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    have mem := wordMem ((a, t) :: word)
    change μ j a (negativeWord F A word) ∈ S
    simpa only [negativeWord, index] using mem
  have translationClosed : S ≤ S.comap F.translation := by
    apply Submodule.span_le.mpr
    rintro _ ⟨word, rfl⟩
    change F.translation (negativeWord F A word) ∈ S
    induction word with
    | nil => rw [negativeWord, F.translation_vacuum]; exact S.zero_mem
    | cons head tail ih =>
      obtain ⟨a, j⟩ := head
      let k := -(j : ℤ) - 1
      let x := negativeWord F A tail
      have cov := LinearMap.congr_fun (F.covariance (a : V) k) x
      change F.translation (μ k a x) - μ k a (F.translation x) =
        -(k : ℂ) • μ (k - 1) a x at cov
      change F.translation (μ k a x) ∈ S
      rw [sub_eq_iff_eq_add.mp cov]
      have shift : μ (k - 1) a x ∈ S :=
        closed a (k - 1) (by dsimp [k]; omega) (wordMem tail)
      exact S.add_mem (S.smul_mem _ shift)
        (closed a k (by dsimp [k]; omega) ih)
  let conf : A := ⟨ω, 2, by decide, grades.conformal_span ▸ Submodule.mem_span_singleton_self ω⟩
  have primaryLow (a : P) : iP a ∈ A := by
    refine ⟨3, by decide, ?_⟩
    have mem : iP a ∈ iP.range := ⟨a, rfl⟩
    rw [primaryRange] at mem
    exact Submodule.map_subtype_le (G.grade 3) _ mem
  have every (n : ℕ) : G.grade n ≤ S := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n ≤ 6
      · intro x hx
        have mem := wordMem [(⟨x, n, hn, hx⟩, 0)]
        have creation : μ (-1) x F.vacuum = x := F.creation x
        simpa only [negativeWord, Nat.cast_zero, neg_zero, zero_sub, creation] using mem
      · rw [grade_eq_virasoro_sup_primary_modes vir grades gradeOne iP hi primaryRange
          b hs dim translate weightThree pairing virAdj adjP eleven primarySeparates
          @modularVanishing energy n (by omega) (fun k _ => nondegenerate k) (split n (by omega))]
        apply sup_le
        · apply Submodule.span_le.mpr
          rintro _ ⟨k, hk, x, rfl⟩
          by_cases step : k + 1 = n
          · rw [show (k : ℤ) - n + 1 = 0 by omega, ← translate]
            exact translationClosed (ih k hk x.property)
          · exact closed conf ((k : ℤ) - n + 1) (by omega) (ih k hk x.property)
        · apply Submodule.span_le.mpr
          rintro _ ⟨k, _, hk, a, x, rfl⟩
          exact closed ⟨iP a, primaryLow a⟩ ((k : ℤ) + 2 - n) (by omega)
            (ih k (by omega) x.property)
  refine top_unique ?_
  rw [← exhaustive]
  apply iSup_le
  intro k
  by_cases hk : k < 0
  · rw [G.negative k hk]
    exact bot_le
  · rw [← Int.toNat_of_nonneg (Int.le_of_not_gt hk)]
    exact every k.toNat

#print axioms grade_eq_virasoro_sup_primary_modes
#print axioms lowWeightWordSpan_eq_top

run_cmd do
  for name in [``grade_eq_virasoro_sup_primary_modes, ``lowWeightWordSpan_eq_top] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axiom closure for {name}: {axioms}"

end

end D5.S3.VertexAlgebra.StateField.C48StrongGeneration
