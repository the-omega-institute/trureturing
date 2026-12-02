/- GID: D5/S3/VertexAlgebra/StateField/C48WeightNineCommutatorGram
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/StateField/C48WeightNineCommutatorGram
   mirror-E: none(waiver:registration-audit-pending)
   anchors: []
   utility: none
   digest: Finite Ward elimination for the bilinear Gram of the weight-nine Casimir mode. -/

import D5.S3.VertexAlgebra.StateField.C48WeightNinePrimaryRank

/-! The ordinary commutators at offsets one through six determine the full
bilinear Gram on the image of the projected Casimir mode. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48WeightNineCommutatorGram

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open BorcherdsPermutations (modesOfStateField)
open C48WeightNinePrimaryRank (primarySpace)
open C48CasimirVacuumProjection (casimirResidualTwelve)
open LinearMap (BilinForm)
open scoped BigOperators

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {F : StateFieldVertexAlgebra V} {G : Grading F} {ω : V}

local notation "P[" n "]" => primarySpace G ω n
local notation "modes" => modesOfStateField F.stateField

private def primaryInGrade (n : ℕ) : P[n] →ₗ[ℂ] G.grade n :=
  Submodule.inclusion fun _ h => h.1

private def casimirInGrade (K : P[12]) : G.grade 12 :=
  primaryInGrade 12 K

/-- The six positive OPE channels ordered by increasing Ward polynomial degree. -/
def channelWeight (k : Fin 6) : ℕ := 22 - 2 * k.val

/-- Compress the actual block commutator at offset `x + 1` to weight-three primaries. -/
def compressedCommutator (K : P[12]) (π₃ : G.grade 3 →ₗ[ℂ] P[3])
    (x : Fin 6) : Module.End ℂ P[3] :=
  let t : ℤ := (x.val : ℤ) + 1
  let hK := (casimirInGrade K).property
  let raise := (G.modeBlock hK (3 + t) 3).comp (G.modeBlock hK 3 (3 + t))
  let lower := (G.modeBlock hK (3 - t) 3).comp (G.modeBlock hK 3 (3 - t))
  π₃.comp ((raise - lower).comp (primaryInGrade 3))

/-- The actual zero mode of the primary projection of `K_(23-r) K`,
compressed back to the weight-three primary space. -/
def compressedPrimaryChannel (K : P[12]) (π₃ : G.grade 3 →ₗ[ℂ] P[3])
    (k : Fin 6) (π : G.grade (channelWeight k) →ₗ[ℂ] P[channelWeight k]) :
    Module.End ℂ P[3] :=
  let r := channelWeight k
  let U := π (G.modeBlock (casimirInGrade K).property 12 r (casimirInGrade K))
  π₃.comp ((G.modeBlock (primaryInGrade r U).property 3 3).comp (primaryInGrade 3))

/-- The projected ordinary mode `K₅` on weight-three primaries. -/
def projectedCasimirFive (K : P[12]) (π₉ : G.grade 9 →ₗ[ℂ] P[9]) : P[3] →ₗ[ℂ] P[9] :=
  π₉.comp ((G.modeBlock (casimirInGrade K).property 3 9).comp (primaryInGrade 3))

/-- The projected ordinary mode `K₁₇` on weight-nine primaries. -/
def projectedCasimirSeventeen (K : P[12]) (π₃ : G.grade 3 →ₗ[ℂ] P[3]) :
    P[9] →ₗ[ℂ] P[3] :=
  π₃.comp ((G.modeBlock (casimirInGrade K).property 9 3).comp (primaryInGrade 9))

/-- The monomial `(x + 1)^(2j + 1) / (2j + 1)!` evaluated at the six offsets. -/
def normalizedOddMonomial (x j : Fin 6) : ℂ :=
  ((x.val + 1 : ℕ) : ℂ) ^ (2 * j.val + 1) / ((2 * j.val + 1).factorial : ℂ)

/-- The six descendant readouts for the weight-three family. -/
def descendantReadout : Fin 6 → ℂ :=
  ![24, 7312 / 25, 302769 / 125, 6442158003 / 418900,
    419012165231 / 5236250, 67977320631927289 / 190949530000]

private def offset (x : Fin 6) : ℂ := ((x.val + 1 : ℕ) : ℂ)

private def interpolationDenominator (n : ℕ) (x : Fin 6) : ℂ :=
  offset x * ∏ y : Fin n,
    if y.val = x.val then 1 else offset x ^ 2 - ((y.val + 1 : ℕ) : ℂ) ^ 2

/-- The first row extracts twice the degree-four coefficient after dividing
the odd polynomial by the offset and interpolating at the first five squares. -/
private def firstRow (x : Fin 6) : ℂ :=
  if x.val < 5 then (2 * (9 : ℕ).factorial : ℂ) / interpolationDenominator 5 x else 0

/-- The row extracting minus twice the normalized ninth-degree coefficient.
On the six squares the degree-four coefficient of a Lagrange numerator is
minus the sum of the five other squares. -/
def secondRow (x : Fin 6) : ℂ :=
  (2 * (9 : ℕ).factorial : ℂ) * (91 - offset x ^ 2) / interpolationDenominator 6 x

private theorem firstRow_values : firstRow = ![84, -96, 54, -16, 2, 0] := by
  funext x
  fin_cases x <;>
    norm_num [firstRow, interpolationDenominator, offset, Fin.prod_univ_succ, Nat.factorial]

private theorem secondRow_values : secondRow = ![-216, 261, -164, 60, -12, 1] := by
  funext x
  fin_cases x <;>
    norm_num [secondRow, interpolationDenominator, offset, Fin.prod_univ_succ, Nat.factorial]

private def dot (w v : Fin 6 → ℂ) : ℂ := ∑ x, w x * v x

private theorem firstRow_moments (j : Fin 6) :
    dot firstRow (fun x => normalizedOddMonomial x j) =
      ![0, 0, 0, 0, 2, 1] j := by
  fin_cases j <;>
    norm_num [dot, firstRow_values, normalizedOddMonomial, Fin.sum_univ_succ, Nat.factorial]

private theorem secondRow_moments (j : Fin 6) :
    dot secondRow (fun x => normalizedOddMonomial x j) =
      ![0, 0, 0, 0, -2, 0] j := by
  fin_cases j <;>
    norm_num [dot, secondRow_values, normalizedOddMonomial, Fin.sum_univ_succ, Nat.factorial]

private theorem secondRow_descendant :
    dot secondRow descendantReadout = -(85796180430276877 / 11266022270000 : ℂ) := by
  norm_num [dot, descendantReadout, secondRow_values, Fin.sum_univ_succ]

/-- The Ward level-two coordinates pair with the external readout `(156,15)`.
Together with the level-one readout `-6`, the normalized ninth coefficient
receives contributions from the binomial terms of orders eleven, ten and nine. -/
private theorem weightTwelve_ninth_coefficient (a b c : ℂ)
    (ward₁ : 1200 * a + 72 * b = 156) (ward₂ : 72 * a + 72 * b = 24)
    (coefficient : c = 1925 / (11 * 10) - 6 * 65 / 10 + (156 * a + 15 * b)) :
    c = 0 := by
  linear_combination coefficient + (1 / 8 : ℂ) * ward₁ + (1 / 12 : ℂ) * ward₂

private theorem combineWard {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Q L : Fin 6 → E) (vacuum : E) (v w moments : Fin 6 → ℂ)
    (coeff : Fin 6 → Fin 6 → ℂ)
    (ward : ∀ x, Q x = v x • vacuum +
      ∑ k, (∑ j, coeff k j * normalizedOddMonomial x j) • L k)
    (moment : ∀ j, dot w (fun x => normalizedOddMonomial x j) = moments j) :
    (∑ x, w x • Q x) = dot w v • vacuum + ∑ k, (∑ j, coeff k j * moments j) • L k := by
  calc
    _ = dot w v • vacuum + ∑ x, ∑ k,
        (w x * ∑ j, coeff k j * normalizedOddMonomial x j) • L k := by
      simp_rw [ward, smul_add, Finset.sum_add_distrib, Finset.smul_sum,
        smul_smul, dot, Finset.sum_smul]
    _ = dot w v • vacuum + ∑ k, ∑ x,
        (w x * ∑ j, coeff k j * normalizedOddMonomial x j) • L k := by
      congr 1
      exact Finset.sum_comm
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      have collect : (∑ x, w x * ∑ j, coeff k j * normalizedOddMonomial x j) =
          ∑ j, coeff k j * moments j := by
        simp_rw [Finset.mul_sum, mul_left_comm (w _) (coeff k _)]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => congrArg (fun t => coeff k j * t) (moment j)
      rw [← Finset.sum_smul, collect]

private theorem combineReadouts {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Q : Fin 6 → E) (identity gram : E) (w : Fin 6 → ℂ) (m : ℂ)
    (low : ∀ x : Fin 6, x < 5 → Q x = (m * descendantReadout x) • identity)
    (sixth : Q 5 = (m * descendantReadout 5) • identity + gram) :
    (∑ x, w x • Q x) = (m * dot w descendantReadout) • identity + w 5 • gram := by
  have readout (x : Fin 6) :
      Q x = (m * descendantReadout x) • identity + if x = 5 then gram else 0 := by
    by_cases h : x = 5
    · subst x
      simpa using sixth
    · have hx : x < 5 := lt_of_le_of_ne (Fin.le_last x) h
      simp [h, low x hx]
  simp_rw [readout, smul_add, Finset.sum_add_distrib, smul_smul]
  congr 1
  · rw [← Finset.sum_smul]
    congr 1
    simp_rw [dot, Finset.mul_sum, mul_left_comm (w _) m]
  · rw [Finset.sum_eq_single (5 : Fin 6)]
    · simp
    · intro x _ h
      simp [h]
    · simp

private theorem eliminateWeightFourteen {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Q L : Fin 6 → E) (identity gram : E) (v : Fin 6 → ℂ)
    (nu mu : ℂ) (coeff : Fin 6 → Fin 6 → ℂ)
    (ward : ∀ x, Q x = (v x * nu) • identity +
      ∑ k, (∑ j, coeff k j * normalizedOddMonomial x j) • L k)
    (leading : ∀ k, coeff k k = 1) (degree : ∀ k j, k < j → coeff k j = 0)
    (ninth : coeff 5 4 = 0)
    (low : ∀ x : Fin 6, x < 5 → Q x = (mu ^ 2 * descendantReadout x) • identity)
    (sixth : Q 5 = (mu ^ 2 * descendantReadout 5) • identity + gram)
    (scalar12 : ∃ c : ℂ, L 5 = c • identity)
    (zeroTrace : ∀ c : ℂ, L 4 = c • identity → L 4 = 0) :
    L 4 = 0 ∧ gram = (nu * dot secondRow v - mu ^ 2 * dot secondRow descendantReadout) •
      identity := by
  have col₅ (k : Fin 6) : coeff k 5 = if k = 5 then 1 else 0 := by
    by_cases h : k = 5
    · simp [h, leading]
    · simp [h, degree k 5 (lt_of_le_of_ne (Fin.le_last k) h)]
  have col₄ (k : Fin 6) : coeff k 4 = if k = 4 then 1 else 0 := by
    fin_cases k <;> first
    | exact degree _ _ (by decide)
    | exact leading _
    | exact ninth
  have row₁ := combineWard Q L identity (fun x => v x * nu) firstRow
    _ coeff ward firstRow_moments
  have row₂ := combineWard Q L identity (fun x => v x * nu) secondRow
    _ coeff ward secondRow_moments
  have vacuumMoment (w : Fin 6 → ℂ) : dot w (fun x => v x * nu) = nu * dot w v := by
    simp only [dot, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have finish₁ : (∑ x, firstRow x • Q x) =
      (nu * dot firstRow v) • identity + (2 : ℂ) • L 4 + L 5 := by
    rw [row₁, vacuumMoment]
    simp [Fin.sum_univ_succ, col₄, col₅]
    abel
  have finish₂ : (∑ x, secondRow x • Q x) =
      (nu * dot secondRow v) • identity + (-2 : ℂ) • L 4 := by
    rw [row₂, vacuumMoment]
    simp [Fin.sum_univ_succ, col₄]
  obtain ⟨c, hc⟩ := scalar12
  have read₁ := combineReadouts Q identity gram firstRow (mu ^ 2) low sixth
  have read₂ := combineReadouts Q identity gram secondRow (mu ^ 2) low sixth
  rw [show firstRow (5 : Fin 6) = 0 by rw [firstRow_values]; rfl, zero_smul, add_zero] at read₁
  rw [show secondRow (5 : Fin 6) = 1 by rw [secondRow_values]; rfl, one_smul] at read₂
  have equal₁ := finish₁.symm.trans read₁
  rw [hc] at equal₁
  have channelZero : L 4 = 0 := zeroTrace ((mu ^ 2 * dot firstRow descendantReadout -
      nu * dot firstRow v - c) / 2) (by
    linear_combination (norm := module) (1 / 2 : ℂ) • equal₁)
  have equal₂ := read₂.symm.trans finish₂
  rw [channelZero, smul_zero, add_zero] at equal₂
  exact ⟨channelZero, by linear_combination (norm := module) equal₂⟩

private theorem traceZeroScalar
    (E : Type*) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (dim : Module.finrank ℂ E = 42987519) (L : Module.End ℂ E)
    (tr : LinearMap.trace ℂ E L = 0) (c : ℂ) (scalar : L = c • LinearMap.id) : L = 0 := by
  rw [scalar, map_smul, LinearMap.trace_id, dim, smul_eq_mul] at tr
  have hc : c = 0 := (mul_eq_zero.mp tr).resolve_right (by norm_num)
  rw [scalar, hc, zero_smul]

private theorem injective_and_nondegenerate_range {A E : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup E] [Module ℂ E]
    {B : BilinForm ℂ A} {C : BilinForm ℂ E} (hB : B.Nondegenerate)
    (f : A →ₗ[ℂ] E) {c : ℂ} (hc : c ≠ 0)
    (gram : ∀ a b, C (f a) (f b) = c * B a b) :
    Function.Injective f ∧ (C.restrict (LinearMap.range f)).Nondegenerate := by
  refine ⟨(injective_iff_map_eq_zero f).mpr fun a ha => hB.1 a fun b => ?_,
    ⟨?_, ?_⟩⟩
  · have h := gram a b
    rw [ha, map_zero, LinearMap.zero_apply] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hc
  · rintro ⟨_, ⟨a, rfl⟩⟩ h
    have ha : a = 0 := hB.1 a fun b => by
      have hab : C (f a) (f b) = 0 := h ⟨f b, ⟨b, rfl⟩⟩
      exact (mul_eq_zero.mp ((gram a b).symm.trans hab)).resolve_left hc
    apply Subtype.ext
    simp [ha]
  · rintro ⟨_, ⟨b, rfl⟩⟩ h
    have hb : b = 0 := hB.2 b fun a => by
      have hab : C (f a) (f b) = 0 := h ⟨f a, ⟨a, rfl⟩⟩
      exact (mul_eq_zero.mp ((gram a b).symm.trans hab)).resolve_left hc
    apply Subtype.ext
    simp [hb]

local notation "identity₃" => (LinearMap.id : Module.End ℂ P[3])
local notation "ν" => (46764556031250 / 230351 : ℂ)
local notation "μ" => (392718750 / 83156711 : ℂ)
local notation "gramScalar" => (378384515625 / 1075772 : ℂ)

/-- Ward, modular, and orthogonal decomposition data for the actual modes.
The coefficient of `x^(2j+1)/(2j+1)!` in channel `k` is `coeff k j`. -/
structure CommutatorWardReadouts (K : P[12])
    (π₃ : G.grade 3 →ₗ[ℂ] P[3]) (π₉ : G.grade 9 →ₗ[ℂ] P[9])
    (π : ∀ k : Fin 6, G.grade (channelWeight k) →ₗ[ℂ] P[channelWeight k])
    (form : BilinForm ℂ V)
    (v : Fin 6 → ℂ) (coeff : Fin 6 → Fin 6 → ℂ) : Prop where
  casimirNorm : form (K : V) (K : V) = ν
  projectThree : ∀ (v : G.grade 3) (a : P[3]), form (π₃ v : V) (a : V) = form (v : V) (a : V)
  projectNine : ∀ (v : G.grade 9) (p : P[9]), form (p : V) (π₉ v : V) = form (p : V) (v : V)
  projectChannel : ∀ (k : Fin 6) (v : G.grade (channelWeight k)) (p : P[channelWeight k]),
    form (π k v : V) (p : V) = form (v : V) (p : V)
  adjoint : ∀ u v : V, form (modes 17 (K : V) u) v = form u (modes 5 (K : V) v)
  ward : ∀ x : Fin 6, compressedCommutator K π₃ x =
    (v x * form (K : V) (K : V)) • identity₃ +
    ∑ k : Fin 6, (∑ j : Fin 6, coeff k j * normalizedOddMonomial x j) •
      compressedPrimaryChannel K π₃ k (π k)
  leading : ∀ k, coeff k k = 1
  degree : ∀ k j, k < j → coeff k j = 0
  weightTwelveLevelTwo : ∃ a b : ℂ, 1200 * a + 72 * b = 156 ∧ 72 * a + 72 * b = 24 ∧
    coeff 5 4 = 1925 / (11 * 10) - 6 * 65 / 10 + (156 * a + 15 * b)
  vacuumReadout : ∑ x, secondRow x * v x = 2027 / 2262501
  scalarTwelve : ∃ c : ℂ, compressedPrimaryChannel K π₃ 5 (π 5) = c • identity₃
  traceFourteen : LinearMap.trace ℂ P[3] (compressedPrimaryChannel K π₃ 4 (π 4)) = 0
  low : ∀ x : Fin 6, x < 5 →
    compressedCommutator K π₃ x = (μ ^ 2 * descendantReadout x) • identity₃
  sixth : compressedCommutator K π₃ 5 = (μ ^ 2 * descendantReadout 5) • identity₃ +
    (projectedCasimirSeventeen K π₃).comp (projectedCasimirFive K π₉)

/-- The exact Gram and the nondegenerate primary image of the projected `K₅`. -/
structure ProjectedCasimirGram (K : P[12])
    (π₃ : G.grade 3 →ₗ[ℂ] P[3]) (π₉ : G.grade 9 →ₗ[ℂ] P[9])
    (π : ∀ k : Fin 6, G.grade (channelWeight k) →ₗ[ℂ] P[channelWeight k])
    (form : BilinForm ℂ V) : Prop where
  channelFourteen : compressedPrimaryChannel K π₃ 4 (π 4) = 0
  compressedGram : (projectedCasimirSeventeen K π₃).comp (projectedCasimirFive K π₉) =
    gramScalar • identity₃
  gram : ∀ a b : P[3],
    form (projectedCasimirFive K π₉ a : V) (projectedCasimirFive K π₉ b : V) =
      gramScalar * form (a : V) (b : V)
  injective : Function.Injective (projectedCasimirFive K π₉)
  nondegenerateImage :
    ((form.restrict P[9]).restrict (LinearMap.range (projectedCasimirFive K π₉))).Nondegenerate

private theorem gram_of_readouts {form : BilinForm ℂ V}
    (K : P[12]) (π₃ : G.grade 3 →ₗ[ℂ] P[3]) (π₉ : G.grade 9 →ₗ[ℂ] P[9])
    (π : ∀ k : Fin 6, G.grade (channelWeight k) →ₗ[ℂ] P[channelWeight k])
    [FiniteDimensional ℂ P[3]]
    (dim : Module.finrank ℂ P[3] = 42987519)
    (hB : (form.restrict P[3]).Nondegenerate)
    {v : Fin 6 → ℂ} {coeff : Fin 6 → Fin 6 → ℂ}
    (readouts : CommutatorWardReadouts (G := G) (ω := ω) K π₃ π₉ π form v coeff) :
    ProjectedCasimirGram (G := G) (ω := ω) K π₃ π₉ π form := by
  let Q := compressedCommutator (G := G) (ω := ω) K π₃
  let L (k : Fin 6) := compressedPrimaryChannel (G := G) (ω := ω) K π₃ k (π k)
  let imageMode := projectedCasimirFive (G := G) (ω := ω) K π₉
  let gramMode := (projectedCasimirSeventeen K π₃).comp imageMode
  obtain ⟨a, b, ward₁, ward₂, coeff₉⟩ := readouts.weightTwelveLevelTwo
  have ninth := weightTwelve_ninth_coefficient a b (coeff 5 4) ward₁ ward₂ coeff₉
  have ward := readouts.ward
  simp only [readouts.casimirNorm] at ward
  obtain ⟨channelZero, gram⟩ := eliminateWeightFourteen Q L identity₃ gramMode
    v ν μ coeff ward readouts.leading readouts.degree ninth readouts.low readouts.sixth
    readouts.scalarTwelve (traceZeroScalar P[3] dim (L 4) readouts.traceFourteen)
  have scalar : ν * dot secondRow v - μ ^ 2 * dot secondRow descendantReadout = gramScalar := by
    have vacuumReadout : dot secondRow v = _ := readouts.vacuumReadout
    rw [vacuumReadout, secondRow_descendant]
    norm_num
  rw [scalar] at gram
  have gramPair (a b : P[3]) :
      form (imageMode a : V) (imageMode b : V) = gramScalar * form (a : V) (b : V) := by
    let down := G.modeBlock (casimirInGrade K).property 9 3 (primaryInGrade 9 (imageMode a))
    let up := G.modeBlock (casimirInGrade K).property 3 9 (primaryInGrade 3 b)
    calc
      _ = form (imageMode a : V) (up : V) := readouts.projectNine up (imageMode a)
      _ = form (down : V) (b : V) := (readouts.adjoint (imageMode a : V) (b : V)).symm
      _ = form (gramMode a : V) (b : V) := (readouts.projectThree down b).symm
      _ = _ := by rw [gram, LinearMap.smul_apply, LinearMap.id_apply, Submodule.coe_smul,
        form.map_smul₂, smul_eq_mul]
  obtain ⟨injective, nondegenerate⟩ :=
    injective_and_nondegenerate_range (C := form.restrict P[9]) hB imageMode
      (c := gramScalar) (by norm_num) gramPair
  exact ⟨channelZero, gram, gramPair, injective, nondegenerate⟩

/-- For the negative repository Casimir residual, the six ordinary projected
commutators determine the full complex bilinear Gram and nondegenerate image
of the projected `K₅`. -/
theorem projectedCasimirFive_gram_of_commutator_ward
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {form : BilinForm ℂ V}
    (basis : Module.Basis ι ℂ P[3]) (hB : (form.restrict P[3]).Nondegenerate)
    (primaryCasimir : -casimirResidualTwelve F ω basis hB (Submodule.subtype P[3]) ∈ P[12])
    (π₃ : G.grade 3 →ₗ[ℂ] P[3]) (π₉ : G.grade 9 →ₗ[ℂ] P[9])
    (π : ∀ k : Fin 6, G.grade (channelWeight k) →ₗ[ℂ] P[channelWeight k])
    (dim : Fintype.card ι = 42987519)
    (v : Fin 6 → ℂ) (coeff : Fin 6 → Fin 6 → ℂ) :
    let casimir : P[12] := ⟨_, primaryCasimir⟩
    CommutatorWardReadouts (G := G) (ω := ω) casimir π₃ π₉ π form v coeff →
      ProjectedCasimirGram (G := G) (ω := ω) casimir π₃ π₉ π form := by
  intro casimir readouts
  let _ := basis.finiteDimensional_of_finite
  exact gram_of_readouts (G := G) (ω := ω) casimir π₃ π₉ π
    ((Module.finrank_eq_card_basis basis).trans dim) hB readouts

#print axioms projectedCasimirFive_gram_of_commutator_ward

end

end D5.S3.VertexAlgebra.StateField.C48WeightNineCommutatorGram
