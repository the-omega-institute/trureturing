/- GID: D5/S3/VertexAlgebra/StateField/C48EvenPrimaryTrace
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The c=48 trace pairing of weight-four zero modes on grade-three primaries. -/

import D5.S3.VertexAlgebra.StateField.C48MixedPrimaryTrace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! The ordinary grade-three vacuum trace-design identities at weights five
through eight determine the projected trace pairing at weight four. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48EvenPrimaryTrace

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open C48LowerPairTrace (LowerGrades)
open C48MixedPrimaryTrace (lowerPairTrace onePoint primary_commutator)
open C48PrimaryGradeThree (VirasoroRelations mode_three_descendant)
open C48VacuumWard
open BorcherdsPermutations (modesOfStateField)
open LinearMap (BilinForm)
open UpperHalfPlane
open scoped BigOperators MatrixGroups

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {F : StateFieldVertexAlgebra V} (G : Grading F)
variable {P : Type*} [AddCommGroup P] [Module ℂ P]
variable {ω : V}

local notation "μ" => modesOfStateField F.stateField
local notation "vacuumLine" => μ (-2) ω F.vacuum

/-- A weight-four zero mode compressed to the primary coordinate of grade three. -/
def compressedMode (e : (P × ℂ) ≃ₗ[ℂ] G.grade 3) {a : V} (ha : a ∈ G.grade 4) :
    Module.End ℂ P :=
  (LinearMap.fst ℂ P ℂ).comp ((e.symm.conj (G.modeBlock ha 3 3)).comp (LinearMap.inl ℂ P ℂ))

private theorem coefficient_table :
    -wardCoefficient 4 4 (-1) = 39335929 ∧
    -wardCoefficient 3 4 0 = -35459343 ∧
    -wardCoefficient 2 4 1 = 95264513 / 3 ∧
    -wardCoefficient 1 4 2 = -28220820 := by
  decide +kernel

/-- The primary commutator and creativity kill a vacuum descendant when both
primary mode indices on the vacuum are nonnegative. -/
theorem kills_vacuum_descendant {ω a : V}
    (comm : ∀ m j : ℤ,
      μ (m + 1) ω (μ j a F.vacuum) - μ j a (μ (m + 1) ω F.vacuum) =
        (((m + 1) * (4 - 1) - j : ℤ) : ℂ) • μ (m + j) a F.vacuum)
    (m j : ℤ) (hj : 0 ≤ j) (hmj : 0 ≤ m + j) :
    μ j a (μ (m + 1) ω F.vacuum) = 0 := by
  have hj0 : μ j a F.vacuum = 0 := F.creativity a j hj
  have hmj0 : μ (m + j) a F.vacuum = 0 := F.creativity a (m + j) hmj
  have law := comm m j
  rw [hj0, hmj0, map_zero, smul_zero, zero_sub, neg_eq_zero] at law
  exact law

private theorem lower_trace_zero {d : ℤ} {a b u : V}
    (ha : a ∈ G.grade 4) (hb : b ∈ G.grade 4)
    (span : G.grade d = Submodule.span ℂ {u})
    (upA : μ (4 + d - 3 - 1) a u = 0) (upB : μ (4 + d - 3 - 1) b u = 0) :
    lowerPairTrace G ha hb d = 0 := by
  have hu : u ∈ G.grade d := span ▸ Submodule.mem_span_singleton_self u
  have up {c : V} (hc : c ∈ G.grade 4) (hz : μ (4 + d - 3 - 1) c u = 0) :
      G.modeBlock hc d 3 = 0 := by
    apply LinearMap.ext
    intro x
    obtain ⟨z, hzₓ⟩ := Submodule.mem_span_singleton.mp ((le_of_eq span) x.property)
    have hx : x = z • (⟨u, hu⟩ : G.grade d) := Subtype.ext hzₓ.symm
    rw [hx, map_smul]
    have hgen : G.modeBlock hc d 3 ⟨u, hu⟩ = 0 := Subtype.ext hz
    rw [hgen]
    simp
  simp [lowerPairTrace, Grading.modeProduct, up ha upA, up hb upB]

private theorem mode_block {a : V} {form : BilinForm ℂ V}
    (ha : a ∈ G.grade 4) (iP : P →ₗ[ℂ] V) (e : (P × ℂ) ≃ₗ[ℂ] G.grade 3)
    (coords : ∀ z : P × ℂ, (e z : V) = iP z.1 + z.2 • vacuumLine)
    (orthogonal : ∀ p : P, form (iP p) vacuumLine = 0)
    (norm : form vacuumLine vacuumLine = 96)
    (kill : μ 3 a vacuumLine = 0)
    (selfAdjoint : ∀ x y : V, form (μ 3 a x) y = form x (μ 3 a y))
    (z : P × ℂ) :
    e.symm (G.modeBlock ha 3 3 (e z)) = (compressedMode G e ha z.1, 0) := by
  let T := e.symm.conj (G.modeBlock ha 3 3)
  have eval (x : P × ℂ) : (e (T x) : V) = μ 3 a (iP x.1) := by
    change (e (e.symm (G.modeBlock ha 3 3 (e x))) : V) = _
    rw [e.apply_symm_apply]
    change μ 3 a (e x : V) = _
    rw [coords, map_add, map_smul, kill, smul_zero, add_zero]
  change T z = _
  apply Prod.ext
  · change (T z).1 = (T (z.1, 0)).1
    exact congrArg Prod.fst (e.injective (Subtype.ext ((eval z).trans (eval (z.1, 0)).symm)))
  · have h := selfAdjoint (iP z.1) vacuumLine
    rw [kill, map_zero, ← eval z, coords, form.map_add₂, form.map_smul₂,
      orthogonal, norm, zero_add, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_right (by norm_num)

private theorem vacuum_line_norm {G : Grading F} {form : BilinForm ℂ V}
    (grades : LowerGrades G ω form) (vir : VirasoroRelations F ω)
    (virAdj : ∀ (r : ℤ) (x y : V),
      form (μ (1 - r) ω x) y = form x (μ (r + 1) ω y)) :
    form vacuumLine vacuumLine = 96 := by
  change form (μ (1 - 3) ω F.vacuum) vacuumLine = _
  rw [virAdj 3 F.vacuum vacuumLine, show (3 : ℤ) + 1 = 4 by decide,
    mode_three_descendant vir, map_smul, grades.vacuum_norm, smul_eq_mul, mul_one]

private theorem primary_orthogonal {G : Grading F} {form : BilinForm ℂ V} {iP : P →ₗ[ℂ] V}
    (grades : LowerGrades G ω form)
    (highestP : ∀ (p : P) (r : ℤ), 0 < r → μ (r + 1) ω (iP p) = 0)
    (virAdj : ∀ (r : ℤ) (x y : V),
      form (μ (1 - r) ω x) y = form x (μ (r + 1) ω y))
    (p : P) : form (iP p) vacuumLine = 0 := by
  rw [grades.symmetric.eq (iP p)]
  change form (μ (1 - 3) ω F.vacuum) (iP p) = _
  rw [virAdj 3 F.vacuum (iP p), highestP p 3 (by decide), map_zero]

set_option maxHeartbeats 900000 in
-- The four Ward rows and the conjugation of the graded mode blocks exceed the default budget.
/-- The trace pairing of weight-four zero modes on the grade-three primary
summand. Both lower-grade products vanish, and the split vacuum line carries
the zero action of each mode. -/
theorem trace_compressed_weightFour_pair [FiniteDimensional ℂ P]
    {a b : V} {form : BilinForm ℂ V}
    (ha : a ∈ G.grade 4) (hb : b ∈ G.grade 4) (h₁ : G.grade 1 = ⊥)
    (grades : LowerGrades G ω form)
    (iP : P →ₗ[ℂ] V) (e : (P × ℂ) ≃ₗ[ℂ] G.grade 3)
    (coords : ∀ z : P × ℂ, (e z : V) = iP z.1 + z.2 • vacuumLine)
    (f : ModularForm 𝒮ℒ 24)
    (character : qExpansion 1 f =
      (qExpansion 1 ModularForm.discriminant).divXPowOrder ^ 2 * C48Character.gradeSeries G)
    (vir : VirasoroRelations F ω)
    (translate : F.translation = μ 0 ω)
    (translateMode : ∀ (n : ℤ) (v x : V),
      μ n (F.translation v) x = -(n : ℂ) • μ (n - 1) v x)
    (highestP : ∀ (p : P) (r : ℤ), 0 < r → μ (r + 1) ω (iP p) = 0)
    (weightThree : ∀ p : P, μ 1 ω (iP p) = (3 : ℂ) • iP p)
    (virAdj : ∀ (r : ℤ) (x y : V),
      form (μ (1 - r) ω x) y = form x (μ (r + 1) ω y))
    (weightA : μ 1 ω a = (4 : ℂ) • a) (weightB : μ 1 ω b = (4 : ℂ) • b)
    (highestA : ∀ r > (0 : ℤ), μ (r + 1) ω a = 0)
    (highestB : ∀ r > (0 : ℤ), μ (r + 1) ω b = 0)
    (adjA : ∀ (j : ℤ) (x y : V), form (μ j a x) y = form x (μ (2 * 4 - 2 - j) a y))
    (adjB : ∀ (x y : V), form (μ 3 b x) y = form x (μ 3 b y))
    (π : V →ₗ[ℂ] V) (fix : π F.vacuum = F.vacuum)
    (map_grade : ∀ {d : ℤ} {v : V}, v ∈ G.grade d → π v ∈ G.grade d)
    (intertwine : ∀ r > (0 : ℤ), ∀ x, μ (r + 1) ω (π x) = π (μ (r + 1) ω x))
    (traceDesign : ∀ (block : Fin 7), 1 ≤ block.val ∧ block.val ≤ 4 →
      ∀ {v : V} (hv : v ∈ G.grade (weight block)),
        LinearMap.trace ℂ (G.grade 3) (G.modeBlock hv 3 3) =
          LinearMap.trace ℂ (G.grade 3) (G.modeBlock (map_grade hv) 3 3))
    (project : ∀ (block : Fin 7), 1 ≤ block.val ∧ block.val ≤ 4 →
      ∀ {v : V}, v ∈ G.grade (weight block) →
        ∃ α : Fin (words block).length → ℂ,
          π v = ∑ q, α q • vacuumWord F ω (word block q)) :
    LinearMap.trace ℂ P ((compressedMode G e ha).comp (compressedMode G e hb)) =
      1593 * form a b := by
  have : FiniteDimensional ℂ (G.grade 3) := Module.Finite.of_surjective e.toLinearMap e.surjective
  have : FiniteDimensional ℂ (G.grade 2) :=
    grades.conformal_span ▸ FiniteDimensional.span_singleton ℂ ω
  have : FiniteDimensional ℂ (G.grade 0) :=
    grades.vacuum_span ▸ FiniteDimensional.span_singleton ℂ F.vacuum
  have dim := C48Character.primary_three_finrank_of_character grades h₁ f character e
  have commA := primary_commutator translateMode (by rw [translate]) (h := 4)
    (by simpa using weightA) highestA
  have commB := primary_commutator translateMode (by rw [translate]) (h := 4)
    (by simpa using weightB) highestB
  have commBVac (m j : ℤ) := commB m j F.vacuum
  have commAVac (m j : ℤ) := commA m j F.vacuum
  have killA₂ : μ 2 a ω = 0 := by
    have h := kills_vacuum_descendant commAVac (-2) 2 (by decide) (by decide)
    change μ 2 a (μ (-1) ω F.vacuum) = 0 at h
    rw [show μ (-1) ω F.vacuum = ω from F.creation ω] at h
    exact h
  have killB₂ : μ 2 b ω = 0 := by
    have h := kills_vacuum_descendant commBVac (-2) 2 (by decide) (by decide)
    change μ 2 b (μ (-1) ω F.vacuum) = 0 at h
    rw [show μ (-1) ω F.vacuum = ω from F.creation ω] at h
    exact h
  have lower₂ := lower_trace_zero G ha hb grades.conformal_span killA₂ killB₂
  have lower₀ := lower_trace_zero G ha hb grades.vacuum_span
    (show μ 0 a F.vacuum = 0 from F.creativity a 0 (by decide))
    (show μ 0 b F.vacuum = 0 from F.creativity b 0 (by decide))
  have homega : ω ∈ G.grade 2 := grades.conformal_span ▸ Submodule.mem_span_singleton_self ω
  have hvac : F.vacuum ∈ G.grade 0 := grades.vacuum_span ▸ Submodule.mem_span_singleton_self _
  have vacAdj (r : ℤ) (x : V) :
      form F.vacuum (μ (1 - r) ω x) = form (μ (r + 1) ω F.vacuum) x := by
    rw [grades.symmetric.eq F.vacuum, virAdj, grades.symmetric.eq x]
  have topPair : form (μ 7 a b) F.vacuum = form a b := by
    rw [adjA 7 b F.vacuum, show (2 * 4 - 2 - 7 : ℤ) = -1 by decide,
      show μ (-1) a F.vacuum = a from F.creation a, grades.symmetric.eq b a]
  have row (block : Fin 7) (hblock : 1 ≤ block.val ∧ block.val ≤ 4)
      (i : ℕ) (j : ℤ) (hj : (i : ℤ) - 1 = j)
      (hw : weight block + j = 7) :
      onePoint G ha hb i = ((-wardCoefficient block 4 j : ℚ) : ℂ) * form a b := by
    have hv : μ j a b ∈ G.grade (weight block) := by
      simpa only [show (4 : ℤ) + 4 - j - 1 = weight block by omega] using G.mode_mem ha hb j
    have readout : onePoint G ha hb i = G.zeroModeTrace (weight block) (μ j a b) := by
      rw [G.zeroModeTrace_eq hv]
      unfold onePoint
      apply congrArg (LinearMap.trace ℂ (G.grade 3))
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change μ (4 + 4 - (i : ℤ) + 3 - 3 - 1) (μ ((i : ℤ) - 1) a b) x =
        μ (weight block + 3 - 3 - 1) (μ j a b) x
      rw [hj, show (4 : ℤ) + 4 - i + 3 - 3 - 1 = weight block + 3 - 3 - 1 by omega]
    have wordTrace (q : Fin (words block).length) := by
      have hu := vacuumWord_mem_grade G homega hvac (word block q)
      have fact := certificate_wordTrace iP e coords dim vir translate highestP weightThree
        homega h₁ grades.vacuum_span (form F.vacuum) grades.vacuum_norm block q hu
      rw [← G.zeroModeTrace_eq hu, word_weight block q] at fact
      exact fact
    rw [readout]
    simpa only [Rat.cast_neg] using
      projected_iterate_trace_of_top grades ha hb topPair (fun r _ n => commA r n b)
        highestB vacAdj vir π fix intertwine block j hw (G.zeroModeTrace (weight block))
        (by rw [G.zeroModeTrace_eq hv, G.zeroModeTrace_eq (map_grade hv)]
            exact traceDesign block hblock hv)
        (project block hblock hv) wordTrace
  obtain ⟨c₀, c₁, c₂, c₃⟩ := coefficient_table
  have z₀ := row 4 (by decide) 0 (-1) (by decide) (by decide)
  have z₁ := row 3 (by decide) 1 0 (by decide) (by decide)
  have z₂ := row 2 (by decide) 2 1 (by decide) (by decide)
  have z₃ := row 1 (by decide) 3 2 (by decide) (by decide)
  rw [c₀] at z₀
  rw [c₁] at z₁
  rw [c₂] at z₂
  rw [c₃] at z₃
  have fullTrace :
      LinearMap.trace ℂ (G.grade 3) (G.modeProduct ha hb 3 3) = 1593 * form a b := by
    have reduction := G.two_zero_mode_trace_grade_three (h := 4) (by decide) ha hb h₁
    change _ = (∑ i ∈ Finset.range 4, (Nat.choose 3 i : ℂ) * onePoint G ha hb i) -
      lowerPairTrace G ha hb 2 - lowerPairTrace G ha hb 0 at reduction
    rw [reduction, lower₂, lower₀]
    norm_num [Finset.sum_range_succ, Nat.choose, z₀, z₁, z₂, z₃]
    ring
  have killA₃ : μ 3 a vacuumLine = 0 := by
    simpa only [show (-3 : ℤ) + 1 = -2 by decide] using
      kills_vacuum_descendant commAVac (-3) 3 (by decide) (by decide)
  have killB₃ : μ 3 b vacuumLine = 0 := by
    simpa only [show (-3 : ℤ) + 1 = -2 by decide] using
      kills_vacuum_descendant commBVac (-3) 3 (by decide) (by decide)
  have lineNorm := vacuum_line_norm grades vir virAdj
  have orthogonal := primary_orthogonal grades highestP virAdj
  have selfAdjA (x y : V) : form (μ 3 a x) y = form x (μ 3 a y) := adjA 3 x y
  have blockA := mode_block G ha iP e coords orthogonal lineNorm killA₃ selfAdjA
  have blockB := mode_block G hb iP e coords orthogonal lineNorm killB₃ adjB
  have diagonal : e.symm.conj (G.modeProduct ha hb 3 3) =
      LinearMap.prodMap ((compressedMode G e ha).comp (compressedMode G e hb)) 0 := by
    apply LinearMap.ext
    intro z
    change e.symm (G.modeBlock ha 3 3 (G.modeBlock hb 3 3 (e z))) =
      (compressedMode G e ha (compressedMode G e hb z.1), 0)
    let w := G.modeBlock hb 3 3 (e z)
    calc
      e.symm (G.modeBlock ha 3 3 w) =
          e.symm (G.modeBlock ha 3 3 (e (e.symm w))) := by rw [e.apply_symm_apply]
      _ = (compressedMode G e ha (compressedMode G e hb z.1), 0) := by
        rw [blockA (e.symm w), show e.symm w = _ from blockB z]
  rw [← LinearMap.trace_conj' (G.modeProduct ha hb 3 3) e.symm, diagonal,
    LinearMap.trace_prodMap', map_zero, add_zero] at fullTrace
  exact fullTrace

#print axioms primary_commutator
#print axioms coefficient_table
#print axioms compressedMode
#print axioms trace_compressed_weightFour_pair

/-- The primary subspace of grade four is the joint kernel of positive
Virasoro modes restricted to that grade. -/
def weightFourPrimary (ω : V) : Submodule ℂ (G.grade 4) :=
  ⨅ r : {r : ℤ // 0 < r}, LinearMap.ker ((μ (r.val + 1) ω).comp (G.grade 4).subtype)

local notation "P₄" => weightFourPrimary G ω
local notation "ι₄" =>
  LinearMap.comp (Submodule.subtype (Grading.grade G 4)) (Submodule.subtype (weightFourPrimary G ω))

set_option maxHeartbeats 900000 in
-- The proof elaborates both the dependent grade restrictions and their trace pairing.
/-- The projected mode-one products span the weight-four primaries. The projection
preserves the pairings with primary vectors, and the form is nondegenerate on
both primary spaces. -/
theorem span_projected_modeOne [FiniteDimensional ℂ P]
    {form : BilinForm ℂ V} (h₁ : G.grade 1 = ⊥) (grades : LowerGrades G ω form)
    (iP : P →ₗ[ℂ] V) (e : (P × ℂ) ≃ₗ[ℂ] G.grade 3)
    (coords : ∀ z : P × ℂ, (e z : V) = iP z.1 + z.2 • vacuumLine)
    (f : ModularForm 𝒮ℒ 24)
    (character : qExpansion 1 f =
      (qExpansion 1 ModularForm.discriminant).divXPowOrder ^ 2 * C48Character.gradeSeries G)
    (vir : VirasoroRelations F ω) (translate : F.translation = μ 0 ω)
    (translateMode : ∀ (n : ℤ) (v x : V),
      μ n (F.translation v) x = -(n : ℂ) • μ (n - 1) v x)
    (highestP : ∀ (p : P) (r : ℤ), 0 < r → μ (r + 1) ω (iP p) = 0)
    (weightThree : ∀ p : P, μ 1 ω (iP p) = (3 : ℂ) • iP p)
    (weightFour : ∀ u : P₄, μ 1 ω (ι₄ u) = (4 : ℂ) • ι₄ u)
    (virAdj : ∀ (r : ℤ) (x y : V),
      form (μ (1 - r) ω x) y = form x (μ (r + 1) ω y))
    (oddAdj : ∀ (p : P) (x y : V), form (μ 1 (iP p) x) y = -form x (μ 3 (iP p) y))
    (evenAdj : ∀ (u : P₄) (j : ℤ) (x y : V),
      form (μ j (ι₄ u) x) y = form x (μ (2 * 4 - 2 - j) (ι₄ u) y))
    (π : V →ₗ[ℂ] V) (fix : π F.vacuum = F.vacuum)
    (map_grade : ∀ {d : ℤ} {v : V}, v ∈ G.grade d → π v ∈ G.grade d)
    (intertwine : ∀ r > (0 : ℤ), ∀ x, μ (r + 1) ω (π x) = π (μ (r + 1) ω x))
    (traceDesign : ∀ (block : Fin 7), 1 ≤ block.val ∧ block.val ≤ 4 →
      ∀ {v : V} (hv : v ∈ G.grade (weight block)),
        LinearMap.trace ℂ (G.grade 3) (G.modeBlock hv 3 3) =
          LinearMap.trace ℂ (G.grade 3) (G.modeBlock (map_grade hv) 3 3))
    (project : ∀ (block : Fin 7), 1 ≤ block.val ∧ block.val ≤ 4 →
      ∀ {v : V}, v ∈ G.grade (weight block) →
        ∃ α : Fin (words block).length → ℂ,
          π v = ∑ q, α q • vacuumWord F ω (word block q))
    (hs : (form.comp iP iP).Nondegenerate)
    (ht : (form.comp ι₄ ι₄).Nondegenerate)
    (π₄ : G.grade 4 →ₗ[ℂ] P₄)
    (orthogonal_projection : ∀ (x : G.grade 4) (u : P₄),
      form (ι₄ (π₄ x)) (ι₄ u) = form (x : V) (ι₄ u)) :
    let hP (p : P) : iP p ∈ G.grade 3 := by
      have hp : (e (p, 0) : V) = iP p := by simpa only [zero_smul, add_zero] using coords (p, 0)
      rw [← hp]
      exact (e (p, 0)).property
    Submodule.span ℂ (Set.range fun ab : P × P =>
      π₄ ⟨μ 1 (iP ab.1) (iP ab.2), G.mode_mem (hP ab.1) (hP ab.2) 1⟩) = ⊤ := by
  intro hP
  have dimFour := (C48Character.grade_finranks_of_character grades h₁ f character).2.1
  have : FiniteDimensional ℂ (G.grade 4) := Module.finite_of_finrank_pos (by rw [dimFour]; decide)
  let product (a b : P) : P₄ := π₄ ⟨μ 1 (iP a) (iP b), G.mode_mem (hP a) (hP b) 1⟩
  let S := Submodule.span ℂ (Set.range fun ab : P × P => product ab.1 ab.2)
  let s := form.comp iP iP
  let t := form.comp ι₄ ι₄
  have hQ (u : P₄) : ι₄ u ∈ G.grade 4 := u.val.property
  have highestQ (u : P₄) (r : ℤ) (hr : 0 < r) : μ (r + 1) ω (ι₄ u) = 0 :=
    LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp u.property ⟨r, hr⟩)
  have adj₃ (u : P₄) (x y : V) : form (μ 3 (ι₄ u) x) y = form x (μ 3 (ι₄ u) y) :=
    evenAdj u 3 x y
  let A (u : P₄) := compressedMode G e (hQ u)
  have mode (u : P₄) (a : P) : μ 3 (ι₄ u) (iP a) = iP (A u a) := by
    have comm := primary_commutator translateMode (by rw [translate]) (h := 4)
      (by simpa using weightFour u) (highestQ u)
    have kill : μ 3 (ι₄ u) vacuumLine = 0 := by
      simpa only [show (-3 : ℤ) + 1 = -2 by decide] using
        kills_vacuum_descendant (fun m j => comm m j F.vacuum) (-3) 3 (by decide) (by decide)
    have block := mode_block G (hQ u) iP e coords (primary_orthogonal grades highestP virAdj)
      (vacuum_line_norm grades vir virAdj) kill (adj₃ u) (a, 0)
    have h := congrArg (fun z : P × ℂ => (e z : V)) block
    change (e (e.symm (G.modeBlock (hQ u) 3 3 (e (a, 0)))) : V) =
      (e (A u a, 0) : V) at h
    rw [e.apply_symm_apply, coords (A u a, 0)] at h
    change μ 3 (ι₄ u) (e (a, 0) : V) = iP (A u a) + (0 : ℂ) • vacuumLine at h
    simpa only [coords (a, 0), zero_smul, add_zero] using h
  have translation_pair (b : P) (x : V) : form (F.translation x) (iP b) = 0 := by
    rw [translate]
    change form (μ (1 - 1) ω x) (iP b) = 0
    rw [virAdj, highestP b 1 (by decide), map_zero]
  have product_pair (a b : P) (u : P₄) : t (product a b) u = -s (A u a) b := by
    obtain ⟨finite, skew⟩ := (SkewSymmetry.skew_symmetry F (iP a) (ι₄ u)).1 3
    let term (j : ℕ) := (((-1 : ℂ) ^ (3 + (j : ℤ) + 1)) / (j.factorial : ℂ)) •
      (F.translation ^ j) (μ (3 + j) (ι₄ u) (iP a))
    change μ 3 (iP a) (ι₄ u) = ∑ᶠ j, term j at skew
    change Function.HasFiniteSupport term at finite
    have skew_pair : form (μ 3 (iP a) (ι₄ u)) (iP b) = form (μ 3 (ι₄ u) (iP a)) (iP b) := by
      change form.flip (iP b) (μ 3 (iP a) (ι₄ u)) = _
      rw [skew, map_finsum _ finite, finsum_eq_single _ 0]
      · change form (term 0) (iP b) = _
        norm_num [term, Module.End.one_apply]
      · intro j hj
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
        change form (term (k + 1)) (iP b) = 0
        dsimp only [term]
        rw [form.map_smul₂, pow_succ', Module.End.mul_apply, translation_pair, smul_zero]
    change form (ι₄ (product a b)) (ι₄ u) = -form (iP (A u a)) (iP b)
    dsimp only [product]
    rw [orthogonal_projection, oddAdj, grades.symmetric.eq (iP b),
      skew_pair, mode]
  have annihilator : t.orthogonal S = ⊥ := by
    apply eq_bot_iff.mpr
    intro u hu
    have action_zero : A u = 0 := by
      apply LinearMap.ext
      intro a
      change A u a = 0
      apply hs.1
      intro b
      have hpair := (LinearMap.BilinForm.mem_orthogonal_iff.mp hu) (product a b)
        (Submodule.subset_span ⟨(a, b), rfl⟩)
      rw [product_pair, neg_eq_zero] at hpair
      exact hpair
    rw [Submodule.mem_bot]
    apply ht.2
    intro v
    have tr := trace_compressed_weightFour_pair G (hQ v) (hQ u) h₁ grades iP e coords
      f character vir translate translateMode highestP weightThree virAdj
      (weightFour v) (weightFour u) (highestQ v) (highestQ u) (evenAdj v) (adj₃ u)
      π fix map_grade intertwine traceDesign project
    change LinearMap.trace ℂ P ((A v).comp (A u)) = 1593 * t v u at tr
    rw [action_zero, LinearMap.comp_zero, map_zero] at tr
    exact (mul_eq_zero.mp tr.symm).resolve_left (by norm_num)
  have symmetric : t.IsSymm := ⟨fun u v => grades.symmetric.eq (ι₄ u) (ι₄ v)⟩
  change S = ⊤
  rw [← t.orthogonal_orthogonal ht symmetric.isRefl S, annihilator,
    LinearMap.BilinForm.orthogonal_bot]

#print axioms weightFourPrimary
#print axioms span_projected_modeOne

end

end D5.S3.VertexAlgebra.StateField.C48EvenPrimaryTrace
