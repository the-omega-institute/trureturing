/- GID: D5/S3/VertexAlgebra/Moonshine/QuaternionFourierWitness
   generality: G
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:registration-audit-pending)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Dimension.Finrank]
   utility: none
   digest: A five-dimensional isotropic Fourier space with full deleted-module projections. -/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.ReduceModChar

/-! Omega original.

The finite linear construction in trureturing-requests #1392, from sections 1
and 5 of the explicit quaternion obstruction. The coefficient field has
characteristic two and a root `ω² + ω + 1 = 0`. For Hermitian isotropy its
involution sends `ω` to `ω²`, as does conjugation on `𝔽₄`.

The parameter map has modes `s₀ b`, `s₁ a + s₂ c`, `s₃ a + s₄ d`.
Injectivity, full projections and stability are proved by coordinate
identities; Hermitian isotropy is a direct expansion. This is symbolic
linear algebra over the coefficient field, rather than enumeration.

The cohomology, quaternion lifts, Monster fusion and VOA bridge remain
outside this module: https://github.com/the-omega-institute/trureturing-requests/issues/1392.
The source-bound four-slot escape audit is unfinished; no validated
registration is asserted.
-/

set_option autoImplicit false

public section

open scoped BigOperators

namespace D5.S3.VertexAlgebra.Moonshine.QuaternionFourierWitness

variable {K : Type*} [Field K] [CharP K 2]

/-- The deleted five-coordinate permutation module. -/
def deleted : Submodule K (Fin 5 → K) where
  carrier := {v | ∑ j, v j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    change ∑ j, v j = 0 at hv
    change ∑ j, w j = 0 at hw
    change ∑ j, (v j + w j) = 0
    rw [Finset.sum_add_distrib, hv, hw, add_zero]
  smul_mem' := by
    intro r v hv
    change ∑ j, r * v j = 0
    change ∑ j, v j = 0 at hv
    rw [← Finset.mul_sum, hv, mul_zero]

/-- The four vectors of the deleted permutation model. -/
def a : Fin 5 → K := ![1, 1, 0, 0, 0]
def b : Fin 5 → K := ![1, 0, 1, 0, 0]
def c : Fin 5 → K := ![0, 0, 1, 1, 0]
def d : Fin 5 → K := ![0, 0, 1, 0, 1]

/-- Fourier synthesis with the restricted mode spaces `⟨b⟩`, `⟨a,c⟩`, `⟨a,d⟩`. -/
def fourier (ω : K) (s : Fin 5 → K) : Fin 3 → Fin 5 → K :=
  let x := s 0 • b
  let y := s 1 • a + s 2 • c
  let z := s 3 • a + s 4 • d
  ![x + y + z, x + ω • y + ω ^ 2 • z, x + ω ^ 2 • y + ω • z]

/-- The synthesis map is a linear map of actual vector spaces. -/
def fourierMap (ω : K) : (Fin 5 → K) →ₗ[K] (Fin 3 → Fin 5 → K) where
  toFun := fourier ω
  map_add' := by
    intro s t
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fourier, a, b, c, d, Pi.add_apply, smul_eq_mul] <;> ring
  map_smul' := by
    intro r s
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fourier, a, b, c, d, smul_eq_mul] <;> ring

/-- The correlated space, viewed in the ambient cube. -/
def space (ω : K) : Submodule K (Fin 3 → Fin 5 → K) := (fourierMap ω).range

private theorem root_square {ω : K} (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 2 = ω + 1 := by
  apply CharTwo.add_eq_zero.mp
  simpa only [add_assoc] using hω

omit [CharP K 2] in
private theorem root_ne_zero {ω : K} (hω : ω ^ 2 + ω + 1 = 0) : ω ≠ 0 := by
  intro h
  simp [h] at hω

private theorem root_ne_one {ω : K} (hω : ω ^ 2 + ω + 1 = 0) : ω ≠ 1 := by
  intro h
  simp [h, CharTwo.add_self_eq_zero] at hω

private theorem root_cube {ω : K} (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 3 = 1 := by
  apply CharTwo.add_eq_zero.mp
  calc
    ω ^ 3 + 1 = (ω + 1) * (ω ^ 2 + ω + 1) := by ring_nf; reduce_mod_char!
    _ = 0 := by rw [hω, mul_zero]

/-- Every vector of the correlated space lies in the cube of the deleted module. -/
theorem space_deleted (ω : K) {w : Fin 3 → Fin 5 → K} (hw : w ∈ space ω) :
    ∀ i, w i ∈ deleted (K := K) := by
  rcases hw with ⟨s, rfl⟩
  intro i
  change ∑ j, fourier ω s i j = 0
  fin_cases i <;>
    simp [fourier, a, b, c, d, Fin.sum_univ_succ, smul_eq_mul] <;>
    ring_nf <;> reduce_mod_char!

private def recover (ω : K) (w : Fin 3 → Fin 5 → K) : Fin 5 → K :=
  ![w 0 0 + w 1 0 + w 2 0,
    w 0 1 + ω ^ 2 * w 1 1 + ω * w 2 1,
    w 0 3 + ω ^ 2 * w 1 3 + ω * w 2 3,
    w 0 1 + ω * w 1 1 + ω ^ 2 * w 2 1,
    w 0 4 + ω * w 1 4 + ω ^ 2 * w 2 4]

private theorem recover_fourier {ω : K} (hω : ω ^ 2 + ω + 1 = 0) (s : Fin 5 → K) :
    recover ω (fourier ω s) = s := by
  have h2 := root_square hω
  have h3 := root_cube hω
  have h4 : ω ^ 4 = ω := by rw [show 4 = 3 + 1 from rfl, pow_add, h3]; simp
  ext j
  fin_cases j <;>
    simp [recover, fourier, a, b, c, d, smul_eq_mul] <;>
    ring_nf <;> reduce_mod_char! <;> simp only [h2, h3, h4] <;>
    ring_nf <;> reduce_mod_char!

/-- The five scalar parameters are independent: the correlated space has rank five. -/
theorem space_finrank {ω : K} (hω : ω ^ 2 + ω + 1 = 0) :
    Module.finrank K (space ω) = 5 := by
  have hinj : Function.Injective (fourierMap ω) := by
    intro s t h
    have := congrArg (recover ω) h
    exact (recover_fourier hω s).symm.trans (this.trans (recover_fourier hω t))
  change Module.finrank K (fourierMap ω).range = 5
  rw [LinearMap.finrank_range_of_inj hinj]
  exact Module.finrank_fin_fun K

/-- Pure cyclic rotation of the three external positions. -/
def rotate (w : Fin 3 → Fin 5 → K) : Fin 3 → Fin 5 → K := ![w 1, w 2, w 0]

private theorem rotate_fourier {ω : K} (hω : ω ^ 2 + ω + 1 = 0) (s : Fin 5 → K) :
    rotate (fourier ω s) = fourier ω
      ![s 0, ω * s 1, ω * s 2, ω ^ 2 * s 3, ω ^ 2 * s 4] := by
  have h2 := root_square hω
  have h3 := root_cube hω
  have h4 : ω ^ 4 = ω := by rw [show 4 = 3 + 1 from rfl, pow_add, h3]; simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotate, fourier, a, b, c, d, smul_eq_mul] <;>
    ring_nf <;> reduce_mod_char! <;> simp only [h2, h3, h4] <;>
    ring_nf <;> reduce_mod_char!

/-- The space is invariant under cyclic rotation. -/
theorem rotate_mem {ω : K} (hω : ω ^ 2 + ω + 1 = 0)
    {w : Fin 3 → Fin 5 → K} (hw : w ∈ space ω) : rotate w ∈ space ω := by
  rcases hw with ⟨s, rfl⟩
  exact ⟨_, (rotate_fourier hω s).symm⟩

private theorem projection_zero {ω : K} (v : Fin 5 → K) (hv : v ∈ deleted (K := K)) :
    fourier ω ![v 0 + v 1, v 1, v 3, 0, v 4] 0 = v := by
  have hsum : v 0 + v 1 + v 2 + v 3 + v 4 = 0 := by
    simpa [deleted, Fin.sum_univ_succ, add_assoc] using hv
  ext j
  fin_cases j <;>
    simp [fourier, a, b, c, d, smul_eq_mul] <;>
    (try ring_nf) <;> reduce_mod_char!
  exact (CharTwo.add_eq_zero.mp (by convert hsum using 1 <;> ring)).symm

/-- Each of the three projections is onto the entire deleted module. -/
theorem space_projects {ω : K} (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 3)
    (v : Fin 5 → K) (hv : v ∈ deleted (K := K)) :
    ∃ w ∈ space ω, w i = v := by
  let w := fourier ω ![v 0 + v 1, v 1, v 3, 0, v 4]
  have hw : w ∈ space ω := ⟨_, rfl⟩
  have hp : w 0 = v := projection_zero v hv
  fin_cases i
  · exact ⟨w, hw, hp⟩
  · exact ⟨rotate (rotate w), rotate_mem hω (rotate_mem hω hw), hp⟩
  · exact ⟨rotate w, rotate_mem hω hw, hp⟩

/-- The transposition of the first two internal positions. -/
def transpose12 (v : Fin 5 → K) : Fin 5 → K := ![v 1, v 0, v 2, v 3, v 4]

/-- The even plane of internal transpositions, parametrized by its first two bits. -/
def evenTranspositions (p q : Bool) (w : Fin 3 → Fin 5 → K) : Fin 3 → Fin 5 → K :=
  ![if p then transpose12 (w 0) else w 0,
    if q then transpose12 (w 1) else w 1,
    if xor p q then transpose12 (w 2) else w 2]

private theorem even_fourier {ω : K} (hω : ω ^ 2 + ω + 1 = 0)
    (p q : Bool) (s : Fin 5 → K) :
    evenTranspositions p q (fourier ω s) = fourier ω
      ![s 0,
        s 1 + s 0 * ((if p then 1 else 0) + ω ^ 2 * (if q then 1 else 0) +
          ω * (if xor p q then 1 else 0)),
        s 2,
        s 3 + s 0 * ((if p then 1 else 0) + ω * (if q then 1 else 0) +
          ω ^ 2 * (if xor p q then 1 else 0)),
        s 4] := by
  have h2 := root_square hω
  have h3 := root_cube hω
  have h4 : ω ^ 4 = ω := by rw [show 4 = 3 + 1 from rfl, pow_add, h3]; simp
  cases p <;> cases q <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [evenTranspositions, transpose12, fourier, a, b, c, d,
      smul_eq_mul] <;>
    ring_nf <;> reduce_mod_char! <;> simp only [h2, h3, h4] <;>
    ring_nf <;> reduce_mod_char!

/-- All four elements of the even transposition plane preserve the space. -/
theorem evenTranspositions_mem {ω : K} (hω : ω ^ 2 + ω + 1 = 0)
    (p q : Bool) {w : Fin 3 → Fin 5 → K} (hw : w ∈ space ω) :
    evenTranspositions p q w ∈ space ω := by
  rcases hw with ⟨s, rfl⟩
  exact ⟨_, (even_fourier hω p q s).symm⟩

/-- Sum of the three Hermitian dot products, linear in the first variable. -/
def hermitian [StarRing K] (v w : Fin 3 → Fin 5 → K) : K :=
  ∑ i, ∑ j, v i j * star (w i j)

/-- The whole space is totally isotropic, including mixed pairs of vectors. -/
theorem space_totally_isotropic [StarRing K] {ω : K}
    (hω : ω ^ 2 + ω + 1 = 0) (hstar : star ω = ω ^ 2)
    {v w : Fin 3 → Fin 5 → K} (hv : v ∈ space ω) (hw : w ∈ space ω) :
    hermitian v w = 0 := by
  rcases hv with ⟨s, rfl⟩
  rcases hw with ⟨t, rfl⟩
  have h2 := root_square hω
  have h3 := root_cube hω
  have h4 : ω ^ 4 = ω := by rw [show 4 = 3 + 1 from rfl, pow_add, h3]; simp
  have h5 : ω ^ 5 = ω ^ 2 := by rw [show 5 = 3 + 2 from rfl, pow_add, h3]; simp
  have h6 : ω ^ 6 = 1 := by rw [show 6 = 3 + 3 from rfl, pow_add, h3]; simp
  simp [hermitian, fourierMap, fourier, a, b, c, d, Fin.sum_univ_succ,
    smul_eq_mul, star_add, star_mul, star_pow, hstar]
  ring_nf
  reduce_mod_char!
  simp only [h2, h3, h4, h5, h6]
  ring_nf
  reduce_mod_char!

/-- The explicit vector used by the quaternion lift construction. -/
def u (ω : K) : Fin 3 → Fin 5 → K :=
  ![![0, 1, 0, ω, ω ^ 2], ![0, 1, 0, ω ^ 2, ω], ![1, 0, 1, 1, 1]]

/-- The number of nonzero internal entries of a word. -/
noncomputable def weight (v : Fin 5 → K) : ℕ := by
  classical
  exact ∑ j, if v j = 0 then 0 else 1

private theorem u_fourier {ω : K} (hω : ω ^ 2 + ω + 1 = 0) :
    fourier ω ![1, ω, ω, ω ^ 2, ω ^ 2] = u ω := by
  have h2 := root_square hω
  have h3 := root_cube hω
  have h4 : ω ^ 4 = ω := by rw [show 4 = 3 + 1 from rfl, pow_add, h3]; simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fourier, u, a, b, c, d, smul_eq_mul] <;>
    ring_nf <;> reduce_mod_char! <;> simp only [h2, h3, h4] <;>
    ring_nf <;> reduce_mod_char!

/-- Both displayed generators of the binary plane belong to the correlated space. -/
theorem witness_mem {ω : K} (hω : ω ^ 2 + ω + 1 = 0) :
    u ω ∈ space ω ∧ ω • u ω ∈ space ω := by
  have hu : u ω ∈ space ω := ⟨_, u_fourier hω⟩
  exact ⟨hu, (space ω).smul_mem ω hu⟩

omit [CharP K 2] in
private theorem weight_smul (v : Fin 5 → K) {r : K} (hr : r ≠ 0) :
    weight (r • v) = weight v := by
  classical
  simp [weight, smul_eq_mul, hr]

/-- Each nonzero binary combination has weight three in the first two factors
and four equal nonzero entries in the third. The scalar list represents
`u`, `ωu`, and their binary sum `(1+ω)u`. -/
theorem witness_incidences {ω : K} (hω : ω ^ 2 + ω + 1 = 0)
    (r : K) (hr : r = 1 ∨ r = ω ∨ r = 1 + ω) :
    u ω + ω • u ω = (1 + ω) • u ω ∧ u ω ≠ ω • u ω ∧
      r ≠ 0 ∧ weight (r • u ω 0) = 3 ∧ weight (r • u ω 1) = 3 ∧
      weight (r • u ω 2) = 4 ∧
      r • u ω 2 = ![r, 0, r, r, r] := by
  classical
  have hne := root_ne_zero hω
  have hne1 := root_ne_one hω
  have hr0 : r ≠ 0 := by
    rcases hr with rfl | rfl | rfl
    · exact one_ne_zero
    · exact hne
    · intro h
      exact hne1 ((CharTwo.add_eq_zero.mp h).symm)
  refine ⟨?_, ?_, hr0, ?_, ?_, ?_, ?_⟩
  · simp [add_smul]
  · intro h
    apply hne1
    simpa [u, smul_eq_mul] using (congrArg (fun w => w 0 1) h).symm
  · rw [weight_smul _ hr0]
    simp [weight, u, Fin.sum_univ_succ, hne, pow_ne_zero _ hne]
  · rw [weight_smul _ hr0]
    simp [weight, u, Fin.sum_univ_succ, hne, pow_ne_zero _ hne]
  · rw [weight_smul _ hr0]
    simp [weight, u, Fin.sum_univ_succ]
  · ext j
    fin_cases j <;> simp [u, smul_eq_mul]

end D5.S3.VertexAlgebra.Moonshine.QuaternionFourierWitness
