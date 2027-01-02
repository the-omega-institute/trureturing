/- GID: D5/S3/FiniteGroups/RegularRepresentation/TwistedCoefficientRadical
   generality: G
   mirror-B: none(waiver:algebraically-proved)
   mirror-E: none(waiver:exact-finite-matrix)
   anchors: [mathlib/module/Mathlib.Data.Matrix.Basic,
             mathlib/module/Mathlib.LinearAlgebra.Dimension.Constructions]
   utility: none
   digest: Actual monomial projective regular matrices reconstruct coefficients
   from one column; their common centralizer inside the coefficient image is
   precisely the radical-supported coefficient space. -/

import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

noncomputable section

namespace D5.S3.FiniteGroups.TwistedCoefficientRadical

universe u v

variable (B : Type u) (K : Type v) [AddCommGroup B] [Field K]

/-- Normalized nonzero scalar cocycle, in the order of matrix multiplication. -/
structure Cocycle where
  phase : B → B → K
  unit_left : ∀ b, phase 0 b = 1
  unit_right : ∀ a, phase a 0 = 1
  nonzero : ∀ a b, phase a b ≠ 0
  cocycle : ∀ a b j,
    phase a (b + j) * phase b j = phase a b * phase (a + b) j

variable {B K} [Fintype B] [DecidableEq B]

/-- The actual projective regular matrix, with its occupied row in column j. -/
def basisMatrix (c : Cocycle B K) (a : B) : Matrix B B K :=
  Matrix.of (fun i j => if i = a + j then c.phase a j else 0)

omit [Fintype B] in
theorem basisMatrix_apply (c : Cocycle B K) (a i j : B) :
    basisMatrix c a i j = if i = a + j then c.phase a j else 0 := rfl

/-- Matrix multiplication is exactly the cocycle product, not an abstract
    selected-basis-word axiom. -/
theorem basisMatrix_mul (c : Cocycle B K) (a b : B) :
    basisMatrix c a * basisMatrix c b =
      c.phase a b • basisMatrix c (a + b) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (b + j)]
  · by_cases h : i = (a + b) + j
    · simp only [basisMatrix_apply, h, add_assoc, ite_true, Matrix.smul_apply, smul_eq_mul]
      exact c.cocycle a b j
    · have h' : i ≠ a + (b + j) := by simpa [add_assoc] using h
      simp [basisMatrix_apply, h, h']
  · intro x _ hx
    simp [basisMatrix_apply, hx]
  · simp

omit [Fintype B] in
theorem basisMatrix_zero (c : Cocycle B K) :
    basisMatrix c 0 = 1 := by
  ext i j
  simp [basisMatrix_apply, Matrix.one_apply, c.unit_left]

/-- The actual coefficient image in the finite matrix algebra. -/
def combination (c : Cocycle B K) (f : B → K) : Matrix B B K :=
  ∑ a : B, f a • basisMatrix c a

/-- Every matrix entry decodes the unique translation coefficient, with
    its exact scalar cocycle weight. -/
theorem combination_apply (c : Cocycle B K) (f : B → K) (i j : B) :
    combination c f i j = f (i - j) * c.phase (i - j) j := by
  classical
  rw [combination, Matrix.sum_apply, Finset.sum_eq_single (i - j)]
  · have h : i = (i - j) + j := (sub_add_cancel i j).symm
    rw [Matrix.smul_apply, basisMatrix_apply, ite_eq_left h, smul_eq_mul]
  · intro a _ ha
    have hh : i ≠ a + j := by
      intro he
      exact ha (eq_sub_iff_add_eq.mpr he.symm)
    simp [basisMatrix_apply, hh]
  · simp

/-- The normalized distinguished column reconstructs the entire coefficient
    table exactly, including zero coefficients. -/
theorem combination_column_zero (c : Cocycle B K) (f : B → K) (i : B) :
    combination c f i 0 = f i := by
  simp [combination_apply, c.unit_right]

theorem combination_injective (c : Cocycle B K) :
    Function.Injective (combination c) := by
  intro f g h
  funext a
  have h' := congrArg (fun M : Matrix B B K => M a 0) h
  simpa only [combination_column_zero] using h'

/-- The coefficient read of a right translate, at the actual output row a+b. -/
theorem combination_mul_basis_column (c : Cocycle B K) (f : B → K) (a b : B) :
    (combination c f * basisMatrix c b) (a + b) 0 =
      f a * c.phase a b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · simp [basisMatrix_apply, combination_apply, c.unit_right]
  · intro i _ hi
    simp [basisMatrix_apply, hi]
  · simp

/-- The corresponding left translate uses the reversed cocycle phase. -/
theorem basis_mul_combination_column (c : Cocycle B K) (f : B → K) (a b : B) :
    (basisMatrix c b * combination c f) (a + b) 0 =
      c.phase b a * f a := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · simp [basisMatrix_apply, add_comm a b, combination_column_zero]
  · intro i _ hi
    have h : a + b ≠ b + i := by
      intro eq
      have eq' : b + a = b + i := by simpa only [add_comm a b] using eq
      exact hi (add_left_cancel eq').symm
    simp [basisMatrix_apply, h]
  · simp

/-- It is equivalent to use the radical of the cocycle commutator. -/
def Radical (c : Cocycle B K) (a : B) : Prop :=
  ∀ b, c.phase a b = c.phase b a

/-- Centrality among actual projective regular matrices is precisely support
    on the radical. Necessity uses the literal output row read, so no
    independence of a symbolic quotient is assumed. -/
theorem combination_commutes_iff (c : Cocycle B K) (f : B → K) :
    (∀ b, combination c f * basisMatrix c b =
      basisMatrix c b * combination c f) ↔
      ∀ a, f a ≠ 0 → Radical c a := by
  constructor
  · intro h a ha b
    have hh := congrArg (fun M : Matrix B B K => M (a + b) 0) (h b)
    rw [combination_mul_basis_column, basis_mul_combination_column] at hh
    exact mul_left_cancel₀ ha (by simpa only [mul_comm (c.phase b a) (f a)] using hh)
  · intro h b
    simp only [combination, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : f a = 0
    · simp [ha]
    · have hab := h a ha b
      simp only [Matrix.smul_mul, Matrix.mul_smul, basisMatrix_mul]
      rw [hab, add_comm a b]

/-- The coefficient space of the center inside the twisted coefficient image. -/
def centralCoeffSpace (c : Cocycle B K) : Submodule K (B → K) where
  carrier := { f | ∀ a, ¬ Radical c a → f a = 0 }
  zero_mem' := by intro a _; rfl
  add_mem' := by
    intro f g hf hg a ha
    change f a + g a = 0
    rw [hf a ha, hg a ha, zero_add]
  smul_mem' := by
    intro k f hf a ha
    change k * f a = 0
    rw [hf a ha, mul_zero]

theorem mem_centralCoeffSpace_iff (c : Cocycle B K) (f : B → K) :
    f ∈ centralCoeffSpace c ↔
      ∀ b, combination c f * basisMatrix c b =
        basisMatrix c b * combination c f := by
  classical
  rw [combination_commutes_iff]
  change (∀ a, ¬ Radical c a → f a = 0) ↔ (∀ a, f a ≠ 0 → Radical c a)
  constructor
  · intro h a hf
    by_contra hNot
    exact hf (h a hNot)
  · intro h a hNot
    by_contra hf
    exact hNot (h a hf)

/-- Exact central coordinates: restrict to the radical; extend by zero. -/
def centralCoordinateEquiv (c : Cocycle B K) :
    centralCoeffSpace c ≃ₗ[K] ({a : B // Radical c a} → K) := by
  classical
  let G : ({a : B // Radical c a} → K) → centralCoeffSpace c :=
    fun g => ⟨(fun a => if h : Radical c a then g ⟨a,h⟩ else 0), by
      intro a ha
      simp [ha]⟩
  exact
    { toFun := fun f a => f.val a.val
      invFun := G
      left_inv := by
        intro f
        apply Subtype.ext
        funext a
        by_cases ha : Radical c a
        · simp [G, ha]
        · have hf : f.val a = 0 := f.property a ha
          simp [G, ha, hf]
      right_inv := by
        intro g
        funext a
        simp [G, a.property]
      map_add' := by intro f g; rfl
      map_smul' := by intro k f; rfl }

omit [DecidableEq B] in
theorem centralCoeffSpace_finrank (c : Cocycle B K) :
    Module.finrank K (centralCoeffSpace c) =
      Nat.card {a : B // Radical c a} := by
  classical
  let : Fintype {a : B // Radical c a} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact (centralCoordinateEquiv c).finrank_eq.trans
    (Module.finrank_fintype_fun_eq_card K)


/-- The concrete coefficient inclusion is linear. -/
def combinationLinear (c : Cocycle B K) : (B → K) →ₗ[K] Matrix B B K where
  toFun := combination c
  map_add' := by
    intro f g
    ext i j
    simp [combination_apply, add_mul]
  map_smul' := by
    intro k f
    ext i j
    simp [combination_apply, smul_eq_mul, mul_assoc]

theorem combinationLinear_apply (c : Cocycle B K) (f : B → K) :
    combinationLinear c f = combination c f := rfl

/-- The finite matrix span of the twisted basis. -/
def twistedSpace (c : Cocycle B K) : Submodule K (Matrix B B K) :=
  (combinationLinear c).range

theorem basisMatrix_mem_twistedSpace (c : Cocycle B K) (a : B) :
    basisMatrix c a ∈ twistedSpace c := by
  classical
  refine ⟨(fun b => if b = a then 1 else 0), ?_⟩
  change (∑ b : B, (if b = a then (1 : K) else 0) • basisMatrix c b) =
    basisMatrix c a
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

/-- The coefficient image is closed under the actual matrix product. -/
theorem twistedSpace_mul_mem (c : Cocycle B K) (M N : Matrix B B K)
    (hM : M ∈ twistedSpace c) (hN : N ∈ twistedSpace c) :
    M * N ∈ twistedSpace c := by
  obtain ⟨f, rfl⟩ := hM
  obtain ⟨g, rfl⟩ := hN
  simp only [combinationLinear_apply, combination, Finset.sum_mul, Finset.mul_sum]
  apply Submodule.sum_mem (twistedSpace c)
  intro a _
  apply Submodule.sum_mem (twistedSpace c)
  intro b _
  simp only [Matrix.smul_mul, Matrix.mul_smul, basisMatrix_mul]
  exact Submodule.smul_mem (twistedSpace c) _
    (Submodule.smul_mem (twistedSpace c) _
      (Submodule.smul_mem (twistedSpace c) _
        (basisMatrix_mem_twistedSpace c (b+a))))

theorem twistedSpace_one_mem (c : Cocycle B K) :
    (1 : Matrix B B K) ∈ twistedSpace c := by
  rw [← basisMatrix_zero c]
  exact basisMatrix_mem_twistedSpace c 0

/-- Commutation with the concrete finite basis tests commutation with its
    entire actual linear image. -/
theorem commute_twistedSpace_iff (c : Cocycle B K) (M : Matrix B B K) :
    (∀ N ∈ twistedSpace c, M * N = N * M) ↔
      ∀ b, M * basisMatrix c b = basisMatrix c b * M := by
  constructor
  · intro h b
    exact h _ (basisMatrix_mem_twistedSpace c b)
  · intro h N hN
    obtain ⟨f, rfl⟩ := hN
    simp only [combinationLinear_apply, combination, Finset.sum_mul,
      Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
    exact Finset.sum_congr rfl (fun b _ => congrArg (fun Q => f b • Q) (h b))

/-- Actual matrix inclusion of radical-supported central coefficients. -/
def centralMatrixMap (c : Cocycle B K) :
    centralCoeffSpace c →ₗ[K] Matrix B B K :=
  (combinationLinear c).comp (centralCoeffSpace c).subtype

theorem centralMatrixMap_injective (c : Cocycle B K) :
    Function.Injective (centralMatrixMap c) := by
  intro x y h
  apply Subtype.ext
  exact combination_injective c h

/-- Its image is exactly the center of the actual closed product span. -/
theorem centralMatrixMap_range_iff (c : Cocycle B K) (M : Matrix B B K) :
    M ∈ (centralMatrixMap c).range ↔
      M ∈ twistedSpace c ∧ ∀ N ∈ twistedSpace c, M * N = N * M := by
  constructor
  · rintro ⟨f, rfl⟩
    constructor
    · exact ⟨f.val, rfl⟩
    · rw [commute_twistedSpace_iff]
      exact (mem_centralCoeffSpace_iff c f.val).mp f.property
  · rintro ⟨⟨f, rfl⟩, h⟩
    have hf : f ∈ centralCoeffSpace c := by
      apply (mem_centralCoeffSpace_iff c f).mpr
      exact (commute_twistedSpace_iff c (combination c f)).mp h
    exact ⟨⟨f,hf⟩, rfl⟩

/-- The actual central subspace of the twisted regular matrix image has
    dimension the number of radical elements. -/
theorem centralMatrixMap_finrank_range (c : Cocycle B K) :
    Module.finrank K (centralMatrixMap c).range =
      Nat.card {a : B // Radical c a} := by
  rw [LinearMap.finrank_range_of_inj (centralMatrixMap_injective c)]
  exact centralCoeffSpace_finrank c


omit [Fintype B] [DecidableEq B] in
/-- The radical of a normalized nonzero bicharacter-type commutator is an
    actual additive subgroup; this follows from the cocycle identities
    directly, without importing a projective-representation quotient. -/
theorem radical_zero (c : Cocycle B K) : Radical c (0 : B) := by
  intro b
  rw [c.unit_left, c.unit_right]

omit [Fintype B] [DecidableEq B] in
theorem radical_add (c : Cocycle B K) {a b : B}
    (ha : Radical c a) (hb : Radical c b) : Radical c (a+b) := by
  intro j
  apply mul_left_cancel₀ (c.nonzero a b)
  calc
    c.phase a b * c.phase (a+b) j =
        c.phase a (b+j) * c.phase b j := (c.cocycle a b j).symm
    _ = c.phase a (j+b) * c.phase j b := by rw [add_comm b j, hb j]
    _ = c.phase a j * c.phase (a+j) b := c.cocycle a j b
    _ = c.phase j a * c.phase (j+a) b := by rw [ha j, add_comm a j]
    _ = c.phase j (a+b) * c.phase a b := (c.cocycle j a b).symm
    _ = c.phase a b * c.phase j (a+b) := mul_comm _ _

omit [Fintype B] [DecidableEq B] in
theorem radical_neg (c : Cocycle B K) {a : B}
    (ha : Radical c a) : Radical c (-a) := by
  intro j
  apply mul_left_cancel₀ (c.nonzero a (-a+j))
  calc
    c.phase a (-a+j) * c.phase (-a) j =
        c.phase a (-a) * c.phase (a + -a) j := c.cocycle a (-a) j
    _ = c.phase a (-a) := by rw [add_neg_cancel, c.unit_left, mul_one]
    _ = c.phase j a * c.phase (j+a) (-a) := by
      simpa only [add_neg_cancel, c.unit_right, one_mul] using c.cocycle j a (-a)
    _ = c.phase a j * c.phase (a+j) (-a) := by rw [ha j, add_comm a j]
    _ = c.phase a (j + -a) * c.phase j (-a) := (c.cocycle a j (-a)).symm
    _ = c.phase a (-a+j) * c.phase j (-a) := by rw [add_comm j (-a)]

def radicalSubgroup (c : Cocycle B K) : AddSubgroup B where
  carrier := { a | Radical c a }
  zero_mem' := radical_zero c
  add_mem' := radical_add c
  neg_mem' := radical_neg c

/-- Exact coefficient shift under an actual left basis multiplication. -/
def leftShift (c : Cocycle B K) (q : B) (f : B → K) : B → K :=
  fun a => c.phase q (a-q) * f (a-q)

omit [Fintype B] [DecidableEq B] in
theorem leftShift_zero_iff (c : Cocycle B K) (q : B) (f : B → K) (a : B) :
    leftShift c q f a = 0 ↔ f (a-q) = 0 := by
  simp [leftShift, mul_eq_zero, c.nonzero]

theorem basisMatrix_mul_combination (c : Cocycle B K) (q : B) (f : B → K) :
    basisMatrix c q * combination c f = combination c (leftShift c q f) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (i-q)]
  · let a := i-q-j
    have hi : i = q+(i-q) := by rw [add_comm, sub_add_cancel]
    have h1 : i-q = a+j := by dsimp [a]; exact (sub_add_cancel (i-q) j).symm
    have hsub : i-j-q = a := by
      simp [a, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
    have h2 : i-j = q+a := by
      rw [← hsub, add_comm, sub_add_cancel]
    rw [basisMatrix_apply, ite_eq_left hi, combination_apply, combination_apply, leftShift]
    rw [hsub, h1, h2, add_sub_cancel_right]
    change c.phase q (a+j) * (f a * c.phase a j) =
      (c.phase q a * f a) * c.phase (q+a) j
    calc
      c.phase q (a+j) * (f a * c.phase a j) =
          f a * (c.phase q (a+j) * c.phase a j) := by
        simp [mul_left_comm]
      _ = f a * (c.phase q a * c.phase (q+a) j) := by rw [c.cocycle]
      _ = (c.phase q a * f a) * c.phase (q+a) j := by
        simp [mul_assoc, mul_comm]
  · intro b _ hb
    have h : i ≠ q+b := by
      intro eq
      apply hb
      exact eq_sub_iff_add_eq.mpr (by simpa [add_comm q b] using eq.symm)
    simp [basisMatrix_apply, h]
  · simp

/-- A translated central coefficient space is exactly the functions supported
    on the corresponding radical coset. -/
def cosetCoeffSpace (c : Cocycle B K) (q : B) : Submodule K (B → K) where
  carrier := {f | ∀ a, ¬ Radical c (a-q) → f a = 0}
  zero_mem' := by intro a _; rfl
  add_mem' := by
    intro f g hf hg a ha
    change f a + g a = 0
    rw [hf a ha, hg a ha, zero_add]
  smul_mem' := by
    intro k f hf a ha
    change k * f a = 0
    rw [hf a ha, mul_zero]

/-- The actual coefficient shift is a linear equivalence from the center
    coordinates onto one coset's full coefficient space. -/
def translateCentralEquiv (c : Cocycle B K) (q : B) :
    centralCoeffSpace c ≃ₗ[K] cosetCoeffSpace c q := by
  classical
  let F : centralCoeffSpace c → cosetCoeffSpace c q :=
    fun f => ⟨leftShift c q f.val, by
      intro a ha
      exact (leftShift_zero_iff c q f.val a).mpr (f.property (a-q) ha)⟩
  let G : cosetCoeffSpace c q → centralCoeffSpace c :=
    fun g => ⟨(fun a => (c.phase q a)⁻¹ * g.val (a+q)), by
      intro a ha
      have hga : g.val (a+q) = 0 := g.property (a+q) (by simpa using ha)
      simp [hga]⟩
  exact
    { toFun := F
      invFun := G
      left_inv := by
        intro f
        apply Subtype.ext
        funext a
        change (c.phase q a)⁻¹ * leftShift c q f.val (a+q) = f.val a
        simp [leftShift, c.nonzero]
      right_inv := by
        intro g
        apply Subtype.ext
        funext a
        change c.phase q (a-q) * ((c.phase q (a-q))⁻¹ * g.val ((a-q)+q)) = g.val a
        simp [c.nonzero]
      map_add' := by
        intro f g
        apply Subtype.ext
        funext a
        simp [F, leftShift, mul_add]
      map_smul' := by
        intro k f
        apply Subtype.ext
        funext a
        simp [F, leftShift, smul_eq_mul, mul_left_comm] }

omit [DecidableEq B] in
theorem cosetCoeffSpace_finrank (c : Cocycle B K) (q : B) :
    Module.finrank K (cosetCoeffSpace c q) =
      Nat.card {a : B // Radical c a} := by
  exact (translateCentralEquiv c q).finrank_eq.symm.trans (centralCoeffSpace_finrank c)

end D5.S3.FiniteGroups.TwistedCoefficientRadical
