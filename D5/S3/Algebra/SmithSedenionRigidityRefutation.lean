/- GID: D5/S3/Algebra/SmithSedenionRigidityRefutation
   generality: I
   mirror-B: D5/B/S3/Algebra/SmithSedenionRigidityRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Algebra/SmithSedenionRigidityRefutation.claim; result=D5/S3/Algebra/SmithSedenionRigidityRefutation.result; claim=D5/S3/Algebra/SmithSedenionRigidityRefutation.claim
   digest: Two real sedenions attain Catalan norm equality and generate a nonassociative algebra. -/

/-
admission_basis: open-problem-resolution (#41590; Refuted)
proof_shape: claim: definition (bind-only laws); escape_witness: none; consumer: result.
proof_shape: result: content.
escape_witness: The pair X = (f 1, -f 2) and B = (f 3, 0) attains norm equality at two leaves,
  while the two associations of X, X, B differ.
Direct frozen dependencies: none. The closed octonion product is imported from
  D5.S3.VertexAlgebra.MonsterTwistedOctonionNorm.
The designated result is the external open-problem refutation.
-/

import D5.S3.VertexAlgebra.MonsterTwistedOctonionNorm

/-!
Terence R. Smith, arXiv:2611.38059v1 (26 November 2026), Open Problem 7.3,
asks whether the rigidity equivalence of Theorem 4.2 fails in the real sedenions.
The octonion factor is the D5 product expressed in Smith's signed Fano basis
(equations (3)–(4)), with the author's basis e_i denoted here by f i.
The doubling extends the order of factors in equation (6) to octonion pairs.
The uniform average follows equation (8) for every positive leaf count.
-/

set_option autoImplicit false

namespace D5.S3.Algebra.SmithSedenionRigidityRefutation

open scoped BigOperators

open D5.S3.VertexAlgebra

private abbrev Octonion := Fin 8 → ℝ
private abbrev Sedenion := Octonion × Octonion

private def toD5 (a : Octonion) : Octonion :=
  ![a 0, a 1, a 2, a 4, a 3, a 7, a 5, -a 6]

private def fromD5 (a : Octonion) : Octonion :=
  ![a 0, a 1, a 2, a 4, a 3, a 6, -a 7, a 5]

private def octMul (a b : Octonion) : Octonion :=
  fromD5 (MonsterTwistedOctonionNorm.mul (toD5 a) (toD5 b))

/-- The octonion with one possibly nonzero coordinate, at `i`. -/
private def axis (i : Fin 8) (a : ℝ) : Octonion := fun j => if j = i then a else 0

private def f (i : Fin 8) : Octonion := axis i 1

/-- The image of each Smith basis vector, in D5 coordinate order. -/
private theorem toD5_basis (i : Fin 8) :
    toD5 (f i) = ![f 0, f 1, f 2, f 4, f 3, f 6, -(f 7), f 5] i := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [toD5, f, axis]

private theorem fromD5_toD5 (a : Octonion) : fromD5 (toD5 a) = a := by
  funext i
  fin_cases i <;> simp [fromD5, toD5]

private theorem toD5_fromD5 (a : Octonion) : toD5 (fromD5 a) = a := by
  funext i
  fin_cases i <;> simp [fromD5, toD5]

/-- The change of coordinates intertwines multiplication on all real vectors. -/
private theorem toD5_mul (a b : Octonion) :
    toD5 (octMul a b) = MonsterTwistedOctonionNorm.mul (toD5 a) (toD5 b) :=
  toD5_fromD5 _

private def fanoLines : List (Fin 8 × Fin 8 × Fin 8) :=
  [(1, 2, 4), (2, 3, 5), (3, 4, 6), (4, 5, 7), (5, 6, 1), (6, 7, 2), (7, 1, 3)]

private def positiveTriples : List (Fin 8 × Fin 8 × Fin 8) :=
  fanoLines.flatMap fun (i, j, k) => [(i, j, k), (j, k, i), (k, i, j)]

/-- Coefficient of `f k` in `f i * f j`, where `f 0` is the identity. -/
private def coeff (i j k : Fin 8) : ℤ :=
  if i = 0 then
    if j = k then 1 else 0
  else if j = 0 then
    if i = k then 1 else 0
  else if i = j then
    if k = 0 then -1 else 0
  else if (i, j, k) ∈ positiveTriples then 1
  else if (j, i, k) ∈ positiveTriples then -1
  else 0

local dsimproc reduceSmithCoeff (coeff _ _ _) := fun e => do
  if e.hasFVar || e.hasMVar then
    return .continue
  return .done (← Lean.Meta.withTransparency .all (Lean.Meta.whnf e))

/-- Agreement with the bilinear extension of Smith's signed basis table. -/
private theorem octMul_eq_smith (a b : Octonion) (k : Fin 8) :
    octMul a b k = ∑ i, ∑ j, a i * b j * (coeff i j k : ℝ) := by
  fin_cases k <;>
    simp [octMul, fromD5, toD5, MonsterTwistedOctonionNorm.mul, Fin.sum_univ_succ] <;> ring

private def octConj (a : Octonion) : Octonion := fun i => if i = 0 then a i else -a i

/-- The Cayley–Dickson product `(ac - conj(d)b, da + b conj(c))`. -/
private noncomputable def mul (x y : Sedenion) : Sedenion :=
  (octMul x.1 y.1 - octMul (octConj y.2) x.2,
   octMul y.2 x.1 + octMul x.2 (octConj y.1))

private def one : Sedenion := (f 0, 0)

private def X : Sedenion := (f 1, -f 2)
private def B : Sedenion := (f 3, 0)

private theorem X_ne_zero : X ≠ 0 := by
  intro h
  have h1 := congrArg (fun z : Sedenion => z.1 1) h
  norm_num [X, f, axis] at h1

private theorem B_ne_zero : B ≠ 0 := by
  intro h
  have h3 := congrArg (fun z : Sedenion => z.1 3) h
  norm_num [B, f, axis] at h3

private theorem mul_XB : mul X B = (f 7, f 5) := by
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp [mul, X, B, f, axis, octConj, octMul, fromD5, toD5, MonsterTwistedOctonionNorm.mul]

private theorem mul_XX : mul X X = (axis 0 (-2), 0) := by
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp [mul, X, f, axis, octConj, octMul, fromD5, toD5, MonsterTwistedOctonionNorm.mul]
  all_goals norm_num

private theorem associator_ne : mul (mul X X) B ≠ mul X (mul X B) := by
  rw [mul_XX, mul_XB]
  intro h
  have h6 := congrArg (fun z : Sedenion => z.2 6) h
  simp [mul, X, B, f, axis, octConj, octMul, fromD5, toD5, MonsterTwistedOctonionNorm.mul] at h6
  norm_num at h6

/-- The two blocks of eight coefficients, with their ordinary inner product. -/
private def coordinates (x : Sedenion) : Bool × Fin 8 → ℝ
  | (true, i) => x.1 i
  | (false, i) => x.2 i

private noncomputable def euclideanNorm (x : Sedenion) : ℝ :=
  ‖(WithLp.toLp 2 (coordinates x) : EuclideanSpace ℝ (Bool × Fin 8))‖

private theorem euclideanNorm_eq (x : Sedenion) :
    euclideanNorm x = Real.sqrt ((∑ i, (x.1 i) ^ 2) + ∑ i, (x.2 i) ^ 2) := by
  rw [euclideanNorm, EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  simp [coordinates, Real.norm_eq_abs, sq_abs]

private theorem axis_sum_sq (i : Fin 8) (a : ℝ) :
    (∑ j, (axis i a j) ^ 2) = a ^ 2 := by
  simp [axis, apply_ite (fun a : ℝ => a^2)]

private theorem norm_X : euclideanNorm X = Real.sqrt 2 := by
  rw [euclideanNorm_eq]
  norm_num [X, f, axis_sum_sq, Pi.neg_apply, neg_sq]

private theorem norm_B : euclideanNorm B = 1 := by
  rw [euclideanNorm_eq]
  norm_num [B, f, axis_sum_sq]

private theorem norm_XB : euclideanNorm (mul X B) = Real.sqrt 2 := by
  rw [mul_XB, euclideanNorm_eq]
  norm_num [f, axis_sum_sq]

private theorem norm_mul_XB : euclideanNorm (mul X B) = euclideanNorm X * euclideanNorm B := by
  rw [norm_XB, norm_X, norm_B, _root_.mul_one]

/-- A real vector subspace containing the sedenion unit and closed under its product. -/
private structure RealSubalgebra where
  carrier : Submodule ℝ Sedenion
  one_mem : one ∈ carrier
  mul_mem : ∀ ⦃a b⦄, a ∈ carrier → b ∈ carrier → mul a b ∈ carrier

private def RealSubalgebra.Associative (A : RealSubalgebra) : Prop :=
  ∀ ⦃a b c⦄, a ∈ A.carrier → b ∈ A.carrier → c ∈ A.carrier →
    mul (mul a b) c = mul a (mul b c)

/-- The intersection of the unital real subalgebras containing the given set. -/
private def generated (s : Set Sedenion) : RealSubalgebra where
  carrier := ⨅ A : {A : RealSubalgebra // s ⊆ (A.carrier : Set Sedenion)}, A.val.carrier
  one_mem := (Submodule.mem_iInf _).mpr fun A => A.val.one_mem
  mul_mem := by
    intro a b ha hb
    exact (Submodule.mem_iInf _).mpr fun A =>
      A.val.mul_mem ((Submodule.mem_iInf _).mp ha A) ((Submodule.mem_iInf _).mp hb A)

private theorem subset_generated (s : Set Sedenion) : s ⊆ (generated s).carrier := by
  intro a ha
  exact (Submodule.mem_iInf _).mpr fun A => A.property ha

open BinaryTree

/-- At a node, the left subtree receives the first block of factors, and the
right subtree receives the remaining block. The index types use the leaf counts. -/
private noncomputable def treeProduct :
    (t : BinaryTree Unit) → (Fin t.numLeaves → Sedenion) → Sedenion
  | .nil, xs => xs ⟨0, by decide⟩
  | .node _ l r, xs =>
    mul (treeProduct l (fun i => xs (Fin.castAdd r.numLeaves i)))
        (treeProduct r (fun i => xs (Fin.natAdd l.numLeaves i)))

private theorem mem_trees_iff_leaves {n : ℕ} (hn : 1 ≤ n) (t : BinaryTree Unit) :
    t ∈ treesOfNumNodesEq (n - 1) ↔ t.numLeaves = n := by
  rw [mem_treesOfNumNodesEq, numLeaves_eq_numNodes_succ]
  omega

/-- Smith's uniform average over every ordered full binary tree, equation (8). -/
private noncomputable def catalanAverage {n : ℕ} (hn : 1 ≤ n) (xs : Fin n → Sedenion) : Sedenion :=
  (catalan (n - 1) : ℝ)⁻¹ •
    ∑ t ∈ (treesOfNumNodesEq (n - 1)).attach,
      treeProduct t.val (fun i => xs (Fin.cast ((mem_trees_iff_leaves hn t.val).mp t.property) i))

private def twoLeafTree : BinaryTree Unit := .node () .nil .nil

private theorem trees_two_leaves : treesOfNumNodesEq 1 = {twoLeafTree} := by
  simp [treesOfNumNodesEq_succ, pairwiseNode, twoLeafTree]
  rfl

private theorem catalanAverage_two (xs : Fin 2 → Sedenion) :
    catalanAverage (by decide : 1 ≤ 2) xs = mul (xs 0) (xs 1) := by
  unfold catalanAverage
  change (catalan 1 : ℝ)⁻¹ • ∑ t ∈ (treesOfNumNodesEq 1).attach, _ = _
  rw [catalan_one, Nat.cast_one, inv_one, one_smul]
  calc
    _ = ∑ _t ∈ (treesOfNumNodesEq 1).attach, mul (xs 0) (xs 1) := by
      apply Finset.sum_congr rfl
      rintro ⟨t, ht⟩ _
      have ht' : t = twoLeafTree := by simpa [trees_two_leaves] using ht
      subst t
      rfl
    _ = _ := by simp [trees_two_leaves]

/-- The sedenion version of Smith's Theorem 4.2 in the rigidity clause of 7.3. -/
def claim : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n) (xs : Fin n → Sedenion), (∀ i, xs i ≠ 0) →
    ((euclideanNorm (catalanAverage hn xs) = ∏ i, euclideanNorm (xs i)) ↔
      (generated (Set.range xs)).Associative)

theorem result : ¬ claim := by
  intro rigidity
  let xs : Fin 2 → Sedenion := ![X, B]
  have hnonzero : ∀ i, xs i ≠ 0 := by
    intro i
    fin_cases i
    · exact X_ne_zero
    · exact B_ne_zero
  have heq : euclideanNorm (catalanAverage (by decide : 1 ≤ 2) xs) =
      ∏ i, euclideanNorm (xs i) := by
    rw [catalanAverage_two, Fin.prod_univ_two]
    exact norm_mul_XB
  have h := (rigidity 2 (by decide) xs hnonzero).mp heq
  have hx : X ∈ (generated (Set.range xs)).carrier :=
    subset_generated _ ⟨0, rfl⟩
  have hb : B ∈ (generated (Set.range xs)).carrier :=
    subset_generated _ ⟨1, rfl⟩
  exact associator_ne (h hx hx hb)

end D5.S3.Algebra.SmithSedenionRigidityRefutation

-- The utility field in the import header holds three full GIDs on one line.
set_option linter.style.longLine false
