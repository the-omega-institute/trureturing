/- GID: D5/S3/Geometry/DDVV/HermitianCommutatorCount
   generality: G
   mirror-B: D5/B/S3/Geometry/DDVV/HermitianCommutatorCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Construct a Hermitian Frobenius basis and count its ordered commutator energy. -/

import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.InnerProductSpace.OfNorm

/-! Count the diagonal and off-diagonal contributions by the incidence of the
two endpoints of each edge. The same units give a real orthonormal basis of
the full Hermitian space with its entrywise Frobenius inner product. -/

open Matrix
open scoped Matrix.Norms.Frobenius

namespace D5.S3.Geometry.DDVV.HermitianCommutatorCount

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

section MatrixUnitEnergy

variable {α A : Type*} [Fintype α] [DecidableEq α]
  [NormedDivisionRing A] [NormedAlgebra ℝ A] [StarRing A] [NormedStarGroup A]

/-- A normalized off-diagonal Hermitian matrix unit. -/
def edgeUnit (i j : α) (q : A) : Matrix α α A :=
  (Real.sqrt 2)⁻¹ • (single i j q + single j i (star q))

omit [DecidableEq α] [NormedAlgebra ℝ A] [StarRing A] [NormedStarGroup A] in
/-- The Frobenius norm squared is the sum over the actual matrix entries. -/
theorem frobenius_sq (M : Matrix α α A) : ‖M‖^2 = ∑ i, ∑ j, ‖M i j‖^2 := by
  change ‖WithLp.toLp 2 (fun i => WithLp.toLp 2 (M i))‖^2 = _
  simp [PiLp.norm_sq_eq_of_L2]

omit [NormedAlgebra ℝ A] [StarRing A] [NormedStarGroup A] in
private theorem single_sq (i j : α) (q : A) :
    ‖(single i j q : Matrix α α A)‖^2 = ‖q‖^2 := by
  rw [frobenius_sq]
  simp [single_apply, apply_ite (fun v : A => ‖v‖^2), ite_and]

omit [NormedAlgebra ℝ A] [StarRing A] [NormedStarGroup A] in
private theorem two_single_sq (i j k l : α) (q p : A) (hik : i ≠ k) :
    ‖(single i j q + single k l p : Matrix α α A)‖^2 = ‖q‖^2 + ‖p‖^2 := by
  have h (x y : α) :
      ‖(single i j q + single k l p : Matrix α α A) x y‖^2 =
        ‖(single i j q : Matrix α α A) x y‖^2 +
        ‖(single k l p : Matrix α α A) x y‖^2 := by
    by_cases hix : i = x
    · have hkx : k ≠ x := fun h => hik (hix.trans h.symm)
      simp [single_apply, hix, hkx]
    · simp [single_apply, hix]
  rw [frobenius_sq]
  simp_rw [h, Finset.sum_add_distrib, ← frobenius_sq]
  rw [single_sq, single_sq]

private theorem root_factor : ((Real.sqrt 2)⁻¹)^2 = (1/2 : ℝ) := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

omit [DecidableEq α] [StarRing A] [NormedStarGroup A] in
private theorem comm_smul_left (c : ℝ) (X Y : Matrix α α A) :
    (c • X) * Y - Y * (c • X) = c • (X*Y - Y*X) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_sub]

omit [DecidableEq α] [StarRing A] [NormedStarGroup A] in
private theorem comm_smul_right (c : ℝ) (X Y : Matrix α α A) :
    X * (c • Y) - (c • Y) * X = c • (X*Y - Y*X) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_sub]

omit [Fintype α] [NormedStarGroup A] in
/-- Reversing the endpoints and conjugating the coefficient leaves a matrix unit unchanged. -/
theorem edgeUnit_reverse (i j : α) (q : A) :
    edgeUnit j i (star q) = edgeUnit i j q := by
  simp [edgeUnit, add_comm]

/-- The diagonal/edge contribution at a common vertex is the squared scalar norm. -/
theorem diagonal_edge_energy (i j : α) (hij : i ≠ j) (q : A) :
    ‖(single i i (1 : A) : Matrix α α A) * edgeUnit i j q -
      edgeUnit i j q * single i i 1‖^2 = ‖q‖^2 := by
  rw [edgeUnit, comm_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, root_factor]
  have he :
      (single i i (1 : A) : Matrix α α A) * (single i j q + single j i (star q)) -
        (single i j q + single j i (star q)) * single i i 1 =
      single i j q + single j i (-star q) := by
    simp [mul_add, add_mul, hij, Ne.symm hij, sub_eq_add_neg, single_neg]
  rw [he, two_single_sq i j j i q (-star q) hij, norm_neg, norm_star]
  ring

omit [NormedStarGroup A] in
/-- Disjoint diagonal/edge supports commute. -/
theorem diagonal_disjoint_energy (i j k : α) (hij : i ≠ j) (hik : i ≠ k) (q : A) :
    ‖(single i i (1 : A) : Matrix α α A) * edgeUnit j k q -
      edgeUnit j k q * single i i 1‖^2 = 0 := by
  simp [edgeUnit, mul_add, add_mul, hij, hik, Ne.symm hij, Ne.symm hik]

/-- Two units on the same edge contribute the sum of the squared diagonal differences,
with the factor one quarter from the two normalized matrix units. -/
theorem same_edge_energy (i j : α) (hij : i ≠ j) (q p : A) :
    ‖edgeUnit i j q * edgeUnit i j p - edgeUnit i j p * edgeUnit i j q‖^2 =
      (‖q * star p - p * star q‖^2 + ‖star q * p - star p * q‖^2) / 4 := by
  rw [edgeUnit, edgeUnit, comm_smul_left, comm_smul_right, norm_smul, norm_smul,
    mul_pow, mul_pow]
  simp only [Real.norm_eq_abs, sq_abs, root_factor]
  have he :
      (single i j q + single j i (star q) : Matrix α α A) *
        (single i j p + single j i (star p)) -
      (single i j p + single j i (star p)) * (single i j q + single j i (star q)) =
      single i i (q * star p - p * star q) +
        single j j (star q * p - star p * q) := by
    simp [mul_add, add_mul, hij, Ne.symm hij, sub_eq_add_neg, single_add, single_neg] <;> abel
  rw [he, two_single_sq i i j j _ _ hij]
  ring

/-- Two distinct edges incident at a common vertex contribute half the product
of the squared scalar norms. -/
theorem incident_edge_energy (i j k : α) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (q p : A) :
    ‖edgeUnit i j q * edgeUnit i k p - edgeUnit i k p * edgeUnit i j q‖^2 =
      ‖q‖^2 * ‖p‖^2 / 2 := by
  rw [edgeUnit, edgeUnit, comm_smul_left, comm_smul_right, norm_smul, norm_smul,
    mul_pow, mul_pow]
  simp only [Real.norm_eq_abs, sq_abs, root_factor]
  have he :
      (single i j q + single j i (star q) : Matrix α α A) *
        (single i k p + single k i (star p)) -
      (single i k p + single k i (star p)) * (single i j q + single j i (star q)) =
      single j k (star q * p) + single k j (-(star p * q)) := by
    simp [mul_add, add_mul, hij, hik, hjk, Ne.symm hij, Ne.symm hik, Ne.symm hjk,
      sub_eq_add_neg, single_neg]
  rw [he, two_single_sq j k k j _ _ hjk, norm_neg, norm_mul, norm_mul, norm_star, norm_star]
  ring

omit [NormedStarGroup A] in
/-- Disjoint edges commute for arbitrary scalar entries. -/
theorem disjoint_edge_energy (i j k l : α)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (q p : A) :
    ‖edgeUnit i j q * edgeUnit k l p - edgeUnit k l p * edgeUnit i j q‖^2 = 0 := by
  simp [edgeUnit, mul_add, add_mul,
    hik, hil, hjk, hjl, Ne.symm hik, Ne.symm hil, Ne.symm hjk, Ne.symm hjl]


end MatrixUnitEnergy

variable {α κ A : Type*} [Fintype α] [LinearOrder α] [Fintype κ] [DecidableEq κ]
  [NormedDivisionRing A] [NormedAlgebra ℝ A] [StarRing A] [NormedStarGroup A]

/-- The strict upper-triangular index pairs. -/
abbrev Edge (α : Type*) [LinearOrder α] := {p : α × α // p.1 < p.2}

/-- The diagonal indices and one index for each scalar basis element on each edge. -/
abbrev UnitIndex (α κ : Type*) [LinearOrder α] := α ⊕ (Edge α × κ)

/-- The Hermitian matrix units indexed by diagonal positions and scalar basis indices. -/
def matrixUnit (q : κ → A) : UnitIndex α κ → Matrix α α A
  | .inl i => single i i 1
  | .inr (e,k) => edgeUnit e.val.1 e.val.2 (q k)

private def δ (i j : α) : ℝ := if i = j then 1 else 0

private def incidence (i : α) (e : Edge α) : ℝ := δ i e.val.1 + δ i e.val.2

private theorem δ_sum (j : α) : ∑ i : α, δ i j = 1 := by
  simp [δ]

private theorem incidence_sum_vertices (e : Edge α) :
    ∑ i : α, incidence i e = 2 := by
  norm_num [incidence, Finset.sum_add_distrib, δ_sum]

/-- The explicit matrix-unit index has one diagonal coordinate per vertex
and one scalar basis per unordered pair of distinct vertices. -/
theorem card_unitIndex :
    Fintype.card (UnitIndex α κ) = Fintype.card α +
      (Fintype.card α).choose 2 * Fintype.card κ := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_subtype]
  rw [Fintype.card_product_filter_lt]

private theorem card_incident_edges (i : α) :
    Fintype.card {e : Edge α // e.val.1 = i ∨ e.val.2 = i} = Fintype.card α - 1 := by
  let f : {e : Edge α // e.val.1 = i ∨ e.val.2 = i} ≃ {j : α // j ≠ i} :=
    { toFun := fun e => ⟨if e.val.val.1 = i then e.val.val.2 else e.val.val.1, by
        split_ifs with h
        · exact fun he => e.val.property.ne (h.trans he.symm)
        · exact h⟩
      invFun := fun j => ⟨⟨(min i j.val, max i j.val), min_lt_max.mpr (Ne.symm j.property)⟩,
        by rcases le_total i j.val with h | h
           · left; exact min_eq_left h
           · right; exact max_eq_left h⟩
      left_inv := by
        intro e
        apply Subtype.ext
        apply Subtype.ext
        rcases e with ⟨⟨⟨a,b⟩, hab⟩, ha | hb⟩
        · change a = i at ha
          subst a
          change (min i (if i = i then b else i), max i (if i = i then b else i)) = (i,b)
          simp [min_eq_left hab.le, max_eq_right hab.le]
        · change b = i at hb
          subst b
          change (min i (if a = i then i else a), max i (if a = i then i else a)) = (a,i)
          simp [hab.ne, min_eq_right hab.le, max_eq_left hab.le]
      right_inv := by
        intro j
        apply Subtype.ext
        rcases lt_or_gt_of_ne j.property with h | h
        · simp [min_eq_right h.le, j.property]
        · simp [min_eq_left h.le, max_eq_right h.le] }
  rw [Fintype.card_congr f, Fintype.card_subtype_compl]
  simp

private theorem incidence_sum_edges (i : α) :
    ∑ e : Edge α, incidence i e = (Fintype.card α : ℝ) - 1 := by
  have h (e : Edge α) : incidence i e = if e.val.1 = i ∨ e.val.2 = i then 1 else 0 := by
    rcases e with ⟨⟨j,k⟩, hjk⟩
    change δ i j + δ i k = _
    by_cases hij : i = j
    · subst j
      simp [δ, hjk.ne]
    · by_cases hik : i = k
      · subst k
        simp [δ, hij]
      · simp [δ, hij, hik, Ne.symm hij, Ne.symm hik]
  simp_rw [h]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← Fintype.card_subtype,
    card_incident_edges]
  have : Nonempty α := ⟨i⟩
  rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]

omit [LinearOrder α] [NormedAlgebra ℝ A] [StarRing A] [NormedStarGroup A] in
private theorem comm_sq_symm (X Y : Matrix α α A) :
    ‖X * Y - Y * X‖^2 = ‖Y * X - X * Y‖^2 := by
  rw [← norm_neg (X * Y - Y * X), neg_sub]

omit [NormedAlgebra ℝ A] [StarRing A] [NormedStarGroup A] in
private theorem diagonal_pair (i j : α) :
    ‖(single i i (1 : A) : Matrix α α A) * single j j 1 -
      single j j 1 * single i i 1‖^2 = 0 := by
  by_cases h : i = j
  · subst j; simp
  · simp [h, Ne.symm h]

private theorem diagonal_edge (i : α) (e : Edge α) (q : A) (hq : ‖q‖ = 1) :
    ‖(single i i (1 : A) : Matrix α α A) * edgeUnit e.val.1 e.val.2 q -
      edgeUnit e.val.1 e.val.2 q * single i i 1‖^2 = incidence i e := by
  rcases e with ⟨⟨j,k⟩, hjk⟩
  change _ = δ i j + δ i k
  by_cases hij : i = j
  · subst j
    rw [diagonal_edge_energy i k hjk.ne, hq]
    simp [δ, hjk.ne]
  · by_cases hik : i = k
    · subst k
      rw [← edgeUnit_reverse j i q, diagonal_edge_energy i j hij, norm_star, hq]
      simp [δ, hij]
    · rw [diagonal_disjoint_energy i j k hij hik]
      simp [δ, hij, hik]

private theorem different_edges (e f : Edge α) (hef : e ≠ f) (q p : A)
    (hq : ‖q‖ = 1) (hp : ‖p‖ = 1) :
    ‖edgeUnit e.val.1 e.val.2 q * edgeUnit f.val.1 f.val.2 p -
      edgeUnit f.val.1 f.val.2 p * edgeUnit e.val.1 e.val.2 q‖^2 =
      (incidence e.val.1 f + incidence e.val.2 f) / 2 := by
  rcases e with ⟨⟨i,j⟩, hij⟩
  rcases f with ⟨⟨k,l⟩, hkl⟩
  change ‖edgeUnit i j q * edgeUnit k l p - edgeUnit k l p * edgeUnit i j q‖^2 =
    (δ i k + δ i l + (δ j k + δ j l)) / 2
  by_cases hik : i = k
  · subst k
    have hjl : j ≠ l := fun h => hef (by subst l; rfl)
    rw [incident_edge_energy i j l hij.ne hkl.ne hjl, hq, hp]
    simp [δ, hkl.ne, hjl, Ne.symm hij.ne]
  · by_cases hil : i = l
    · subst l
      have hjk : j ≠ k := fun h => hkl.not_gt (h ▸ hij)
      rw [← edgeUnit_reverse k i p, incident_edge_energy i j k hij.ne hik hjk,
        norm_star, hq, hp]
      simp [δ, hik, Ne.symm hij.ne, hjk]
    · by_cases hjk : j = k
      · subst k
        rw [← edgeUnit_reverse i j q, incident_edge_energy j i l (Ne.symm hij.ne) hkl.ne hil,
          norm_star, hq, hp]
        simp [δ, hij.ne, hil, hkl.ne]
      · by_cases hjl : j = l
        · subst l
          rw [← edgeUnit_reverse i j q, ← edgeUnit_reverse k j p,
            incident_edge_energy j i k (Ne.symm hij.ne) (Ne.symm hkl.ne) hik,
            norm_star, norm_star, hq, hp]
          simp [δ, hik, hij.ne, hjk]
        · rw [disjoint_edge_energy i j k l hik hil hjk hjl]
          simp [δ, hik, hil, hjk, hjl]

omit [Fintype κ] in
private theorem same_edge (e : Edge α) (q : κ → A)
    (hpair : ∀ u v : κ, u ≠ v →
      ‖q u * star (q v) - q v * star (q u)‖^2 +
      ‖star (q u) * q v - star (q v) * q u‖^2 = 8)
    (u v : κ) :
    ‖edgeUnit e.val.1 e.val.2 (q u) * edgeUnit e.val.1 e.val.2 (q v) -
      edgeUnit e.val.1 e.val.2 (q v) * edgeUnit e.val.1 e.val.2 (q u)‖^2 =
      if u = v then 0 else 2 := by
  by_cases h : u = v
  · subst v; simp
  · rw [same_edge_energy _ _ e.property.ne, hpair u v h]
    norm_num [h]

/-- The exact ordered-pair commutator tensor energy is beta*n*(d-1)
for any scalar unit family having the stated same-edge norm identities,
where d is the cardinality of the explicit matrix-unit index type. -/
theorem tensor_energy (q : κ → A) (hunit : ∀ u, ‖q u‖ = 1)
    (hpair : ∀ u v : κ, u ≠ v →
      ‖q u * star (q v) - q v * star (q u)‖^2 +
      ‖star (q u) * q v - star (q v) * q u‖^2 = 8) :
    (∑ a : UnitIndex α κ, ∑ b : UnitIndex α κ,
      ‖matrixUnit q a * matrixUnit q b - matrixUnit q b * matrixUnit q a‖^2) =
      (Fintype.card κ : ℝ) * Fintype.card α * (Fintype.card (UnitIndex α κ) - 1) := by
  let n : ℝ := Fintype.card α
  let β : ℝ := Fintype.card κ
  let h := fun e : Edge α => fun u : κ => edgeUnit e.val.1 e.val.2 (q u)
  have hd (i : α) (e : Edge α) (u : κ) :
      ‖(single i i (1 : A) : Matrix α α A) * h e u -
        h e u * single i i 1‖^2 = incidence i e := diagonal_edge i e _ (hunit u)
  have he (e f : Edge α) (u v : κ) :
      ‖h e u * h f v - h f v * h e u‖^2 =
      (incidence e.val.1 f + incidence e.val.2 f) / 2 +
        (if e = f then (if u = v then -1 else 1) else 0) := by
    by_cases hef : e = f
    · subst f
      rw [same_edge e q hpair]
      have hn := e.property.ne
      by_cases huv : u = v <;> simp [incidence, δ, hn, Ne.symm hn, huv] <;> norm_num
    · rw [different_edges e f hef _ _ (hunit u) (hunit v)]
      simp [hef]
  have hdiag (i : α) :
      (∑ b : UnitIndex α κ,
        ‖matrixUnit q (.inl i) * matrixUnit q b - matrixUnit q b * matrixUnit q (.inl i)‖^2) =
      β * (n-1) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    change (∑ j : α, ‖(single i i (1 : A) : Matrix α α A) * single j j 1 -
      single j j 1 * single i i 1‖^2) +
      (∑ e : Edge α, ∑ u : κ, ‖(single i i (1 : A) : Matrix α α A) * h e u -
        h e u * single i i 1‖^2) = _
    simp_rw [diagonal_pair, hd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp [β, n, ← Finset.mul_sum, incidence_sum_edges]
  have hedge (e : Edge α) (u : κ) :
      (∑ b : UnitIndex α κ,
        ‖matrixUnit q (.inr (e,u)) * matrixUnit q b -
          matrixUnit q b * matrixUnit q (.inr (e,u))‖^2) = β * n := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    change (∑ i : α, ‖h e u * (single i i (1 : A) : Matrix α α A) -
      single i i 1 * h e u‖^2) +
      (∑ f : Edge α, ∑ v : κ, ‖h e u * h f v - h f v * h e u‖^2) = _
    have hδ (i : α) : ‖h e u * (single i i (1 : A) : Matrix α α A) -
      single i i 1 * h e u‖^2 = incidence i e := (comm_sq_symm _ _).trans (hd i e u)
    simp_rw [hδ, incidence_sum_vertices, he, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have hsum : (∑ f : Edge α, ∑ v : κ, if e = f then (if u = v then (-1 : ℝ) else 1) else 0) =
        β - 2 := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      rw [Finset.sum_congr rfl (fun v hv => ite_eq_right (Ne.symm (Finset.mem_erase.mp hv).1))]
      have : Nonempty κ := ⟨u⟩
      simp [β, Finset.card_erase_of_mem, Nat.cast_sub Fintype.card_pos]
      ring
    rw [hsum]
    simp only [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, incidence_sum_edges]
    change 2 + (β * ((n-1+(n-1))/2) + (β-2)) = _
    ring
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp_rw [hdiag, hedge, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_sum, Fintype.card_prod, Nat.cast_add, Nat.cast_mul]
  change n * (β*(n-1)) + (Fintype.card (Edge α) : ℝ) * (β*(β*n)) =
    β*n*(n + (Fintype.card (Edge α) : ℝ)*β - 1)
  ring

end

end D5.S3.Geometry.DDVV.HermitianCommutatorCount

open WithLp
open scoped RealInnerProductSpace

namespace D5.S3.Geometry.DDVV.HermitianFrobeniusBasis

open HermitianCommutatorCount

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

variable {α κ A : Type*} [Fintype α] [LinearOrder α] [Fintype κ]
  [NormedDivisionRing A] [NormedAlgebra ℝ A] [StarRing A] [StarModule ℝ A]
  [NormedStarGroup A] [InnerProductSpaceable A]

local instance : InnerProductSpace ℝ A :=
  InnerProductSpace.ofNorm ℝ (E := A) (InnerProductSpaceable.parallelogram_identity)

/-- Square matrices with the entrywise real inner product. -/
abbrev MatSpace (α A : Type*) := PiLp 2 (fun _ : α => PiLp 2 (fun _ : α => A))

/-- Bundle a matrix in the Frobenius inner product space. -/
def pack (M : Matrix α α A) : MatSpace α A := toLp 2 (fun i => toLp 2 (M i))

/-- Forget the Frobenius inner product structure. -/
def unpack (M : MatSpace α A) : Matrix α α A := Matrix.of (fun i j => M i j)

@[simp] private theorem unpack_pack (M : Matrix α α A) : unpack (pack M) = M := rfl

@[simp] private theorem pack_apply (M : Matrix α α A) (i j : α) : pack M i j = M i j := rfl

variable (α A) in
/-- The subspace of Hermitian matrices in the entrywise inner product space. -/
def hermitian : Submodule ℝ (MatSpace α A) where
  carrier := {M | (unpack M).IsHermitian}
  zero_mem' := Matrix.isHermitian_zero
  add_mem' hX hY := hX.add hY
  smul_mem' c _ hX := hX.smul (by simp [IsSelfAdjoint] : IsSelfAdjoint c)

private theorem hermitian_entry {M : MatSpace α A} (hM : M ∈ hermitian α A) (i j : α) :
    star (M j i) = M i j := by
  change (unpack M).IsHermitian at hM
  exact hM.apply i j

private theorem norm_pack (M : Matrix α α A) : ‖pack M‖ = ‖M‖ := rfl

private theorem inner_pack (X Y : Matrix α α A) :
    ⟪pack X, pack Y⟫ = ∑ i, ∑ j, ⟪X i j, Y i j⟫ := by
  simp [PiLp.inner_apply]

private theorem inner_single (i j : α) (a : A) (M : Matrix α α A) :
    ⟪pack (single i j a), pack M⟫ = ⟪a, M i j⟫ := by
  rw [inner_pack]
  have h (x y : α) : ⟪single i j a x y, M x y⟫ =
      if i = x ∧ j = y then ⟪a, M x y⟫ else 0 := by
    split_ifs with hh <;> simp [single_apply, hh]
  simp_rw [h, ite_and]
  simp

private theorem inner_star (x y : A) : ⟪star x, star y⟫ = ⟪x, y⟫ := by
  have h := norm_add_sq_real (star x) (star y)
  rw [← star_add, norm_star, norm_star, norm_star, norm_add_sq_real] at h
  linarith

private theorem pack_add (X Y : Matrix α α A) : pack (X + Y) = pack X + pack Y := rfl
private theorem pack_smul (c : ℝ) (X : Matrix α α A) : pack (c • X) = c • pack X := rfl

private theorem inner_edge (i j : α) (q : A) (M : Matrix α α A) :
    ⟪pack (edgeUnit i j q), pack M⟫ =
      (Real.sqrt 2)⁻¹ * (⟪q, M i j⟫ + ⟪star q, M j i⟫) := by
  rw [edgeUnit, pack_smul, pack_add, real_inner_smul_left, inner_add_left, inner_single, inner_single]

private theorem lower_entry (i j : α) (hij : i ≠ j) (q : A) :
    edgeUnit i j q j i = (Real.sqrt 2)⁻¹ • star q := by
  simp [edgeUnit, single_apply, hij]

private theorem upper_entry (i j : α) (hij : i ≠ j) (q : A) :
    edgeUnit i j q i j = (Real.sqrt 2)⁻¹ • q := by
  simp [edgeUnit, single_apply, Ne.symm hij]

private theorem edgeUnit_hermitian (i j : α) (q : A) : (edgeUnit i j q).IsHermitian := by
  change (edgeUnit i j q)ᴴ = _
  simp [edgeUnit, conjTranspose_smul, conjTranspose_add, conjTranspose_single, add_comm]

private theorem diagonal_hermitian (i : α) : (single i i (1 : A)).IsHermitian := by
  change (single i i (1 : A))ᴴ = _
  rw [conjTranspose_single, star_one]

private def unitVector (q : κ → A) (u : UnitIndex α κ) : hermitian α A :=
  ⟨pack (matrixUnit q u), by
    change (matrixUnit q u).IsHermitian
    rcases u with i | ⟨e,k⟩
    · exact diagonal_hermitian i
    · exact edgeUnit_hermitian _ _ _⟩

private theorem disjoint_entry (e f : Edge α) (hef : e ≠ f) (q : A) :
    edgeUnit f.val.1 f.val.2 q e.val.1 e.val.2 = 0 ∧
    edgeUnit f.val.1 f.val.2 q e.val.2 e.val.1 = 0 := by
  have h₁ : ¬ (f.val.1 = e.val.1 ∧ f.val.2 = e.val.2) :=
    fun h => hef (Subtype.ext (Prod.ext h.1.symm h.2.symm))
  have h₂ : ¬ (f.val.2 = e.val.1 ∧ f.val.1 = e.val.2) :=
    fun h => e.property.not_gt (by simpa [h.1, h.2] using f.property)
  have h₃ : ¬ (f.val.1 = e.val.2 ∧ f.val.2 = e.val.1) := fun h => h₂ ⟨h.2, h.1⟩
  have h₄ : ¬ (f.val.2 = e.val.2 ∧ f.val.1 = e.val.1) := fun h => h₁ ⟨h.2, h.1⟩
  simp only [edgeUnit, Matrix.smul_apply, Matrix.add_apply, single_apply,
    ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃, ite_eq_right h₄, add_zero, smul_zero, and_self]

private theorem diagonal_entry (e : Edge α) (q : A) (i : α) :
    edgeUnit e.val.1 e.val.2 q i i = 0 := by
  have h₁ : ¬ (e.val.1 = i ∧ e.val.2 = i) := fun h => e.property.ne (h.1.trans h.2.symm)
  have h₂ : ¬ (e.val.2 = i ∧ e.val.1 = i) := fun h => h₁ ⟨h.2, h.1⟩
  simp [edgeUnit, single_apply, h₁, h₂]

private theorem units_orthonormal (b : OrthonormalBasis κ ℝ A) :
    Orthonormal ℝ (unitVector (α := α) b) := by
  classical
  rw [orthonormal_iff_ite]
  intro u v
  change ⟪pack (matrixUnit b u), pack (matrixUnit b v)⟫ = _
  rcases u with i | ⟨e,k⟩ <;> rcases v with j | ⟨f,l⟩
  · rw [matrixUnit, matrixUnit, inner_single]
    by_cases h : i = j
    · subst j
      simp
    · simp [single_apply, h, Ne.symm h]
  · rw [matrixUnit, matrixUnit, inner_single, diagonal_entry]
    simp
  · rw [real_inner_comm, matrixUnit, matrixUnit, inner_single, diagonal_entry]
    simp
  · rw [matrixUnit, matrixUnit, inner_edge]
    by_cases h : e = f
    · subst f
      rw [upper_entry _ _ e.property.ne, lower_entry _ _ e.property.ne,
        real_inner_smul_right, real_inner_smul_right, inner_star]
      have hc : ((Real.sqrt 2)⁻¹)^2 = 1/2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hscale (x : ℝ) :
          (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * x + (Real.sqrt 2)⁻¹ * x) = x := by
        linear_combination 2 * x * hc
      rw [hscale, b.inner_eq_ite]
      simp
    · rw [(disjoint_entry e f h (b l)).1, (disjoint_entry e f h (b l)).2]
      simp [h]

private theorem units_span (b : OrthonormalBasis κ ℝ A)
    (hreal : ∀ x : A, star x = x → ∃ c : ℝ, c • (1 : A) = x) :
    ⊤ ≤ Submodule.span ℝ (Set.range (unitVector (α := α) b)) := by
  classical
  intro X _
  choose a ha using fun i : α => hreal (X.val i i) (hermitian_entry X.property i i)
  let coefficient : UnitIndex α κ → ℝ
    | .inl i => a i
    | .inr (e,k) => Real.sqrt 2 * b.repr (X.val e.val.1 e.val.2) k
  let Y : hermitian α A := ∑ u, coefficient u • unitVector b u
  have hentry (i j : α) : Y.val i j =
      (∑ k : α, a k • (single k k (1 : A)) i j) +
        ∑ e : Edge α, ∑ k : κ,
          (Real.sqrt 2 * b.repr (X.val e.val.1 e.val.2) k) • edgeUnit e.val.1 e.val.2 (b k) i j := by
    change ((∑ u, coefficient u • unitVector b u : hermitian α A) : MatSpace α A) i j = _
    rw [Submodule.coe_sum]
    change ((∑ u, ((coefficient u • unitVector b u : hermitian α A) : MatSpace α A)).ofLp i).ofLp j = _
    rw [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [SetLike.val_smul, PiLp.smul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
    rfl
  have hdiag (i : α) : Y.val i i = X.val i i := by
    rw [hentry]
    simp [diagonal_entry, single_apply, smul_ite, ha]
  have hupper (i j : α) (hij : i < j) : Y.val i j = X.val i j := by
    let e : Edge α := ⟨(i,j), hij⟩
    rw [hentry]
    have hd (k : α) : (single k k (1 : A)) i j = 0 :=
      single_apply_of_ne k k _ i j (fun h => hij.ne (h.1.symm.trans h.2))
    simp only [hd, smul_zero, Finset.sum_const_zero, zero_add]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
    have hz : (∑ f ∈ Finset.univ.erase e, ∑ k : κ,
        (Real.sqrt 2 * b.repr (X.val f.val.1 f.val.2) k) • edgeUnit f.val.1 f.val.2 (b k) i j) = 0 := by
      apply Finset.sum_eq_zero
      intro f hf
      apply Finset.sum_eq_zero
      intro k _
      have h := (disjoint_entry e f (Ne.symm (Finset.mem_erase.mp hf).1) (b k)).1
      change edgeUnit f.val.1 f.val.2 (b k) i j = 0 at h
      simp [h]
    rw [hz, add_zero]
    change (∑ k : κ, (Real.sqrt 2 * b.repr (X.val i j) k) • edgeUnit i j (b k) i j) = _
    have hc (r : ℝ) : Real.sqrt 2 * r * (Real.sqrt 2)⁻¹ = r := by
      field_simp [Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 2)]
    simp_rw [upper_entry i j hij.ne, smul_smul, hc]
    exact b.sum_repr _
  have hYX : Y = X := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    apply PiLp.ext
    intro j
    rcases lt_trichotomy i j with h | rfl | h
    · exact hupper i j h
    · exact hdiag i
    · rw [← hermitian_entry Y.property i j, ← hermitian_entry X.property i j, hupper j i h]
  rw [← hYX]
  exact Submodule.sum_mem _ (fun u _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩))

/-- The diagonal and normalized upper-triangular units form a real Frobenius
orthonormal basis of the entire self-adjoint space. -/
def basis (b : OrthonormalBasis κ ℝ A)
    (hreal : ∀ x : A, star x = x → ∃ c : ℝ, c • (1 : A) = x) :
    OrthonormalBasis (UnitIndex α κ) ℝ (hermitian α A) :=
  OrthonormalBasis.mk (units_orthonormal b) (units_span b hreal)

/-- Reading the orthonormal basis as ordinary matrices recovers the explicit
matrix units used in the commutator count. -/
theorem unpack_basis (b : OrthonormalBasis κ ℝ A)
    (hreal : ∀ x : A, star x = x → ∃ c : ℝ, c • (1 : A) = x)
    (u : UnitIndex α κ) :
    unpack ((basis b hreal u : hermitian α A).val) = matrixUnit b u := by
  simp [basis, unitVector]

private def packLinear : Matrix α α A →ₗ[ℝ] MatSpace α A where
  toFun := pack
  map_add' := pack_add
  map_smul' := pack_smul

private def unpackHermitian : hermitian α A →ₗ[ℝ] Matrix α α A where
  toFun X := unpack X.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Bilinear commutator in the Frobenius inner product space. -/
def commutator : hermitian α A →ₗ[ℝ] hermitian α A →ₗ[ℝ] MatSpace α A :=
  let multiplication := LinearMap.mul ℝ (Matrix α α A)
  ((multiplication - multiplication.flip).compl₁₂ unpackHermitian unpackHermitian).compr₂ₛₗ packLinear

/-- The commutator has its raw Frobenius norm on ordinary matrices. -/
theorem commutator_norm (X Y : hermitian α A) :
    ‖commutator X Y‖ = ‖unpack X.val * unpack Y.val - unpack Y.val * unpack X.val‖ :=
  norm_pack _

/-- Hermitian input vectors carry the raw Frobenius norm. -/
theorem unpack_norm (X : hermitian α A) : ‖X‖ = ‖unpack X.val‖ := rfl

end

end D5.S3.Geometry.DDVV.HermitianFrobeniusBasis
