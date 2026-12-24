/- GID: D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/CayleyProduct
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/CayleyProduct
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cartesian assembly and ordered Cayley transfers in an order-six orbit. -/

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
Direct-product assembly for the question of Jiang, Liu and Wang, §7(ii).
https://arxiv.org/html/2612.14991v1#S7.I1.ix2.p1.1
https://github.com/the-omega-institute/trureturing/issues/42644
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false


open Matrix NormedSpace
open scoped BigOperators Matrix Kronecker

namespace D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.Product

variable {G Q D : Type*} [Group G] [Group Q] [Group D]

/-- The two sets of connections for the Cartesian graph product. -/
def connections (S : Set Q) (T : Set D) : Set (Q × D) :=
  (S ×ˢ ({1} : Set D)) ∪ (({1} : Set Q) ×ˢ T)

/-- At most one orientation of each edge is present, and there are no loops. -/
def Oriented (S : Set G) : Prop := ∀ h ∈ S, h⁻¹ ∉ S

private theorem Oriented.one_not_mem {S : Set G} (hS : Oriented S) : 1 ∉ S :=
  fun h => hS 1 h (by simpa using h)

private theorem oriented_connections {S : Set Q} {T : Set D}
    (hS : Oriented S) (hT : Oriented T) : Oriented (connections S T) := by
  rintro ⟨q, d⟩ h hi
  change (q ∈ S ∧ d = 1) ∨ (q = 1 ∧ d ∈ T) at h
  change (q⁻¹ ∈ S ∧ d⁻¹ = 1) ∨ (q⁻¹ = 1 ∧ d⁻¹ ∈ T) at hi
  rcases h with ⟨hq, rfl⟩ | ⟨rfl, hd⟩
  · exact hi.elim (fun h => hS q hq h.1) (fun h => hT.one_not_mem (by simpa using h.2))
  · exact hi.elim (fun h => hS.one_not_mem (by simpa using h.1)) (fun h => hT d hd h.2)

private theorem closure_connections (S : Set Q) (T : Set D) :
    Subgroup.closure (connections S T) = (Subgroup.closure S).prod (Subgroup.closure T) := by
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ?_
  · rintro ⟨q, d⟩ h
    change (q ∈ S ∧ d = 1) ∨ (q = 1 ∧ d ∈ T) at h
    rcases h with ⟨hq, rfl⟩ | ⟨rfl, hd⟩
    · exact ⟨Subgroup.subset_closure hq, (Subgroup.closure T).one_mem⟩
    · exact ⟨(Subgroup.closure S).one_mem, Subgroup.subset_closure hd⟩
  · rw [← Subgroup.closure_insert_one S, ← Subgroup.closure_insert_one T,
      ← Subgroup.closure_prod (Set.mem_insert 1 S) (Set.mem_insert 1 T)]
    apply (Subgroup.closure_le _).mpr
    rintro ⟨q, d⟩ ⟨hq, hd⟩
    have hq' : (q, (1 : D)) ∈ Subgroup.closure (connections S T) := by
      rcases Set.mem_insert_iff.mp hq with rfl | hq
      · exact (Subgroup.closure (connections S T)).one_mem
      · exact Subgroup.subset_closure (Or.inl ⟨hq, rfl⟩)
    have hd' : ((1 : Q), d) ∈ Subgroup.closure (connections S T) := by
      rcases Set.mem_insert_iff.mp hd with rfl | hd
      · exact (Subgroup.closure (connections S T)).one_mem
      · exact Subgroup.subset_closure (Or.inr ⟨rfl, hd⟩)
    simpa using (Subgroup.closure (connections S T)).mul_mem hq' hd'

noncomputable def skewAdj (S : Set G) : Matrix G G ℝ := by
  classical
  exact Matrix.of fun x y => (if x⁻¹ * y ∈ S then 1 else 0) -
    (if y⁻¹ * x ∈ S then 1 else 0)

private theorem skewAdj_one_iff {S : Set G} (hS : Oriented S) (x y : G) :
    skewAdj S x y = 1 ↔ x⁻¹ * y ∈ S := by
  classical
  by_cases hp : x⁻¹ * y ∈ S
  · have hn : y⁻¹ * x ∉ S := by simpa using hS _ hp
    simp [skewAdj, hp, hn]
  · by_cases hn : y⁻¹ * x ∈ S <;> norm_num [skewAdj, hp, hn]

theorem skewAdj_forward_arc {S : Set G} (hS : Oriented S) (x h : G) :
    skewAdj S x (x * h) = 1 ↔ h ∈ S := by
  rw [skewAdj_one_iff hS]
  simp

/-- The undirected support of the oriented Cayley graph. -/
def underlyingGraph (S : Set G) (hS : Oriented S) : SimpleGraph G where
  Adj x y := x⁻¹ * y ∈ S ∨ y⁻¹ * x ∈ S
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x => by simpa using hS.one_not_mem⟩

private theorem reachable_iff_mem_closure {S : Set G} (hS : Oriented S) (x y : G) :
    (underlyingGraph S hS).Reachable x y ↔ x⁻¹ * y ∈ Subgroup.closure S := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => simp
    | @cons a b c ha _ ih =>
      have hab : a⁻¹ * b ∈ Subgroup.closure S := by
        rcases ha with h | h
        · exact Subgroup.subset_closure h
        · simpa using (Subgroup.closure S).inv_mem (Subgroup.subset_closure h)
      simpa [mul_assoc] using (Subgroup.closure S).mul_mem hab ih
  · have steps (g : G) (hg : g ∈ Subgroup.closure S) (a : G) :
        (underlyingGraph S hS).Reachable a (a * g) := by
      induction hg using Subgroup.closure_induction generalizing a with
      | mem h hh =>
        apply SimpleGraph.Adj.reachable
        exact Or.inl (by simpa using hh)
      | one => simp
      | mul g h _ _ ig ih =>
        simpa [mul_assoc] using (ig a).trans (ih (a * g))
      | inv g _ ih =>
        simpa using (ih (a * g⁻¹)).symm
    intro h
    simpa [mul_assoc] using steps (x⁻¹ * y) h x

private theorem connected_iff_generates {S : Set G} (hS : Oriented S) :
    (underlyingGraph S hS).Connected ↔ Subgroup.closure S = ⊤ := by
  constructor
  · intro h
    apply top_unique
    intro g _
    simpa using (reachable_iff_mem_closure hS 1 g).mp (h.preconnected 1 g)
  · intro h
    exact (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
      ⟨1, fun y => (reachable_iff_mem_closure hS 1 y).mpr (by simp [h])⟩

private theorem generates_connections_iff (S : Set Q) (T : Set D) :
    Subgroup.closure (connections S T) = ⊤ ↔
      Subgroup.closure S = ⊤ ∧ Subgroup.closure T = ⊤ := by
  rw [closure_connections]
  constructor
  · intro h
    have all (p : Q × D) : p ∈ (Subgroup.closure S).prod (Subgroup.closure T) := by simp [h]
    exact ⟨top_unique (fun q _ => (all (q, 1)).1), top_unique (fun d _ => (all (1, d)).2)⟩
  · rintro ⟨hS, hT⟩
    rw [hS, hT, Subgroup.top_prod_top]

variable [DecidableEq G] [DecidableEq Q] [DecidableEq D]

/-- Right multiplication is encoded as +1 at row x, column x*g. -/
def rowShift (g : G) : Matrix G G ℝ := Matrix.of fun x y => if x * g = y then 1 else 0

private theorem rowShift_one : rowShift (1 : G) = 1 := by
  ext x y
  simp [rowShift, Matrix.one_apply]

private theorem rowShift_mul [Fintype G] (g h : G) :
    rowShift (g * h) = rowShift g * rowShift h := by
  ext x y
  simp only [rowShift, Matrix.of_apply, Matrix.mul_apply, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc]

private theorem rowShift_mulVec_single [Fintype G] (g u : G) :
    rowShift g *ᵥ Pi.single u 1 = Pi.single (u * g⁻¹) 1 := by
  rw [Matrix.mulVec_single_one]
  ext v
  have h : v * g = u ↔ u * g⁻¹ = v := by
    rw [eq_comm, mul_inv_eq_iff_eq_mul]
  by_cases hv : v * g = u
  · simp [Matrix.col_apply, rowShift, (h.mp hv).symm]
  · have hne : v ≠ u * g⁻¹ := fun he => hv (h.mpr he.symm)
    simp [Matrix.col_apply, rowShift, hv, hne]

theorem skewAdj_eq_sum_rowShift (S : Finset G) :
    skewAdj (S : Set G) = ∑ h ∈ S, (rowShift h - rowShift h⁻¹) := by
  classical
  ext x y
  have hpos (h : G) : x * h = y ↔ x⁻¹ * y = h :=
    ⟨fun e => by simp [← e], fun e => by simp [← e]⟩
  have hneg (h : G) : x⁻¹ * y = h⁻¹ ↔ y⁻¹ * x = h := by
    constructor <;> intro e <;> simpa using congrArg Inv.inv e
  simp only [skewAdj, Matrix.of_apply, Finset.mem_coe, Matrix.sum_apply,
    Matrix.sub_apply, Finset.sum_sub_distrib, rowShift, hpos, hneg,
    Finset.sum_ite_eq]

private theorem rowShift_pow [Fintype G] (g : G) (n : ℕ) : rowShift (g ^ n) = (rowShift g) ^ n := by
  induction n with
  | zero => simp [rowShift_one]
  | succ n ih => rw [pow_succ, pow_succ, rowShift_mul, ih]

private theorem rowShift_kronecker (q : Q) (d : D) :
    rowShift (q, d) = rowShift q ⊗ₖ rowShift d := by
  ext ⟨x, a⟩ ⟨y, b⟩
  by_cases hq : x * q = y <;> by_cases hd : a * d = b <;>
    simp [rowShift, Prod.mk_mul_mk, hq, hd]

private theorem skewAdj_connections {S : Set Q} {T : Set D}
    (hS : Oriented S) (hT : Oriented T) :
    skewAdj (connections S T) =
      skewAdj S ⊗ₖ (1 : Matrix D D ℝ) + (1 : Matrix Q Q ℝ) ⊗ₖ skewAdj T := by
  classical
  ext ⟨x, a⟩ ⟨y, b⟩
  by_cases hq : x = y <;> by_cases hd : a = b
  · subst y
    subst b
    simp [skewAdj, connections,
      hS.one_not_mem, hT.one_not_mem]
  · subst y
    simp [skewAdj, connections,
      hS.one_not_mem, hd]
  · subst b
    simp [skewAdj, connections,
      hT.one_not_mem, hq]
  · simp [skewAdj, connections, hq, Ne.symm hq, hd, Ne.symm hd, inv_mul_eq_one]

section Exponential

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private def liftLeft : Matrix m m ℝ →+* Matrix (m × n) (m × n) ℝ where
  toFun A := A ⊗ₖ 1
  map_one' := Matrix.one_kronecker_one
  map_zero' := Matrix.zero_kronecker _
  map_add' A B := Matrix.add_kronecker A B _
  map_mul' A B := by
    simpa only [one_mul] using
      (Matrix.mul_kronecker_mul A B (1 : Matrix n n ℝ) (1 : Matrix n n ℝ))

private def liftRight : Matrix n n ℝ →+* Matrix (m × n) (m × n) ℝ where
  toFun B := 1 ⊗ₖ B
  map_one' := Matrix.one_kronecker_one
  map_zero' := Matrix.kronecker_zero _
  map_add' A B := Matrix.kronecker_add _ A B
  map_mul' A B := by
    simpa only [one_mul] using
      (Matrix.mul_kronecker_mul (1 : Matrix m m ℝ) (1 : Matrix m m ℝ) A B)

private theorem exp_kronecker_sum (A : Matrix m m ℝ) (B : Matrix n n ℝ) :
    exp (A ⊗ₖ (1 : Matrix n n ℝ) + (1 : Matrix m m ℝ) ⊗ₖ B) = exp A ⊗ₖ exp B := by
  have hcomm (A : Matrix m m ℝ) (B : Matrix n n ℝ) :
      Commute (A ⊗ₖ (1 : Matrix n n ℝ)) ((1 : Matrix m m ℝ) ⊗ₖ B) := by
    change (A ⊗ₖ 1) * (1 ⊗ₖ B) = (1 ⊗ₖ B) * (A ⊗ₖ 1)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp
  have hL : Continuous (liftLeft (m := m) (n := n)) :=
    continuous_matrix fun i j => (continuous_apply_apply i.1 j.1).mul continuous_const
  have hR : Continuous (liftRight (m := m) (n := n)) :=
    continuous_matrix fun i j => continuous_const.mul (continuous_apply_apply i.2 j.2)
  have eL : exp (A ⊗ₖ (1 : Matrix n n ℝ)) = exp A ⊗ₖ 1 := by
    open scoped Norms.Operator in
    exact (NormedSpace.map_exp liftLeft hL A).symm
  have eR : exp ((1 : Matrix m m ℝ) ⊗ₖ B) = 1 ⊗ₖ exp B := by
    open scoped Norms.Operator in
    exact (NormedSpace.map_exp liftRight hR B).symm
  rw [Matrix.exp_add_of_commute _ _ (hcomm A B), eL, eR, ← Matrix.mul_kronecker_mul]
  simp

end Exponential

variable [Fintype Q] [Fintype D]

private theorem exp_product (S : Set Q) (T : Set D) (hS : Oriented S) (hT : Oriented T)
    (t : ℝ) :
    exp (t • skewAdj (connections S T)) = exp (t • skewAdj S) ⊗ₖ exp (t • skewAdj T) := by
  rw [skewAdj_connections hS hT, smul_add, ← Matrix.smul_kronecker, ← Matrix.kronecker_smul,
    exp_kronecker_sum]

private theorem exp_product_eq_shift {S : Set Q} {T : Set D} (hS : Oriented S) (hT : Oriented T)
    {τ : ℝ} {q : Q} {d : D} (eS : exp (τ • skewAdj S) = rowShift q)
    (eT : exp (τ • skewAdj T) = rowShift d) :
    exp (τ • skewAdj (connections S T)) = rowShift (q, d) := by
  rw [exp_product S T hS hT, eS, eT, rowShift_kronecker]

variable [Fintype G]

private theorem exp_nat_mul_eq_shift {A : Matrix G G ℝ} {τ : ℝ} {g : G}
    (h : exp (τ • A) = rowShift g) (n : ℕ) :
    exp (((n : ℝ) * τ) • A) = rowShift (g ^ n) := by
  rw [mul_smul, Nat.cast_smul_eq_nsmul ℝ, Matrix.exp_nsmul, h, rowShift_pow]

/-- The identity orbit is enumerated by its first six powers. -/
def orbitVertex (g : G) (i : Fin 6) : G := g ^ (i : ℕ)

omit [DecidableEq G] [Fintype G] in
private theorem orbitVertex_injective {g : G} (hg : orderOf g = 6) :
    Function.Injective (orbitVertex g) := by
  intro i j hij
  apply Fin.ext
  have h := (pow_inj_mod (x := g)).mp hij
  simpa [hg, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using h

omit [DecidableEq G] [Fintype G] in
private theorem orbitVertex_range {g : G} (hg : orderOf g = 6) :
    Set.range (orbitVertex g) = (Subgroup.zpowers g : Set G) := by
  have hfin : IsOfFinOrder g := orderOf_pos_iff.mp (by rw [hg]; decide)
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact Subgroup.npow_mem_zpowers g _
  · intro hx
    obtain ⟨n, hn⟩ := hfin.mem_powers_iff_mem_zpowers.mpr hx
    exact ⟨⟨n % 6, Nat.mod_lt _ (by decide)⟩, by
      simpa [orbitVertex, hg] using (pow_mod_orderOf g n).trans hn⟩

noncomputable def orbit (g : G) : Finset G :=
  Finset.univ.image (orbitVertex g)

omit [Fintype G] in
private theorem orbit_card {g : G} (hg : orderOf g = 6) : (orbit g).card = 6 := by
  rw [orbit, Finset.card_image_of_injective _ (orbitVertex_injective hg)]
  simp

omit [Fintype G] in
private theorem ordered_pairs_card {g : G} (hg : orderOf g = 6) :
    (orbit g).offDiag.card = 30 := by
  rw [Finset.offDiag_card, orbit_card hg]

/-- The source vertex is the column and the target vertex is the row. -/
private theorem ordered_transfer {A : Matrix G G ℝ} {τ : ℝ} {g : G}
    (hτ : 0 < τ) (hg : orderOf g = 6) (he : exp (τ • A) = rowShift g)
    {u v : G} (huv : (u, v) ∈ (orbit g).offDiag) :
    ∃ n : ℕ, 0 < n ∧ n < 6 ∧ 0 < (n : ℝ) * τ ∧
      exp (((n : ℝ) * τ) • A) v u = 1 ∧
      exp (((n : ℝ) * τ) • A) *ᵥ Pi.single u 1 = Pi.single v 1 := by
  obtain ⟨hu, hv, hne⟩ := Finset.mem_offDiag.mp huv
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
  let n := ((i : ℕ) + 6 - (j : ℕ)) % 6
  have hi := i.isLt
  have hj := j.isLt
  have hij : (i : ℕ) ≠ (j : ℕ) := fun h => hne (congrArg (orbitVertex g) (Fin.ext h))
  have hn : 0 < n := by dsimp [n]; omega
  have hlt : n < 6 := Nat.mod_lt _ (by decide)
  have hidx : ((j : ℕ) + n) % 6 = (i : ℕ) % 6 := by dsimp [n]; omega
  have hpow : g ^ ((j : ℕ) + n) = g ^ (i : ℕ) :=
    (pow_inj_mod (x := g)).mpr (by simpa [hg] using hidx)
  have hrow : orbitVertex g j * g ^ n = orbitVertex g i := by
    simpa only [orbitVertex, ← pow_add] using hpow
  refine ⟨n, hn, hlt, mul_pos (Nat.cast_pos.mpr hn) hτ, ?_, ?_⟩
  · rw [exp_nat_mul_eq_shift he]
    simp [rowShift, hrow]
  · rw [exp_nat_mul_eq_shift he, rowShift_mulVec_single]
    rw [← hrow, mul_inv_cancel_right]

/-- The assembly of the connected, nonabelian witness with six transfer vertices. -/
theorem six_vertex_mst {S : Set Q} {T : Set D}
    (hS : Oriented S) (hT : Oriented T)
    (genS : Subgroup.closure S = ⊤) (genT : Subgroup.closure T = ⊤)
    (noncommQ : ∃ a b : Q, a * b ≠ b * a)
    {τ : ℝ} (hτ : 0 < τ) {q : Q} {d : D} (hq : orderOf q = 2) (hd : orderOf d = 3)
    (eS : exp (τ • skewAdj S) = rowShift q) (eT : exp (τ • skewAdj T) = rowShift d) :
    let C := connections S T
    let g := (q, d)
    let A := skewAdj C
    (∃ a b : Q × D, a * b ≠ b * a) ∧
    (∃ hC : Oriented C, (underlyingGraph C hC).Connected) ∧
    orderOf g = 6 ∧ exp (τ • A) = rowShift g ∧
    (orbit g : Set (Q × D)) = (Subgroup.zpowers g : Set (Q × D)) ∧
    (orbit g).card = 6 ∧ (orbit g).offDiag.card = 30 ∧
    ∀ u v : Q × D, (u, v) ∈ (orbit g).offDiag →
      ∃ n : ℕ, 0 < n ∧ n < 6 ∧ 0 < (n : ℝ) * τ ∧
        |exp (((n : ℝ) * τ) • A) v u| = 1 ∧
        exp (((n : ℝ) * τ) • A) *ᵥ Pi.single u 1 = Pi.single v 1 := by
  dsimp only
  obtain ⟨a, b, hab⟩ := noncommQ
  have hC := oriented_connections hS hT
  have hg : orderOf (q, d) = 6 := by rw [Prod.orderOf_mk, hq, hd]; decide
  have he := exp_product_eq_shift hS hT eS eT
  refine ⟨⟨(a, 1), (b, 1), fun h => hab (congrArg Prod.fst h)⟩,
    ⟨hC, (connected_iff_generates hC).mpr ((generates_connections_iff S T).mpr ⟨genS, genT⟩)⟩,
    hg, he, ?_, orbit_card hg, ordered_pairs_card hg, ?_⟩
  · simpa only [orbit, Finset.coe_image, Finset.coe_univ, Set.image_univ] using orbitVertex_range hg
  · intro u v huv
    obtain ⟨n, hn, hn6, hnt, hentry, hcol⟩ := ordered_transfer hτ hg he huv
    exact ⟨n, hn, hn6, hnt, by rw [hentry, abs_one], hcol⟩

end D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.Product
