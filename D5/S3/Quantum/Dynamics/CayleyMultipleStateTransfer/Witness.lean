/- GID: D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/Witness
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/Witness
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: An unweighted connected nonabelian Cayley graph has six multiple-transfer vertices. -/

import D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.QuaternionWalk
import D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.AbelianWalk
import D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.CayleyProduct

/-!
Jiang–Liu–Wang, *Perfect state transfer in oriented abelian Cayley graphs*,
arXiv:2612.14991v1, §7(ii), asks for multiple state transfer on more than four
vertices of an oriented Cayley graph over a nonabelian group.
https://arxiv.org/html/2612.14991v1#S7.I1.ix2.p1.1

The paper's column-state convention is given in (1.2) and (1.3). The row shift
with entry one at (x, xh) sends the basis column at x to the one at xh⁻¹.
The concrete walk has phase +1 at positive times on all 30 ordered pairs of an
order-six orbit.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false


open Matrix NormedSpace
open scoped BigOperators Matrix.Norms.Operator

namespace D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.Witness

open Quaternion
abbrev D := Multiplicative Abelian.D
abbrev G := Q × D

noncomputable local instance : DecidableEq Q := Classical.decEq Q
noncomputable local instance : Fintype Q := @Fintype.ofFinite Q q_finite
local instance : DecidableEq D := (inferInstance : DecidableEq Abelian.D)
local instance : Fintype D := (inferInstance : Fintype Abelian.D)

noncomputable def qConnections : Finset Q := Finset.univ.image posMap

def dConnections : Finset D :=
  Finset.univ.image (Multiplicative.ofAdd ∘ Abelian.connection)

/-- The connections in the two axes of the direct product. -/
noncomputable def connections : Set G :=
  Product.connections (qConnections : Set Q) (dConnections : Set D)

private theorem qConnections_coe : (qConnections : Set Q) = positiveSet := by
  simp [qConnections, positiveSet]

private theorem q_oriented : Product.Oriented (qConnections : Set Q) := by
  rw [qConnections_coe]
  intro h hh hi
  apply Set.disjoint_left.mp positiveSet_disjoint_inv hh
  simpa only [Set.mem_inv] using hi

private theorem dConnections_coe : (dConnections : Set D) =
    Multiplicative.toAdd ⁻¹' (Abelian.connections : Set Abelian.D) := by
  rfl

private theorem d_oriented : Product.Oriented (dConnections : Set D) := by
  rw [dConnections_coe]
  exact Abelian.connections_oriented.2

private theorem d_generates : Subgroup.closure (dConnections : Set D) = ⊤ := by
  rw [dConnections_coe, ← AddSubgroup.toSubgroup_closure,
    Abelian.connections_generate]
  rfl

private theorem qAdjacency_eq :
    Product.skewAdj (qConnections : Set Q) = quaternionAdjacency := by
  rw [Product.skewAdj_eq_sum_rowShift, qConnections, Finset.sum_image posMap_injective.injOn]
  simp only [AxisTriple, Fintype.sum_prod_type, posMap, quaternionAdjacency]
  have h (q : Q) : Product.rowShift q = rowRegular q := by
    ext x y
    change (if x * q = y then (1 : ℝ) else 0) = if y = x * q then 1 else 0
    simp only [eq_comm (a := x * q)]
  simp only [h]

private theorem dRowShift_eq (d : Abelian.D) :
    Product.rowShift (Multiplicative.ofAdd d : D) = Abelian.translate (-d) := by
  ext x y
  change (if x.toAdd + d = y.toAdd then (1 : ℝ) else 0) =
    if y.toAdd + -d = x.toAdd then 1 else 0
  have h : y.toAdd - d = x.toAdd ↔ x.toAdd + d = y.toAdd :=
    sub_eq_iff_eq_add.trans eq_comm
  simp only [← sub_eq_add_neg, h]

private theorem dAdjacency_eq :
    Product.skewAdj (dConnections : Set D) = Abelian.paperSkewAdj := by
  rw [Product.skewAdj_eq_sum_rowShift, dConnections, Finset.sum_image
    (Multiplicative.ofAdd.injective.comp Abelian.connection_injective).injOn,
    Abelian.paperSkewAdj_transpose, Abelian.skewAdj_eq_sum,
    Matrix.transpose_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.transpose_sub, Abelian.translate_transpose,
    Abelian.translate_transpose]
  change Product.rowShift (Multiplicative.ofAdd _) -
    Product.rowShift (Multiplicative.ofAdd (-Abelian.connection i)) = _
  rw [dRowShift_eq, dRowShift_eq]
  rfl

private theorem qConnections_card : qConnections.card = 27 := by
  rw [← Nat.card_eq_finsetCard]
  change Nat.card (qConnections : Set Q) = 27
  rw [qConnections_coe]
  exact positiveSet_card

private theorem dConnections_card : dConnections.card = 32 :=
  Abelian.connections_card

private theorem vertex_card : Nat.card G = 13824 := by
  rw [Nat.card_prod, q_card]
  change 128 * Nat.card Abelian.D = 13824
  rw [Nat.card_eq_fintype_card]
  decide

private theorem connection_card : Nat.card connections = 59 := by
  classical
  let L : Q ↪ G := ⟨fun q => (q, 1), fun _ _ h => congrArg Prod.fst h⟩
  let R : D ↪ G := ⟨fun d => (1, d), fun _ _ h => congrArg Prod.snd h⟩
  have hc : connections = (↑(qConnections.map L ∪ dConnections.map R) : Set G) := by
    ext ⟨q, d⟩
    change (q ∈ qConnections ∧ d = 1) ∨ (q = 1 ∧ d ∈ dConnections) ↔ _
    rw [Finset.mem_coe, Finset.mem_union]
    constructor
    · rintro (⟨hq, rfl⟩ | ⟨rfl, hd⟩)
      · exact Or.inl (Finset.mem_map.mpr ⟨q, hq, rfl⟩)
      · exact Or.inr (Finset.mem_map.mpr ⟨d, hd, rfl⟩)
    · rintro (h | h)
      · obtain ⟨p, hp, he⟩ := Finset.mem_map.mp h
        change (p, (1 : D)) = (q, d) at he
        cases he
        exact Or.inl ⟨hp, rfl⟩
      · obtain ⟨a, ha, he⟩ := Finset.mem_map.mp h
        change ((1 : Q), a) = (q, d) at he
        cases he
        exact Or.inr ⟨rfl, ha⟩
  have hd : Disjoint (qConnections.map L) (dConnections.map R) := by
    rw [Finset.disjoint_left]
    intro v hv hw
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨d, _, h⟩ := Finset.mem_map.mp hw
    have hq1 : q = 1 := (congrArg Prod.fst h).symm
    have h1 : (1 : Q) ∈ qConnections := hq1 ▸ hq
    exact q_oriented 1 h1 (by simpa using h1)
  rw [hc]
  change Nat.card (qConnections.map L ∪ dConnections.map R : Finset G) = 59
  rw [Nat.card_eq_finsetCard, Finset.card_union_of_disjoint hd, Finset.card_map,
    Finset.card_map, qConnections_card, dConnections_card]

def shift : G := (z, Multiplicative.ofAdd (0, Abelian.b))

noncomputable def τ : ℝ := Real.pi / (6 * Real.sqrt 3)

theorem six_vertex_transfer :
    Nat.card G = 13824 ∧ Nat.card connections = 59 ∧
    (∃ a b : G, a * b ≠ b * a) ∧
    (∃ hC : Product.Oriented connections,
      (Product.underlyingGraph connections hC).Connected ∧
      ∀ x h : G, Product.skewAdj connections x (x * h) = 1 ↔ h ∈ connections) ∧
    orderOf shift = 6 ∧ exp (τ • Product.skewAdj connections) = Product.rowShift shift ∧
    (Product.orbit shift : Set G) = (Subgroup.zpowers shift : Set G) ∧
    (Product.orbit shift).card = 6 ∧ (Product.orbit shift).offDiag.card = 30 ∧
    ∀ u v : G, (u, v) ∈ (Product.orbit shift).offDiag →
      ∃ n : ℕ, 0 < n ∧ n < 6 ∧ 0 < (n : ℝ) * τ ∧
        |exp (((n : ℝ) * τ) • Product.skewAdj connections) v u| = 1 ∧
        exp (((n : ℝ) * τ) • Product.skewAdj connections) *ᵥ Pi.single u 1 =
          Pi.single v 1 := by
  have eqQ : exp (τ • Product.skewAdj (qConnections : Set Q)) =
      Product.rowShift z := by
    rw [qAdjacency_eq, τ, quaternion_exp_at_tau]
    ext x y
    simp only [rowRegular, Product.rowShift, Matrix.of_apply]
    simp only [eq_comm (a := y)]
  have eqD : exp (τ • Product.skewAdj (dConnections : Set D)) =
      Product.rowShift (Multiplicative.ofAdd (0, Abelian.b)) := by
    rw [dAdjacency_eq, dRowShift_eq]
    change exp ((Real.pi / (6 * Real.sqrt 3)) • Abelian.paperSkewAdj) =
      Abelian.translate (-(0 : Abelian.H), -Abelian.b)
    rw [neg_zero]
    exact Abelian.paper_skew_walk_exp
  obtain ⟨hnc, ⟨ho, hc⟩, ht⟩ := Product.six_vertex_mst q_oriented d_oriented
    (qConnections_coe ▸ positiveSet_generates) d_generates q_nonabelian
    Abelian.transfer_time_pos z_orderOf
    ((orderOf_ofAdd_eq_addOrderOf _).trans Abelian.b_shift_order) eqQ eqD
  exact ⟨vertex_card, connection_card, hnc, ⟨ho, hc, Product.skewAdj_forward_arc ho⟩, ht⟩

/-- The existence question in Jiang–Liu–Wang §7(ii), with the column-state
convention of (1.2) and (1.3). -/
def claim : Prop :=
  ∃ (V : Type) (_ : Group V) (_ : Fintype V) (_ : DecidableEq V),
    ∃ (C : Set V) (hC : Product.Oriented C) (W : Finset V),
      (∃ a b : V, a * b ≠ b * a) ∧ (Product.underlyingGraph C hC).Connected ∧
      4 < W.card ∧ ∀ u ∈ W, ∀ v ∈ W, u ≠ v →
        ∃ t : ℝ, 0 < t ∧
          (exp (t • Product.skewAdj C) *ᵥ Pi.single u 1 = Pi.single v 1 ∨
           exp (t • Product.skewAdj C) *ᵥ Pi.single u 1 = -Pi.single v 1)

theorem result : claim := by
  obtain ⟨_, _, hnc, ⟨ho, hc, _⟩, _, _, _, hcard, _, ht⟩ := six_vertex_transfer
  refine ⟨G, inferInstance, inferInstance, inferInstance, connections, ho,
    Product.orbit shift, hnc, hc, by rw [hcard]; decide, ?_⟩
  intro u hu v hv hne
  obtain ⟨n, _, _, hpos, _, hpst⟩ := ht u v (Finset.mem_offDiag.mpr ⟨hu, hv, hne⟩)
  exact ⟨(n : ℝ) * τ, hpos, Or.inl hpst⟩

end D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.Witness
