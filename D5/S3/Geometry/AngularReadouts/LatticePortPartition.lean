/- GID: D5/S3/Geometry/AngularReadouts/LatticePortPartition
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/LatticePortPartition
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The ordinary conditional sum over all finite interior sites of a lattice port equals its bilinear readout. -/
import D5.S3.Geometry.AngularReadouts.LatticePortSites

namespace D5.S3.Geometry.AngularReadouts.LatticePortPartition
open D5.S3.Geometry.AngularReadouts
open D5.S3.Geometry.AngularReadouts.TwoSquareTransfer
open LatticePortExport RawBilinearPort LatticePortSites
set_option autoImplicit false

private theorem sumCons {n : ℕ} (f : (Fin (n+1) → Address) → ℚ) :
    ∑ h, f h = ∑ a : Address, ∑ h : Fin n → Address, f (Fin.cons a h) := by
  rw [← Fintype.sum_prod_type (fun a : Address × (Fin n → Address) => f (Fin.cons a.1 a.2))]
  exact Fintype.sum_equiv (Fin.consEquiv (fun _ => Address)).symm _ _ (fun _ => by simp)

private theorem symm_weight (t : ℚ) (i j : Address) : coupling t i j = coupling t j i := by
  unfold coupling
  simp only [D5.S3.Geometry.UnitQuaternions.OctantEdgeSumFrame.Vertex.dot]
  ac_rfl

private def pathWeight {n : ℕ} (t : Fin n → ℚ) (i : Address) (p : Fin n → Address) :=
  ∏ k, coupling (t k) (Fin.cons (α := fun _ => Address) i p k.castSucc) (p k)

private theorem path_sum (n : ℕ) (t : Fin n → ℚ) (i j : Address) (N : Table) :
    (∑ p : Fin n → Address, pathWeight t i p * N (Fin.cons (α := fun _ => Address) i p (Fin.last n)) j) =
      prepend (List.ofFn t) N i j := by
  induction n generalizing i with
  | zero => simp [pathWeight,prepend,Fin.cons_zero]
  | succ n ih =>
    rw [sumCons,List.ofFn_succ,prepend,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [← ih _ a,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    simp [pathWeight,Fin.prod_univ_succ,Fin.cons_succ,← Fin.succ_last,mul_assoc]

private def loop (u : Fin 4 → ℚ) (i : Address) :=
  (coupling (u 0) * coupling (u 1) * coupling (u 2) * coupling (u 3)) i i

private def walk4 (t : Fin 4 → ℚ) (a b c d e : Address) : ℚ :=
  coupling (t 0) a b * coupling (t 1) b c * coupling (t 2) c d * coupling (t 3) d e

private theorem loop_sum (u : Fin 4 → ℚ) (i : Address) :
    loop u i = ∑ a : Address, ∑ b : Address, ∑ c : Address, walk4 u i a b c i := by
  simp only [loop,Matrix.mul_assoc]
  simp only [Matrix.mul_apply,Finset.mul_sum,walk4,mul_assoc]

private def leftCycle (f : Fin 14 → ℚ) : Fin 4 → ℚ := ![f 4,f 5,f 6,f 7]
private def rightCycle (f : Fin 14 → ℚ) : Fin 4 → ℚ := ![f 8,f 9,f 10,f 11]
private def spineEdges (f : Fin 14 → ℚ) : Fin 4 → ℚ := ![f 0,f 1,f 2,f 3]

private def spine (f : Fin 14 → ℚ) : Table :=
  coupling (f 0) * (coupling (f 1) * Matrix.diagonal (loop (leftCycle f)) *
    coupling (f 2) * Matrix.diagonal (loop (rightCycle f)) * coupling (f 3))

private theorem spine_sum (f : Fin 14 → ℚ) (i j : Address) :
    spine f i j = ∑ a : Address, ∑ b : Address, ∑ c : Address,
      walk4 (spineEdges f) i a b c j * loop (rightCycle f) c * loop (leftCycle f) b := by
  simp only [spine,Matrix.mul_assoc]
  simp_rw [Matrix.mul_apply (M := coupling (f 0)),Matrix.mul_apply (M := coupling (f 1)),
    Matrix.diagonal_mul,Matrix.mul_apply (M := coupling (f 2)),Matrix.diagonal_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  simp [walk4,spineEdges]
  ring

private def tail (f : Fin 14 → ℚ) (i : Address) : ℚ :=
  ∑ k, coupling (f 12) i k * CenterLeafFilter.leaf k (f 13)

private def fixedWeight (f : Fin 14 → ℚ) (i base j : Address) (x : Fin 11 → Address) : ℚ :=
  (coupling (f 12) i (x 0) * coupling (f 13) (x 0) (x 1)) *
  walk4 (spineEdges f) base (x 2) (x 3) (x 4) j *
  walk4 (leftCycle f) (x 3) (x 5) (x 6) (x 7) (x 3) *
  walk4 (rightCycle f) (x 4) (x 8) (x 9) (x 10) (x 4)

private theorem fixed_sum (f : Fin 14 → ℚ) (i base j : Address) :
    ∑ x, fixedWeight f i base j x = tail f i * spine f base j := by
  rw [mul_comm (tail f i)]
  simp only [tail,CenterLeafFilter.leaf,spine_sum,loop_sum,Finset.sum_mul,Finset.mul_sum]
  iterate 11
    rw [sumCons]
    apply Finset.sum_congr rfl
    intro _ _
  simp only [Finset.univ_unique,Finset.sum_singleton]
  unfold fixedWeight
  simp only [Fin.cons_zero]
  ac_rfl

private theorem at_path {n : ℕ} (i j : Address) (p : Fin n → Address) (x : Fin 11 → Address)
    (u : Fin (n+1)) :
    Sum.elim (pins i j) (Sum.elim p x) (path u) = Fin.cons (α := fun _ => Address) i p u := by
  refine Fin.cases ?_ (fun _ => ?_) u <;> rfl

private theorem factor_weight {n : ℕ} (w : Slot n → ℚ) (i j : Address)
    (p : Fin n → Address) (x : Fin 11 → Address) :
    RawIncidenceGluing.weight (gadget w) (pins i j) (Sum.elim p x) =
      pathWeight (fun k => w (.inl k)) i p *
      fixedWeight (fun k => w (.inr k)) i (Fin.cons (α := fun _ => Address) i p (Fin.last n)) j x := by
  simp only [RawIncidenceGluing.weight,gadget,Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro k _
    simp only [endpoints,at_path,Fin.cons_succ]
    exact symm_weight _ _ _
  · simp [Fin.prod_univ_succ,endpoints,fixedWeight,walk4,spineEdges,leftCycle,rightCycle,
      fixed,at_path,pins]
    rw [symm_weight (w (.inr 0)) (x 2),symm_weight (w (.inr 1)) (x 3),
      symm_weight (w (.inr 4)) (x 5),symm_weight (w (.inr 5)) (x 6),
      symm_weight (w (.inr 9)) (x 9),symm_weight (w (.inr 10)) (x 10)]
    ring

/-- Every interior address is summed once. The formula holds for arbitrary
rational labels on the exported geometry, including the empty prefix. -/
theorem conditional_eq_readBack {n : ℕ} (w : Slot n → ℚ) (i j : Address) :
    RawIncidenceGluing.conditional (gadget w) (pins i j) = readBack w i j := by
  let total := RawIncidenceGluing.weight (gadget w) (pins i j)
  let split := Equiv.sumPiEquivProdPi (fun _ : Interior n => Address)
  have disjoint : (∑ h, total h) =
      ∑ p : Fin n → Address, ∑ x : Fin 11 → Address, total (Sum.elim p x) := by
    rw [← Fintype.sum_prod_type (fun a : (Fin n → Address) × (Fin 11 → Address) =>
      total (Sum.elim a.1 a.2))]
    apply Fintype.sum_equiv split
    intro h
    congr 1
    funext u
    cases u <;> rfl
  change (∑ h, total h) = _
  rw [disjoint]
  simp only [total,factor_weight,← Finset.mul_sum,fixed_sum]
  let t := fun k : Fin n => w (.inl k)
  let f := fun k : Fin 14 => w (.inr k)
  change (∑ p, pathWeight t i p * (tail f i * spine f (Fin.cons (α := fun _ => Address) i p (Fin.last n)) j)) =
    tail f i * prepend (List.ofFn t) (spine f) i j
  simp_rw [mul_left_comm (pathWeight t i _) (tail f i)]
  rw [← Finset.mul_sum,path_sum]

theorem conditional_export (A : EvenAngularWords.Mat) (i j : Address) :
    RawIncidenceGluing.conditional
      (gadget (atSlot (parameters A).1 (parameters A).2)) (pins i j) = value A i j :=
  (conditional_eq_readBack _ i j).trans (readBack_parameters A i j)

/-- Look up each actual bond's rational parameter from the serialized coordinate list. -/
theorem conditional_edges (A : EvenAngularWords.Mat) (i j : Address) :
    RawIncidenceGluing.conditional (gadget (fun k : Slot (parameters A).1.length =>
      ((edges A).lookup (key _ k)).getD 0)) (pins i j) = value A i j :=
  (conditional_eq_readBack _ i j).trans (readEdges_export A i j)

end D5.S3.Geometry.AngularReadouts.LatticePortPartition
