/- GID: D5/S3/Geometry/AngularReadouts/ExactOneOrientedCircuitClasses
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneOrientedCircuitClasses
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Restrict Ryser's circuit witness to the actual mask. The generic rational family belongs to VNP and inherits nonmembership in VP from its size-preserving permanent projection. -/
import D5.S3.Geometry.AngularReadouts.ExactOneOrientedCircuitProjection
import D5.S3.Geometry.AngularReadouts.SharedSlotBoxVP

namespace D5.S3.Geometry.AngularReadouts.ExactOneOrientedCircuitClasses
open MvPolynomial Finset ExactOneOrientedTripleCover ExactOneOrientedTripleProjection
open ExactOneOrientedCircuitProjection ExactOneMatchingWeights
set_option autoImplicit false

private def keep (q : ℕ) (v : Cell (dim q)) := mask (triples q) v.1 v.2

private def restrictLeaf (q : ℕ) : Cell (dim q) ⊕ Fin (dim q) → (Cell (dim q) ⊕ Fin (dim q)) ⊕ ℚ
  | .inl v => if keep q v then .inl (.inl v) else .inr 0
  | .inr j => .inl (.inr j)

noncomputable def witness (q : ℕ) :=
  bind₁ (OmegaMatching.leaf ∘ restrictLeaf q) (Paper.ryserWit ℚ (dim q))

theorem witness_size (q : ℕ) :
    Nc.CSize (witness q) (40*(dim q+1)^4) (40*(dim q+1)^4) := by
  have h := Paper.csize_ryser ℚ (dim q)
  refine ⟨OmegaMatching.computes_project _ h.1,?_⟩
  unfold witness
  rw [← aeval_eq_bind₁]
  apply le_trans (NS1.totalDegree_aeval_le _ _ ?_) h.2
  intro i
  change (OmegaMatching.leaf (restrictLeaf q i)).totalDegree≤1
  cases restrictLeaf q i <;> simp [OmegaMatching.leaf]

theorem witness_sum (q : ℕ) :
    family.poly q=∑ e : Fin (dim q) → Bool, Nc.bits (witness q) e := by
  let B : Matrix (Fin (dim q)) (Fin (dim q)) (MvPolynomial (Cell (dim q)) ℚ) := fun i j => X (i,j)
  let M : Matrix (Fin (dim q)) (Fin (dim q)) (MvPolynomial (Cell (dim q)) ℚ) :=
    masked (mask (triples q)) B
  let restrictVar (v : Cell (dim q)) := M v.1 v.2
  change total (mask (triples q)) B=_
  rw [masked_permanent (mask (triples q)) B]
  change M.permanent=_
  rw [← Nc.aeval_genPerm M]
  change aeval restrictVar (Nc.genPerm ℚ (dim q))=_
  rw [Paper.genPerm_eq_ryser,map_sum]
  apply sum_congr rfl
  intro e _
  let bitMap := Sum.elim (X (R:=ℚ) (σ:=Cell (dim q))) (fun j : Fin (dim q) => if e j then 1 else 0)
  change aeval restrictVar (aeval bitMap _) = aeval bitMap (bind₁ _ _)
  simp only [aeval_eq_bind₁,bind₁_bind₁]
  congr 1
  apply congrArg (fun f : (Cell (dim q) ⊕ Fin (dim q)) → MvPolynomial (Cell (dim q)) ℚ => bind₁ f)
  funext i
  cases i with
  | inl v =>
    cases h : mask (triples q) v.1 v.2 <;>
      simp [bitMap,restrictLeaf,OmegaMatching.leaf,restrictVar,M,B,masked,keep,h]
  | inr j => by_cases b : e j <;> simp [bitMap,restrictLeaf,OmegaMatching.leaf,b]

theorem member : family ∈ Statement.VNP ℚ := by
  refine ⟨dim,witness,⟨max (24*(1+5)) ((1+5)^24),?_⟩,witness_sum⟩
  intro q
  have env := SharedSlotBoxVP.power_envelope 24 1 q (q+4) (by simp)
  have a : dim q+1≤(q+4)^5 := by simp only [dim,size]; ring_nf; omega
  have b : 40≤(q+4)^4 := by ring_nf; omega
  have bound : 40*(dim q+1)^4≤(q+4)^24 := calc
    _ ≤ (q+4)^4*((q+4)^5)^4 := Nat.mul_le_mul b (Nat.pow_le_pow_left a _)
    _ = _ := by ring
  have h := witness_size q
  refine ⟨?_,h.2.trans (bound.trans env),h.1.mono (bound.trans env)⟩
  change Fintype.card (Cell (dim q) ⊕ Fin (dim q))≤_
  simp only [Cell,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  apply le_trans _ (bound.trans env)
  nlinarith only [Nat.zero_le ((dim q)^4),Nat.zero_le ((dim q)^3),Nat.zero_le ((dim q)^2),Nat.zero_le (dim q)]

theorem classification : family ∈ Statement.VNP ℚ ∧ family ∉ Statement.VP ℚ := ⟨member,not_vp⟩

end D5.S3.Geometry.AngularReadouts.ExactOneOrientedCircuitClasses
