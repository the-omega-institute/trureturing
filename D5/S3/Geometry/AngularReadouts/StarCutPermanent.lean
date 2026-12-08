/- GID: D5/S3/Geometry/AngularReadouts/StarCutPermanent
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/StarCutPermanent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Four rationally weighted cut edges per conflict project the alternating-star polynomial to the weighted independent-set polynomial and the marked rook permanent. -/
import D5.S3.Geometry.AngularReadouts.RootedStarCuts
import D5.S3.Geometry.AngularReadouts.DiagonalSlotRooks

namespace D5.S3.Geometry.AngularReadouts.StarCutPermanent
open FreeSlotPolynomial FixedSlotColoring AlternatingStarColoring StarCutProjection RootedStarCuts
open DiagonalSlotRooks MvPolynomial
set_option autoImplicit false
variable {n : ℕ} {R : Type} [CommRing R] [Algebra ℚ R]

abbrev Vertex (g : Edges n) := Fin n ⊕ ↥g
abbrev Index (g : Edges n) := Fin n ⊕ (↥g × Fin 4)

def ends (g : Edges n) : Index g → Option (Vertex g) × Option (Vertex g)
  | .inl v => (none,some (.inl v))
  | .inr (e,0) => (none,some (.inr e))
  | .inr (e,1) => (some (.inl e.val.1),some (.inr e))
  | .inr (e,2) => (some (.inl e.val.2),some (.inr e))
  | .inr (e,3) => (some (.inl e.val.1),some (.inl e.val.2))

private theorem refs (g : Edges n) (v : Vertex g) : ∃ i, ends g i = (none,some v) := by
  cases v with
  | inl v => exact ⟨.inl v,rfl⟩
  | inr e => exact ⟨.inr (e,0),rfl⟩

/-- The two entries for an edge are its uncut and cut weights, respectively. -/
def coefficient : Fin 4 → Bool → ℚ
  | 0, b => if b then 4/15 else -1/15
  | 1, b | 2, b => if b then 2 else 1
  | 3, b => if b then 5/2 else 1

def weights (g : Edges n) (w : Fin n → R) : Index g → Bool → R
  | .inl v, b => if b then w v else 1
  | .inr (_,k), b => algebraMap ℚ R (coefficient k b)

def localWeight (x y z : Bool) : ℚ :=
  coefficient 0 z * coefficient 1 (x != z) * coefficient 2 (y != z) * coefficient 3 (x != y)

/-- Summing the private bit gives exactly the hard-core interaction, including its normalization. -/
theorem exclude (x y : Bool) : ∑ z : Bool, localWeight x y z = if x && y then 0 else 1 := by
  rw [Fintype.sum_bool]
  cases x <;> cases y <;> norm_num [localWeight,coefficient]

private theorem factor (g : Edges n) (w : Fin n → R) (a : Fin n → Bool) (z : ↥g → Bool) :
    (∏ i, weights g w i (crossing (label (Sum.elim a z)) (ends g i))) =
      (∏ v, if a v then w v else 1) *
      ∏ e : ↥g, algebraMap ℚ R (localWeight (a e.val.1) (a e.val.2) (z e)) := by
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro v _
    simp [weights,ends,crossing,label]
  · apply Finset.prod_congr rfl
    intro e _
    rw [Fin.prod_univ_four]
    simp [weights,ends,crossing,label,localWeight,map_mul]

private theorem eliminate (g : Edges n) (a : Fin n → Bool) :
    (∑ z : ↥g → Bool, ∏ e : ↥g, algebraMap ℚ R (localWeight (a e.val.1) (a e.val.2) (z e))) =
      if independent g a then 1 else 0 := by
  classical
  rw [← Fintype.prod_sum (fun (e : ↥g) (b : Bool) =>
    algebraMap ℚ R (localWeight (a e.val.1) (a e.val.2) b))]
  simp_rw [← map_sum,exclude]
  by_cases ok : independent g a
  · simp only [ok,ite_true]
    apply Finset.prod_eq_one
    intro e _
    have h := ok e.val e.property
    cases hx : a e.val.1 <;> cases hy : a e.val.2 <;> simp_all
  · simp only [ok,ite_false]
    obtain ⟨e,he,hx,hy⟩ : ∃ e ∈ g, a e.1 = true ∧ a e.2 = true := by
      simpa [independent] using ok
    apply Finset.prod_eq_zero (i := (⟨e,he⟩ : ↥g)) (Finset.mem_univ _)
    simp [hx,hy]

/-- Any enumeration of the gadget edges gives the same independent-set polynomial. -/
theorem independent_sets (g : Edges n) (w : Fin n → R) {m : ℕ} (q : Fin m ≃ Index g) :
    let es := ordered q (ends g)
    aeval (assignment es (weights g w ∘ indexOf q (ends g)))
        (unrestricted _ (compile threeSlot (spokes es))) =
      ∑ a : {a : Fin n → Bool // independent g a}, ∏ v, if a.val v then w v else 1 := by
  dsimp only
  rw [indexed_sum q (ends g) (refs g)]
  rw [← (Equiv.sumArrowEquivProdArrow (Fin n) ↥g Bool).symm.sum_comp,Fintype.sum_prod_type]
  classical
  let mass (a : Fin n → Bool) : R := ∏ v, if a v then w v else 1
  trans ∑ a : Fin n → Bool, if independent g a then mass a else 0
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    change (∑ z : ↥g → Bool, ∏ i, weights g w i (crossing (label (Sum.elim a z)) (ends g i))) = _
    simp_rw [factor]
    rw [← Finset.mul_sum,eliminate]
    by_cases h : independent g a <;> simp [h,mass]
  · rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (fun _ => by simp) mass

theorem permanent {k m : ℕ} (A : Matrix (Fin k) (Fin k) R) (q : Fin m ≃ Index (boardEdges k)) :
    let g := boardEdges k
    let es := ordered q (ends g)
    aeval (assignment es (weights g (ThreeLiteralReverseProjection.substitution A) ∘ indexOf q (ends g)))
        (unrestricted _ (compile threeSlot (spokes es))) = A.permanent := by
  dsimp only
  rw [independent_sets,independent_permanent]

/-- The same finite set of rational constants serves all board sizes. -/
def constants : List ℚ := [0,1,-1,-1/15,4/15,2,5/2]

private theorem coefficient_mem (k : Fin 4) (b : Bool) : coefficient k b ∈ constants := by
  fin_cases k <;> cases b <;> norm_num [coefficient,constants]

/-- The generic permanent is an ordinary projection of the slot polynomial. Every
    physical-slot variable maps to one of seven constants or one matrix entry. -/
theorem generic_projection {k m : ℕ} (q : Fin m ≃ Index (boardEdges k)) :
    let g := boardEdges k
    let es := ordered q (ends g)
    let A := Matrix.of fun i j : Fin k => (X (i,j) : MvPolynomial _ ℚ)
    ∃ σ : Frame es × FreeSlotPolynomial.Name → MvPolynomial (Fin k × Fin k) ℚ,
      (∀ p, (∃ r ∈ constants, σ p = C r) ∨ ∃ ij, σ p = X ij) ∧
      aeval σ (unrestricted _ (compile threeSlot (spokes es))) = A.permanent := by
  dsimp only
  let A := Matrix.of fun i j : Fin k => (X (i,j) : MvPolynomial _ ℚ)
  let g := boardEdges k
  let w := weights g (ThreeLiteralReverseProjection.substitution A)
  let es := ordered q (ends g)
  refine ⟨assignment es (w ∘ indexOf q (ends g)),?_,permanent A q⟩
  intro p
  rcases assignment_cases es (w ∘ indexOf q (ends g)) p with h|h|⟨j,b,h⟩
  · exact Or.inl ⟨0,by simp [constants],by simpa using h⟩
  · exact Or.inl ⟨1,by simp [constants],by simpa using h⟩
  · rw [h]
    change (∃ r ∈ constants, w (indexOf q (ends g) j) b = C r) ∨
      ∃ ij, w (indexOf q (ends g) j) b = X ij
    cases indexOf q (ends g) j with
    | inl v =>
      cases b
      · exact Or.inl ⟨1,by simp [constants],by simp [w,weights]⟩
      · simp only [w,weights,ite_true,ThreeLiteralReverseProjection.substitution]
        cases finSumFinEquiv.symm v with
        | inl x => exact Or.inr ⟨finProdFinEquiv.symm x,rfl⟩
        | inr z => exact Or.inl ⟨-1,by simp [constants],by simp⟩
    | inr pair =>
      exact Or.inl ⟨coefficient pair.2 b,coefficient_mem _ _,rfl⟩

theorem frames {k m : ℕ} (q : Fin m ≃ Index (boardEdges k)) :
    3 * (spokes (ordered q (ends (boardEdges k)))).length ≤ 6 * (8*k^3 + 5*k^2 + k) := by
  rw [frame_count,ordered,List.length_ofFn]
  have size := Fintype.card_congr q
  simp [Index,ThreeLiteralRookClauses.Area] at size
  have bound := board_edge_bound k
  nlinarith [show k*k=k^2 by ring]

end D5.S3.Geometry.AngularReadouts.StarCutPermanent
