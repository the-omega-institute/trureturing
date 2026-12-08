/- GID: D5/S3/Geometry/AngularReadouts/DiagonalSlotRooks
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/DiagonalSlotRooks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Products of signed nine-color interactions contract to the weighted independent sets of a graph and hence to the marked rook permanent. -/
import D5.S3.Geometry.AngularReadouts.DiagonalSlotBoolean
import D5.S3.Geometry.AngularReadouts.ThreeLiteralReverseProjection

namespace D5.S3.Geometry.AngularReadouts.DiagonalSlotRooks
open DiagonalSlotTransfer DiagonalSlotBoolean ThreeLiteralRookClauses
set_option autoImplicit false
variable {n : ℕ} {R : Type*} [CommRing R]

abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)
def independent (es : Edges n) (a : Fin n → Bool) := ∀ e ∈ es, ¬(a e.1=true ∧ a e.2=true)
instance (es : Edges n) (a : Fin n → Bool) : Decidable (independent es a) := by unfold independent; infer_instance

def graph (es : Edges n) (w : Fin n → R) :=
  ∑ p : Fin n → Color, (∏ i, domain R 1 4 (p i)*unary (w i) (p i)) *
    ∏ e ∈ es, exclusion R (p e.1) (p e.2)

private def encode (a : Fin n → Bool) := fun i => state (a i)
private def decode (p : Fin n → Color) := fun i => decide (p i=4)
private theorem inverse (a : Fin n → Bool) : decode (encode a)=a := by
  funext i
  cases h : a i <;> simp [decode,encode,state,h]

theorem graph_eq (es : Edges n) (w : Fin n → R) :
    graph es w = 7^(11*n+7*es.card) *
      ∑ a : {a : Fin n → Bool // independent es a}, ∏ i, if a.val i then w i else 1 := by
  classical
  let f (p : Fin n → Color) := (∏ i, domain R 1 4 (p i)*unary (w i) (p i)) *
    ∏ e ∈ es, exclusion R (p e.1) (p e.2)
  let ok := Finset.univ.filter (independent es)
  have supported : ∀ p ∈ Finset.univ, p ∉ ok.image encode → f p=0 := by
    intro p _ out
    by_cases valid : ∀ i, p i=1 ∨ p i=4
    · let a := decode p
      have repr : encode a=p := by
        funext i
        rcases valid i with h|h <;> simp [a,encode,state,decode,h]
      have bad : ¬ independent es a := fun h => out (Finset.mem_image.mpr ⟨a,by simp [ok,h],repr⟩)
      unfold independent at bad
      push Not at bad
      obtain ⟨e,he,h₁,h₂⟩ := bad
      have zero : exclusion R (p e.1) (p e.2)=0 := by
        rw [← repr]; simp [encode,exclusion_eq,h₁,h₂]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero he zero)
    · obtain ⟨i,hi⟩ := not_forall.mp valid
      have z : domain R 1 4 (p i)=0 := by rw [domain_eq _ _ _ (by decide),ite_eq_right hi]
      exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [z,zero_mul])) _
  have row (a : Fin n → Bool) (ha : independent es a) :
      f (encode a)=7^(11*n+7*es.card)*(∏ i, if a i then w i else 1) := by
    have d (i : Fin n) : domain R 1 4 (state (a i))=7^4 := by
      rw [domain_eq _ _ _ (by decide)]
      cases a i <;> simp [state]
    have one (i : Fin n) : domain R 1 4 (state (a i))*unary (w i) (state (a i))=
        7^11*(if a i then w i else 1) := by rw [d,unary_eq]; ring
    have edge (e) (he : e ∈ es) : exclusion R (state (a e.1)) (state (a e.2))=7^7 := by
      rw [exclusion_eq]; simp [ha e he]
    simp only [f,encode]
    simp_rw [one]
    rw [Finset.prod_mul_distrib]
    rw [Finset.prod_congr rfl edge]
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul,pow_add]
    ring
  change ∑ p, f p=_
  rw [← Finset.sum_subset (Finset.subset_univ (ok.image encode)) supported,
    Finset.sum_image (fun _ _ _ _ h => by simpa only [inverse] using congrArg decode h)]
  rw [Finset.mul_sum]
  have hsum := Finset.sum_subtype ok (F:=inferInstance) (p:=independent es) (fun a => by simp [ok]) (fun a =>
    (7:R)^(11*n+7*es.card)*(∏ i, if a i then w i else 1))
  rw [← hsum]
  exact Finset.sum_congr rfl (fun a h => row a (Finset.mem_filter.mp h).2)

private def conflict (k : ℕ) (p : Fin (Area k+k) × Fin (Area k+k)) : Prop :=
  (∃ i j l : Fin k, j≠l ∧ p=(old (cell i j),old (cell i l))) ∨
  (∃ j i l : Fin k, i≠l ∧ p=(old (cell i j),old (cell l j))) ∨
  ∃ i j : Fin k, p=(old (cell i j),marker i)

private instance (k : ℕ) (p : Fin (Area k+k) × Fin (Area k+k)) : Decidable (conflict k p) := by
  unfold conflict
  infer_instance

def boardEdges (k : ℕ) : Edges (Area k+k) := Finset.univ.filter (conflict k)

/-- A row triple, a column triple, or a cell suffices to name every emitted conflict. -/
theorem board_edge_bound (k : ℕ) : (boardEdges k).card ≤ 2*k^3+k^2 := by
  classical
  let P := Fin k × Fin k
  let Q := Fin k × Fin k × Fin k
  let cover : (Q ⊕ Q) ⊕ P → Fin (Area k+k) × Fin (Area k+k)
    | .inl (.inl (i,j,l)) => (old (cell i j),old (cell i l))
    | .inl (.inr (j,i,l)) => (old (cell i j),old (cell l j))
    | .inr (i,j) => (old (cell i j),marker i)
  have sub : boardEdges k ⊆ Finset.univ.image cover := by
    intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨i,j,l,_,rfl⟩|⟨j,i,l,_,rfl⟩|⟨i,j,rfl⟩
    · exact Finset.mem_image.mpr ⟨.inl (.inl (i,j,l)),Finset.mem_univ _,rfl⟩
    · exact Finset.mem_image.mpr ⟨.inl (.inr (j,i,l)),Finset.mem_univ _,rfl⟩
    · exact Finset.mem_image.mpr ⟨.inr (i,j),Finset.mem_univ _,rfl⟩
  have bound := (Finset.card_le_card sub).trans Finset.card_image_le
  simp only [Finset.card_univ,Fintype.card_sum,P,Q,Fintype.card_prod,Fintype.card_fin] at bound
  calc
    _ ≤ _ := bound
    _ = _ := by ring

private theorem board_ok (k : ℕ) (a : Fin (Area k+k) → Bool) :
    independent (boardEdges k) a ↔ (ThreeLiteralWireContraction.toCNF (markedBoard k)).eval a=true := by
  classical
  rw [marked_iff]
  simp only [independent,boardEdges,Finset.mem_filter,Finset.mem_univ,true_and,conflict,Rooks,Function.comp_apply]
  constructor
  · intro h
    refine ⟨⟨fun i j l hj hl => ?_,fun j i l hi hl => ?_⟩,fun i j hij => ?_⟩
    · by_contra ne
      exact h _ (Or.inl ⟨i,j,l,ne,rfl⟩) ⟨hj,hl⟩
    · by_contra ne
      exact h _ (Or.inr (Or.inl ⟨j,i,l,ne,rfl⟩)) ⟨hi,hl⟩
    · cases hm : a (marker i)
      · rfl
      · exact False.elim (h _ (Or.inr (Or.inr ⟨i,j,rfl⟩)) ⟨hij,hm⟩)
  · rintro ⟨⟨hr,hc⟩,hm⟩ e (⟨i,j,l,ne,rfl⟩|⟨j,i,l,ne,rfl⟩|⟨i,j,rfl⟩) ⟨hx,hy⟩
    · exact ne (hr i j l hx hy)
    · exact ne (hc j i l hx hy)
    · simp [hm i j hx] at hy

theorem independent_permanent [Algebra ℚ R] {k : ℕ} (A : Matrix (Fin k) (Fin k) R) :
    (∑ a : {a : Fin (Area k+k) → Bool // independent (boardEdges k) a},
      ∏ i, if a.val i then ThreeLiteralReverseProjection.substitution A i else 1) = A.permanent := by
  rw [← ThreeLiteralReverseProjection.marked_permanent A,ThreeLiteralWitnessPolynomial.eval_witness]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight (board_ok k)) _ _ (fun _ => rfl)

theorem permanent [Algebra ℚ R] {k : ℕ} (A : Matrix (Fin k) (Fin k) R) :
    graph (boardEdges k) (ThreeLiteralReverseProjection.substitution A) =
      7^(11*(Area k+k)+7*(boardEdges k).card)*A.permanent := by
  rw [graph_eq,independent_permanent]

end D5.S3.Geometry.AngularReadouts.DiagonalSlotRooks
