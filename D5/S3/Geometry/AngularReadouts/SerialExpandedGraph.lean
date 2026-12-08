/- GID: D5/S3/Geometry/AngularReadouts/SerialExpandedGraph
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SerialExpandedGraph
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Explicit indexing of five constituent edges and two private leaves per input edge converts independent local replacement counts into a weighted identity on the serial graph. -/
import D5.S3.Geometry.AngularReadouts.SerialPaddedCell
import D5.S3.Geometry.AngularReadouts.SerialSlotReadout

namespace D5.S3.Geometry.AngularReadouts.SerialExpandedGraph
open SerialPaddedCell SerialEdgeWindows SerialEdgeFibers UniformEdgePathFibers
open TwoStepLiftMultiplicity GapStarEdges SixFrameResidueLifts DoubleLeafPathReplacement
set_option autoImplicit false
variable {V R : Type} {n : ℕ}
abbrev Big (V : Type) (n : ℕ) := V ⊕ (Fin n × Bool)

def endpoints (l r : Fin n → V) (i : Fin n) : Fin 5 → Big V n × Big V n :=
  let x := Sum.inl (l i)
  let y := Sum.inl (r i)
  let u := Sum.inr (i,false)
  let v := Sum.inr (i,true)
  ![(x,u),(u,y),(x,v),(v,y),(u,v)]

def side (l r : Fin n → V) (b : Bool) (e : Fin (n*5)) : Big V n :=
  let ij := finProdFinEquiv.symm e
  let ends := endpoints l r ij.1 ij.2
  if b then ends.2 else ends.1

def labels (s : Fin n → Names) (e : Fin (n*5)) := let ij := finProdFinEquiv.symm e; rows (s ij.1) ij.2

theorem covered (l r : Fin n → V) (h : Covered l r) : Covered (side l r false) (side l r true) := by
  rintro (v|⟨i,b⟩)
  · obtain ⟨i,hl|hr⟩ := h v
    · exact ⟨finProdFinEquiv (i,0),Or.inl (by simp [side,endpoints,hl])⟩
    · exact ⟨finProdFinEquiv (i,1),Or.inr (by simp [side,endpoints,hr])⟩
  · cases b
    · exact ⟨finProdFinEquiv (i,0),Or.inr (by simp [side,endpoints])⟩
    · exact ⟨finProdFinEquiv (i,2),Or.inr (by simp [side,endpoints])⟩

def chart (l : Fin n → V) : ((V → Z) × (Fin n → Z × Z)) ≃ (Big V n → Z) where
  toFun a := Sum.elim a.1 (fun ⟨i,b⟩ => a.1 (l i) + if b then (a.2 i).2 else (a.2 i).1)
  invFun C := (C ∘ Sum.inl,fun i => (C (.inr (i,false))-C (.inl (l i)),C (.inr (i,true))-C (.inl (l i))))
  left_inv a := by ext <;> simp
  right_inv C := by funext v; rcases v with _|⟨i,b⟩ <;> first | rfl | cases b <;> simp

private theorem difference (l r : Fin n → V) (c : V → Z) (u : Fin n → Z × Z) (i : Fin n) (j : Fin 5) :
    chart l (c,u) (side l r true (finProdFinEquiv (i,j))) - chart l (c,u) (side l r false (finProdFinEquiv (i,j))) =
    sinks (c (r i)-c (l i)) (u i).1 (u i).2 j - sources (u i).1 (u i).2 j := by
  fin_cases j <;> simp [endpoints,side,chart,sources,sinks] <;> abel

abbrev Factors (s : Fin n → Names) (l r : Fin n → V) (C : Big V n → Z) :=
  (e : Fin (n*5)) → Middle (labels s e) (C (side l r true e)-C (side l r false e))

private theorem factors (s : Fin n → Names) (l r : Fin n → V) (c : V → Z) (u : Fin n → Z × Z) :
    Nat.card (Factors s l r (chart l (c,u))) = ∏ i, Nat.card (Moves (s i) (c (r i)-c (l i)) (u i)) := by
  rw [Nat.card_pi,← finProdFinEquiv.prod_comp]
  simp only [labels,Equiv.symm_apply_apply,difference,Fintype.prod_prod_type,Nat.card_pi]

open scoped Classical in
theorem contracted [Fintype V] [CommSemiring R] (s : Fin n → Names) (l r : Fin n → V) (W : (V → Z) → R) :
    (∑ x : Data (labels s) (side l r false) (side l r true), W (x.1 ∘ Sum.inl)) =
      ∑ c : V → Z, (∏ i, (Nat.card (Cell (s i) (c (r i)-c (l i))) : R))*W c := by
  classical
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change (∑ C : Big V n → Z, (Fintype.card (Factors s l r C) : R) * W (C ∘ Sum.inl))=_
  rw [← (chart l).sum_comp (fun C => (Fintype.card (Factors s l r C) : R)*W (C ∘ Sum.inl)),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  change (∑ u, (Fintype.card (Factors s l r (chart l (c,u))) : R) * W c)=_
  rw [← Finset.sum_mul]
  apply congrArg (· * W c)
  simp only [← Nat.card_eq_fintype_card,factors,Nat.cast_prod]
  rw [← Fintype.prod_sum (fun (i : Fin n) (uv : Z × Z) => (Nat.card (Moves (s i) (c (r i)-c (l i)) uv) : R))]
  apply Finset.prod_congr rfl
  intro i _
  rw [Nat.card_sigma,Nat.cast_sum]

end D5.S3.Geometry.AngularReadouts.SerialExpandedGraph
