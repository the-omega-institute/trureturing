/- GID: D5/S3/Geometry/AngularReadouts/ThreeSlotRookPermanent
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThreeSlotRookPermanent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The permanent is an ordinary rational projection of a polynomial-size visible window family supported on three fixed unordered slots. -/
import D5.S3.Geometry.AngularReadouts.ThreeSlotIndependentSets

namespace D5.S3.Geometry.AngularReadouts.ThreeSlotRookPermanent
open ThreeSlotIndependentSets ThreeSlotIndexedGraph FreeSlotPolynomial MvPolynomial ThreeLiteralRookClauses
set_option autoImplicit false
variable {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]

def vertexNumber (n : ℕ) : Vertex n ≃ Fin (2+n*3) :=
  ((Equiv.refl _).sumCongr finProdFinEquiv).trans finSumFinEquiv

def portNumber (es : DiagonalSlotRooks.Edges n) : Port es ≃ Fin (1+(n*4+es.card)) := by
  letI : LinearOrder (Fin n × Fin n) := LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective
  let order := (es.orderIsoOfFin rfl).toEquiv.symm
  exact ((Equiv.refl _).sumCongr ((finProdFinEquiv.sumCongr order).trans finSumFinEquiv)).trans finSumFinEquiv

def graph (es : DiagonalSlotRooks.Edges n) := edges (vertexNumber n) (portNumber es) (ends es)
private def port (es : DiagonalSlotRooks.Edges n) := index (vertexNumber n) (portNumber es) (ends es)

def labels (es : DiagonalSlotRooks.Edges n) (w : Fin n → R) :=
  ThreeSlotDirectedGraph.substitution (graph es) (forward es w ∘ port es) (backward es ∘ port es)

theorem stable (es : DiagonalSlotRooks.Edges n) (w : Fin n → R) :
    aeval (labels es w) (unrestricted (3*(8*VisibleGraphWalk.period (graph es))) (ThreeSlotDirectedGraph.checks (graph es))) =
      ∑ a : {a : Fin n → Bool // DiagonalSlotRooks.independent es a}, ∏ i, if a.val i then w i else 1 :=
  (ThreeSlotIndexedGraph.projection (vertexNumber n) (portNumber es) (ends es) (forward es w) (backward es)).trans (reduction es w)

theorem stable_images (es : DiagonalSlotRooks.Edges n) (w : Fin n → R) (p) :
    labels es w p=0 ∨ labels es w p=1 ∨ labels es w p=algebraMap ℚ R (ThreeSlotDirectedGraph.normal (graph es)) ∨
      labels es w p=algebraMap ℚ R (1/3) ∨ ∃ i, labels es w p=w i := by
  obtain z|u|k|⟨i,hi⟩ := ThreeSlotDirectedGraph.images (graph es) (forward es w ∘ port es) (backward es ∘ port es) p
  · exact Or.inl z
  · exact Or.inr (Or.inl u)
  · exact Or.inr (Or.inr (Or.inl k))
  · change labels es w p=forward es w (port es i) ∨ labels es w p=backward es (port es i) at hi
    rcases h : port es i with j|⟨j,k⟩|e <;> rw [h] at hi
    · simp only [forward,backward] at hi; tauto
    · fin_cases k <;> simp [forward,backward] at hi <;> tauto
    · simp only [forward,backward,or_self] at hi; tauto

abbrev board (k : ℕ) := graph (DiagonalSlotRooks.boardEdges k)
abbrev frames (k : ℕ) := 3*(8*VisibleGraphWalk.period (board k))
def windows (k : ℕ) := ThreeSlotDirectedGraph.checks (board k)

theorem resources (k : ℕ) :
    frames k ≤ 288*(4+8*(k*k)+7*k+2*k^3) ∧ (windows k).length=frames k+1 := by
  have bound := DiagonalSlotRooks.board_edge_bound k
  have length {n : ℕ} (s : DiagonalSlotRooks.Edges n) : (graph s).length=1+(n*4+s.card) := by simp [graph,edges]
  obtain ⟨sz,win⟩ := ThreeSlotDirectedGraph.resources (board k)
  constructor
  · rw [frames,sz,board,length]
    apply Nat.mul_le_mul_left
    unfold Area
    rw [pow_two] at bound
    omega
  · exact win.trans (congrArg (·+1) sz.symm)

def projectionLabels {k : ℕ} (A : Matrix (Fin k) (Fin k) R) :=
  labels (DiagonalSlotRooks.boardEdges k) (ThreeLiteralReverseProjection.substitution A)

theorem permanent {k : ℕ} (A : Matrix (Fin k) (Fin k) R) :
    aeval (projectionLabels A) (unrestricted (frames k) (windows k))=A.permanent :=
  (stable (DiagonalSlotRooks.boardEdges k) _).trans (DiagonalSlotRooks.independent_permanent A)

theorem image {k : ℕ} (A : Matrix (Fin k) (Fin k) R) (p) :
    (∃ q : ℚ, projectionLabels A p=algebraMap ℚ R q) ∨ ∃ i j, projectionLabels A p=A i j := by
  obtain z|u|kappa|third|⟨i,h⟩ := stable_images (DiagonalSlotRooks.boardEdges k) (ThreeLiteralReverseProjection.substitution A) p
  · exact Or.inl ⟨0,by simpa [projectionLabels] using z⟩
  · exact Or.inl ⟨1,by simpa [projectionLabels] using u⟩
  · exact Or.inl ⟨_,kappa⟩
  · exact Or.inl ⟨_,third⟩
  · change projectionLabels A p=ThreeLiteralReverseProjection.substitution A i at h
    unfold ThreeLiteralReverseProjection.substitution at h
    cases eq : finSumFinEquiv.symm i with
    | inl cell => exact Or.inr ⟨_,_,by simpa only [eq,Sum.elim_inl,ThreeLiteralReverseProjection.unflatten] using h⟩
    | inr row => exact Or.inl ⟨-1,by simpa only [eq,Sum.elim_inr,map_neg,map_one] using h⟩

theorem support {k : ℕ} (A : Matrix (Fin k) (Fin k) R) (p : Fin (frames k) × Name)
    (off : ThreeSlotColoring.keep p.2=false) : projectionLabels A p=0 := by
  simp [projectionLabels,labels,ThreeSlotDirectedGraph.substitution,ThreeSlotNormalization.labels,
    ThreeSlotNormalization.scale,ThreeSlotWeights.atFrame,ThreeSlotWeights.assign,off]

def slotName : Fin 3 → Name := ![⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(0,4),by decide⟩]

noncomputable def restrictSlots {m : ℕ} (p : Fin m × Name) : MvPolynomial (Fin m × Fin 3) ℚ :=
  if ThreeSlotColoring.keep p.2 then X (p.1,ThreeSlotWeights.slotIndex p.2) else 0

noncomputable def polynomial (k : ℕ) : MvPolynomial (Fin (frames k) × Fin 3) ℚ :=
  aeval restrictSlots (unrestricted (frames k) (windows k))

def compactLabels {k : ℕ} (A : Matrix (Fin k) (Fin k) R) (j : Fin (frames k) × Fin 3) :=
  projectionLabels A (j.1,slotName j.2)

theorem exact_permanent {k : ℕ} (A : Matrix (Fin k) (Fin k) R) :
    aeval (compactLabels A) (polynomial k)=A.permanent := by
  rw [polynomial,comp_aeval_apply]
  have same (p : Fin (frames k) × Name) :
      aeval (compactLabels A) (restrictSlots p)=projectionLabels A p := by
    by_cases h : ThreeSlotColoring.keep p.2=true
    · have inv : ∀ s : Name, ThreeSlotColoring.keep s=true → slotName (ThreeSlotWeights.slotIndex s)=s := by decide
      simp [restrictSlots,h,compactLabels,inv _ h]
    · simp [restrictSlots,h,support A p (Bool.eq_false_iff.mpr h)]
  simp only [same,permanent]

theorem compact_image {k : ℕ} (A : Matrix (Fin k) (Fin k) R) (p : Fin (frames k) × Fin 3) :
    (∃ q : ℚ, compactLabels A p=algebraMap ℚ R q) ∨ ∃ i j, compactLabels A p=A i j :=
  image A _

end D5.S3.Geometry.AngularReadouts.ThreeSlotRookPermanent
