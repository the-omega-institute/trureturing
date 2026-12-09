/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantDenseClauseVerifier
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantDenseClauseVerifier
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Signed monotone clauses compile to computable dense permissions and a binary denominator. Existence of an accepted grid word is exactly satisfiability; the output payload is quadratically bounded in the explicit clause matrix size. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantUniformVerifier
import D5.S3.Geometry.AngularReadouts.KleinOctantFullClauseSum

namespace D5.S3.Geometry.AngularReadouts.KleinOctantDenseClauseVerifier
set_option autoImplicit false

open KleinOctantUniformVerifier KleinOctantResidueAutomaton KleinOctantSynchronousWeights
open KleinOctantGridReadback KleinOctantClauseLayout KleinOctantClauseReduction KleinOctantClauseWeights
open KleinOctantClauseBits KleinOctantClausePinTable KleinOctantBinaryTests
open KleinOctantGridClauseSelection KleinOctantUnrestrictedSum TernarySupportTransfer
variable {m n : ℕ}

private instance bitDec (k top : ℕ) (s : KleinOctantClauseBits.Mask n) (h : ℕ) (v : Bool) :
    Decidable (atBit k top s h v) := by
  let tail := k+n≤h → v=top.testBit (h-(k+n))
  apply decidable_of_iff ((h<k → v=false) ∧ (∀ i : Fin n, h=k+i.val → s i=false → v=false) ∧ tail)
  unfold atBit
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro ht j eq
    have e := ht (by omega)
    simpa only [eq,Nat.add_sub_cancel_left] using e
  · intro ht lo
    exact ht _ (by omega)

def permission (s : Clauses m n) (pos : Fin (m+1) → Bool) : Permit m (width m n) :=
  fun i j h v => @decide (permits s pos i j h.val (decide (v.val=1))) (by unfold permits; infer_instance)

def denBits (m n : ℕ) (h : Fin (width m n)) : Digit :=
  if (3*scale m n).testBit h.val then 1 else 0

theorem denBits_eq : denBits m n=denominator m n := by
  funext h
  let w := denominator m n
  have bit := KleinOctantPhysicalCube.middle 0 0 w h
  have hb : (3*scale m n).testBit h.val=decide ((w h).val=1) := by
    simpa [KleinOctantPhysicalCube.padded,w,denom_value] using bit
  unfold denBits
  rw [hb]
  change (if decide ((w h).val=1) then 1 else 0)=w h
  generalize w h=d
  fin_cases d <;> rfl

/-- Matrix payload counts one sign per clause and one occurrence bit per variable and clause. -/
theorem payload_bound (m n : ℕ) :
    denseInputBits m (width m n)≤1505*((m+1)*(n+1))^2 := by
  unfold denseInputBits width
  ring_nf
  omega

private theorem word_kept (s : Clauses m n) (pos : Fin (m+1) → Bool)
    (w : Word m (width m n)) (hw : admissible (denominator m n) w) :
    (∀ i j h, permission s pos i j h (w h (KleinOctantSynchronousRows.physical i j))=true) ↔
      keeps s pos (phys (denominator m n) w) := by
  have grid := on_read (@denom_pos m n) hw
  rw [denom_value] at grid
  rw [←selected _ _ _ grid]
  simp only [permission,decide_eq_true_eq,read_bit]

theorem word_reduction (s : Clauses m n) (pos : Fin (m+1) → Bool) (ne : ∀ i, 0<full (s i)) :
    Nonempty (Solutions s pos) ↔ ∃ w, admissible (denBits m n) w ∧
      ∀ i j h, permission s pos i j h (w h (KleinOctantSynchronousRows.physical i j))=true := by
  rw [denBits_eq]
  constructor
  · rintro ⟨x⟩
    let a := correspond s pos ne x
    obtain ⟨f,hf,hg,eq,_⟩ := a.property
    have gr : on (readWord (denominator m n)) a.val := by
      rw [denom_value]
      exact ⟨f,hf,hg,eq⟩
    obtain ⟨w,hw,read⟩ := represented denom_pos _ gr
    refine ⟨w,hw,(word_kept s pos w hw).2 ?_⟩
    rw [read]
    exact a.property
  · rintro ⟨w,hw,bits⟩
    exact ⟨(correspond s pos ne).symm ⟨_,(word_kept s pos w hw).1 bits⟩⟩

theorem reduction : ∃ A : Machine, ∀ {m n} (s : Clauses m n) (pos : Fin (m+1) → Bool),
    (∀ i, 0<full (s i)) → (Nonempty (Solutions s pos) ↔
      ∃ w, masked A (denBits m n) (permission s pos) w=true) := by
  obtain ⟨A,correctA⟩ := correct
  refine ⟨A,?_⟩
  intro m n s pos ne
  have hd : 0<readWord (denBits m n) := denBits_eq ▸ denom_pos
  rw [word_reduction s pos ne]
  apply exists_congr
  intro w
  rw [mask_check,correctA _ w hd]


end D5.S3.Geometry.AngularReadouts.KleinOctantDenseClauseVerifier
