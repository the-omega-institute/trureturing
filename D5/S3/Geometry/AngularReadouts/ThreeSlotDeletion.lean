/- GID: D5/S3/Geometry/AngularReadouts/ThreeSlotDeletion
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThreeSlotDeletion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Deleting any one fixed slot obstructs a tied reciprocal step and annihilates the three-slot rook polynomial over every rational algebra. -/
import D5.S3.Geometry.AngularReadouts.ThreeSlotRookPermanent

namespace D5.S3.Geometry.AngularReadouts.ThreeSlotDeletion
open ThreeSlotWeights VisibleGateResidue FreeSlotPrefixSum DiagonalSlotWiring
open SlotVisibleFrame FreeSlotPolynomial MvPolynomial
set_option autoImplicit false
variable {m : ℕ} {V R : Type*} [CommRing R] [Algebra ℚ R]

/-- All three frames of a logical step can avoid the erased slot. -/
abbrev survives (z : Fin 3) (a b : Fin 9) : Prop :=
  residue3 a≠residue3 b ∧ digit a b≠z ∧ digit b (a+6)≠z ∧ digit (a+6) b≠z

theorem differences : ∀ (z : Fin 3) (a b : Fin 9), survives z a b ↔
    b-a=(![2,1,7] : Fin 3 → Fin 9) z ∨ b-a=(![4,5,8] : Fin 3 → Fin 9) z := by decide +kernel

theorem asymmetric : ∀ (z : Fin 3) (a b : Fin 9), survives z a b → ¬survives z b a := by decide +kernel

omit [Algebra ℚ R] in
private theorem zero_step (U : Fin (3*m) → Fin 3 → R) (z : Fin 3) (off : ∀ f, U f z=0)
    (i : Fin m) (a b : Fin 9) (bad : ¬survives z a b) : interaction U i a b=0 := by
  by_cases h : residue3 a=residue3 b
  · simp [interaction,weight,h]
  · by_cases p : digit a b=z
    · simp [interaction,weight,p,off]
    · by_cases q : digit b (a+6)=z
      · simp [interaction,weight,q,off]
      · have r : digit (a+6) b=z := by by_contra ne; exact bad ⟨h,p,q,ne⟩
        simp [interaction,weight,r,off]

/-- Any named timeline containing a reverse traversal has no surviving boundary path. -/
theorem no_path (name : Fin (m+1) → V) (anchor : V → Fin (m+1))
    (opp : ∃ j l : Fin m, name j.castSucc=name l.succ ∧ name j.succ=name l.castSucc)
    (z : Fin 3) (p : Path m) (ok : allowed p (ties name anchor)) :
    ∃ i : Fin m, ¬survives z (p i.castSucc) (p i.succ) := by
  obtain ⟨j,l,start,stop⟩ := opp
  have tied := (consistent name anchor p).mp ok.2
  have lift {u v : Fin (m+1)} (eq : name u=name v) : p u=p v := by
    rw [← congrFun tied u,← congrFun tied v]
    simp only [Function.comp_apply,eq]
  by_cases h : survives z (p j.castSucc) (p j.succ)
  · exact ⟨l,by rw [← lift start,← lift stop]; exact asymmetric z _ _ h⟩
  · exact ⟨j,h⟩

theorem reciprocal_zero (name : Fin (m+1) → V) (anchor : V → Fin (m+1))
    (opp : ∃ j l : Fin m, name j.castSucc=name l.succ ∧ name j.succ=name l.castSucc)
    (U : Fin (3*m) → Fin 3 → R) (z : Fin 3) (off : ∀ f, U f z=0) :
    aeval (atFrame U) (unrestricted (3*m) (compile m (ties name anchor)))=0 := by
  rw [ThreeSlotWeights.frames]
  apply Finset.sum_eq_zero
  intro p _
  split
  · rename_i ok
    obtain ⟨i,bad⟩ := no_path name anchor opp z p ok
    exact Finset.prod_eq_zero (Finset.mem_univ i) (zero_step U z off i _ _ bad)
  · rfl

/-- Weights on the two surviving slots can vary independently at every physical frame. -/
theorem rook_zero (k : ℕ) (z : Fin 3) (σ : Fin (ThreeSlotRookPermanent.frames k) × Fin 3 → R)
    (off : ∀ f, σ (f,z)=0) : aeval σ (ThreeSlotRookPermanent.polynomial k)=0 := by
  let U := fun f s => σ (f,s)
  have at_slot (p : Fin (ThreeSlotRookPermanent.frames k) × Name) :
      aeval σ (ThreeSlotRookPermanent.restrictSlots p)=atFrame U p := by
    by_cases h : ThreeSlotColoring.keep p.2=true <;>
      simp [ThreeSlotRookPermanent.restrictSlots,atFrame,assign,h,U]
  rw [ThreeSlotRookPermanent.polynomial,comp_aeval_apply]
  simp only [at_slot]
  let es := ThreeSlotRookPermanent.board k
  let s := ThreeSlotDirectedGraph.sequence es
  exact reciprocal_zero (ThreeSlotDirectionTape.names s)
    (ThreeSlotDirectionTape.anchor (ThreeSlotDirectedGraph.anchor es))
    (ThreeSlotDirectionTape.opposing s ⟨0,VisibleGraphWalk.pos es⟩) U z off

end D5.S3.Geometry.AngularReadouts.ThreeSlotDeletion
