/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantOccurrencePins
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantOccurrencePins
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Arbitrarily many internal winner observations in uniquely extending occurrence links specialize the two original weights per variable. The transfer holds over every commutative semiring, including zero weights. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantOccurrenceWeights

namespace D5.S3.Geometry.AngularReadouts.KleinOctantOccurrencePins
open KleinOctantOccurrenceCopy KleinOctantOccurrenceWeights KleinOctantUniformFormula ExactOneRookBlocks
set_option autoImplicit false
variable {v m k h : ℕ} (F : Formula v m) (L : Link k h)
abbrev Query (m h : ℕ) := Occ m → Fin h → Fin 3 → Prop
variable (Q : Query m h)
def required (y : Fin (v+(m*3)*k)) := ∃ o i j, Q o i j ∧ port F o (L.rows i j)=y
def allowed (x : Fin v) (b : Bool) := ∀ o i j, F o.1 o.2=x → Q o i j → L.bits b (L.rows i j)=true

variable {R : Type*} [CommSemiring R] (W : Fin v → Bool → R)
noncomputable def observed (y : Fin (v+(m*3)*k)) (b : Bool) : R :=
  open scoped Classical in if required F L Q y → b=true then liftWeight W y b else 0
noncomputable def reduced (x : Fin v) (b : Bool) : R :=
  open scoped Classical in if allowed F L Q x b then W x b else 0

private theorem at_slot (a : Fin v → Bool) (o : Occ m) (i : Fin h) (j : Fin 3) :
    fill F L a (port F o (L.rows i j))=L.bits (a (F o.1 o.2)) (L.rows i j) :=
  at_port F a _ (fun p => (L.ends (a (F p.1 p.2))).1) o _

theorem weighted : value (formula F L) (observed F L Q W)=value F (reduced F L Q W) := by
  classical
  rw [KleinOctantUniformFormula.weighted,KleinOctantUniformFormula.weighted]
  let _ := assnType F
  let _ := assnType (formula F L)
  rw [←(solutions F L).sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  change (∏ y, observed F L Q W y (fill F L a.val y))=∏ x, reduced F L Q W x (a.val x)
  by_cases ok : ∀ x, allowed F L Q x (a.val x)
  · have pass (y) : required F L Q y → fill F L a.val y=true := by
      rintro ⟨o,i,j,hq,rfl⟩
      rw [at_slot]; exact ok _ o i j rfl hq
    simpa only [observed,reduced,ite_eq_left (pass _),ite_eq_left (ok _)] using product_weight F L W a.val
  · obtain ⟨x,bad⟩ := not_forall.mp ok
    have orig := Finset.prod_eq_zero (s:=Finset.univ) (f:=fun t => reduced F L Q W t (a.val t))
      (Finset.mem_univ x) (by simp [reduced,bad])
    unfold allowed at bad
    push Not at bad
    obtain ⟨o,i,j,hx,hq,no⟩ := bad
    let y := port F o (L.rows i j)
    have fail : ¬(required F L Q y → fill F L a.val y=true) := by
      intro p
      have yes := p ⟨o,i,j,hq,rfl⟩
      rw [show fill F L a.val y=L.bits (a.val x) (L.rows i j) by simpa [y,hx] using at_slot F L a.val o i j] at yes
      simp_all
    rw [orig]
    exact Finset.prod_eq_zero (Finset.mem_univ y) (by simp [observed,fail])

end D5.S3.Geometry.AngularReadouts.KleinOctantOccurrencePins
