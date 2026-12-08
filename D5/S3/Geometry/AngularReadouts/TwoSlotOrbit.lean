/- GID: D5/S3/Geometry/AngularReadouts/TwoSlotOrbit
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/TwoSlotOrbit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Changing the two retained slot names while preserving their signed residue sets preserves the full guarded polynomial with independent weights per frame. -/
import D5.S3.Geometry.AngularReadouts.FreeSlotPrefixSum

namespace D5.S3.Geometry.AngularReadouts.TwoSlotOrbit
open IntervalSlotReader IntervalTape FreeSlotPrefixSum FreeSlotPolynomial SlotVisibleFrame MvPolynomial
set_option autoImplicit false
variable {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]

def gap (s : Name) := s.val.2.val-s.val.1.val
abbrev admits (s : Name) (d : Fin 9) : Prop := d=(Fin.ofNat 9 (gap s)) ∨ d= -(Fin.ofNat 9 (gap s))

set_option maxRecDepth 8192 in
/-- A visible slot admits exactly one ordered gate for each residue it realizes. -/
theorem multiplicity : ∀ (s : Name) (d : Fin 9),
    (Finset.univ.filter (fun g : Gate => name (slot g)=s ∧ modNine g=d)).card =
      if admits s d then 1 else 0 := by decide +kernel

def labels (a b : Name) (U : Fin n × Bool → R) (p : Fin n × Name) : R :=
  (if p.2=a then U (p.1,false) else 0)+(if p.2=b then U (p.1,true) else 0)

omit [Algebra ℚ R] in
private theorem letter (s : Name) (x y : Fin 9) (w : R) :
    (∑ g : Gate, if accumulate x g=y then (if name (slot g)=s then w else 0) else 0) =
      if admits s (y-x) then w else 0 := by
  have diff : ∀ u v : Fin 9, ∀ g : Gate, accumulate u g=v ↔ modNine g=v-u := by
    intro u v g
    simp only [accumulate,show (64 : Fin 9)=1 by decide,one_mul]
    abel_nf
    constructor <;> intro h <;> linear_combination (norm := abel) h
  have every (g : Gate) : (if accumulate x g=y then (if name (slot g)=s then w else 0) else 0) =
      if name (slot g)=s ∧ modNine g=y-x then w else 0 := by
    simp only [diff]; split_ifs <;> tauto
  simp only [every,← Finset.sum_filter,Finset.sum_const,multiplicity]
  split <;> simp

omit [Algebra ℚ R] in
private theorem step (a b : Name) (U : Fin n × Bool → R) (p : Path n) (j : Fin n) :
    stepWeight (fun i g => labels a b U (i,name (slot g))) p j =
      (if admits a (p j.succ-p j.castSucc) then U (j,false) else 0)+
      (if admits b (p j.succ-p j.castSucc) then U (j,true) else 0) := by
  unfold stepWeight labels
  have add (h : Prop) [Decidable h] (v w : R) :
      (if h then v+w else 0)=(if h then v else 0)+(if h then w else 0) := by split <;> simp
  simp only [add,Finset.sum_add_distrib,letter]

theorem invariant (m : ℕ) (ws : List Window) (a b a' b' : Name)
    (ha : ∀ d, admits a d ↔ admits a' d) (hb : ∀ d, admits b d ↔ admits b' d)
    (U : Fin (3*m) × Bool → R) :
    aeval (labels a b U) (unrestricted (3*m) (compile m ws)) =
      aeval (labels a' b' U) (unrestricted (3*m) (compile m ws)) := by
  rw [FreeSlotPrefixSum.polynomial,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro p _
  have evalStep (s t : Name) (j : Fin (3*m)) :
      aeval (labels s t U) (stepWeight (fun i g => X (R:=ℚ) (i,name (slot g))) p j) =
        stepWeight (fun i g => labels s t U (i,name (slot g))) p j := by
    simp [stepWeight,map_sum,apply_ite]
  unfold score
  split_ifs <;> simp only [one_mul,zero_mul,map_zero,map_prod,evalStep,step,ha,hb]

def diagonal : Name := ⟨(0,0),by decide⟩
def third : Name := ⟨(2,5),by decide⟩

theorem exchange (m : ℕ) (ws : List Window) (a b : Name) (h : gap a=0)
    (g : gap b=3 ∨ gap b=6) (U : Fin (3*m) × Bool → R) :
    aeval (labels a b U) (unrestricted (3*m) (compile m ws)) =
      aeval (labels diagonal third U) (unrestricted (3*m) (compile m ws)) := by
  apply invariant
  · simp [admits,h,show gap diagonal=0 by decide]
  · rcases g with g|g <;> simp only [admits,g,show gap third=3 by decide] <;> decide

theorem pair_count :
    (Finset.univ.filter (fun p : Name × Name => gap p.1=0 ∧ (gap p.2=3 ∨ gap p.2=6))).card=56 := by
  decide +kernel

end D5.S3.Geometry.AngularReadouts.TwoSlotOrbit
