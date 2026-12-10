/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATBipyramidSeries
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATBipyramidSeries
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two weighted bipyramids in series preserve the off-diagonal cycle identity. A three-edge path with binary internal weights violates it and has exactly one forbidden endpoint pair. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidWeightClassification

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidSeries
open Finset KleinOctantSATSharedAxisFaces KleinOctantSATBipyramidEdgeWeights
set_option autoImplicit false
variable {R : Type*} [CommSemiring R]

def step (w : Fin 6 → Axis → R) (x y : Axis) := if x=y then 0 else edgeWeight w x y

def series (A : Axis → Axis → R) (d : Axis → R) (B : Axis → Axis → R) (x y : Axis) :=
  ∑ z,A x z*d z*B z y

private theorem sole_term (w u : Fin 6 → Axis → R) (d : Axis → R) (x y : Axis) (ne : x≠y) :
    series (step w) d (step u) x y=edgeWeight w x (complete x y)*d (complete x y)*edgeWeight u (complete x y) y := by
  fin_cases x <;> fin_cases y <;> first
    | exact (ne rfl).elim
    | simp [series,step,Fin.sum_univ_three]; rfl

theorem two_balanced (w u : Fin 6 → Axis → R) (d : Axis → R) :
    KleinOctantSATBipyramidEdgeWeights.Balanced (series (step w) d (step u)) := by
  let A := edgeWeight w
  let B := edgeWeight u
  let F (h : Axis → Axis → R) := h 0 1*h 1 2*h 2 0
  let G (h : Axis → Axis → R) := h 1 0*h 2 1*h 0 2
  have ha : F A=G A := balanced w
  have hb : F B=G B := balanced u
  let h := series (step w) d (step u)
  have left : F h=G A*G B*(d 0*d 1*d 2) := by
    dsimp only [F,G,h]
    rw [sole_term _ _ _ 0 1 (by decide),sole_term _ _ _ 1 2 (by decide),sole_term _ _ _ 2 0 (by decide)]
    change (A 0 2*d 2*B 2 1)*(A 1 0*d 0*B 0 2)*(A 2 1*d 1*B 1 0)=_
    ac_rfl
  have right : G h=F A*F B*(d 0*d 1*d 2) := by
    dsimp only [F,G,h]
    rw [sole_term _ _ _ 1 0 (by decide),sole_term _ _ _ 2 1 (by decide),sole_term _ _ _ 0 2 (by decide)]
    change (A 1 2*d 2*B 2 0)*(A 2 0*d 0*B 0 1)*(A 0 1*d 1*B 1 2)=_
    ac_rfl
  change F h=G h
  rw [left,right,ha,hb]

theorem two_realizes {K : Type*} [Field K] (w u : Fin 6 → Axis → K) (d : Axis → K) :
    Realizes (series (step w) d (step u)) :=
  (KleinOctantSATBipyramidWeightClassification.realizes_iff _).mpr (two_balanced w u d)

/-- Unit private weights, with one forbidden colour at each of the two internal vertices. -/
def path3 : Axis → Axis → ℚ :=
  let A := step (fun _ _ => (1:ℚ))
  series (series A ![0,1,1] A) ![1,0,1] A

theorem three_table : ∀ x y,path3 x y=(![![1,3,2],![0,1,1],![1,2,1]] : Axis → Axis → ℚ) x y := by decide +kernel

theorem three_support (x y : Axis) : path3 x y≠0 ↔ ¬(x=1 ∧ y=0) := by
  rw [three_table]
  fin_cases x <;> fin_cases y <;> decide

theorem three_obstruction : ¬Realizes path3 := by
  intro possible
  have h := necessary possible
  unfold KleinOctantSATBipyramidEdgeWeights.Balanced at h
  simp only [three_table] at h
  norm_num at h

def edges : Fin 3 → Fin 4 × Fin 4 := ![(0,1),(1,2),(2,3)]
private def publicWeight (x y : Axis) : Fin 4 → Axis → ℚ :=
  ![fun a => if a=x then 1 else 0,![0,1,1],![1,0,1],fun a => if a=y then 1 else 0]

def pathWeight (x y : Axis) : KleinOctantSATBipyramidGluing.Vertex (Fin 4) (Fin 3) → Axis → ℚ :=
  Sum.elim (publicWeight x y) (fun _ _ => 1)

private instance properDec (a : Fin 4 → Axis) : Decidable (Proper edges a) := by unfold Proper; infer_instance

private theorem graph_value : ∀ x y : Axis,
    (∑ a : {z // Proper edges z},∏ v,publicWeight x y v (a.val v))=path3 x y := by decide +kernel

open scoped Classical in
theorem face_value (x y : Axis) :
    (∑ a : KleinOctantSATAxisFacePropagation.Solution (KleinOctantSATBipyramidGluing.faces edges),
      ∏ v,pathWeight x y v (a.val v))=path3 x y := by
  have h := eliminate edges (pathWeight x y)
  have unit (a b : Axis) : edgeWeight (fun _ _ => (1:ℚ)) a b=1 := by simp [edgeWeight]
  simp only [pathWeight,Sum.elim_inl,Sum.elim_inr,unit,prod_const_one,mul_one] at h
  trans (∑ a : {z // Proper edges z},∏ v,publicWeight x y v (a.val v))
  · convert h using 2
    · ext; simp
    · rfl
    · ext; simp
  · exact graph_value x y

/-- Endpoint weights normalize all five allowed unequal pairs to unit weight. -/
def normalized (x y : Axis) : ℚ :=
  (![1,2,3/2] : Axis → ℚ) x * path3 x y * (![2/3,1/3,1/2] : Axis → ℚ) y

theorem one_forbidden_unit : ∀ x y : Axis,x≠y → normalized x y=(if x=1 ∧ y=0 then 0 else 1) := by
  intro x y ne
  rw [normalized,three_table]
  fin_cases x <;> fin_cases y <;> first | exact (ne rfl).elim | decide +kernel

theorem normalized_obstruction : ¬Realizes normalized := by
  intro h
  have no := necessary h
  unfold KleinOctantSATBipyramidEdgeWeights.Balanced at no
  rw [one_forbidden_unit 0 1 (by decide),one_forbidden_unit 1 2 (by decide),one_forbidden_unit 2 0 (by decide),
    one_forbidden_unit 1 0 (by decide),one_forbidden_unit 2 1 (by decide),one_forbidden_unit 0 2 (by decide)] at no
  norm_num at no

end D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidSeries
