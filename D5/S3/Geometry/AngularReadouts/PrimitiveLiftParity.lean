/- GID: D5/S3/Geometry/AngularReadouts/PrimitiveLiftParity
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PrimitiveLiftParity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single parity test and an optional binary shift normalize every lift of a primitive ray, including the central child. -/
import D5.S3.Geometry.AngularReadouts.ProjectiveRayTerminal

namespace D5.S3.Geometry.AngularReadouts.PrimitiveLiftParity
open BlueprintRayAddress ProjectiveRayTerminal
set_option autoImplicit false

/-- For a primitive input the only possible nontrivial divisor is two. -/
theorem content_dvd (p : Ray) (d : Fin 4) (pos : positive p) (prim : content p=1) :
    content (lift d p) ∣ (if d=0 then 2 else 1) := by
  let q := lift d p
  let g := content q
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ (lift_positive d p pos).1
  have eq := peel_lift d p pos
  change peel q=some _ at eq
  rw [← recover q,peel_scale _ _ hg] at eq
  cases t : peel (primitive q) with
  | none => simp [t] at eq
  | some a =>
    have coords := congrArg Prod.snd (Option.some.inj (by simpa only [t,Option.map_some] using eq))
    have fact := congrArg content coords
    simp only [content_scale,prim,mul_one] at fact
    exact ⟨_,fact.symm⟩

/-- The low bits of the three input coordinates determine whether to halve all outputs. -/
def halve (d : Fin 4) (p : Ray) : Bool := decide
  (d=0 ∧ p.1%2=p.2.1%2 ∧ p.2.1%2=p.2.2%2)

theorem divisor (p : Ray) (d : Fin 4) (pos : positive p) (prim : content p=1) :
    content (lift d p)=if halve d p then 2 else 1 := by
  have div := content_dvd p d pos prim
  by_cases hd : d=0
  · subst d
    have even : 2 ∣ content (lift 0 p) ↔ halve 0 p=true := by
      obtain ⟨x,y,z⟩ := p
      simp only [content,lift,Nat.dvd_gcd_iff,halve,decide_eq_true_eq,true_and]
      omega
    have choices : content (lift 0 p)=1 ∨ content (lift 0 p)=2 :=
      (Nat.dvd_prime Nat.prime_two).mp div
    rcases choices with h|h <;> rw [h] at even ⊢ <;> split <;> simp_all
  · have h : content (lift d p)=1 := Nat.eq_one_of_dvd_one (by simpa [hd] using div)
    simp [h,halve,hd]

def step (d : Fin 4) (p : Ray) : Ray :=
  let q := lift d p
  if halve d p then (q.1/2,q.2.1/2,q.2.2/2) else q

theorem normalized (p : Ray) (d : Fin 4) (pos : positive p) (prim : content p=1) :
    step d p=primitive (lift d p) := by
  rw [primitive,divisor p d pos prim]
  cases h : halve d p <;> simp [step,h]

theorem lift_primitive (d : Fin 4) (p : Ray) (pos : positive p) :
    step d (primitive p)=primitive (lift d p) := by
  rw [normalized _ _ (primitive_positive p pos) (primitive_content p pos)]
  have hg : 0<content p := Nat.gcd_pos_of_pos_left _ pos.1
  calc
    _ = primitive (scale (content p) (lift d (primitive p))) := (primitive_scale _ hg _).symm
    _ = _ := by rw [← lift_scale,recover]

/-- A local certificate equates three short sums to the next primitive coordinates, optionally doubled. -/
def localStep (d : Fin 4) (child parent : Ray) :=
  lift d child=scale (if halve d child then 2 else 1) parent

theorem local_iff (d : Fin 4) (p q : Ray) (pos : positive p) (prim : content p=1) :
    localStep d p q ↔ q=step d p := by
  have reconstructed := recover (lift d p)
  rw [divisor p d pos prim,← normalized p d pos prim] at reconstructed
  unfold localStep
  constructor
  · intro h
    have eq := h.symm.trans reconstructed.symm
    cases hbit : halve d p <;> simpa [scale,Prod.ext_iff,hbit] using eq
  · rintro rfl
    exact reconstructed.symm

theorem word (w : Word) : w.foldr step (1,1,1)=primitive (encode w) := by
  induction w with
  | nil => decide
  | cons d ds ih => rw [List.foldr_cons,ih,lift_primitive _ _ (encode_positive _)]; rfl

end D5.S3.Geometry.AngularReadouts.PrimitiveLiftParity
