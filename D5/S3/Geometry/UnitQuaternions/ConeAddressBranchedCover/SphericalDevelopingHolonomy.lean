/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalDevelopingHolonomy
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalDevelopingHolonomy
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The specified eight-octant mesh has 24 even signed developing frames. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.DevelopingTransport
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! Spherical developing transport along the actual edge gluings. -/

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingHolonomy

open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.DevelopingTransport

private def signedPerm (p : Equiv.Perm Corner) (t s : Signs) : Signs :=
  fun k => s (p k) ^^ t k

private def zeroSigns : Signs := fun _ => false

private def parity (s : Signs) : Bool := s 0 ^^ s 1 ^^ s 2

private def stepFace (e : Edge) (f : Face) : Option Face :=
  (cross e f zeroSigns).map Prod.fst

private def stepActs (e : Edge) (f : Face) : Prop :=
  match stepFace e f with
  | none => ∀ s, cross e f s = none
  | some g => ∃ p : Equiv.Perm Corner, ∃ t : Signs,
      ∀ s, cross e f s = some (g, signedPerm p t s)

private instance (e : Edge) (f : Face) : Decidable (stepActs e f) := by
  unfold stepActs
  split <;> infer_instance

set_option maxHeartbeats 3200000 in
private theorem every_step_acts : ∀ e f, stepActs e f := by
  decide +kernel

private def followsBy (x : Labels) (f : Face) (b : Bool) (path : List Edge)
    (g : Face) (c : Bool) (p : Equiv.Perm Corner) (t : Signs) : Prop :=
  ∀ s, follow x ⟨f,b,s⟩ path = some ⟨g,c,signedPerm p t s⟩

private theorem act_comp (p q : Equiv.Perm Corner) (t u s : Signs) :
    signedPerm q u (signedPerm p t s) =
      signedPerm (q.trans p) (fun k => t (q k) ^^ u k) s := by
  funext k
  simp [signedPerm]

private theorem path_acts (x : Labels) (path : List Edge) (f : Face) (b : Bool) :
    (∀ s, follow x ⟨f,b,s⟩ path = none) ∨
      ∃ g c p t, followsBy x f b path g c p t := by
  induction path generalizing f b with
  | nil =>
    right
    refine ⟨f,b,Equiv.refl _,zeroSigns,fun s => ?_⟩
    simp only [follow, Option.some.injEq, Reading.mk.injEq, true_and]
    funext k
    simp [signedPerm, zeroSigns]
  | cons e path ih =>
    have step := every_step_acts e f
    unfold stepActs at step
    cases eq : stepFace e f with
    | none =>
      rw [eq] at step
      left
      intro s
      simp [follow,step s]
    | some g =>
      rw [eq] at step
      obtain ⟨p,t,step⟩ := step
      rcases ih g (b ^^ x e) with fail | ⟨h,c,q,u,rest⟩
      · left
        intro s
        simpa [follow, step s] using fail (signedPerm p t s)
      · right
        refine ⟨h,c,q.trans p,(fun k => t (q k) ^^ u k),fun s => ?_⟩
        simpa [follow,step s,act_comp] using rest (signedPerm p t s)

private def developed (r : Reading) : Face × Signs := (r.face, r.signs)

private theorem forget_sheet (x y : Labels) (path : List Edge) (f : Face) (b c : Bool)
    (s : Signs) :
    (follow x ⟨f,b,s⟩ path).map developed = (follow y ⟨f,c,s⟩ path).map developed := by
  induction path generalizing f b c s with
  | nil => rfl
  | cons e path ih =>
    simp only [follow]
    cases k : cross e f s with
    | none => rfl
    | some next => exact ih next.1 (b ^^ x e) (c ^^ y e) next.2

/-- Spherical transport on the original surface uses the existing face chart crossing. -/
def baseFollow (f : Face) (s : Signs) (path : List Edge) : Option (Face × Signs) :=
  (follow (fun _ => false) ⟨f,false,s⟩ path).map developed

private theorem zero_act (p : Equiv.Perm Corner) (t : Signs) :
    signedPerm p t zeroSigns = t := by
  funext k
  simp [signedPerm, zeroSigns]

private theorem tetrahedral_action : ∀ (p : Equiv.Perm Corner) (t : Signs),
    parity t = false → ∃ σ : Equiv.Perm Vertex,
      ∀ v, signedPerm p t (tetrahedron v) = tetrahedron (σ v) := by
  decide +kernel

private theorem tetrahedron_origin : tetrahedron 0 = zeroSigns := by
  decide +kernel

private theorem realizes_tetrahedral_permutation (σ : Equiv.Perm Vertex) :
    ∃ path : List Edge, ∀ v, baseFollow 0 (tetrahedron v) path = some (0,tetrahedron (σ v)) := by
  obtain ⟨path,action⟩ := normalized_cover_full_holonomy false false σ
  refine ⟨path,fun v => ?_⟩
  rw [baseFollow, forget_sheet (fun _ => false) (normalLabels false false) path 0 false false,
    action v]
  rfl

private theorem coordinate_separation : ∀ i j : Corner,
    (∀ v : Vertex, tetrahedron v i = tetrahedron v j) → i = j := by
  decide +kernel

private theorem frame_faithful (p q : Equiv.Perm Corner) (t u : Signs)
    (h : ∀ v, signedPerm p t (tetrahedron v) = signedPerm q u (tetrahedron v)) :
    p = q ∧ t = u := by
  have flips := h 0
  rw [tetrahedron_origin, zero_act, zero_act] at flips
  refine ⟨?_,flips⟩
  subst u
  apply Equiv.ext
  intro i
  apply coordinate_separation
  intro v
  have value := congrFun (h v) i
  exact Bool.xor_left_inj.mp value

private theorem closed_transport_structure (path : List Edge) (out : Signs)
    (run : baseFollow 0 zeroSigns path = some (0,out)) :
    ∃ p : Equiv.Perm Corner, ∃ t : Signs, parity t = false ∧
      ∀ s, baseFollow 0 s path = some (0, signedPerm p t s) := by
  rcases path_acts (fun _ => false) path 0 false with fail | ⟨g,c,p,t,action⟩
  · simp [baseFollow, fail] at run
  · have first := action zeroSigns
    have explicit : baseFollow 0 zeroSigns path = some (g,t) := by
      rw [baseFollow, first, zero_act]
      rfl
    have face_eq := congrArg Prod.fst (Option.some.inj (explicit.symm.trans run))
    change g = 0 at face_eq
    subst g
    have parity' := closed_walk_preserves_parity (fun _ => false)
      ⟨0,false,zeroSigns⟩ ⟨0,c,t⟩ path (by simpa only [zero_act] using first) rfl
    refine ⟨p,t,parity',fun s => ?_⟩
    rw [baseFollow, action s]
    rfl

/-- The actual closed developments are exactly the signed permutations with even
sign parity. The same path acts on every initial sign assignment. -/
theorem closed_frames_iff_even (p : Equiv.Perm Corner) (t : Signs) :
    (∃ path : List Edge, ∀ s, baseFollow 0 s path = some (0,signedPerm p t s)) ↔
      parity t = false := by
  constructor
  · rintro ⟨path,action⟩
    obtain ⟨q,u,even,h⟩ := closed_transport_structure path t (by
      simpa only [zero_act] using action zeroSigns)
    have same := fun v : Vertex => congrArg Prod.snd
      (Option.some.inj ((action (tetrahedron v)).symm.trans (h (tetrahedron v))))
    exact (congrArg parity (frame_faithful p q t u same).2).trans even
  · intro even
    obtain ⟨σ,spec⟩ := tetrahedral_action p t even
    obtain ⟨path,reduced⟩ := realizes_tetrahedral_permutation σ
    have at_origin : baseFollow 0 zeroSigns path = some (0,tetrahedron (σ 0)) := by
      simpa only [tetrahedron_origin] using reduced 0
    obtain ⟨q,u,_,h⟩ := closed_transport_structure path (tetrahedron (σ 0)) at_origin
    have same v : signedPerm p t (tetrahedron v) = signedPerm q u (tetrahedron v) :=
      (spec v).trans (congrArg Prod.snd (Option.some.inj ((reduced v).symm.trans (h (tetrahedron v)))))
    obtain ⟨rfl,rfl⟩ := frame_faithful p q t u same
    exact ⟨path,h⟩

/-- The even signed frames on the three coordinate axes. -/
def EvenFrame := {w : Equiv.Perm Corner × Signs // parity w.2 = false}

instance : Fintype EvenFrame :=
  inferInstanceAs (Fintype {w : Equiv.Perm Corner × Signs // parity w.2 = false})

private noncomputable def onTetrahedron (w : EvenFrame) : Equiv.Perm Vertex :=
  Classical.choose (tetrahedral_action w.val.1 w.val.2 w.property)

private theorem onTetrahedron_eq (w : EvenFrame) (v : Vertex) :
    signedPerm w.val.1 w.val.2 (tetrahedron v) = tetrahedron (onTetrahedron w v) :=
  Classical.choose_spec (tetrahedral_action w.val.1 w.val.2 w.property) v

/-- The four tetrahedral sign vectors distinguish their vertices. -/
theorem tetrahedron_injective : Function.Injective tetrahedron := by
  unfold Function.Injective
  decide +kernel

private theorem onTetrahedron_bijective : Function.Bijective onTetrahedron := by
  constructor
  · intro p q same
    have h (v : Vertex) := (onTetrahedron_eq p v).trans
      ((congrArg (fun σ : Equiv.Perm Vertex => tetrahedron (σ v)) same).trans
        (onTetrahedron_eq q v).symm)
    obtain ⟨perm,flips⟩ := frame_faithful p.val.1 q.val.1 p.val.2 q.val.2 h
    exact Subtype.ext (Prod.ext perm flips)
  · intro σ
    obtain ⟨path,tracks⟩ := realizes_tetrahedral_permutation σ
    obtain ⟨p,t,even,acts⟩ := closed_transport_structure path (tetrahedron (σ 0)) (by
      simpa only [tetrahedron_origin] using tracks 0)
    let w : EvenFrame := ⟨(p,t),even⟩
    refine ⟨w,Equiv.ext fun v => tetrahedron_injective ?_⟩
    apply (onTetrahedron_eq w v).symm.trans
    exact congrArg Prod.snd (Option.some.inj ((acts (tetrahedron v)).symm.trans (tracks v)))

/-- The action on the four vertices lists the 24 distinct spherical return frames. -/
noncomputable def tetrahedralEquiv : EvenFrame ≃ Equiv.Perm Vertex :=
  Equiv.ofBijective onTetrahedron onTetrahedron_bijective

theorem card_evenFrame : Fintype.card EvenFrame = 24 := by
  rw [Fintype.card_congr tetrahedralEquiv, Fintype.card_perm]
  rfl

private theorem parity_composition : ∀ (p : Equiv.Perm Corner) (t u : Signs),
    parity (fun k => t (p k) ^^ u k) = (parity t ^^ parity u) := by
  decide +kernel

/-- Composition in the order of successive chart developments. -/
def compose (first next : EvenFrame) : EvenFrame :=
  ⟨(next.val.1.trans first.val.1, fun k => first.val.2 (next.val.1 k) ^^ next.val.2 k), by
    rw [parity_composition, first.property, next.property]
    rfl⟩

/-- The tetrahedral action intertwines composition of the actual signed frame maps. -/
theorem tetrahedralEquiv_compose (first next : EvenFrame) :
    tetrahedralEquiv (compose first next) =
      (tetrahedralEquiv first).trans (tetrahedralEquiv next) := by
  apply Equiv.ext
  intro v
  apply tetrahedron_injective
  change tetrahedron (onTetrahedron (compose first next) v) =
    tetrahedron (onTetrahedron next (onTetrahedron first v))
  rw [← onTetrahedron_eq, ← onTetrahedron_eq]
  change signedPerm (next.val.1.trans first.val.1)
    (fun k => first.val.2 (next.val.1 k) ^^ next.val.2 k) (tetrahedron v) =
      signedPerm next.val.1 next.val.2 (tetrahedron (onTetrahedron first v))
  rw [← onTetrahedron_eq, act_comp]

private def turnAbout (center : Corner) (s : Signs) : Signs :=
  fun k => if k = center then s k else !s k

/-- Around each of the four filled corners, one circuit through the actual six
incident faces fixes its signed axis and flips the other two. -/
theorem base_link_frame : ∀ v (s : Signs),
    let start := baseCorner (v,0)
    let edges := List.ofFn (linkEdges v)
    baseFollow start.1 s edges = some (start.1, turnAbout start.2 s) := by
  decide +kernel

private theorem turnAbout_has_no_fixed_signs (center : Corner) (s : Signs) :
    turnAbout center s ≠ s := by
  intro h
  let k := center + 1
  have ne : k ≠ center := by
    fin_cases center <;> decide
  have at_k := congrFun h k
  simp only [turnAbout, ite_eq_right ne] at at_k
  cases s k <;> simp_all

/-- The local developing permutation has order two on every frame. -/
theorem base_link_order_two (v : Vertex) (s : Signs) :
    let start := baseCorner (v,0)
    let edges := List.ofFn (linkEdges v)
    baseFollow start.1 s (edges ++ edges) = some (start.1,s) ∧
      baseFollow start.1 s edges ≠ some (start.1,s) := by
  dsimp only
  constructor
  · revert v s
    decide +kernel
  · intro e
    have eq := Option.some.inj ((base_link_frame v s).symm.trans e)
    exact turnAbout_has_no_fixed_signs _ _ (congrArg Prod.snd eq)

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingHolonomy
