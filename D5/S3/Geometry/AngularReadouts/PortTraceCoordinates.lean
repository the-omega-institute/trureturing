/- GID: D5/S3/Geometry/AngularReadouts/PortTraceCoordinates
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PortTraceCoordinates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A block lift has independent two-bit traces at all four boundary ports and seven further free bits. -/
import D5.S3.Geometry.AngularReadouts.PortBlockEdgeLift

namespace D5.S3.Geometry.AngularReadouts.PortTraceCoordinates
open TetrahedralPortBlock PortBlockEdgeLift
set_option autoImplicit false

abbrev Bits := Fin 2 → Bool
abbrev Core := Bits × Bool × (Fin 4 → Bool)
abbrev Ports := Fin 4 → Bits
abbrev Lift (F : Cell → Faces) := {E // lifts F E}

def boundary (E : Cell → Edges) (p : Fin 4) : Tri := trace (E (some (p,2))) 0
def read (E : Cell → Edges) (p : Fin 4) : Bits := fun i => boundary E p i.castSucc

def core (k : Seed) : Core := (k.1,k.2 none,fun p => k.2 (some (p,0)))
def tailBits (k : Seed) (p : Fin 4) : Bits := ![k.2 (some (p,1)),k.2 (some (p,2))]
def pack (c : Core) (t : Ports) : Seed :=
  (c.1, fun
    | none => c.2.1
    | some (p,s) => (![c.2.2 p,t p 0,t p 1] : Fin 3 → Bool) s)

private theorem core_pack (c : Core) (t : Ports) : core (pack c t) = c := rfl

private theorem pack_back (k : Seed) : pack (core k) (tailBits k) = k := by
  refine Prod.ext rfl ?_
  funext x
  rcases x with _ | ⟨p,s⟩
  · rfl
  · fin_cases s <;> rfl

/-- The first edge of the terminal triangle is fixed at the second collar layer,
    and the second edge at the third. Their offsets depend only on the core. -/
def offset (F : Cell → Faces) (c : Core) (p : Fin 4) : Bits :=
  let e := build F (pack c (fun _ _ => false)) (some (p,0))
  ![F (some (p,1)) 1 ^^ e.2 1, F (some (p,2)) 2 ^^ e.2 2]

theorem read_pack (F : Cell → Faces) (c : Core) (t : Ports) (p : Fin 4) (i : Fin 2) :
    read (build F (pack c t)) p i = (offset F c p i ^^ t p i) := by
  fin_cases i <;> rfl

private theorem cancel (a b : Bool) : (a ^^ (a ^^ b)) = b := by cases a <;> cases b <;> rfl

/-- The second field is the actual pair of edge labels of the exposed triangle. -/
def coordinates (F : Cell → Faces) (h : compatible F) : Lift F ≃ Core × Ports where
  toFun E := (core (seed E.val),read E.val)
  invFun v :=
    let k := pack v.1 (fun p i => offset F v.1 p i ^^ v.2 p i)
    ⟨build F k,build_lifts F h k⟩
  left_inv E := by
    apply Subtype.ext
    let k := seed E.val
    have hk := build_seed F E.val E.property
    have hr (p i) : read E.val p i = (offset F (core k) p i ^^ tailBits k p i) := by
      calc
        _ = read (build F (pack (core k) (tailBits k))) p i := by rw [pack_back, hk]
        _ = _ := read_pack ..
    change build F (pack (core k) (fun p i => offset F (core k) p i ^^ read E.val p i)) = E.val
    simp_rw [hr,cancel]
    rw [pack_back,hk]
  right_inv v := by
    rcases v with ⟨c,t⟩
    let k := pack c (fun p i => offset F c p i ^^ t p i)
    have hs : seed (build F k) = k := (liftEquiv F h).right_inv k
    apply Prod.ext
    · change core (seed (build F k)) = c
      rw [hs]
      exact core_pack _ _
    · funext p i
      change read (build F (pack _ _)) p i = t p i
      rw [read_pack,cancel]

theorem complete_trace (F : Cell → Faces) (E : Lift F) (p : Fin 4) :
    boundary E.val p = ![read E.val p 0,read E.val p 1,
        F (some (p,2)) 0 ^^ read E.val p 0 ^^ read E.val p 1] := by
  have hp := congrFun (E.property.1 (some (p,2))) 0
  change parity (boundary E.val p) = _ at hp
  rw [← hp]
  change boundary E.val p = ![boundary E.val p 0,boundary E.val p 1,
    parity (boundary E.val p) ^^ boundary E.val p 0 ^^ boundary E.val p 1]
  generalize boundary E.val p = v
  revert v
  decide +kernel

end D5.S3.Geometry.AngularReadouts.PortTraceCoordinates
