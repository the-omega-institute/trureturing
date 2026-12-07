/- GID: D5/S3/Geometry/AngularReadouts/PortBlockEdgeLift
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PortBlockEdgeLift
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every compatible binary face marking of the thirteen-tetrahedron port block has exactly 32768 edge lifts, parameterized by fifteen free bits. -/
import D5.S3.Geometry.AngularReadouts.TetrahedralPortBlock

namespace D5.S3.Geometry.AngularReadouts.PortBlockEdgeLift
open TetrahedralPortBlock

set_option autoImplicit false

abbrev Tri := Fin 3 → Bool
abbrev Faces := Fin 4 → Bool
/-- The first triple stores edges 01,02,12 and the second stores 03,13,23. -/
abbrev Edges := Tri × Tri

def parity (v : Tri) := v 0 ^^ v 1 ^^ v 2

def trace (e : Edges) : Fin 4 → Tri
  | 0 => ![e.1 2,e.2 1,e.2 2]
  | 1 => ![e.1 1,e.2 0,e.2 2]
  | 2 => ![e.1 0,e.2 0,e.2 1]
  | 3 => e.1

def faces (e : Edges) : Faces := fun i => parity (trace e i)
def even (f : Faces) : Prop := f 3 = (f 0 ^^ f 1 ^^ f 2)

/-- Given a base triangle and the free bit on edge 03, faces 2 and 1 determine
    edges 13 and 23 respectively. -/
def fill (v : Tri) (f : Faces) (b : Bool) : Edges :=
  (v, ![b, f 2 ^^ v 0 ^^ b, f 1 ^^ v 1 ^^ b])

private theorem fill_faces : ∀ (v : Tri) (f : Faces) (b : Bool),
    parity v = f 3 → even f → faces (fill v f b) = f := by
  unfold even
  decide +kernel

private theorem recover : ∀ e : Edges, fill e.1 (faces e) (e.2 0) = e := by decide +kernel

def compatible (F : Cell → Faces) : Prop :=
  (∀ c, even (F c)) ∧ ∀ p s,
    F (some (p,s)) 3 = F (previous p s).1 (previous p s).2

def lifts (F : Cell → Faces) (E : Cell → Edges) : Prop :=
  (∀ c, faces (E c) = F c) ∧ ∀ p s,
    (E (some (p,s))).1 = trace (E (previous p s).1) (previous p s).2

abbrev Seed := (Fin 2 → Bool) × (Cell → Bool)

def seed (E : Cell → Edges) : Seed :=
  (fun i => (E none).1 i.castSucc, fun c => (E c).2 0)

private def center (F : Cell → Faces) (k : Seed) : Edges :=
  fill ![k.1 0,k.1 1,F none 3 ^^ k.1 0 ^^ k.1 1] (F none) (k.2 none)

private def layer (F : Cell → Faces) (k : Seed) (p : Fin 4) (s : Fin 3)
    (base : Tri) : Edges := fill base (F (some (p,s))) (k.2 (some (p,s)))

def build (F : Cell → Faces) (k : Seed) : Cell → Edges
  | none => center F k
  | some (p,s) =>
    let e₀ := layer F k p 0 (trace (center F k) p)
    let e₁ := layer F k p 1 (trace e₀ 0)
    match s with
    | 0 => e₀
    | 1 => e₁
    | 2 => layer F k p 2 (trace e₁ 0)

private theorem central_base (a b z : Bool) :
    parity ![a,b,z ^^ a ^^ b] = z := by cases a <;> cases b <;> cases z <;> decide

private theorem join_base (F : Cell → Faces) (k : Seed) (p : Fin 4) (s : Fin 3) :
    (build F k (some (p,s))).1 = trace (build F k (previous p s).1) (previous p s).2 := by
  fin_cases s <;> rfl

private theorem fill_layer (F : Cell → Faces) (k : Seed) (p : Fin 4) (s : Fin 3) :
    build F k (some (p,s)) =
      fill (trace (build F k (previous p s).1) (previous p s).2)
        (F (some (p,s))) (k.2 (some (p,s))) := by
  fin_cases s <;> rfl

theorem build_lifts (F : Cell → Faces) (h : compatible F) (k : Seed) : lifts F (build F k) := by
  have base : faces (build F k none) = F none := fill_faces _ _ _ (central_base ..) (h.1 _)
  have step (p s) (ih : faces (build F k (previous p s).1) = F (previous p s).1) :
      faces (build F k (some (p,s))) = F (some (p,s)) := by
    rw [fill_layer]
    exact fill_faces _ _ _ ((congrFun ih _).trans (h.2 p s).symm) (h.1 _)
  refine ⟨?_, join_base F k⟩
  rintro (_ | ⟨p,s⟩)
  · exact base
  · fin_cases s
    · exact step p 0 base
    · exact step p 1 (step p 0 base)
    · exact step p 2 (step p 1 (step p 0 base))

private theorem seed_build (F : Cell → Faces) (k : Seed) : seed (build F k) = k := by
  apply Prod.ext
  · funext i
    fin_cases i <;> rfl
  · funext c
    rcases c with _ | ⟨p,s⟩
    · rfl
    · fin_cases s <;> rfl

private theorem recover_base (v : Tri) : ![v 0,v 1,parity v ^^ v 0 ^^ v 1] = v := by
  revert v
  decide +kernel

theorem build_seed (F : Cell → Faces) (E : Cell → Edges) (h : lifts F E) :
    build F (seed E) = E := by
  have base : build F (seed E) none = E none := by
    change fill ![(E none).1 0,(E none).1 1,F none 3 ^^ (E none).1 0 ^^ (E none).1 1]
      (F none) ((E none).2 0) = E none
    rw [← h.1 none]
    change fill ![_,_,parity (E none).1 ^^ _ ^^ _] _ _ = _
    rw [recover_base, recover]
  have step (p s) (ih : build F (seed E) (previous p s).1 = E (previous p s).1) :
      build F (seed E) (some (p,s)) = E (some (p,s)) := by
    rw [fill_layer, ih, ← h.2 p s, ← h.1 (some (p,s))]
    exact recover _
  funext c
  rcases c with _ | ⟨p,s⟩
  · exact base
  · fin_cases s
    · exact step p 0 base
    · exact step p 1 (step p 0 base)
    · exact step p 2 (step p 1 (step p 0 base))

def liftEquiv (F : Cell → Faces) (h : compatible F) : {E // lifts F E} ≃ Seed where
  toFun e := seed e.val
  invFun k := ⟨build F k, build_lifts F h k⟩
  left_inv e := Subtype.ext (build_seed F e.val e.property)
  right_inv := seed_build F

open scoped Classical in
theorem lift_count (F : Cell → Faces) (h : compatible F) :
    Fintype.card {E // lifts F E} = 32768 := by
  rw [Fintype.card_congr (liftEquiv F h)]
  simp [Seed, TetrahedralPortBlock.Cell, Fintype.card_pi, Fintype.card_option]

end D5.S3.Geometry.AngularReadouts.PortBlockEdgeLift
