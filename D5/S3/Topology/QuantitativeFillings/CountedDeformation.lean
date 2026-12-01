/- GID: D5/S3/Topology/QuantitativeFillings/CountedDeformation
   generality: G
   mirror-B: D5/B/S3/Topology/QuantitativeFillings/CountedDeformation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/L/Topology/diksteinoppenheimvalentinerbranth2026cosystolic]
   utility: none
   digest: Finite relative edge-path deformations count only genuine triangular faces. -/

module

public import D5.S3.Topology.BarycentricGraphDistance
public import Mathlib.Combinatorics.Quiver.Symmetric
import Lean.Elab.Tactic.Omega

/-! Actual face paths use Mathlib's quiver paths, including singleton edges.
The certificate is the finite contextual closure of backtracks, stutters and
actual nondegenerate triangle moves. Its index counts only the last kind. -/

@[expose] public section

namespace D5.S3.Topology.QuantitativeFillings

open BarycentricGraphDistance (Vertex)
open Quiver

set_option autoImplicit false
noncomputable section
local instance countedDeformationDecidableEq (V : Type*) : DecidableEq V := Classical.decEq V

variable {V : Type*}

instance faceQuiver (K : PreAbstractSimplicialComplex V) : Quiver (Vertex K) where
  Hom x y := PLift (({x.val, y.val} : Finset V) ∈ K)

instance faceReverse (K : PreAbstractSimplicialComplex V) :
    HasInvolutiveReverse (Vertex K) where
  reverse' e := ⟨by simpa only [Finset.pair_comm] using e.down⟩
  inv' e := by cases e; rfl

abbrev FacePath (K : PreAbstractSimplicialComplex V) (x y : Vertex K) := Path x y

variable {K : PreAbstractSimplicialComplex V} {x y z w : Vertex K}

/-- The singleton face supplies the stutter edge at an actual vertex. -/
def stay (x : Vertex K) : x ⟶ x := ⟨by simpa using x.property⟩

/-- A finite certificate; all context paths are paths in the same actual complex. -/
inductive Deformation : {x y : Vertex K} → FacePath K x y → FacePath K x y → ℕ → Prop
  | refl {x y : Vertex K} (p : FacePath K x y) : Deformation p p 0
  | stutter (x : Vertex K) : Deformation (stay x).toPath .nil 0
  | backtrack {x y : Vertex K} (e : x ⟶ y) : Deformation (e.toPath.comp (reverse e).toPath) .nil 0
  | triangle {x y z : Vertex K} (e : x ⟶ y) (f : y ⟶ z) (g : x ⟶ z)
      (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
      (hface : ({x.val, y.val, z.val} : Finset V) ∈ K) :
      Deformation (e.toPath.comp f.toPath) g.toPath 1
  | symm {x y : Vertex K} {p q : FacePath K x y} {n : ℕ} : Deformation p q n → Deformation q p n
  | trans {x y : Vertex K} {p q r : FacePath K x y} {m n : ℕ} :
      Deformation p q m → Deformation q r n → Deformation p r (m + n)
  | context {x y z w : Vertex K} {p q : FacePath K y z} {n : ℕ} (l : FacePath K x y)
      (r : FacePath K z w) : Deformation p q n →
      Deformation ((l.comp p).comp r) ((l.comp q).comp r) n

namespace Deformation

/-- Extend a relative certificate by a fixed path on the right. -/
theorem append_right {p q : FacePath K x y} {n : ℕ} (h : Deformation p q n)
    (r : FacePath K y z) : Deformation (p.comp r) (q.comp r) n := by
  simpa using h.context (.nil : FacePath K x x) r

/-- Extend a relative certificate by a fixed path on the left. -/
theorem append_left {p q : FacePath K y z} {n : ℕ} (h : Deformation p q n)
    (l : FacePath K x y) : Deformation (l.comp p) (l.comp q) n := by
  simpa using h.context l (.nil : FacePath K z z)

/-- Replacing two successive subpaths adds the two genuine triangle counts. -/
theorem append {p q : FacePath K x y} {r s : FacePath K y z} {m n : ℕ}
    (h : Deformation p q m) (k : Deformation r s n) :
    Deformation (p.comp r) (q.comp s) (m + n) :=
  (h.append_right r).trans (k.append_left q)

/-- An arbitrary path followed by its reverse cancels for free. -/
theorem cancel (p : FacePath K x y) : Deformation (p.comp p.reverse) .nil 0 := by
  induction p with
  | nil => exact .refl _
  | @cons y z p e ih =>
    have h := (Deformation.backtrack e).context p p.reverse
    have h' : Deformation ((p.cons e).comp (p.cons e).reverse)
        (p.comp p.reverse) 0 := by
      change Deformation ((p.comp e.toPath).comp
        ((reverse e).toPath.comp p.reverse)) (p.comp p.reverse) 0
      simpa only [Path.comp_assoc, Path.comp_nil, Path.nil_comp] using h
    simpa using h'.trans ih

/-- Cancel the reverse followed by the original path, also at cost zero. -/
theorem cancel_reverse (p : FacePath K x y) :
    Deformation (p.reverse.comp p) .nil 0 := by
  simpa using cancel p.reverse

/-- A contraction of the comparison loop gives a relative path replacement. -/
theorem replace {p q : FacePath K x y} {n : ℕ}
    (h : Deformation (p.comp q.reverse) .nil n) : Deformation p q n := by
  have ins := ((cancel_reverse q).symm.append_left p)
  have out := h.append_right q
  have out' : Deformation (p.comp (q.reverse.comp q)) q n := by
    simpa only [Path.comp_assoc, Path.nil_comp] using out
  have h' := ins.trans out'
  simpa only [Path.comp_assoc, Path.comp_nil, Path.nil_comp, Nat.zero_add] using h'

/-- Contracting under conjugation preserves the triangle count. -/
theorem conjugate {p : FacePath K y y} {n : ℕ} (h : Deformation p .nil n)
    (c : FacePath K x y) : Deformation ((c.comp p).comp c.reverse) .nil n := by
  simpa using (h.context c c.reverse).trans (cancel c)

end Deformation

@[simp]
theorem length_reverse (p : FacePath K x y) : p.reverse.length = p.length := by
  induction p with
  | nil => rfl
  | cons p e ih => simp [ih, Nat.add_comm]

/-- All actual edges, as well as the initial vertex, lie in the subcomplex. -/
def Supported (Y : PreAbstractSimplicialComplex V) :
    {x y : Vertex K} → FacePath K x y → Prop
  | x, _, .nil => ({x.val} : Finset V) ∈ Y
  | _, _, @Path.cons _ _ _ y z p _ =>
      Supported Y p ∧ ({y.val, z.val} : Finset V) ∈ Y

namespace Supported
variable {Y : PreAbstractSimplicialComplex V}

theorem start {p : FacePath K x y} (h : Supported Y p) :
    ({x.val} : Finset V) ∈ Y := by
  induction p with
  | nil => simpa only [Supported] using h
  | cons p e ih =>
    simp only [Supported] at h
    exact ih h.1

theorem finish {p : FacePath K x y} (h : Supported Y p) :
    ({y.val} : Finset V) ∈ Y := by
  cases p with
  | nil => simpa only [Supported] using h
  | @cons z t p e =>
    simp only [Supported] at h
    exact (Y.isRelLowerSet_faces h.2).2
      (by intro a ha; have ha' := Finset.mem_singleton.mp ha; subst a; simp)
      (Finset.singleton_nonempty _)

theorem comp {p : FacePath K x y} {q : FacePath K y z}
    (hp : Supported Y p) (hq : Supported Y q) : Supported Y (p.comp q) := by
  induction q with
  | nil => exact hp
  | cons q e ih =>
    simp only [Supported] at hq
    simp only [Path.comp_cons, Supported]
    exact ⟨ih hq.1, hq.2⟩

theorem reverse {p : FacePath K x y} (hp : Supported Y p) : Supported Y p.reverse := by
  induction p with
  | nil => exact hp
  | @cons y z p e ih =>
    have hz := hp.finish
    simp only [Supported] at hp
    apply Supported.comp (q := p.reverse)
    · simp only [Hom.toPath, Supported]
      exact ⟨hz, by simpa only [Finset.pair_comm] using hp.2⟩
    · exact ih hp.1

end Supported
end
end D5.S3.Topology.QuantitativeFillings
