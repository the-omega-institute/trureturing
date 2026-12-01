/- GID: D5/S3/Topology/QuantitativeFillings/IndexedCover
   generality: G
   mirror-B: D5/B/S3/Topology/QuantitativeFillings/IndexedCover
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/L/Topology/diksteinoppenheimvalentinerbranth2026cosystolic]
   utility: none
   digest: The common-source-vertex indexed nerve has symmetric actual-source edge lifts. -/

module

public import D5.S3.Topology.QuantitativeFillings.ThreeShortLoops
import Lean.Elab.Tactic.Omega

/-! The nerve retains the cover indices and uses common source vertices. -/

@[expose] public section
namespace D5.S3.Topology.QuantitativeFillings
open BarycentricGraphDistance (Vertex)
open Quiver
set_option autoImplicit false
noncomputable section
local instance indexedCoverDecidableEq (V : Type*) : DecidableEq V := Classical.decEq V

variable {V I : Type*} {K : PreAbstractSimplicialComplex V}

/-- Indices are retained, and every face has one common source vertex. -/
def nerve (Y : I → PreAbstractSimplicialComplex V) : PreAbstractSimplicialComplex I where
  faces := {s | s.Nonempty ∧ ∃ u : Vertex K, ∀ i ∈ s, ({u.val} : Finset V) ∈ Y i}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, ?_⟩
    intro t hts ht
    exact ⟨ht, hs.2.imp (fun u hu i hi => hu i (hts hi))⟩

/-- Local source geometry. All paths carry actual member edges, including
in intersections. The filling field is only the ambient consequence of local
short-loop contractions, not any law about nerve lifts or global costs. -/
structure CoverData (Y : I → PreAbstractSimplicialComplex V) (D1 D2 R : ℕ) where
  subcomplex : ∀ i, Y i ≤ K
  nonempty : ∀ i, ∃ u : Vertex K, ({u.val} : Finset V) ∈ Y i
  memberPaths : ∀ i (u v : Vertex K), ({u.val} : Finset V) ∈ Y i →
    ({v.val} : Finset V) ∈ Y i →
    ∃ p : FacePath K u v, Supported (Y i) p ∧ p.length ≤ D1
  intersectionPaths : ∀ i j (u v : Vertex K),
    ({u.val} : Finset V) ∈ Y i → ({u.val} : Finset V) ∈ Y j →
    ({v.val} : Finset V) ∈ Y i → ({v.val} : Finset V) ∈ Y j →
    ∃ p : FacePath K u v, Supported (Y i) p ∧ Supported (Y j) p ∧ p.length ≤ D2
  shortFillings : ∀ i, ShortFillings (K := K) (Y i) (2 * D1 + 2 * D2 + 1) R

namespace CoverData
variable {Y : I → PreAbstractSimplicialComplex V} {D1 D2 R : ℕ}
variable (G : CoverData (K := K) Y D1 D2 R)

def center (i : I) : Vertex K := (G.nonempty i).choose

theorem center_mem (i : I) : ({(G.center i).val} : Finset V) ∈ Y i :=
  (G.nonempty i).choose_spec

def basePath (i : I) (u : Vertex K) (hu : ({u.val} : Finset V) ∈ Y i) :
    FacePath K (G.center i) u :=
  (G.memberPaths i (G.center i) u (G.center_mem i) hu).choose

theorem basePath_supported (i : I) (u : Vertex K) (hu : ({u.val} : Finset V) ∈ Y i) :
    Supported (Y i) (G.basePath i u hu) :=
  (G.memberPaths i (G.center i) u (G.center_mem i) hu).choose_spec.1

theorem basePath_length (i : I) (u : Vertex K) (hu : ({u.val} : Finset V) ∈ Y i) :
    (G.basePath i u hu).length ≤ D1 :=
  (G.memberPaths i (G.center i) u (G.center_mem i) hu).choose_spec.2

/-- Choosing by the unordered finite face makes the pair choice symmetric. -/
def facePoint (s : Finset I) (hs : s ∈ nerve (K := K) Y) : Vertex K := hs.2.choose

theorem facePoint_mem (s : Finset I) (hs : s ∈ nerve (K := K) Y) (i : I) (hi : i ∈ s) :
    ({(facePoint s hs).val} : Finset V) ∈ Y i := hs.2.choose_spec i hi

theorem facePoint_congr {s t : Finset I} (hs : s ∈ nerve (K := K) Y)
    (ht : t ∈ nerve (K := K) Y) (h : s = t) : facePoint s hs = facePoint t ht := by
  cases h
  rfl

def pairPoint {i j : Vertex (nerve (K := K) Y)} (e : i ⟶ j) : Vertex K :=
  facePoint {i.val, j.val} e.down

theorem pairPoint_left {i j : Vertex (nerve (K := K) Y)} (e : i ⟶ j) :
    ({(pairPoint e).val} : Finset V) ∈ Y i.val :=
  facePoint_mem _ e.down _ (Finset.mem_insert_self _ _)

theorem pairPoint_right {i j : Vertex (nerve (K := K) Y)} (e : i ⟶ j) :
    ({(pairPoint e).val} : Finset V) ∈ Y j.val :=
  facePoint_mem _ e.down _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

theorem pairPoint_reverse {i j : Vertex (nerve (K := K) Y)} (e : i ⟶ j) :
    pairPoint (reverse e) = pairPoint e := by
  exact facePoint_congr _ _ (Finset.pair_comm j.val i.val)

def edgeLift {i j : Vertex (nerve (K := K) Y)} (e : i ⟶ j) :
    FacePath K (G.center i.val) (G.center j.val) :=
  (G.basePath i.val (pairPoint e) (pairPoint_left e)).comp
    (G.basePath j.val (pairPoint e) (pairPoint_right e)).reverse

theorem edgeLift_reverse {i j : Vertex (nerve (K := K) Y)} (e : i ⟶ j) :
    G.edgeLift (reverse e) = (G.edgeLift e).reverse := by
  let S := {u : Vertex K // ({u.val} : Finset V) ∈ Y i.val ∧
    ({u.val} : Finset V) ∈ Y j.val}
  have h : (⟨pairPoint (reverse e), pairPoint_right (reverse e),
      pairPoint_left (reverse e)⟩ : S) =
      ⟨pairPoint e, pairPoint_left e, pairPoint_right e⟩ :=
    Subtype.ext (pairPoint_reverse e)
  have hc := congrArg (fun u : S =>
    (G.basePath j.val u.val u.property.2).comp
      (G.basePath i.val u.val u.property.1).reverse) h
  simpa only [edgeLift, Path.reverse_comp, Path.reverse_reverse] using hc

/-- The canonical lift is fixed independently of the source loop. -/
def lift (G : CoverData (K := K) Y D1 D2 R) {i : Vertex (nerve (K := K) Y)} :
    {j : Vertex (nerve (K := K) Y)} → FacePath (nerve (K := K) Y) i j →
      FacePath K (G.center i.val) (G.center j.val)
  | _, .nil => .nil
  | _, .cons p e => (G.lift p).comp (G.edgeLift e)

@[simp]
theorem lift_comp {i j k : Vertex (nerve (K := K) Y)}
    (p : FacePath (nerve (K := K) Y) i j) (q : FacePath (nerve (K := K) Y) j k) :
    G.lift (p.comp q) = (G.lift p).comp (G.lift q) := by
  induction q with
  | nil => rfl
  | cons q e ih => simp only [Path.comp_cons, lift, ih, Path.comp_assoc]

/-- An actual common-vertex nerve triangle has a relative simulation costing
at most 3 R. The two intersection paths in each short loop lie in the same
actual member as its two center paths. -/
theorem lifted_triangle {i j k : Vertex (nerve (K := K) Y)}
    (e : i ⟶ j) (f : j ⟶ k) (g : i ⟶ k)
    (hface : ({i.val, j.val, k.val} : Finset I) ∈ nerve (K := K) Y) :
    ∃ n, n ≤ 3 * R ∧ Deformation ((G.edgeLift e).comp (G.edgeLift f)) (G.edgeLift g) n := by
  obtain ⟨u, hu⟩ := hface.2
  have hui := hu i.val (by simp)
  have huj := hu j.val (by simp)
  have huk := hu k.val (by simp)
  obtain ⟨q01, hq01i, hq01j, lq01⟩ := G.intersectionPaths i.val j.val
    (pairPoint e) u (pairPoint_left e) (pairPoint_right e) hui huj
  obtain ⟨q12, hq12j, hq12k, lq12⟩ := G.intersectionPaths j.val k.val
    (pairPoint f) u (pairPoint_left f) (pairPoint_right f) huj huk
  obtain ⟨q02, hq02i, hq02k, lq02⟩ := G.intersectionPaths i.val k.val
    (pairPoint g) u (pairPoint_left g) (pairPoint_right g) hui huk
  exact three_short_loops (Y i.val) (Y j.val) (Y k.val) D1 D2 R
    (fun {_} p hp hl => G.shortFillings i.val p hp (hl.trans (Nat.le_succ _)))
    (fun {_} p hp hl => G.shortFillings j.val p hp (hl.trans (Nat.le_succ _)))
    (fun {_} p hp hl => G.shortFillings k.val p hp (hl.trans (Nat.le_succ _)))
    _ _ _ _ _ _ q01 q12 q02
    (G.basePath_supported _ _ _) (G.basePath_supported _ _ _)
    (G.basePath_supported _ _ _) (G.basePath_supported _ _ _)
    (G.basePath_supported _ _ _) (G.basePath_supported _ _ _)
    hq01i hq01j hq12j hq12k hq02i hq02k
    (G.basePath_length _ _ _) (G.basePath_length _ _ _)
    (G.basePath_length _ _ _) (G.basePath_length _ _ _)
    (G.basePath_length _ _ _) (G.basePath_length _ _ _)
    lq01 lq12 lq02

#print axioms lifted_triangle
end CoverData
end
end D5.S3.Topology.QuantitativeFillings
