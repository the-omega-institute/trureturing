/- GID: D5/S3/Topology/QuantitativeFillings/MemberFillings
   generality: G
   mirror-B: D5/B/S3/Topology/QuantitativeFillings/MemberFillings
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/L/Topology/diksteinoppenheimvalentinerbranth2026cosystolic]
   utility: none
   digest: Native subcomplex contractions preserve triangle counts under inclusion. -/

module
public import D5.S3.Topology.QuantitativeFillings.ThreeShortLoops

/-! Restricting a supported path preserves every actual edge. Inclusion of a
subcomplex preserves genuine triangles, and therefore their exact counts. -/
@[expose] public section
namespace D5.S3.Topology.QuantitativeFillings
open BarycentricGraphDistance (Vertex)
open Quiver
set_option autoImplicit false
noncomputable section
local instance memberFillingsDecidableEq (V : Type*) : DecidableEq V := Classical.decEq V
variable {V : Type*} {K Y : PreAbstractSimplicialComplex V}

/-- The actual inclusion, on vertices and on edge-face proofs. -/
def inclusion (h : Y ≤ K) : Prefunctor (Vertex Y) (Vertex K) where
  obj u := ⟨u.val, h u.property⟩
  map e := ⟨h e.down⟩

/-- Forget the ambient vertex proofs and retain the actual member edges. -/
def restrictPath (Y : PreAbstractSimplicialComplex V) {x : Vertex K} :
    ∀ {y : Vertex K} (p : FacePath K x y) (hp : Supported Y p),
      FacePath Y ⟨x.val, hp.start⟩ ⟨y.val, hp.finish⟩
  | _, .nil, _ => .nil
  | _, .cons p e, hp =>
    (restrictPath Y p (by simp only [Supported] at hp; exact hp.1)).cons
      ⟨by simp only [Supported] at hp; exact hp.2⟩

@[simp]
theorem inclusion_restrict (h : Y ≤ K) {x y : Vertex K} (p : FacePath K x y)
    (hp : Supported Y p) : (inclusion h).mapPath (restrictPath Y p hp) = p := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    simp only [restrictPath, Prefunctor.mapPath_cons]
    congr 1
    exact ih _

@[simp]
theorem restrict_length {x y : Vertex K} (p : FacePath K x y) (hp : Supported Y p) :
    (restrictPath Y p hp).length = p.length := by
  induction p with
  | nil => rfl
  | cons p e ih => simp only [restrictPath, Path.length_cons, ih]

theorem inclusion_reverse (h : Y ≤ K) {x y : Vertex Y} (e : x ⟶ y) :
    (inclusion h).map (reverse e) = reverse ((inclusion h).map e) := by
  cases e
  rfl

/-- An actual inclusion preserves the complete elementary certificate. -/
theorem Deformation.include (h : Y ≤ K) {x y : Vertex Y} {p q : FacePath Y x y}
    {n : ℕ} (d : Deformation p q n) :
    Deformation ((inclusion h).mapPath p) ((inclusion h).mapPath q) n := by
  induction d with
  | refl p => exact .refl _
  | stutter x =>
    exact Deformation.stutter ((inclusion h).obj x)
  | backtrack e =>
    simpa only [Prefunctor.mapPath_comp, Prefunctor.mapPath_toPath,
      Prefunctor.mapPath_nil, inclusion_reverse] using Deformation.backtrack ((inclusion h).map e)
  | @triangle x y z e f g hxy hyz hxz hf =>
    apply Deformation.triangle ((inclusion h).map e) ((inclusion h).map f) ((inclusion h).map g)
    · intro he; exact hxy (Subtype.ext (congrArg (fun v : Vertex K => v.val) he))
    · intro he; exact hyz (Subtype.ext (congrArg (fun v : Vertex K => v.val) he))
    · intro he; exact hxz (Subtype.ext (congrArg (fun v : Vertex K => v.val) he))
    · exact h hf
  | symm d ih => exact ih.symm
  | trans d e ih je => exact ih.trans je
  | context l r d ih =>
    simpa only [Prefunctor.mapPath_comp] using ih.context ((inclusion h).mapPath l)
      ((inclusion h).mapPath r)

/-- This premise really requires every intermediate path and triangle to
belong to the member, because its certificate is formed in that complex. -/
def LocalShortFillings (Y : PreAbstractSimplicialComplex V) (L R : ℕ) : Prop :=
  ∀ {x : Vertex Y} (p : FacePath Y x x), p.length ≤ L → Fills p R

/-- Native member contractions supply the ambient local-loop hypothesis. -/
theorem shortFillings_of_local (h : Y ≤ K) {L R : ℕ}
    (localFill : LocalShortFillings Y L R) : ShortFillings (K := K) Y L R := by
  intro x p hp hlen
  obtain ⟨n, hn, hd⟩ := localFill (restrictPath Y p hp) (by simpa using hlen)
  refine ⟨n, hn, ?_⟩
  have hd' := hd.include h
  have heq := inclusion_restrict h p hp
  rw [heq] at hd'
  exact hd'

#print axioms shortFillings_of_local
end
end D5.S3.Topology.QuantitativeFillings
