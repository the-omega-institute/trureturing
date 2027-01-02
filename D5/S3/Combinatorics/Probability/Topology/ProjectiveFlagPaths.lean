/- GID: D5/S3/Combinatorics/Probability/Topology/ProjectiveFlagPaths
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/Topology/ProjectiveFlagPaths
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Literal triangle and backtrack contractions preserve projective matrix path gain. When all actual flag loops contract by these moves, curved invertible matrix gains are scalar rephasings of vertex potentials, and prescribed phases admit realization exactly when they are scalar edge coboundaries. -/
import D5.S3.Combinatorics.Probability.Topology.CurvedFlagHolonomy
import D5.S3.ConceptDynamics.Gluing.ZigzagHolonomyCoboundaryCriterion
import Mathlib.GroupTheory.QuotientGroup.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.Topology.ProjectiveFlagPaths
open CurvedFlagHolonomy
open Quiver
open D5.S3.ConceptDynamics.Gluing.ZigzagHolonomyCoboundaryCriterion

variable {A : Type*} [Fintype A] [DecidableEq A] (K : Finset (Finset A))
variable {F : Type*} [Field F] {r : Type*} [Fintype r] [DecidableEq r]

/-- The actual rank-increasing edges form a quiver; its zigzags have both orientations. -/
scoped instance flagQuiver : Quiver (Vertex K) where
  Hom u v := PLift (below K u v)

private def arrowEdge {u v : Vertex K} (e : u ⟶ v) : Edge K := ⟨(u,v),e.down⟩

/-- The public scalar edge gain, bundled as a homomorphism for the quotient construction. -/
private def scalarHom : Fˣ →* Gain (F := F) (r := r) where
  toFun := scalarGain
  map_one' := by simp [scalarGain]
  map_mul' a b := by simp [scalarGain]

private theorem scalarComm (c : Fˣ) (g : Gain (F := F) (r := r)) :
    scalarHom (r := r) c * g = g * scalarHom c := by
  apply Units.ext
  exact Algebra.commutes (c : F) (g : Matrix r r F)

/-- Quotient by genuine scalar invertible matrix gains, not by arbitrary matrix phases. -/
def scalarSubgroup : Subgroup (Gain (F := F) (r := r)) := (scalarHom (F := F) (r := r)).range

instance scalarNormal : (scalarSubgroup (F := F) (r := r)).Normal where
  conj_mem n hn g := by
    obtain ⟨c, rfl⟩ := hn
    exact ⟨c, by rw [← scalarComm c g, mul_assoc, mul_inv_cancel, mul_one]⟩

abbrev ProjectiveGain := Gain (F := F) (r := r) ⧸ scalarSubgroup

private def project (g : Gain (F := F) (r := r)) : ProjectiveGain (F := F) (r := r) :=
  QuotientGroup.mk' scalarSubgroup g

private theorem project_scalar (c : Fˣ) :
    project (scalarHom (r := r) c) = 1 :=
  (QuotientGroup.eq_one_iff _).2 ⟨c,rfl⟩

private theorem phase_scalar (c : Fˣ) (g : Gain (F := F) (r := r)) :
    (↑(scalarHom (r := r) c * g) : Matrix r r F) = (↑c : F) • (↑g : Matrix r r F) := by
  change (algebraMap F (Matrix r r F)) (c : F) * (↑g : Matrix r r F) = _
  rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul]

private def quotientGain (H : Edge K → Gain (F := F) (r := r))
    {u v : Vertex K} (e : u ⟶ v) : ProjectiveGain (F := F) (r := r) :=
  project (H (arrowEdge K e))

abbrev FlagPath (u v : Symmetrify (Vertex K)) := @Path (Symmetrify (Vertex K)) _ u v

def forwardPath {u v : Symmetrify (Vertex K)} (h : below K u v) : @Path (Symmetrify (Vertex K)) _ u v :=
  Path.nil.cons (Sum.inl (PLift.up h : @Quiver.Hom (Vertex K) (flagQuiver K) u v))

def projectivePathGain (H : Edge K → Gain (F := F) (r := r))
    {u v : Symmetrify (Vertex K)} (p : FlagPath K u v) : ProjectiveGain (F := F) (r := r) :=
  p.weight (signedGain (quotientGain K H))

omit [Fintype A] [DecidableEq A] in
private theorem qWeight_forward
    (H : Edge K → Gain (F := F) (r := r))
    {u v : Symmetrify (Vertex K)} (h : below K u v) :
    projectivePathGain K H (forwardPath K h) = project (H ⟨(u,v),h⟩) := by
  simp [projectivePathGain, forwardPath, Path.weight_cons, Path.weight_nil, signedGain, quotientGain, arrowEdge]

/-- The actual ordered triangle relation and backtracking generate a congruence on edge zigzags.
The triangle has three literal rank-colored comparable faces, not a freely specified relation. -/
inductive TriangleMove : {u v : Symmetrify (Vertex K)} → FlagPath K u v → FlagPath K u v → Prop
| refl {u v} (p : FlagPath K u v) : TriangleMove p p
| symm {u v} {p q : FlagPath K u v} : TriangleMove p q → TriangleMove q p
| trans {u v} {p q s : FlagPath K u v} : TriangleMove p q → TriangleMove q s → TriangleMove p s
| comp {u v w} {p q : FlagPath K u v} {s t : FlagPath K v w} :
    TriangleMove p q → TriangleMove s t → TriangleMove (p.comp s) (q.comp t)
| backtrack {u v : Symmetrify (Vertex K)} (e : @Quiver.Hom (Symmetrify (Vertex K)) _ u v) :
    TriangleMove ((Path.nil.cons e).cons (Quiver.reverse e)) Path.nil
| face (t : Triangle K) :
    TriangleMove ((forwardPath K t.property.1).comp (forwardPath K t.property.2))
      (forwardPath K (below_trans K t.property.1 t.property.2))

omit [Fintype A] [DecidableEq A] in
/-- All literal edge-path contractions preserve the matrix projective transport. -/
theorem weight_move (H : Edge K → Gain (F := F) (r := r)) (phase : Triangle K → Fˣ)
    (h : Curved K H phase) {u v : Symmetrify (Vertex K)} {p q : FlagPath K u v}
    (m : TriangleMove K p q) : projectivePathGain K H p = projectivePathGain K H q := by
  induction m with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | @comp u v w p q s t _ _ ih₁ ih₂ =>
    unfold projectivePathGain at *
    rw [Path.weight_comp (signedGain (quotientGain K H)) p s,
      Path.weight_comp (signedGain (quotientGain K H)) q t, ih₁, ih₂]
  | backtrack e =>
    cases e with
    | inl e => simp [projectivePathGain, Path.weight_cons, Path.weight_nil, signedGain, symmetrify_reverse]
    | inr e => simp [projectivePathGain, Path.weight_cons, Path.weight_nil, signedGain, symmetrify_reverse]
  | face t =>
    have h' : H (e01 K t) * H (e12 K t) = scalarHom (phase t) * H (e02 K t) := by
      apply Units.ext
      exact (h t).trans (phase_scalar (phase t) (H (e02 K t))).symm
    have he : project (H (e01 K t)) * project (H (e12 K t)) = project (H (e02 K t)) := by
      change QuotientGroup.mk' scalarSubgroup _ * QuotientGroup.mk' scalarSubgroup _ = _
      rw [← map_mul, h', map_mul]
      change project (scalarHom (phase t)) * project (H (e02 K t)) = _
      rw [project_scalar, one_mul]
    calc
      _ = projectivePathGain K H (forwardPath K t.property.1) * projectivePathGain K H (forwardPath K t.property.2) :=
        Path.weight_comp (signedGain (quotientGain K H)) _ _
      _ = _ := by
        erw [qWeight_forward, qWeight_forward, qWeight_forward]
        exact he

/-- A purely combinatorial filling condition on the literal edge paths. -/
def TriangleSimplyConnected : Prop :=
  ∀ (u : Symmetrify (Vertex K)) (p : FlagPath K u u), TriangleMove K p Path.nil

omit [Fintype A] [DecidableEq A] in
/-- If every actual flag loop contracts by backtrack and triangle moves, every curved
matrix edge system is scalar rephasing of actual vertex-potential transport. -/
theorem projective_potential_of_triangle_contraction
    (H : Edge K → Gain (F := F) (r := r)) (phase : Triangle K → Fˣ)
    (h : Curved K H phase) (hc : TriangleSimplyConnected K) :
    ∃ (P : Vertex K → Gain (F := F) (r := r)) (g : Edge K → Fˣ),
       H = rephase K (potentialGain K P) g := by
  have hlo : ∀ (u : Vertex K) (p : FlagPath K u u),
      p.weight (signedGain (quotientGain K H)) = 1 := by
    intro u p
    have hh := weight_move K H phase h (hc u p)
    exact hh.trans (Path.weight_nil (signedGain (quotientGain K H)) u)
  obtain ⟨f, hf⟩ := (exists_potential_iff_closed_zigzag_holonomy_eq_one
    (quotientGain K H)).2 hlo
  choose P hP using fun u => QuotientGroup.mk'_surjective scalarSubgroup (f u)
  have hscalar (e : Edge K) : H e * ((P e.val.1)⁻¹ * P e.val.2)⁻¹ ∈ scalarSubgroup := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' scalarSubgroup (H e * ((P e.val.1)⁻¹ * P e.val.2)⁻¹) = 1
    rw [map_mul, map_inv, map_mul, map_inv, hP, hP]
    have hh := hf (⟨e.property⟩ : e.val.1 ⟶ e.val.2)
    change project (H e) = (f e.val.1)⁻¹ * f e.val.2 at hh
    change project (H e) * ((f e.val.1)⁻¹ * f e.val.2)⁻¹ = 1
    rw [hh, mul_inv_cancel]
  choose g hg using fun e => (MonoidHom.mem_range.mp (hscalar e))
  refine ⟨P,g,?_⟩
  funext e
  change H e = scalarHom (g e) * ((P e.val.1)⁻¹ * P e.val.2)
  rw [hg]
  simp [mul_assoc]

omit [Fintype A] [DecidableEq A] in
/-- On a carrier satisfying the actual triangle contraction condition, the prescribed
curvature phase is literally a scalar edge coboundary, not just trivial on a selected cycle. -/
theorem phase_coboundary_of_triangle_contraction [Nonempty r]
    (H : Edge K → Gain (F := F) (r := r)) (phase : Triangle K → Fˣ)
    (h : Curved K H phase) (hc : TriangleSimplyConnected K) :
    ∃ g : Edge K → Fˣ, phase = coboundary K g := by
  obtain ⟨P,g,hP⟩ := projective_potential_of_triangle_contraction K H phase h hc
  have hflat : Curved K (potentialGain K P) (fun _ => 1) := by
    intro t
    simp only [Units.val_one, one_smul]
    change (↑((P t.val.1)⁻¹ * P t.val.2.1 * ((P t.val.2.1)⁻¹ * P t.val.2.2)) : Matrix r r F) =
      ↑((P t.val.1)⁻¹ * P t.val.2.2)
    simp [mul_assoc]
  have h' := rephase_curved K (potentialGain K P) (fun _ => 1) hflat g
  rw [← hP] at h'
  refine ⟨g, ?_⟩
  funext t
  apply Units.ext
  have he : (↑(phase t) : F) • (↑(H (e02 K t)) : Matrix r r F) =
      (↑(coboundary K g t) : F) • (↑(H (e02 K t)) : Matrix r r F) :=
    (h t).symm.trans (by simpa using h' t)
  have hh := congrArg (fun X : Matrix r r F => X * (↑((H (e02 K t))⁻¹) : Matrix r r F)) he
  simp only [Matrix.smul_mul, Units.mul_inv] at hh
  let i : r := Classical.choice (inferInstance : Nonempty r)
  simpa [Matrix.smul_apply] using congrFun (congrFun hh i) i

omit [Fintype A] [DecidableEq A] in
/-- On a triangle-contractible literal carrier, a prescribed phase is realizable by
invertible matrix edge lifts of any fixed positive width exactly when it is a scalar coboundary. -/
theorem curved_exists_iff_coboundary [Nonempty r] (phase : Triangle K → Fˣ)
    (hc : TriangleSimplyConnected K) :
    (∃ H : Edge K → Gain (F := F) (r := r), Curved K H phase) ↔
      ∃ g : Edge K → Fˣ, phase = coboundary K g := by
  constructor
  · rintro ⟨H,h⟩
    exact phase_coboundary_of_triangle_contraction K H phase h hc
  · rintro ⟨g,rfl⟩
    have hflat : Curved K (fun _ => (1 : Gain (F := F) (r := r))) (fun _ => 1) := by
      intro t
      simp
    refine ⟨rephase K (fun _ => 1) g, ?_⟩
    simpa using (rephase_curved K (fun _ => (1 : Gain (F := F) (r := r))) (fun _ => 1) hflat g)

/-- Nontrivial evaluation on an actual integral closed triangular flag chain obstructs
triangle contraction, independent of the dimension of the invertible matrix gains. -/
theorem marked_phase_obstructs_triangle_contraction [Nonempty r]
    (H : Edge K → Gain (F := F) (r := r)) (phase : Triangle K → Fˣ)
    (h : Curved K H phase) (z : Triangle K → ℤ) (hz : ∀ e, boundary K z e = 0)
    (hne : evaluate K phase z ≠ 1) : ¬ TriangleSimplyConnected K := by
  intro hc
  obtain ⟨g,hg⟩ := phase_coboundary_of_triangle_contraction K H phase h hc
  apply hne
  rw [hg,coboundary_pairing]
  simp [hz]

end D5.S3.Combinatorics.Probability.Topology.ProjectiveFlagPaths
