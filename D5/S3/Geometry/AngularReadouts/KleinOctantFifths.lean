/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantFifths
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantFifths
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For arbitrary vertex-color observations in the two-coloring link, rational and integral linear witnesses sharing zeros are equivalent to compatible bounded witnesses on the fifths grid. The compression preserves every requested vertex winner. -/
import D5.S3.Geometry.AngularReadouts.ColorFaceFifths
import D5.S3.Geometry.AngularReadouts.KleinOctantThirdsSupport

namespace D5.S3.Geometry.AngularReadouts.KleinOctantFifths
open KleinOctantThirdsLink
open KleinOctantIntegralLink (linear)
open ColorFaceFifths (Face grade weights Box)
set_option autoImplicit false

abbrev Query := Vertex → Color → Prop
def FreeModel (Q : Query) := ∃ (a : Fin 107 → ℚ) (z : Fin 107 → ℤ),
  linear rows a ∧ linear rows z ∧ (∀ i, 0≤a i) ∧ (∀ i, a i=0 → z i=0) ∧
  ∀ v k, Q v k → a (coord v k)=1
def Grid (n : ℕ) (Q : Query) := ∃ w : Fin 107 → ℤ × ℤ,
  (∀ i, Box n (w i)) ∧ (∀ c, w (rows c 0)+w (rows c 1)+w (rows c 2)=((n : ℤ),1)) ∧
  ∀ v k, Q v k → w (coord v k)=((n : ℤ),1)

def Accepts (Q : Query) (f : Vertex → Face) :=
  (∀ v k, Q v k → grade (f v) k=.unit) ∧ ∀ e,
    ColorFaceFifths.admissible (grade (f (forbid e).1) (forbid e).2.2) (grade (f (forbid e).2.1) (forbid e).2.2)

theorem to_faces {Q : Query} (model : FreeModel Q) : ∃ f, Accepts Q f := by
  classical
  obtain ⟨a,z,ha,hz,pos,zero,pins⟩ := model
  have atVertex {R : Type} [CommRing R] {p : Fin 107 → R} (ok : linear rows p) (v : Vertex) :
      p (coord v 0)+p (coord v 1)+p (coord v 2)=1 := by simpa [rows,vertexRow] using ok (vertexRow v)
  have atEdge {R : Type} [CommRing R] {p : Fin 107 → R} (ok : linear rows p) (e : Edge) :
      p (coord (forbid e).1 (forbid e).2.2)+p (coord (forbid e).2.1 (forbid e).2.2)+p (slack e)=1 := by
    simpa [rows,edgeRow] using ok (edgeRow e)
  choose f fits using fun v => ColorFaceFifths.choose_face (fun k => a (coord v k)) (fun k => z (coord v k))
    (fun _ => pos _) (atVertex ha v) (atVertex hz v) (fun _ => zero _)
  exact ⟨f,fun v k h => ColorFaceFifths.preserves_unit (fits v k) (pins v k h),fun e =>
    ColorFaceFifths.clash (fits _ _) (fits _ _) (atEdge ha e) (pos _) (atEdge hz e) (zero _)⟩

theorem from_faces {Q : Query} {f : Vertex → Face} (ok : Accepts Q f) : Grid 5 Q := by
  let g (v : Vertex) (k : Color) := weights (grade (f v) k)
  let s (e : Edge) := ((5,1) : ℤ × ℤ)-g (forbid e).1 (forbid e).2.2-g (forbid e).2.1 (forbid e).2.2
  refine ⟨pack g s,?_,?_,?_⟩
  · intro x
    obtain ⟨i|e,rfl⟩ := (@finSumFinEquiv 36 71).surjective x
    · obtain ⟨⟨v,k⟩,rfl⟩ := (@finProdFinEquiv 12 3).surjective i
      change Box 5 (pack g s (coord v k))
      rw [read_coord]; exact ColorFaceFifths.bounded _
    · change Box 5 (pack g s (slack e))
      rw [read_slack]; exact ColorFaceFifths.edge_box _ _ (ok.2 e)
  · intro c
    obtain ⟨v|e,rfl⟩ := (@finSumFinEquiv 12 71).surjective c
    · simpa [rows,g] using ColorFaceFifths.total (f v)
    · simp [rows,s]
  · intro v k h
    rw [read_coord]; change weights (grade (f v) k)=(5,1)
    rw [ok.1 v k h]; rfl

theorem of_grid {n : ℕ} (hn : 0<n) {Q : Query} (h : Grid n Q) : FreeModel Q := by
  obtain ⟨w,box,eqs,pins⟩ := h
  have npos : (0 : ℚ)<n := by exact_mod_cast hn
  refine ⟨fun i => ((w i).1 : ℚ)/n,fun i => (w i).2,?_,?_,?_,?_,?_⟩
  · intro c
    have e : (w (rows c 0)).1+(w (rows c 1)).1+(w (rows c 2)).1=(n : ℤ) := congrArg Prod.fst (eqs c)
    have eq := congrArg (fun t : ℤ => (t : ℚ)) e
    push_cast at eq
    change ((w (rows c 0)).1 : ℚ)/n+((w (rows c 1)).1 : ℚ)/n+((w (rows c 2)).1 : ℚ)/n=1
    rw [←add_div,←add_div,eq,div_self (ne_of_gt npos)]
  · intro c; exact congrArg Prod.snd (eqs c)
  · intro i; exact div_nonneg (by exact_mod_cast (box i).1) npos.le
  · intro i hi
    apply (box i).2.2.2.2.1
    have q : ((w i).1 : ℚ)=0 := (div_eq_zero_iff.mp hi).resolve_right (ne_of_gt npos)
    exact_mod_cast q
  · intro v k hq; dsimp only; rw [pins v k hq]; simp [ne_of_gt npos]

theorem denominator_five (Q : Query) : FreeModel Q ↔ Grid 5 Q :=
  ⟨fun h => (to_faces h).elim (fun _ f => from_faces f),of_grid (by decide)⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantFifths
