/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/DevelopedChartSaturation
   generality: G
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/DevelopedChartSaturation
   mirror-E: none(waiver:saturated-developed-chart)
   anchors: []
   utility: none
   digest: Equal local quotient fibers yield an ambient open developed chart. -/
import Mathlib.Topology.Constructions
import Mathlib.Topology.Homeomorph.Lemmas

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.DevelopedChartSaturation
open Set Topology
noncomputable section

private theorem image_open_of_saturated {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (q : X → Z) (hq : IsQuotientMap q) (W : Set X)
    (hopen : IsOpen W) (sat : ∀ x y, q x = q y → y ∈ W → x ∈ W) :
    IsOpen (q '' W) := by
  have he : q ⁻¹' (q '' W) = W := by
    ext x
    constructor
    · rintro ⟨y,hy,hxy⟩
      exact sat x y hxy.symm hy
    · intro hx
      exact ⟨x,hx,rfl⟩
  exact hq.isCoinducing.isOpen_preimage.mp (he.symm ▸ hopen)

/-- Two quotient presentations of the same local fibers yield a genuine
homeomorphism on an open saturated region of the original quotient.
No globally Hausdorff ambient quotient is assumed. -/
theorem saturated_development_homeo {X Z Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] [TopologicalSpace Y]
    (q : X → Z) (hq : IsQuotientMap q) (W : Set X) (hopen : IsOpen W)
    (sat : ∀ x y, q x = q y → y ∈ W → x ∈ W)
    (d : q ⁻¹' (q '' W) → Y) (hd : IsQuotientMap d)
    (fibers : ∀ x y : q ⁻¹' (q '' W), d x = d y ↔ q x.val = q y.val) :
    IsOpen (q '' W) ∧ Nonempty ((q '' W) ≃ₜ Y) := by
  classical
  have hs := image_open_of_saturated q hq W hopen sat
  let r : q ⁻¹' (q '' W) → (q '' W) := (q '' W).restrictPreimage q
  have hr : IsQuotientMap r := hq.restrictPreimage_isOpen hs
  let e : (q '' W) → Y := fun z => d (Classical.choose (hr.surjective z))
  have er (x : q ⁻¹' (q '' W)) : e (r x) = d x := by
    apply (fibers _ _).2
    exact congrArg Subtype.val (Classical.choose_spec (hr.surjective (r x)))
  have ei : Function.Injective e := by
    intro z w h
    obtain ⟨x,rfl⟩ := hr.surjective z
    obtain ⟨y,rfl⟩ := hr.surjective w
    apply Subtype.ext
    exact (fibers x y).1 (by calc d x = e (r x) := (er x).symm
                               _ = e (r y) := h
                               _ = d y := er y)
  have es : Function.Surjective e := by
    intro y
    obtain ⟨x,rfl⟩ := hd.surjective y
    exact ⟨r x,er x⟩
  let E := Equiv.ofBijective e ⟨ei,es⟩
  have ce : Continuous e := hr.continuous_iff.mpr (by
    have he : e ∘ r = d := funext er
    rw [he]
    exact hd.continuous)
  refine ⟨hs,⟨{toEquiv := E, continuous_toFun := ce, continuous_invFun := ?_}⟩⟩
  apply hd.continuous_iff.mpr
  have hcomp : E.symm ∘ d = r := by
    funext x
    change E.symm (d x) = r x
    rw [← er x]
    exact E.symm_apply_apply (r x)
  change Continuous (E.symm ∘ d)
  rw [hcomp]
  exact hr.continuous

#print axioms saturated_development_homeo
end
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.DevelopedChartSaturation
