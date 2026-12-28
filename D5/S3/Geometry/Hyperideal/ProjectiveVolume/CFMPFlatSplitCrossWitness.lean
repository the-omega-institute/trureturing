/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPFlatSplitCrossWitness
   generality: G
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPFlatSplitCrossWitness
   mirror-E: none(waiver:exact-split-cosine-sign)
   anchors: []
   utility: none
   digest: Exact original-cosine numerator positivity forbids split opposite flat packets under adjacent cross witnesses. -/
import D5.S3.Geometry.Hyperideal.CFMPAnisotropicAngleCorners
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPFlatSplitCrossWitness
open D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface
open D5.S3.Geometry.Hyperideal.CFMPAnisotropicAngleCorners

/-- The actual numerator is positive whenever the two cross products
dominate the target-opposite product. This excludes a π-angle. -/
theorem cross_numerator_positive (r a b o c d : ℝ)
    (hr : 0<r) (ha : 0<a) (hb : 0<b) (ho : 0<o)
    (hc : 0<c) (hd : 0<d) (hcross : r*o≤a*c+b*d) :
    0<N r a b o c d := by
  unfold N
  have hp := mul_pos ha hb
  have hq := mul_pos hc hd
  have hx := mul_nonneg hr.le (sub_nonneg.mpr hcross)
  nlinarith only [hp,hq,hx,ho]

/-- In the two-label case, a mixed pair of adjacent lengths provides the
cross inequality. If both cross pairs are homogeneous but use different
labels, the same conclusion is AMGM. -/
theorem mixed_two_label_cross (r o a b c d : ℝ)
    (hr : 0<r) (ho : 0<o)
    (ha : a=r ∨ a=o) (hb : b=r ∨ b=o)
    (hc : c=r ∨ c=o) (hd : d=r ∨ d=o)
    (hasR : a=r ∨ b=r ∨ c=r ∨ d=r)
    (hasO : a=o ∨ b=o ∨ c=o ∨ d=o) :
    r*o ≤ a*c+b*d := by
  have hp := mul_pos hr ho
  have hrr := sq_nonneg r
  have hoo := sq_nonneg o
  have hdiff := sq_nonneg (r-o)
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl
  all_goals
    simp at hasR hasO
  all_goals
    first
    | nlinarith only [hp,hrr,hoo,hdiff]
    | subst o; nlinarith [hrr]
    | subst r; nlinarith [hoo]

/-- Exact raw cosine positivity for arbitrary positive hyperideal length
coordinates under the cross witness. -/
theorem cross_raw_cos_positive (r a b o c d : ℝ)
    (hr : 1<r) (ha : 1<a) (hb : 1<b) (ho : 1<o)
    (hc : 1<c) (hd : 1<d) (hcross : r*o≤a*c+b*d) :
    0<rawCos r a b o c d := by
  obtain ⟨⟨h1,h2⟩,_⟩ := original_cosine_interface r a b o c d hr ha hb ho hc hd
  unfold rawCos
  exact div_pos (cross_numerator_positive r a b o c d (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hcross)
    (Real.sqrt_pos.mpr (mul_pos h1 h2))

/-- Any distinct-owner target/opposite edge in a genuinely two-label cell
with both labels among the remaining four cannot carry the π value of an
extended flat packet. The positivity is stronger than excluding −1. -/
theorem mixed_two_label_no_pi (r o a b c d : ℝ)
    (hr : 1<r) (ho : 1<o)
    (ha : a=r ∨ a=o) (hb : b=r ∨ b=o)
    (hc : c=r ∨ c=o) (hd : d=r ∨ d=o)
    (hasR : a=r ∨ b=r ∨ c=r ∨ d=r)
    (hasO : a=o ∨ b=o ∨ c=o ∨ d=o) :
    0<rawCos r a b o c d := by
  have hA : 1<a := ha.elim (fun h => h.symm ▸ hr) (fun h => h.symm ▸ ho)
  have hB : 1<b := hb.elim (fun h => h.symm ▸ hr) (fun h => h.symm ▸ ho)
  have hC : 1<c := hc.elim (fun h => h.symm ▸ hr) (fun h => h.symm ▸ ho)
  have hD : 1<d := hd.elim (fun h => h.symm ▸ hr) (fun h => h.symm ▸ ho)
  exact cross_raw_cos_positive r a b o c d hr hA hB ho hC hD
    (mixed_two_label_cross r o a b c d (by linarith) (by linarith)
      ha hb hc hd hasR hasO)


/-- Exact original cosine on the five-identical-length chart, reading one
majority edge opposite the singleton. -/
theorem singleton_raw_formula (x y : ℝ) (hx : 1<x) :
    rawCos x x x y x x = (2*x^2-(x-1)*y)/(x-1+2*x^2) := by
  have hD : 0<D1 x x x := by
    unfold D1
    nlinarith [sq_nonneg (x-1),mul_nonneg (sq_nonneg x) (show 0≤x by linarith)]
  have hDD : D2 x x x = D1 x x x := by unfold D1 D2; ring
  have hroot : Real.sqrt (D1 x x x*D2 x x x)=D1 x x x := by
    rw [hDD,Real.sqrt_mul_self hD.le]
  unfold rawCos
  rw [hroot]
  have hx2 : x-1+2*x^2≠0 := by nlinarith [sq_nonneg x]
  apply (div_eq_div_iff hD.ne' hx2).2
  unfold N D1
  ring

/-- The exact boundary is attained at majority cosh 2 and singleton cosh
17. The lower bound 17 is sharp across arbitrary majority lengths >1. -/
theorem singleton_pi_iff (x y : ℝ) (hx : 1<x) :
    rawCos x x x y x x ≤ -1 ↔ 4*x^2+x-1≤(x-1)*y := by
  rw [singleton_raw_formula x y hx,div_le_iff₀ (show 0<x-1+2*x^2 by nlinarith [sq_nonneg x])]
  constructor <;> intro h <;> linarith

theorem singleton_pi_lower (x y : ℝ) (hx : 1<x)
    (h : rawCos x x x y x x≤ -1) : 17≤y := by
  have hh := (singleton_pi_iff x y hx).mp h
  have hp : 0<x-1 := by linarith
  have hxy : (x-1)*17≤(x-1)*y := by
    nlinarith [sq_nonneg (x-2)]
  exact le_of_mul_le_mul_left hxy hp

theorem singleton_pi_sharp : rawCos 2 2 2 17 2 2 = -1 := by
  rw [singleton_raw_formula 2 17 (by norm_num)]
  norm_num


end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPFlatSplitCrossWitness
