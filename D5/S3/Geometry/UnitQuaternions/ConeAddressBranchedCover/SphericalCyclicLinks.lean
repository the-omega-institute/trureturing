/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalCyclicLinks
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Quarter-disk sectors and the angular circle of a cyclic link. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.DevelopingTransport
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingHolonomy
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalOctantGluing
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Quot
import Mathlib.Tactic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Constructions
import Mathlib.Topology.Instances.AddCircle.Real

/-! Quarter-disk sectors and the angular circle of a cyclic link. -/

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment

open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.DevelopingTransport

open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingHolonomy (baseFollow base_link_frame base_link_order_two closed_frames_iff_even
  EvenFrame card_evenFrame)

open Set

abbrev QuarterDisk :=
  {uv : ℝ × ℝ // 0 ≤ uv.1 ∧ 0 ≤ uv.2 ∧ uv.1^2 + uv.2^2 < 1}

private theorem radius_from_three_coordinates (x : Corner → ℝ) :
    isUnit x ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
  unfold isUnit
  simp [Fin.sum_univ_succ]
  constructor <;> intro h <;> linarith

private noncomputable def quarterDiskCoord (uv : QuarterDisk) : Corner → ℝ :=
  ![Real.sqrt (1-uv.val.1^2-uv.val.2^2),uv.val.1,uv.val.2]

private noncomputable def capFromQuarterDisk (uv : QuarterDisk) : CornerCap := by
  let x := quarterDiskCoord uv
  have h : 0 < 1-uv.val.1^2-uv.val.2^2 := by linarith [uv.property.2.2]
  refine ⟨⟨x,⟨?_,?_⟩⟩,?_⟩
  · apply (radius_from_three_coordinates _).2
    change (Real.sqrt (1-uv.val.1^2-uv.val.2^2))^2 + uv.val.1^2 + uv.val.2^2 = 1
    rw [Real.sq_sqrt h.le]
    ring
  · intro k
    fin_cases k
    · exact Real.sqrt_nonneg _
    · exact uv.property.1
    · exact uv.property.2.1
  · exact Real.sqrt_pos.2 h

private def capToQuarterDisk (x : CornerCap) : QuarterDisk := by
  refine ⟨(x.val.val 1,x.val.val 2),x.val.property.2 1,x.val.property.2 2,?_⟩
  have rad := (radius_from_three_coordinates _).1 x.val.property.1
  have pos : 0 < (x.val.val 0)^2 := sq_pos_of_pos x.property
  linarith

/-- A spherical octant near one corner is a closed quadrant inside an open
disk. The two shared arcs are exactly the two coordinate axes of the chart. -/
private noncomputable def one_octant_corner_chart : CornerCap ≃ₜ QuarterDisk where
  toFun := capToQuarterDisk
  invFun := capFromQuarterDisk
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    funext k
    fin_cases k
    · have rad := (radius_from_three_coordinates _).1 x.val.property.1
      change Real.sqrt (1 - x.val.val 1^2 - x.val.val 2^2) = x.val.val 0
      have eq : 1 - x.val.val 1^2 - x.val.val 2^2 = x.val.val 0 ^ 2 := by linarith
      rw [eq,Real.sqrt_sq x.property.le]
    · rfl
    · rfl
  right_inv uv := by
    apply Subtype.ext
    rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((continuous_apply (A := fun _ : Corner => ℝ) 1).comp
      (continuous_subtype_val.comp continuous_subtype_val)).prodMk
      ((continuous_apply (A := fun _ : Corner => ℝ) 2).comp
        (continuous_subtype_val.comp continuous_subtype_val))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have first : Continuous (fun uv : QuarterDisk => uv.val.1) :=
      continuous_fst.comp continuous_subtype_val
    have second : Continuous (fun uv : QuarterDisk => uv.val.2) :=
      continuous_snd.comp continuous_subtype_val
    fin_cases i
    · change Continuous (fun uv : QuarterDisk => Real.sqrt (1-uv.val.1^2-uv.val.2^2))
      exact Real.continuous_sqrt.comp ((continuous_const.sub (first.pow 2)).sub (second.pow 2))
    · exact first
    · exact second

private theorem corner_chart_coordinates (x : CornerCap) :
    (one_octant_corner_chart x).val.1 = x.val.val 1 ∧
      (one_octant_corner_chart x).val.2 = x.val.val 2 :=
  ⟨rfl,rfl⟩

private def baseSector (i : Fin 12) : Fin 6 :=
  ⟨i.val % 6,Nat.mod_lt _ (by decide)⟩

def sphereSector (i : Fin 12) : Fin 4 :=
  ⟨i.val % 4,Nat.mod_lt _ (by decide)⟩

/-- Advancing across a lifted link edge advances both the base and target
link, including at the wraparound. -/
private theorem link_cycle_residues :
    ∀ i : Fin 12,
      baseSector (i+1) = baseSector i + 1 ∧
        sphereSector (i+1) = sphereSector i + 1 := by
  decide +kernel

/-- Each base link interval is hit twice, and each signed target link
interval is hit three times by the actual twelve-sector cycle. -/
theorem link_interval_degrees :
    (∀ i : Fin 6, Fintype.card {j : Fin 12 // baseSector j = i} = 2) ∧
    (∀ i : Fin 4, Fintype.card {j : Fin 12 // sphereSector j = i} = 3) := by
  decide +kernel

theorem base_sector_follows_actual_link :
    ∀ (v : Vertex) (p : Equiv.Perm Corner) (t : Signs) (i : Fin 12),
      (linkChartAt v p t i).map Prod.fst = some (linkFaces v (baseSector i)) := by
  decide +kernel

private theorem sphere_sector_follows_actual_link (v : Vertex) (p : Equiv.Perm Corner) (t : Signs)
    (i : Fin 12) :
    linkTargetSector v p t i =
      linkTargetSector v p t (Fin.castLE (by decide) (sphereSector i)) :=
  target_link_sectors_repeat v p t i

abbrev CapAt (corner : Corner) := {x : PositiveOctant // 0 < x.val corner}

private theorem permuted_octant_radius (p : Equiv.Perm Corner) (x : PositiveOctant) :
    isUnit (fun k => x.val (p k)) :=
  (Equiv.sum_comp p (fun k => x.val k ^ 2)).trans x.property.1

def renameOctant (p : Equiv.Perm Corner) (x : PositiveOctant) : PositiveOctant :=
  ⟨fun k => x.val (p k),⟨permuted_octant_radius p x,fun k => x.property.2 (p k)⟩⟩

theorem rename_octahedron_continuous (p : Equiv.Perm Corner) :
    Continuous (renameOctant p) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact (continuous_apply (A := fun _ : Corner => ℝ) (p i)).comp continuous_subtype_val

private noncomputable def corner_cap_renaming (corner : Corner) (p : Equiv.Perm Corner)
    (place : p 0 = corner) : CapAt corner ≃ₜ CornerCap where
  toFun x := ⟨renameOctant p x.val,by simpa [renameOctant,place] using x.property⟩
  invFun x := ⟨renameOctant p.symm x.val,by simpa [renameOctant,← place] using x.property⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    funext k
    simp [renameOctant]
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    funext k
    simp [renameOctant]
  continuous_toFun := Continuous.subtype_mk ((rename_octahedron_continuous p).comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk ((rename_octahedron_continuous p.symm).comp continuous_subtype_val) _

/-- In any face, either choice of the two transverse coordinate orders gives
a quarter-disk chart, with the two zero coordinates specifying its boundary arcs. -/
noncomputable def arbitrary_corner_chart (corner : Corner) (p : Equiv.Perm Corner)
    (place : p 0 = corner) : CapAt corner ≃ₜ QuarterDisk :=
  (corner_cap_renaming corner p place).trans one_octant_corner_chart

theorem arbitrary_corner_chart_coordinates (corner : Corner) (p : Equiv.Perm Corner)
    (place : p 0 = corner) (x : CapAt corner) :
    let target := arbitrary_corner_chart corner p place x
    target.val.1 = x.val.val (p 1) ∧ target.val.2 = x.val.val (p 2) :=
  ⟨rfl,rfl⟩

abbrev OpenRadius := {r : ℝ // 0 < r ∧ r < 1}
abbrev LinkInterval := {t : ℝ // 0 ≤ t ∧ t ≤ 1}

abbrev PuncturedSmallQuarterDisk :=
  {uv : QuarterDisk // 0 < uv.val.1 + uv.val.2 ∧ uv.val.1 + uv.val.2 < 1}

private noncomputable def quarterToSector (point : PuncturedSmallQuarterDisk) : OpenRadius × LinkInterval := by
  let u := point.val.val.1
  let v := point.val.val.2
  have positive : 0 < u + v := point.property.1
  refine ⟨⟨u+v,point.property⟩,⟨v/(u+v),?_⟩⟩
  constructor
  · exact div_nonneg point.val.property.2.1 positive.le
  · exact (div_le_one positive).2 (by linarith [point.val.property.1])

private def quarterFromSector (coord : OpenRadius × LinkInterval) : PuncturedSmallQuarterDisk := by
  obtain ⟨⟨r,hpr,hir⟩,⟨t,hpt,hit⟩⟩ := coord
  let u := r * (1-t)
  let v := r * t
  have hu : 0 ≤ u := mul_nonneg hpr.le (sub_nonneg.mpr hit)
  have hv : 0 ≤ v := mul_nonneg hpr.le hpt
  have sum : u+v=r := by dsimp [u,v]; ring
  have radius : u^2 + v^2 < 1 := by
    have sq : (u+v)^2 < (1 : ℝ)^2 := by
      rw [sum]
      exact pow_lt_pow_left₀ hir hpr.le (by decide : 2 ≠ 0)
    nlinarith [mul_nonneg hu hv]
  exact ⟨⟨(u,v),hu,hv,radius⟩,by simpa only [sum] using And.intro hpr hir⟩

/-- Removing the center of the small quarter-disk identifies the sector
with the product of its radial interval and its closed angular interval. -/
noncomputable def quarter_sector_coordinates :
    PuncturedSmallQuarterDisk ≃ₜ OpenRadius × LinkInterval where
  toFun := quarterToSector
  invFun := quarterFromSector
  left_inv point := by
    apply Subtype.ext
    apply Subtype.ext
    let u := point.val.val.1
    let v := point.val.val.2
    have ne : u+v ≠ 0 := point.property.1.ne'
    change ((u+v)*(1-v/(u+v)),(u+v)*(v/(u+v))) = (u,v)
    apply Prod.ext <;> dsimp only <;> field_simp; ring
  right_inv := by
    rintro ⟨⟨r,hr⟩,⟨t,ht⟩⟩
    have sum : r*(1-t)+r*t=r := by ring
    apply Prod.ext
    · apply Subtype.ext
      exact sum
    · apply Subtype.ext
      change r*t/(r*(1-t)+r*t)=t
      rw [sum]
      field_simp [hr.1.ne']
  continuous_toFun := by
    have u : Continuous (fun point : PuncturedSmallQuarterDisk => point.val.val.1) :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
    have v : Continuous (fun point : PuncturedSmallQuarterDisk => point.val.val.2) :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact u.add v
    · apply Continuous.subtype_mk
      exact v.div (u.add v) (fun point => point.property.1.ne')
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have rad : Continuous (fun coord : OpenRadius × LinkInterval => coord.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have angle : Continuous (fun coord : OpenRadius × LinkInterval => coord.2.val) :=
      continuous_subtype_val.comp continuous_snd
    exact (rad.mul (continuous_const.sub angle)).prodMk (rad.mul angle)

theorem sector_axes_are_endpoints (point : PuncturedSmallQuarterDisk) :
    let angle := (quarter_sector_coordinates point).2.val
    (angle = 0 ↔ point.val.val.2 = 0) ∧ (angle = 1 ↔ point.val.val.1 = 0) := by
  let u := point.val.val.1
  let v := point.val.val.2
  have ne : u+v ≠ 0 := point.property.1.ne'
  change (v/(u+v)=0 ↔ v=0) ∧ (v/(u+v)=1 ↔ u=0)
  constructor
  · simp [div_eq_zero_iff,ne]
  · rw [div_eq_iff ne]
    constructor <;> intro h <;> linarith

open Set

private instance twelve_positive : Fact (0 < (12 : ℝ)) := ⟨by norm_num⟩

noncomputable def wrapLink (period : ℝ) :
    AddCircle (12 : ℝ) → AddCircle period :=
  AddCircle.liftIco 12 0 ((↑) : ℝ → AddCircle period)

theorem wrap_link_coe (period x : ℝ) (inside : x ∈ Ico (0 : ℝ) 12) :
    wrapLink period (x : AddCircle (12 : ℝ)) = (x : AddCircle period) :=
  AddCircle.liftIco_zero_coe_apply inside

/-- The angular coordinate in the twelve-sector link maps continuously to
any circle whose period divides twelve. -/
private theorem continuous_wrap_link {period : ℝ} {degree : ℕ} (periods : (degree : ℝ)*period = 12) :
    Continuous (wrapLink period) := by
  apply AddCircle.liftIco_zero_continuous
  · symm
    rw [AddCircle.coe_zero]
    exact (AddCircle.coe_eq_zero_iff period).2 ⟨degree,by simpa [zsmul_eq_mul] using periods⟩
  · exact (AddCircle.continuous_mk' period).continuousOn

private theorem period_does_not_change_target (period x : ℝ) (j : ℤ) :
    (↑(x+j*period) : AddCircle period) = (x : AddCircle period) := by
  rw [AddCircle.coe_add]
  have h : (↑(j*period) : AddCircle period) = 0 :=
    (AddCircle.coe_eq_zero_iff period).2 ⟨j,by simp [zsmul_eq_mul]⟩
  rw [h,add_zero]

private theorem angle_representatives_related {period : ℝ} {x r : ℝ}
    (same : (x : AddCircle period) = (r : AddCircle period)) :
    ∃ j : ℤ, x = r + j * period := by
  have eq : (↑(x-r) : AddCircle period) = 0 := by
    rw [AddCircle.coe_sub,same,sub_self]
  obtain ⟨j,hj⟩ := (AddCircle.coe_eq_zero_iff period).1 eq
  refine ⟨j,?_⟩
  rw [zsmul_eq_mul] at hj
  linarith

private theorem shifted_angle_bounds {period : ℝ} {degree : ℕ} (positive : 0 < period)
    (periods : (degree : ℝ)*period = 12) {r : ℝ} (hr : r ∈ Ico 0 period)
    (j : Fin degree) : r + (j.val : ℝ) * period ∈ Ico (0 : ℝ) 12 := by
  refine ⟨add_nonneg hr.1 (mul_nonneg (Nat.cast_nonneg _) positive.le),?_⟩
  have index : (j.val : ℝ)+1 ≤ degree := by
    exact_mod_cast j.isLt
  have le : ((j.val : ℝ)+1)*period ≤ 12 := by
    rw [← periods]
    exact mul_le_mul_of_nonneg_right index positive.le
  linarith [hr.2]

/-- Every angle, including a seam angle, has exactly the stated number of
distinct preimages under the wrapping map of the twelve-sector link. -/
private theorem wrap_link_exact_degree {period : ℝ} {degree : ℕ} (positive : 0 < period)
    (periods : (degree : ℝ)*period = 12) (target : AddCircle period) :
    Nonempty (Fin degree ≃ {point : AddCircle (12 : ℝ) // wrapLink period point = target}) := by
  let _ : Fact (0 < period) := ⟨positive⟩
  obtain ⟨r,hr,at_r⟩ := AddCircle.eq_coe_Ico target
  let fromIndex (j : Fin degree) :
      {point : AddCircle (12 : ℝ) // wrapLink period point = target} :=
    ⟨(r + (j.val : ℝ)*period : ℝ),by
      rw [wrap_link_coe period _ (shifted_angle_bounds positive periods hr j)]
      have h := period_does_not_change_target period r (j.val : ℤ)
      simpa only [Int.cast_natCast, at_r] using h⟩
  refine ⟨Equiv.ofBijective fromIndex ⟨?_,?_⟩⟩
  · intro i j same
    have hi : r + (i.val : ℝ)*period ∈ Ico (0 : ℝ) (0+12) := by
      simpa only [zero_add] using shifted_angle_bounds positive periods hr i
    have hj : r + (j.val : ℝ)*period ∈ Ico (0 : ℝ) (0+12) := by
      simpa only [zero_add] using shifted_angle_bounds positive periods hr j
    have h := (AddCircle.coe_eq_coe_iff_of_mem_Ico hi hj).1 (congrArg Subtype.val same)
    apply Fin.ext
    exact_mod_cast (mul_right_cancel₀ positive.ne' (add_left_cancel h))
  · rintro ⟨point,at_point⟩
    obtain ⟨x,hx,repr⟩ := AddCircle.eq_coe_Ico point
    have same : (x : AddCircle period) = (r : AddCircle period) := by
      rw [← wrap_link_coe period x hx,repr,at_point,at_r]
    obtain ⟨i,hi⟩ := angle_representatives_related same
    have lower : 0 ≤ i := by
      by_contra! h
      have im : (i : ℝ) ≤ -1 := by exact_mod_cast (show i ≤ -1 by omega)
      have imul := mul_le_mul_of_nonneg_right im positive.le
      linarith [hx.1,hr.2]
    have upper : i < (degree : ℤ) := by
      by_contra! h
      have im : (degree : ℝ) ≤ (i : ℝ) := by exact_mod_cast h
      have imul := mul_le_mul_of_nonneg_right im positive.le
      linarith [hx.2,hr.1]
    let j : Fin degree := ⟨i.toNat,by omega⟩
    refine ⟨j,Subtype.ext ?_⟩
    change (↑(r + (i.toNat : ℝ)*period) : AddCircle (12 : ℝ)) = point
    rw [← Int.cast_natCast,Int.toNat_of_nonneg lower,← hi,repr]

private theorem wrapped_base_link_degree (target : AddCircle (6 : ℝ)) :
    Nonempty (Fin 2 ≃ {point : AddCircle (12 : ℝ) // wrapLink 6 point = target}) :=
  wrap_link_exact_degree (by norm_num) (by norm_num) target

private theorem wrapped_sphere_link_degree (target : AddCircle (4 : ℝ)) :
    Nonempty (Fin 3 ≃ {point : AddCircle (12 : ℝ) // wrapLink 4 point = target}) :=
  wrap_link_exact_degree (by norm_num) (by norm_num) target

abbrev LinkSectorPoint (n : ℕ) := Σ _ : Fin n, LinkInterval

def linkStart : LinkInterval := ⟨0,le_rfl,zero_le_one⟩
def linkFinish : LinkInterval := ⟨1,zero_le_one,le_rfl⟩

def linkSucc {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val+1)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

inductive JoinLinkEnds (n : ℕ) :
    LinkSectorPoint n → LinkSectorPoint n → Prop
  | next (i : Fin n) : JoinLinkEnds n ⟨i,linkFinish⟩ ⟨linkSucc i,linkStart⟩

private def realLinkAngle (n : ℕ) (x : LinkSectorPoint n) : ℝ :=
  (x.1.val : ℝ) + x.2.val

private theorem realLinkAngle_bounds (n : ℕ) (x : LinkSectorPoint n) :
    realLinkAngle n x ∈ Icc (0 : ℝ) n := by
  refine ⟨add_nonneg (Nat.cast_nonneg _) x.2.property.1,?_⟩
  have hi : (x.1.val : ℝ) + 1 ≤ n := by exact_mod_cast x.1.isLt
  unfold realLinkAngle
  linarith [x.2.property.2]

private theorem joined_angles_agree {n : ℕ} {x y : LinkSectorPoint n} (h : JoinLinkEnds n x y) :
    (realLinkAngle n x : AddCircle (n : ℝ)) = (realLinkAngle n y : AddCircle (n : ℝ)) := by
  cases h with
  | next i =>
    change (↑((i.val : ℝ)+1) : AddCircle (n : ℝ)) = ↑(((i.val+1)%n : ℕ) + (0 : ℝ))
    rw [add_zero]
    by_cases inside : i.val+1 < n
    · rw [Nat.mod_eq_of_lt inside,Nat.cast_add,Nat.cast_one]
    · have le : i.val + 1 = n := by omega
      have cast : (i.val : ℝ)+1 = n := by exact_mod_cast le
      rw [cast,le,Nat.mod_self,Nat.cast_zero,AddCircle.coe_period,AddCircle.coe_zero]

private def quotientLinkAngle (n : ℕ) : Quot (JoinLinkEnds n) → AddCircle (n : ℝ) :=
  Quot.lift (fun x => (realLinkAngle n x : AddCircle (n : ℝ))) (fun _ _ => joined_angles_agree)

private theorem continuous_quotient_link_angle (n : ℕ) : Continuous (quotientLinkAngle n) := by
  unfold quotientLinkAngle
  apply continuous_quot_lift
  apply (AddCircle.continuous_mk' (n : ℝ)).comp
  apply continuous_sigma
  intro i
  change Continuous (fun a : LinkInterval => (i.val : ℝ)+a.val)
  exact continuous_const.add continuous_subtype_val

private theorem quotient_link_angle_surjective {n : ℕ} (positive : 0 < n) :
    Function.Surjective (quotientLinkAngle n) := by
  let _ : Fact (0 < (n : ℝ)) := ⟨by exact_mod_cast positive⟩
  intro target
  obtain ⟨r,hr,at_r⟩ := AddCircle.eq_coe_Ico target
  have index : ⌊r⌋₊ < n := (Nat.floor_lt hr.1).2 hr.2
  let i : Fin n := ⟨⌊r⌋₊,index⟩
  have lower : (i.val : ℝ) ≤ r := Nat.floor_le hr.1
  have upper : r < (i.val : ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨Quot.mk _ ⟨i,⟨r-i.val,sub_nonneg.mpr lower,by linarith⟩⟩,?_⟩
  change (↑((i.val : ℝ)+(r-i.val)) : AddCircle (n : ℝ)) = target
  rw [show (i.val : ℝ)+(r-i.val)=r by ring,at_r]

theorem normalize_link_endpoint {n : ℕ} (point : LinkSectorPoint n) :
    ∃ normal : LinkSectorPoint n, normal.2.val < 1 ∧
      Quot.mk (JoinLinkEnds n) point = Quot.mk (JoinLinkEnds n) normal := by
  obtain ⟨i,t⟩ := point
  by_cases boundary : t.val = 1
  · have eq : t = linkFinish := Subtype.ext boundary
    subst t
    exact ⟨⟨linkSucc i,linkStart⟩,zero_lt_one,Quot.sound (JoinLinkEnds.next i)⟩
  · exact ⟨⟨i,t⟩,lt_of_le_of_ne t.property.2 boundary,rfl⟩

private theorem normalized_angle_mem {n : ℕ} (point : LinkSectorPoint n)
    (openEnd : point.2.val < 1) :
    realLinkAngle n point ∈ Ico (0 : ℝ) (0+(n : ℝ)) := by
  refine ⟨(realLinkAngle_bounds n point).1,?_⟩
  have hi : (point.1.val : ℝ)+1 ≤ n := by exact_mod_cast point.1.isLt
  unfold realLinkAngle
  linarith

private theorem normalized_sector_index {n : ℕ} (point : LinkSectorPoint n)
    (openEnd : point.2.val < 1) :
    ⌊realLinkAngle n point⌋₊ = point.1.val := by
  apply Nat.floor_eq_on_Ico
  refine ⟨?_,?_⟩
  · unfold realLinkAngle
    linarith [point.2.property.1]
  · unfold realLinkAngle
    linarith

private theorem quotient_link_angle_injective {n : ℕ} (positive : 0 < n) :
    Function.Injective (quotientLinkAngle n) := by
  let _ : Fact (0 < (n : ℝ)) := ⟨by exact_mod_cast positive⟩
  intro x y same
  induction x using Quot.inductionOn with
  | _ a =>
    induction y using Quot.inductionOn with
    | _ b =>
      obtain ⟨c,hc,ac⟩ := normalize_link_endpoint a
      obtain ⟨d,hd,bd⟩ := normalize_link_endpoint b
      rw [ac,bd] at same ⊢
      change (realLinkAngle n c : AddCircle (n : ℝ)) = realLinkAngle n d at same
      have sameReal := (AddCircle.coe_eq_coe_iff_of_mem_Ico
        (normalized_angle_mem c hc) (normalized_angle_mem d hd)).1 same
      have first := (normalized_sector_index c hc).symm.trans
        ((congrArg Nat.floor sameReal).trans (normalized_sector_index d hd))
      obtain ⟨i,u⟩ := c
      obtain ⟨j,v⟩ := d
      have eqIJ : i = j := Fin.ext first
      subst j
      have eqUV : u = v := by
        apply Subtype.ext
        exact add_left_cancel sameReal
      subst v
      rfl

/-- Gluing the successive endpoints of the link intervals produces a circle
with the indicated period. This uses the actual quotient topology. -/
noncomputable def glued_link_circle_homeomorphism {n : ℕ} (positive : 0 < n) :
    Quot (JoinLinkEnds n) ≃ₜ AddCircle (n : ℝ) := by
  let _ : CompactSpace LinkInterval := compactSpace_Icc (0 : ℝ) 1
  let continuousAngle := continuous_quotient_link_angle n
  exact (Equiv.ofBijective _ ⟨quotient_link_angle_injective positive,
    quotient_link_angle_surjective positive⟩).toHomeomorphOfContinuousClosed
      continuousAngle continuousAngle.isClosedMap

theorem glued_link_circle_coordinates {n : ℕ} (positive : 0 < n) (i : Fin n) (t : LinkInterval) :
    glued_link_circle_homeomorphism positive (Quot.mk (JoinLinkEnds n) ⟨i,t⟩) =
      (↑((i.val : ℝ)+t.val) : AddCircle (n : ℝ)) := rfl

private def linkResidue {n : ℕ} (positive : 0 < n) (i : Fin 12) : Fin n :=
  ⟨i.val % n,Nat.mod_lt _ positive⟩

private theorem reduction_preserves_successor {n : ℕ} (positive : 0 < n) (divides : n ∣ 12)
    (i : Fin 12) :
    linkResidue positive (linkSucc i) = linkSucc (linkResidue positive i) := by
  apply Fin.ext
  change (i.val+1)%12%n = (i.val%n+1)%n
  rw [Nat.mod_mod_of_dvd _ divides, Nat.mod_add_mod]

private def residueLinkMap {n : ℕ} (positive : 0 < n) (divides : n ∣ 12) :
    Quot (JoinLinkEnds 12) → Quot (JoinLinkEnds n) :=
  Quot.map (fun x => ⟨linkResidue positive x.1,x.2⟩) (by
    intro x y side
    cases side with
    | next i =>
      change JoinLinkEnds n ⟨linkResidue positive i,linkFinish⟩
        ⟨linkResidue positive (linkSucc i),linkStart⟩
      rw [reduction_preserves_successor positive divides]
      exact JoinLinkEnds.next _)

/-- Reducing the actual sector number and keeping its angular coordinate
agrees with the continuous wrapping map through the two glued link charts. -/
theorem exact_link_map_commutes {n degree : ℕ} (positive : 0 < n) (factor : degree*n = 12)
    (point : Quot (JoinLinkEnds 12)) :
    let divides : n ∣ 12 := ⟨degree,by simpa [Nat.mul_comm] using factor.symm⟩
    quotientLinkAngle n (residueLinkMap positive divides point) =
      wrapLink n (quotientLinkAngle 12 point) := by
  dsimp only
  induction point using Quot.inductionOn with
  | _ represented =>
    obtain ⟨normal,below,eq⟩ := normalize_link_endpoint represented
    rw [eq]
    let t := normal.2.val
    let i := normal.1.val
    have bounds : (i : ℝ)+t ∈ Ico (0 : ℝ) 12 := by
      simpa only [realLinkAngle,zero_add,Nat.cast_ofNat,i,t] using normalized_angle_mem normal below
    change (↑(((i%n : ℕ) : ℝ)+t) : AddCircle (n : ℝ)) =
      wrapLink n (↑((i : ℝ)+t) : AddCircle (12 : ℝ))
    rw [wrap_link_coe n _ bounds]
    have h := period_does_not_change_target (n : ℝ) (((i%n : ℕ) : ℝ)+t) ((i/n : ℕ) : ℤ)
    have index : (i : ℝ) = ↑(i%n) + (↑(i/n) : ℝ)*(n : ℝ) := by
      exact_mod_cast (by rw [Nat.mul_comm,Nat.mod_add_div] : i = i%n+(i/n)*n)
    conv_rhs => rw [index]
    rw [show (↑(i%n) + (↑(i/n) : ℝ)*(n : ℝ)) + t =
      ↑(i%n)+t+(↑(i/n) : ℝ)*(n : ℝ) by ring]
    simpa only [Int.cast_natCast] using h.symm

private def RadialSide (n : ℕ) (x y : OpenRadius × LinkSectorPoint n) : Prop :=
  x.1 = y.1 ∧ JoinLinkEnds n x.2 y.2

private def radiusAndLink (n : ℕ) :
    Quot (RadialSide n) → OpenRadius × Quot (JoinLinkEnds n) :=
  Quot.lift (fun x => (x.1,Quot.mk (JoinLinkEnds n) x.2)) (by
    intro x y h
    exact Prod.ext h.1 (Quot.sound h.2))

private def glueAtRadius (n : ℕ) (r : OpenRadius) :
    Quot (JoinLinkEnds n) → Quot (RadialSide n) :=
  Quot.lift (fun x => Quot.mk (RadialSide n) (r,x)) (by
    intro a b h
    exact Quot.sound ⟨rfl,h⟩)

private noncomputable def radialLinkEquiv (n : ℕ) :
    Quot (RadialSide n) ≃ OpenRadius × Quot (JoinLinkEnds n) where
  toFun := radiusAndLink n
  invFun p := glueAtRadius n p.1 p.2
  left_inv := by
    intro x
    induction x using Quot.inductionOn with | _ a => rfl
  right_inv := by
    rintro ⟨r,x⟩
    induction x using Quot.inductionOn with | _ a => rfl

private instance openRadiusLocallyCompact : LocallyCompactSpace OpenRadius := by
  change LocallyCompactSpace (Ioo (0 : ℝ) 1)
  exact isOpen_Ioo.locallyCompactSpace

private noncomputable def radialLinkHomeomorph (n : ℕ) :
    Quot (RadialSide n) ≃ₜ OpenRadius × Quot (JoinLinkEnds n) where
  toEquiv := radialLinkEquiv n
  continuous_toFun := by
    change Continuous (radiusAndLink n)
    apply continuous_quot_lift
    exact continuous_fst.prodMk (continuous_quot_mk.comp continuous_snd)
  continuous_invFun := by
    apply (isQuotientMap_quot_mk (r := JoinLinkEnds n)).continuous_lift_prod_right
    change Continuous (Quot.mk (RadialSide n))
    exact continuous_quot_mk

/-- Gluing the punctured sectors pairs their angular intervals at equal radius.
The resulting cylinder has the product topology of an open radius and a circle. -/
private noncomputable def radial_link_cylinder {n : ℕ} (positive : 0 < n) :
    Quot (RadialSide n) ≃ₜ OpenRadius × AddCircle (n : ℝ) :=
  (radialLinkHomeomorph n).trans
    (Homeomorph.prodCongr (Homeomorph.refl _) (glued_link_circle_homeomorphism positive))

private theorem radial_link_cylinder_coordinates {n : ℕ} (positive : 0 < n)
    (r : OpenRadius) (i : Fin n) (theta : LinkInterval) :
    radial_link_cylinder positive (Quot.mk (RadialSide n) (r,⟨i,theta⟩)) =
      (r,(↑((i.val : ℝ)+theta.val) : AddCircle (n : ℝ))) := rfl

private def residueRadialMap {n : ℕ} (positive : 0 < n) (divides : n ∣ 12) :
    Quot (RadialSide 12) → Quot (RadialSide n) :=
  Quot.map (fun x => (x.1,⟨linkResidue positive x.2.1,x.2.2⟩)) (by
    rintro ⟨rx,x⟩ ⟨ry,y⟩ ⟨same,side⟩
    refine ⟨same,?_⟩
    cases side with
    | next i =>
      change JoinLinkEnds n ⟨linkResidue positive i,linkFinish⟩
        ⟨linkResidue positive (linkSucc i),linkStart⟩
      rw [reduction_preserves_successor positive divides]
      exact JoinLinkEnds.next _)

private theorem radial_maps_residue {n : ℕ} (positive : 0 < n) (divides : n ∣ 12)
    (point : Quot (RadialSide 12)) :
    radiusAndLink n (residueRadialMap positive divides point) =
      Prod.map id (residueLinkMap positive divides) (radiusAndLink 12 point) := by
  induction point using Quot.inductionOn with | _ a => rfl

/-- In the punctured sector model, the lifted map keeps the radial coordinate
and reduces the continuous angular coordinate by the target period. -/
private theorem radial_map_under_cylinders {n degree : ℕ} (positive : 0 < n) (factor : degree*n = 12)
    (point : Quot (RadialSide 12)) :
    let divides : n ∣ 12 := ⟨degree,by simpa only [Nat.mul_comm] using factor.symm⟩
    radial_link_cylinder positive (residueRadialMap positive divides point) =
      Prod.map id (wrapLink n) (radial_link_cylinder (by decide : 0 < 12) point) := by
  dsimp only
  change Prod.map id (quotientLinkAngle n)
      (radiusAndLink n (residueRadialMap _ _ point)) =
    Prod.map id (wrapLink n) (Prod.map id (quotientLinkAngle 12) (radiusAndLink 12 point))
  rw [radial_maps_residue]
  exact Prod.ext rfl (exact_link_map_commutes positive factor (radiusAndLink 12 point).2)

private def constant_radius_fiber {X Y : Type*} (f : X → Y) (q : OpenRadius × Y) :
    {x : OpenRadius × X // Prod.map id f x = q} ≃ {x : X // f x = q.2} where
  toFun x := ⟨x.val.2,congrArg Prod.snd x.property⟩
  invFun x := ⟨(q.1,x.val),Prod.ext rfl x.property⟩
  left_inv x := by
    apply Subtype.ext
    exact Prod.ext (congrArg Prod.fst x.property).symm rfl
  right_inv x := rfl

/-- The punctured continuous local models have two sheets over the bottle link
and three over the sphere link, at every target radius and angle. -/
private theorem radial_sector_exact_degree {n degree : ℕ} (positive : 0 < n) (factor : degree*n = 12)
    (target : Quot (RadialSide n)) :
    let divides : n ∣ 12 := ⟨degree,by simpa only [Nat.mul_comm] using factor.symm⟩
    Nonempty (Fin degree ≃
      {point : Quot (RadialSide 12) // residueRadialMap positive divides point = target}) := by
  dsimp only
  let H := radial_link_cylinder (by decide : 0 < 12)
  let K := radial_link_cylinder positive
  have casts : (degree : ℝ)*(n : ℝ) = 12 := by exact_mod_cast factor
  obtain ⟨angles⟩ := wrap_link_exact_degree (by exact_mod_cast positive) casts (K target).2
  refine ⟨angles.trans ((constant_radius_fiber (wrapLink n) (K target)).symm.trans ?_)⟩
  exact (H.toEquiv.subtypeEquiv fun point => by
    have commutes : K (residueRadialMap positive _ point) = Prod.map id (wrapLink n) (H point) :=
      radial_map_under_cylinders positive factor point
    change residueRadialMap positive _ point = target ↔ Prod.map id (wrapLink n) (H point) = K target
    rw [← commutes,K.injective.eq_iff]).symm

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment
