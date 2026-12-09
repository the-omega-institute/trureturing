/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATEmbeddedQueries
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATEmbeddedQueries
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every negative angular oracle input in the slab interpolation has an explicit face-to-face Euclidean realization. All squared lengths have bounded rational codes, and matching count recovery uses these exact reads. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATSlabInterface
import D5.S3.Geometry.AngularReadouts.KleinOctantSATSlabOracle

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATEmbeddedQueries
set_option autoImplicit false

open GridIncidence GridPortPartition KleinOctantSATNegativeEdgeInterpolation
open KleinOctantSATNegativeMetricOracle KleinOctantSATSlabOracle KleinOctantSATTranslatingSlab
open KleinOctantSATSlabFaces KleinOctantSATSlabSeparation KleinOctantSATSlabInterface
open KleinOctantSATTetrahedronMetric
variable {q : ℕ}

def scales (order : Order q) (w : EdgeId q → ℚ) (n : ℕ) : ℚ :=
  if h : n<countEdges q then -w (order ⟨n,h⟩) else 1

noncomputable def radii (order : Order q) (w : EdgeId q → ℚ) (n : ℕ) :=
  Real.sqrt (scales order w n:ℝ)

theorem positive (order : Order q) (w : EdgeId q → ℚ) (neg : ∀ e,w e<0) (n : ℕ) :
    0<scales order w n := by unfold scales; split <;> first | exact neg_pos.mpr (neg _) | norm_num

theorem encoded (order : Order q) (w : EdgeId q → ℚ) (neg : ∀ e,w e<0) (i : Fin (countEdges q)) (c : Fin 5) (k : Fin 6) :
    squared (KleinOctantSATTranslatingSlab.spokes (layer (radii order w) i.val ∘ cell c)) k=
    (encode order w (order i) c k:ℝ) := by
  have eq := rational_metric (scales order w) (positive order w neg) i.val c k
  have prev : i.val-1 < countEdges q := (previous i).isLt
  apply eq.trans
  simp only [scales,dite_eq_left i.isLt,dite_eq_left prev,encode,Equiv.symm_apply_apply,previous]
  fin_cases c <;> fin_cases k <;> simp [lengths,KleinOctantSATMetricNeutralBridge.rect,KleinOctantSATTetrahedronRational.scale]

theorem contacts (order : Order q) (w : EdgeId q → ℚ) (neg : ∀ e,w e<0) (n : ℕ) (i j : Fin 5) (P : Pt ℝ) :
    let r := radii order w
    hull (layer r n) (verts i) P ∧ hull (layer r (n+1)) (verts j) P ↔
      shared (base r n) (r n) (orientation n) i j P := by
  dsimp only
  let r := radii order w
  have pos (k : ℕ) : 0<r k := Real.sqrt_pos.mpr (Rat.cast_pos.mpr (positive order w neg k))
  have orient : orientation (n+1)= -orientation n := by simp [orientation,pow_succ]
  have nz : orientation n≠0 := pow_ne_zero _ (by norm_num)
  change hull (points _ _ _ _) _ _ ∧ hull (points _ _ _ (orientation (n+1))) _ _ ↔ _
  rw [orient]
  exact adjacent _ _ _ _ _ (pos n) (pos (n+1)) nz _ _ _

/-- The common numerator and denominator are explicit even when incoming and
outgoing scales have different denominators. -/
theorem length_codes (u d v f B : ℕ) (hd : 0<d) (hf : 0<f) (hu : u≤B) (hv : v≤B) (dd : d≤B) (ff : f≤B)
    (i : Fin 5) (k : Fin 6) :
    let N := lengths (u*f : ℤ) (v*d : ℤ) i k
    0≤N ∧ N≤3*(B:ℤ)^2 ∧ d*f≤B^2 ∧ (N:ℚ)/(d*f:ℕ)=lengths ((u:ℚ)/d) ((v:ℚ)/f) i k := by
  have ub : (u:ℤ)*f≤(B:ℤ)^2 := by rw [pow_two]; exact_mod_cast Nat.mul_le_mul hu ff
  have vb : (v:ℤ)*d≤(B:ℤ)^2 := by rw [pow_two]; exact_mod_cast Nat.mul_le_mul hv dd
  have ub0 : 0≤(u:ℤ)*f := by positivity
  have vb0 : 0≤(v:ℤ)*d := by positivity
  have db : d*f≤B^2 := by rw [pow_two]; exact Nat.mul_le_mul dd ff
  have dz : (d:ℚ)≠0 := by exact_mod_cast hd.ne'
  have fz : (f:ℚ)≠0 := by exact_mod_cast hf.ne'
  dsimp only
  fin_cases i <;> fin_cases k <;>
    simp [lengths,KleinOctantSATMetricNeutralBridge.rect,KleinOctantSATTetrahedronRational.scale,db] <;>
    repeat' apply And.intro
  all_goals first | positivity | linarith only [ub,vb,ub0,vb0] | field_simp

open KleinOctantSATRootOracle KleinOctantSATSignCounting KleinOctantSATDyadicSign
open KleinOctantSATRawPortPrecision KleinOctantSATCouplingPrecision

theorem matching_count (order : Order q) (E : KleinOctantSATOneEdgeCancellation.Mask q) :
    (count (measured (fun x s => let w := parameter (data x s)
      KleinOctantSATSlabOracle.recover KleinOctantSATSlabOracle.raw order w (offset w))) E).1=
    (KleinOctantSATOneEdgeCancellation.matchings E).card := by
  simp_rw [KleinOctantSATSlabOracle.recovery _ _ _ (offset_bounds _).1 (offset_bounds _).2]
  apply count_from_ports
  intro p e
  simp only [sub_self,abs_zero]
  unfold radius
  positivity


end D5.S3.Geometry.AngularReadouts.KleinOctantSATEmbeddedQueries
