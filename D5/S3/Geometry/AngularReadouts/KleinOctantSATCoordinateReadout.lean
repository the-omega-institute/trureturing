/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATCoordinateReadout
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATCoordinateReadout
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A quadratic number of fractional bits on independently perturbed rational Cartesian coordinates and scalar ports suffices to recover the exact number of perfect matchings from partition signs. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPivotCoordinates

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATCoordinateReadout
set_option autoImplicit false

open GridIncidence GridPortPartition GridEdgeProjection TwoSquareTransfer
open KleinOctantSATRawPortPrecision KleinOctantSATCouplingPrecision KleinOctantSATPivotCoordinates
variable {q : ℕ}

noncomputable def coordinateBits (q : ℕ) := digits q+scalarBits+5
noncomputable def tolerance (q : ℕ) : ℚ := 1/(2:ℚ)^coordinateBits q

private theorem balance : tolerance q*((2:ℚ)^scalarBits*32)=radius q := by
  simp only [tolerance,coordinateBits,radius,pow_add]
  field_simp
  ring

private theorem small : tolerance q≤1/32 := by
  unfold tolerance coordinateBits
  have a : (1:ℚ)≤2^(digits q+scalarBits) := one_le_pow₀ (by norm_num)
  rw [pow_add _ _ 5,div_le_div_iff₀ (by positivity) (by norm_num)]
  norm_num at *
  linarith

def Near (i : Address) (p : Triple) (δ : ℚ) := ∀ k, |native i k-p k|≤δ

theorem observed_nonzero (i : Address) (p : Triple) (near : Near i p (tolerance q)) : vec p≠0 := by
  have nn : 0≤tolerance q := by unfold tolerance; positivity
  have h := sup_error nn near
  have le : (tolerance q:ℝ)≤1/32 := by
    convert (Rat.cast_le (K:=ℝ)).2 (small (q:=q)) using 1
    norm_num
  intro z
  rw [z,sub_zero] at h
  linarith [native_norm i]

abbrev Endpoints (q : ℕ) := EdgeId q → Address → Triple

/-- Each endpoint on each edge may have different coordinate errors. -/
theorem coordinate_quarter (X : Cell q → ℚ) (unit : ∀ c, |X c|≤1)
    (W : EdgeId q → ℚ) (P R : Endpoints q)
    (hw : ∀ e, |W e-parameter X e|≤tolerance q)
    (hp : ∀ e i, Near i (P e i) (tolerance q)) (hr : ∀ e i, Near i (R e i) (tolerance q)) :
    |evaluate (fun e i j => edge (W e) (P e i) (R e j))-partition X|≤1/4 := by
  apply quarter X unit
  intro e i j
  let δ := tolerance q
  let B : ℚ := 2^scalarBits
  have nn : 0≤δ := by dsimp [δ,tolerance]; positivity
  have b : 1≤B := one_le_pow₀ (by norm_num)
  have slope : |parameter X e-1|≤B := by
    have h := factor_bound X unit e 0 0
    rw [diagonal] at h
    simpa using (abs_sub_le (parameter X e) 0 1).trans (by simpa using h : |parameter X e-0|+|0-1|≤B)
  have rel {k : Address} {p : Triple} (h : Near k p δ) :
      ‖vec (native k)-vec p‖≤((3*δ:ℚ):ℝ)*‖vec (native k)‖ := by
    push_cast
    apply (sup_error nn h).trans
    simpa using mul_le_mul_of_nonneg_left (native_norm k) (show (0:ℝ)≤3*(δ:ℝ) by positivity)
  have h := edge_error i j _ _ (parameter X e) (W e) (rel (hp e i)) (rel (hr e j))
  apply h.trans
  calc
    _ ≤ δ+B*(8*(3*δ)) := add_le_add (hw e) (mul_le_mul_of_nonneg_right slope (by positivity))
    _ ≤ δ*(B*32) := by nlinarith [mul_le_mul_of_nonneg_right b nn]
    _ = radius q := balance

open KleinOctantSATRootOracle KleinOctantSATSignCounting KleinOctantSATDyadicSign KleinOctantSATUnitColumn

theorem count_from_coordinates (W : Query q → ℚ → EdgeId q → ℚ)
    (P R : Query q → ℚ → Endpoints q)
    (hw : ∀ (p : Probe q) e, |W p.input (dyadic p) e-parameter (data p.input (dyadic p)) e|≤tolerance q)
    (hp : ∀ (p : Probe q) e i, Near i (P p.input (dyadic p) e i) (tolerance q))
    (hr : ∀ (p : Probe q) e i, Near i (R p.input (dyadic p) e i) (tolerance q))
    (E : KleinOctantSATOneEdgeCancellation.Mask q) :
    (count (measured (fun x s => evaluate (fun e i j => edge (W x s e) (P x s e i) (R x s e j)))) E).1=
      (KleinOctantSATOneEdgeCancellation.matchings E).card := by
  apply measured_count
  intro p
  have h := coordinate_quarter (data p.input (dyadic p))
    (fun c => abs_le.mpr (unit_weights _ (unit p).1 (unit p).2 c.1 c.2)) _ _ _ (hw p) (hp p) (hr p)
  rwa [show partition (data p.input (dyadic p))=KleinOctantSATMatrixReadout.value (column p.input (dyadic p)) by
    rw [KleinOctantSATMatrixReadout.permanent]; exact GridEdgePermanent.partition_eq_permanent _] at h


end D5.S3.Geometry.AngularReadouts.KleinOctantSATCoordinateReadout
