/- GID: D5/S3/Geometry/UnitQuaternions/PairedFrameFixedMounts
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/PairedFrameFixedMounts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A diagonal 64-gate mean gives a sharp stability gap and the unique projective fixed mounts. -/
import D5.S3.Geometry.UnitQuaternions.BilateralRouteMoments
import D5.S3.Geometry.UnitQuaternions.PairedHopfSupport

noncomputable section

namespace D5.S3.Geometry.UnitQuaternions.PairedFrameFixedMounts

open HurwitzEndpointMoment (Address unit sign)
open HurwitzAxisCovariance (avg)
open BilateralRouteMoments (endpoint gateMean)
open QuaternionQuarticFrame (coord)
open PairedHopfSupport (dot)
open scoped Quaternion BigOperators

abbrev Q := ℍ[ℝ]

/-- The two routes use the very same left and right addresses. -/
def frame (s : Bool) (l r : Address) : Q :=
  unit l * endpoint s * star (unit r)

/-- Squared projective frame overlap with fixed output and input mounts. -/
def squaredOverlap (u v : Q) (l r : Address) : ℝ :=
  (dot (frame true l r) (u * frame false l r * v))^2

private def pull (a : Address) (x : Q) : Q :=
  star (unit a) * x * unit a

private theorem addressNorm (a : Address) : Quaternion.normSq (unit a) = 1 := by
  obtain ⟨i, j, k⟩ := a
  cases i <;> cases j <;> cases k <;>
    norm_num [Quaternion.normSq_def', unit, sign]

private theorem starUnit_mul (a : Address) : star (unit a) * unit a = (1 : Q) := by
  rw [Quaternion.star_mul_self, addressNorm, Quaternion.coe_one]

private theorem unit_mul_starUnit (a : Address) : unit a * star (unit a) = (1 : Q) := by
  rw [Quaternion.self_mul_star, addressNorm, Quaternion.coe_one]

private theorem re_comm (a b : Q) : (a * b).re = (b * a).re := by
  simp only [Quaternion.re_mul]
  ring

private theorem dot_trace (a b : Q) : dot a b = (star a * b).re := by
  simp only [dot, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  ring

private theorem dot_transport (l r : Address) (a b : Q) :
    dot (unit l * a * star (unit r)) (unit l * b * star (unit r)) = dot a b := by
  rw [dot_trace, dot_trace]
  simp only [star_mul, star_star, mul_assoc]
  rw [← mul_assoc (star (unit l)) (unit l), starUnit_mul, one_mul, re_comm (unit r)]
  simp only [mul_assoc, starUnit_mul, mul_one]

private theorem bring_mounts_inside (l r : Address) (u v : Q) :
    u * frame false l r * v =
      unit l * (pull l u * endpoint false * pull r v) * star (unit r) := by
  simp only [frame, pull, mul_assoc]
  rw [← mul_assoc (unit l) (star (unit l)), unit_mul_starUnit l, one_mul,
    unit_mul_starUnit r, mul_one]

private def lin (w x : Q) : ℝ :=
  w.re * x.re + w.imI * x.imI + w.imJ * x.imJ + w.imK * x.imK

private def coordinateMoments (x : Q) : Q :=
  ⟨x.re^2, (x.imJ^2 + x.imK^2)/2, (x.imI^2 + x.imK^2)/2,
    (x.imI^2 + x.imJ^2)/2⟩

/-- The eight native conjugations diagonalize every squared linear readout. -/
private theorem avg_pull_square (w x : Q) :
    avg (fun a => (lin w (pull a x))^2) =
      ∑ i : Fin 4, (coord w i)^2 * coord (coordinateMoments x) i := by
  simp only [avg, Fintype.sum_bool]
  norm_num [lin, pull, unit, sign, coordinateMoments, coord, Fin.sum_univ_four,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  ring

private theorem avg_sum (f : Fin 4 → Address → ℝ) :
    avg (fun a => ∑ i, f i a) = ∑ i, avg (f i) := by
  unfold avg
  simp only [Fintype.sum_bool]
  simp only [← Finset.sum_div, ← Finset.sum_add_distrib]

private theorem avg_mul_const (f : Address → ℝ) (c : ℝ) :
    avg (fun a => f a * c) = avg f * c := by
  simp only [avg, Fintype.sum_bool]
  ring

private def evaluatedRows (rows : Fin 4 → Q) (y : Q) : Q :=
  ⟨lin (rows 0) y, lin (rows 1) y, lin (rows 2) y, lin (rows 3) y⟩

private theorem coord_evaluatedRows (rows : Fin 4 → Q) (y : Q) (i : Fin 4) :
    coord (evaluatedRows rows y) i = lin (rows i) y := by
  fin_cases i <;> simp [coord, evaluatedRows]

private def bilinear (rows : Fin 4 → Q) (x y : Q) : ℝ :=
  lin (evaluatedRows rows y) x

/-- Independence permits two applications of the single-address moment law. -/
private theorem mean_bilinear_square (rows : Fin 4 → Q) (u v : Q) :
    gateMean (fun l r => (bilinear rows (pull l u) (pull r v))^2) =
      ∑ i : Fin 4, ∑ j : Fin 4,
        ((coord (rows i) j)^2 * coord (coordinateMoments v) j) *
          coord (coordinateMoments u) i := by
  simp only [gateMean, bilinear, avg_pull_square, coord_evaluatedRows, avg_sum, avg_mul_const,
    Finset.sum_mul]

/-- Integer bilinear rows after clearing the common endpoint normalization. -/
private def endpointRows : Fin 4 → Q :=
  ![⟨572580, 60439, 0, 0⟩, ⟨60439, -572580, 0, 0⟩,
    ⟨0, 0, -553860, 157289⟩, ⟨0, 0, -157289, -553860⟩]

private theorem dot_endpoints (x y : Q) :
    dot (endpoint true) (x * endpoint false * y) =
      bilinear endpointRows x y / 575761 := by
  have scale (t : ℝ) :
      dot (t • (⟨745, 144, 0, 0⟩ : Q)) (x * (t • (⟨756, 65, 0, 0⟩ : Q)) * y) =
        t^2 * bilinear endpointRows x y := by
    norm_num [dot, bilinear, evaluatedRows, lin, endpointRows, smul_eq_mul,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
      Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul]
    ring
  have hs : (Real.sqrt (575761 : ℝ))^2 = 575761 := Real.sq_sqrt (by norm_num)
  simpa [endpoint, inv_pow, hs, div_eq_mul_inv, mul_comm] using
    (scale ((Real.sqrt (575761 : ℝ))⁻¹))

private theorem pointwise (u v : Q) (l r : Address) :
    squaredOverlap u v l r = (bilinear endpointRows (pull l u) (pull r v))^2 / (575761 : ℝ)^2 := by
  unfold squaredOverlap
  rw [bring_mounts_inside, frame, dot_transport, dot_endpoints, div_pow]

private theorem gateMean_div (f : Address → Address → ℝ) (c : ℝ) :
    gateMean (fun l r => f l r / c) = gateMean f / c := by
  have avg_div (g : Address → ℝ) : avg (fun a => g a / c) = avg g / c := by
    simpa only [div_eq_mul_inv] using avg_mul_const g c⁻¹
  simp only [gateMean, avg_div]

/-- Numerators in the coordinate order (1, i, j, k), with denominator 4 · 575761². -/
def coefficientNumerator (i j : Fin 4) : ℝ :=
  (![![1311391425600, 0, 7305745442, 7305745442],
     ![0, 663001458242, 331500729121, 331500729121],
     ![7305745442, 331500729121, 634608756000, 352587685921],
     ![7305745442, 331500729121, 352587685921, 634608756000]] : Fin 4 → Fin 4 → ℝ) i j

/-- The diagonal coefficients of the 64-address squared-overlap average. -/
def coefficient (i j : Fin 4) : ℝ :=
  coefficientNumerator i j / (4 * (575761 : ℝ)^2)

private theorem evaluate (u v : Q) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      ((coord (endpointRows i) j)^2 * coord (coordinateMoments v) j) *
        coord (coordinateMoments u) i) / (575761 : ℝ)^2 =
      ∑ i : Fin 4, ∑ j : Fin 4, coefficient i j * (coord u i)^2 * (coord v j)^2 := by
  norm_num [Fin.sum_univ_four, coefficient, coefficientNumerator, endpointRows,
    coordinateMoments, coord]
  ring

/-- The uniform bi-mount identity for arbitrary real quaternion mounts. -/
private theorem uniform_bimount_squared_overlap (u v : Q) :
    gateMean (squaredOverlap u v) =
      ∑ i : Fin 4, ∑ j : Fin 4, coefficient i j * (coord u i)^2 * (coord v j)^2 := by
  have h : squaredOverlap u v =
      (fun l r => (bilinear endpointRows (pull l u) (pull r v))^2 / (575761 : ℝ)^2) :=
    funext fun l => funext fun r => pointwise u v l r
  rw [h, gateMean_div, mean_bilinear_square, evaluate]

open Finset

/-- The sixteen input/output basis choices in a pair of quaternion mounts. -/
abbrev Entry := Fin 4 × Fin 4

private theorem weighted_gap (K w : Entry → ℝ) (hw : ∀ e, 0≤w e)
    (mass : ∑ e, w e = 1) (top : K (0,0)=32400/32761)
    (lower : ∀ e, e≠(0,0) → K e ≤ 1/2) :
    (32039/65522 : ℝ)*(1-w (0,0)) ≤ 32400/32761-∑ e, w e*K e := by
  let t : Entry := (0,0)
  have rest : ∑ e ∈ univ.erase t, w e*K e ≤ ∑ e ∈ univ.erase t, w e*(1/2) := by
    apply sum_le_sum
    intro e he
    exact mul_le_mul_of_nonneg_left (lower e (ne_of_mem_erase he)) (hw e)
  have sumW := add_sum_erase univ w (mem_univ t)
  have sumK := add_sum_erase univ (fun e => w e*K e) (mem_univ t)
  rw [←Finset.sum_mul] at rest
  change K t=32400/32761 at top
  rw [top] at sumK
  rw [mass] at sumW
  change (32039/65522:ℝ)*(1-w t) ≤ 32400/32761-∑ e, w e*K e
  linarith

/-- The two unit mounts have independent coordinates; equality forces both scalar squares to be one. -/
private theorem sharp_mount_gap (K : Entry → ℝ) (a b : Fin 4 → ℝ)
    (ha : ∑ i,a i^2=1) (hb : ∑ i,b i^2=1)
    (max00 : K (0,0)=32400/32761) (others : ∀ e, e≠(0,0) → K e ≤ 1/2) :
    (32039/65522:ℝ)*(1-(a 0)^2*(b 0)^2) ≤ 32400/32761-∑ e, a e.1^2*b e.2^2*K e ∧
    ((∑ e, a e.1^2*b e.2^2*K e)=32400/32761 ↔ (a 0)^2=1 ∧ (b 0)^2=1) := by
  let w : Entry → ℝ := fun e => a e.1^2*b e.2^2
  have hn : ∀ e, 0≤w e := fun e => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have summ : ∑ e,w e=1 := by
    simp only [w,Fintype.sum_prod_type,←Finset.mul_sum,hb,mul_one,ha]
  have gap := weighted_gap K w hn summ max00 others
  have boundA : a 0^2≤1 := ha ▸ Finset.single_le_sum (fun i _ => sq_nonneg (a i)) (Finset.mem_univ 0)
  have boundB : b 0^2≤1 := hb ▸ Finset.single_le_sum (fun i _ => sq_nonneg (b i)) (Finset.mem_univ 0)
  refine ⟨gap,?_⟩
  constructor
  · intro h
    change (∑ e,w e*K e)=32400/32761 at h
    rw [h] at gap
    have ab : 1≤a 0^2*b 0^2 := by
      change (32039/65522:ℝ)*(1-a 0^2*b 0^2) ≤ _ at gap
      linarith
    have ba := mul_le_mul_of_nonneg_left boundB (sq_nonneg (a 0))
    have bb := mul_le_mul_of_nonneg_right boundA (sq_nonneg (b 0))
    constructor <;> linarith
  · rintro ⟨oneA,oneB⟩
    have w0 : w (0,0)=1 := by simp [w,oneA,oneB]
    have rest := Finset.add_sum_erase Finset.univ w (Finset.mem_univ ((0,0):Entry))
    rw [w0,summ] at rest
    have zr : ∑ e ∈ univ.erase ((0,0):Entry), w e=0 := by linarith
    have each := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => hn e)).mp zr
    change (∑ e,w e*K e)=32400/32761
    rw [←Finset.add_sum_erase univ (fun e => w e*K e) (mem_univ ((0,0):Entry)),w0,max00]
    simp [Finset.sum_eq_zero fun e h => show w e*K e=0 by rw [each e h,zero_mul]]

/-- The freely chosen mounts at the output and input, in this order. -/
abbrev Mounts := Q × Q
def mean (p : Mounts) : ℝ := gateMean (squaredOverlap p.1 p.2)

private theorem coord_mass {u : Q} (hu : Quaternion.normSq u = 1) :
    ∑ i, (coord u i)^2 = 1 := by
  simpa [coord,Fin.sum_univ_four,Quaternion.normSq_def',pow_two,mul_comm] using hu

private theorem scalar_sq_iff {q : Q} (hq : Quaternion.normSq q = 1) :
    q.re^2 = 1 ↔ q=1 ∨ q= -1 := by
  constructor
  · intro hr
    simp only [Quaternion.normSq_def'] at hq
    have hi : q.imI = 0 := by nlinarith [sq_nonneg q.imJ,sq_nonneg q.imK,sq_nonneg q.imI]
    have hj : q.imJ = 0 := by nlinarith [sq_nonneg q.imI,sq_nonneg q.imK,sq_nonneg q.imJ]
    have hk : q.imK = 0 := by nlinarith [sq_nonneg q.imJ,sq_nonneg q.imI,sq_nonneg q.imK]
    rcases sq_eq_one_iff.mp hr with hr | hr
    · left; ext <;> simp [hr,hi,hj,hk]
    · right; ext <;> simp [hr,hi,hj,hk]
  · rintro (rfl|rfl) <;> norm_num

private theorem also_at_scalar (l r : Address) :
    squaredOverlap 1 1 l r = 32400/32761 := by
  simp only [squaredOverlap,one_mul,mul_one,frame,dot_transport]
  norm_num [endpoint, dot,smul_eq_mul,Quaternion.re_mul,Quaternion.re_star,
    Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star]
  have hs : (Real.sqrt 575761)^2=(575761:ℝ) := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 575761 ≠ 0 := by positivity
  field_simp [hn]
  nlinarith [hs,congrArg (· ^ 2) hs]

private theorem exists_le_avg (f : Address → ℝ) (m : ℝ) (h : avg f ≤ m) : ∃ a, f a ≤ m := by
  by_contra! above
  unfold avg at h
  simp only [Fintype.sum_bool] at h
  linarith only [h,above (true,true,true),above (true,true,false),
    above (true,false,true),above (true,false,false),above (false,true,true),
    above (false,true,false),above (false,false,true),above (false,false,false)]

/-- Matrix, stability and optimality of a uniformly averaged squared projective overlap. -/
def mountLaw (p : Mounts) (value : ℝ) : Prop :=
  value = ∑ i : Fin 4, ∑ j : Fin 4, coefficient i j * (coord p.1 i)^2 * (coord p.2 j)^2 ∧
  (Quaternion.normSq p.1=1 → Quaternion.normSq p.2=1 →
    (32039/65522:ℝ)*(1-p.1.re^2*p.2.re^2) ≤ 32400/32761-value ∧
    (value=32400/32761 ↔ (p.1=1 ∨ p.1= -1) ∧ (p.2=1 ∨ p.2= -1)) ∧
    ∃ l r : Address, squaredOverlap p.1 p.2 l r ≤ 32400/32761) ∧
  (∀ l r : Address, squaredOverlap 1 1 l r = 32400/32761) ∧
  mean (⟨0,1,0,0⟩,⟨0,1,0,0⟩) = 1/2

/-- The uniform squared overlap has a diagonal 16-coefficient formula. The best two
unit mounts are the projective identities. Both the optimal value and the stability
coefficient are attained by explicit mounts. -/
theorem paired_frame_fixed_mounts (p : Mounts) : mountLaw p (mean p) := by
  refine ⟨uniform_bimount_squared_overlap p.1 p.2,?_,also_at_scalar,?_⟩
  · intro hu hv
    let K := fun e : Entry => coefficient e.1 e.2
    have top : K (0,0)=32400/32761 := by norm_num [K,coefficient,coefficientNumerator]
    have rest : ∀ e : Entry,e≠(0,0) → K e ≤ 1/2 := by
      rintro ⟨i,j⟩ h
      fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num [K,coefficient,coefficientNumerator]
    obtain ⟨gap,eqv⟩ := sharp_mount_gap K _ _ (coord_mass hu) (coord_mass hv) top rest
    have converted : (∑ e : Entry,(coord p.1 e.1)^2*(coord p.2 e.2)^2*K e)=mean p := by
      rw [mean,uniform_bimount_squared_overlap, Fintype.sum_prod_type]
      simp [K,mul_comm,mul_assoc]
    rw [converted] at gap eqv
    change _*(1-p.1.re^2*p.2.re^2) ≤ _ at gap
    change _ ↔ p.1.re^2=1 ∧ p.2.re^2=1 at eqv
    refine ⟨gap,eqv.trans (and_congr (scalar_sq_iff hu) (scalar_sq_iff hv)),?_⟩
    have scalar_bound (x : Q) (hx : Quaternion.normSq x=1) : x.re^2 ≤ 1 := by
      simp only [Quaternion.normSq_def'] at hx
      nlinarith [sq_nonneg x.imI,sq_nonneg x.imJ,sq_nonneg x.imK]
    have mass := mul_le_mul (scalar_bound p.1 hu) (scalar_bound p.2 hv) (sq_nonneg _) zero_le_one
    have ceiling : mean p ≤ 32400/32761 := by nlinarith only [mass,gap]
    change avg (fun r => avg (fun l => squaredOverlap p.1 p.2 l r)) ≤ 32400/32761 at ceiling
    obtain ⟨r,hr⟩ := exists_le_avg (fun r => avg (fun l => squaredOverlap p.1 p.2 l r)) _ ceiling
    obtain ⟨l,hl⟩ := exists_le_avg (fun l => squaredOverlap p.1 p.2 l r) _ hr
    exact ⟨l,r,hl⟩
  · rw [mean,uniform_bimount_squared_overlap]
    norm_num [coord,Fin.sum_univ_four,coefficient,coefficientNumerator]

end D5.S3.Geometry.UnitQuaternions.PairedFrameFixedMounts
