/- GID: D5/S3/Geometry/UnitQuaternions/BilateralRouteMoments
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/BilateralRouteMoments
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The eight native left addresses isotropize four-dimensional raw second moments at every right address. -/

import D5.S3.Geometry.UnitQuaternions.HurwitzAxisCovariance
import D5.S3.Geometry.UnitQuaternions.QuaternionQuarticFrame

noncomputable section

namespace D5.S3.Geometry.UnitQuaternions.BilateralRouteMoments

open HurwitzEndpointMoment (Address unit sign)
open HurwitzAxisCovariance (avg)
open QuaternionQuarticFrame (coord)
open scoped Quaternion

/-- The native bilateral observation with one address on each side. -/
def observed (d : ℍ[ℝ]) (l r : Address) (i : Fin 4) : ℝ :=
  coord (unit l * d * star (unit r)) i

/-- Independent uniform left and right addresses. -/
def gateMean (f : Address → Address → ℝ) : ℝ :=
  avg (fun r => avg (fun l => f l r))

private theorem avg_const (c : ℝ) : avg (fun _ => c) = c := by
  simp [avg]
  ring

private theorem avg_div (f : Address → ℝ) (c : ℝ) :
    avg (fun a => f a / c) = avg f / c := by
  simp [avg]
  ring

private theorem unit_normSq (r : Address) : Quaternion.normSq (unit r) = 1 := by
  obtain ⟨i,j,k⟩ := r
  cases i <;> cases j <;> cases k <;> norm_num [unit, sign, Quaternion.normSq_def']

private theorem left_first (d : ℍ[ℝ]) (i : Fin 4) :
    avg (fun l => coord (unit l * d) i) = coord d i / 2 := by
  fin_cases i <;> simp [avg, coord, unit, sign] <;> ring

private theorem right_first (d : ℍ[ℝ]) (i : Fin 4) :
    avg (fun r => coord (d * star (unit r)) i) = coord d i / 2 := by
  fin_cases i <;> simp [avg, coord, unit, sign] <;> ring

private theorem left_second (d : ℍ[ℝ]) (i j : Fin 4) :
    avg (fun l => coord (unit l * d) i * coord (unit l * d) j) =
      if i = j then Quaternion.normSq d / 4 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [avg, coord, unit, sign, Quaternion.normSq_def'] <;> ring

/-- At a fixed right address the eight left addresses have half the pre-rotated
mean and an isotropic uncentered second moment. -/
private theorem fixed_right_moments (d : ℍ[ℝ]) (r : Address) (i j : Fin 4) :
    avg (fun l => observed d l r i) = coord (d * star (unit r)) i / 2 ∧
    avg (fun l => observed d l r i * observed d l r j) =
      (if i = j then Quaternion.normSq d / 4 else 0) := by
  simp only [observed, mul_assoc]
  refine ⟨left_first _ _, ?_⟩
  simpa [map_mul, Quaternion.normSq_star, unit_normSq] using
    (left_second (d * star (unit r)) i j)

/-- The uniform 64-address mean and uncentered second moment. -/
private theorem gate_moments (d : ℍ[ℝ]) (i j : Fin 4) :
    gateMean (fun l r => observed d l r i) = coord d i / 4 ∧
    gateMean (fun l r => observed d l r i * observed d l r j) =
      (if i = j then Quaternion.normSq d / 4 else 0) := by
  unfold gateMean
  simp only [(fixed_right_moments _ _ _ j).1, (fixed_right_moments _ _ _ _).2,
    avg_const, avg_div, right_first]
  constructor
  · ring
  · trivial

/-- The covariance of the bilateral gate law around its own mean. -/
private theorem gate_covariance (d : ℍ[ℝ]) (i j : Fin 4) :
    gateMean (fun l r => (observed d l r i - coord d i / 4) *
      (observed d l r j - coord d j / 4)) =
      (if i = j then Quaternion.normSq d / 4 else 0) - coord d i * coord d j / 16 := by
  have centered (f g : Address → Address → ℝ) (a b : ℝ) :
      gateMean (fun l r => (f l r - a) * (g l r - b)) =
        gateMean (fun l r => f l r * g l r) - b * gateMean f - a * gateMean g + a * b := by
    simp only [gateMean, avg, Fintype.sum_bool]
    ring
  rw [centered, (gate_moments d i j).2, (gate_moments d i i).1, (gate_moments d j j).1]
  ring

/-- An independent fair sign represents the centered two-route displacement. -/
def signedMean (f : Bool → Address → Address → ℝ) : ℝ :=
  (gateMean (f false) + gateMean (f true)) / 2

/-- An independently chosen fair route sign centers the law while preserving
its second moment, so its covariance is isotropic. -/
private theorem fair_route_moments (d : ℍ[ℝ]) (i j : Fin 4) :
    signedMean (fun s l r => sign s * observed d l r i) = 0 ∧
    signedMean (fun s l r =>
      (sign s * observed d l r i) * (sign s * observed d l r j)) =
      (if i = j then Quaternion.normSq d / 4 else 0) := by
  have negMean (f : Address → Address → ℝ) :
      gateMean (fun l r => -f l r) = -gateMean f := by
    simp [gateMean, avg]
    ring
  simp [signedMean, sign, negMean, (gate_moments d i j).2]

/-- The two equal-time endpoints share the normalization of their integer pairs. -/
def endpoint (first : Bool) : ℍ[ℝ] :=
  (Real.sqrt 575761)⁻¹ • (if first then ⟨745,144,0,0⟩ else ⟨756,65,0,0⟩ : ℍ[ℝ])

def halfDifference : ℍ[ℝ] := (1 / 2 : ℝ) • (endpoint true - endpoint false)

def halfSum : ℍ[ℝ] := (1 / 2 : ℝ) • (endpoint true + endpoint false)

/-- Squared norms of the two particular equal-time endpoints, their half-sum,
and their half-difference. -/
private theorem endpoint_energies :
    Quaternion.normSq (endpoint true) = 1 ∧ Quaternion.normSq (endpoint false) = 1 ∧
    Quaternion.normSq halfSum = 361 / 362 ∧ Quaternion.normSq halfDifference = 1 / 362 := by
  have hs : (Real.sqrt 575761)^2 = (575761 : ℝ) := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 575761 ≠ 0 := by positivity
  norm_num [Quaternion.normSq_def', halfSum, halfDifference, endpoint, smul_eq_mul]
  repeat' constructor
  all_goals (field_simp [hn]; nlinarith only [hs])

/-- Equal-time half-difference at each fixed right address, on all 64 gates,
and after independent fair choice of the route sign. -/
private theorem equal_time_second_moments (r : Address) (i j : Fin 4) :
    avg (fun l => observed halfDifference l r i * observed halfDifference l r j) =
      (if i = j then 1 / 1448 else 0) ∧
    gateMean (fun l r => observed halfDifference l r i * observed halfDifference l r j) =
      (if i = j then 1 / 1448 else 0) ∧
    signedMean (fun s l r => (sign s * observed halfDifference l r i) *
      (sign s * observed halfDifference l r j)) = (if i = j then 1 / 1448 else 0) := by
  rw [(fixed_right_moments _ _ _ _).2, (gate_moments _ _ _).2, (fair_route_moments _ _ _).2,
    endpoint_energies.2.2.2]
  norm_num

/-- Select one displacement, one right address, and one row of the moment matrix. -/
structure Experiment where
  displacement : ℍ[ℝ]
  right : Address
  row : Fin 4

/-- A column of the row under fixed-right, unrestricted, and fair-sign sampling. -/
structure Readings where
  fixedMean : ℝ
  fixedRaw : ℝ
  fullMean : ℝ
  fullRaw : ℝ
  fullCentered : ℝ
  signedMean : ℝ
  signedRaw : ℝ

def momentRead (e : Experiment) (j : Fin 4) : Readings :=
  let z := observed e.displacement
  let i := e.row
  let mean (k : Fin 4) := gateMean (fun l r => z l r k)
  ⟨avg (fun l => z l e.right i), avg (fun l => z l e.right i * z l e.right j),
   mean i, gateMean (fun l r => z l r i * z l r j),
   gateMean (fun l r => (z l r i - mean i) * (z l r j - mean j)),
   signedMean (fun s l r => sign s * z l r i),
   signedMean (fun s l r => (sign s * z l r i) * (sign s * z l r j))⟩

/-- Exact first and second moments of the addressed frame and normalized equal-time endpoints. -/
def momentLaw (e : Experiment) (read : Fin 4 → Readings) : Prop :=
  let d := e.displacement
  let i := e.row
  (∀ j, let raw := if i = j then Quaternion.normSq d / 4 else 0
    (read j).fixedMean = coord (d * star (unit e.right)) i / 2 ∧
    (read j).fixedRaw = raw ∧ (read j).fullMean = coord d i / 4 ∧ (read j).fullRaw = raw ∧
    (read j).fullCentered = raw - coord d i * coord d j / 16 ∧
    (read j).signedMean = 0 ∧ (read j).signedRaw = raw) ∧
  Quaternion.normSq (endpoint true) = 1 ∧ Quaternion.normSq (endpoint false) = 1 ∧
  Quaternion.normSq halfSum = 361 / 362 ∧ Quaternion.normSq halfDifference = 1 / 362 ∧
  (d = halfDifference → ∀ j, let raw := if i = j then (1:ℝ) / 1448 else 0
    (read j).fixedRaw = raw ∧ (read j).fullRaw = raw ∧ (read j).signedRaw = raw)

/-- Each fixed-right eight-address frame and the full 64-address frame are isotropic
at second order about the origin. Centering subtracts the bilateral mean outer
product. A fair independent route sign gives zero mean. -/
theorem bilateral_route_moments (e : Experiment) : momentLaw e (momentRead e) := by
  refine ⟨?_, endpoint_energies.1, endpoint_energies.2.1, endpoint_energies.2.2.1,
    endpoint_energies.2.2.2, ?_⟩
  · intro j
    let d := e.displacement
    let i := e.row
    have h := fixed_right_moments d e.right i j
    have g := gate_moments d i j
    have f := fair_route_moments d i j
    refine ⟨h.1, h.2, g.1, g.2, ?_, f.1, f.2⟩
    change gateMean (fun l r => (observed d l r i - gateMean (fun a b => observed d a b i)) *
      (observed d l r j - gateMean (fun a b => observed d a b j))) = _
    rw [g.1, (gate_moments d j j).1]
    exact gate_covariance d i j
  · intro hd j
    simpa only [momentRead, hd] using equal_time_second_moments e.right e.row j

end D5.S3.Geometry.UnitQuaternions.BilateralRouteMoments
