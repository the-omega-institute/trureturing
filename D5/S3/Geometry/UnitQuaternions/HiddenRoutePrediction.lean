/- GID: D5/S3/Geometry/UnitQuaternions/HiddenRoutePrediction
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/HiddenRoutePrediction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The native bilateral frames give the exact irreducible loss when two independent fair route signs are hidden. -/

import D5.S3.Geometry.UnitQuaternions.BilateralRouteMoments

noncomputable section
namespace D5.S3.Geometry.UnitQuaternions.HiddenRoutePrediction

open scoped Quaternion
open HurwitzEndpointMoment (Address Gate sign)
open BilateralRouteMoments (observed gateMean halfSum halfDifference endpoint)

def avgGate (f : Gate → ℝ) : ℝ := gateMean (fun l r => f (l,r))
def frame (q : ℍ[ℝ]) (g : Gate) (i : Fin 4) := observed q g.1 g.2 i

private theorem avg_finite (f : Gate → ℝ) : avgGate f = (∑ g : Gate, f g) / 64 := by
  simp only [avgGate, gateMean, HurwitzAxisCovariance.avg, Fintype.sum_prod_type, Fintype.sum_bool]
  ring

private theorem avg_add (f h : Gate → ℝ) :
    avgGate (fun g => f g + h g) = avgGate f + avgGate h := by
  simp only [avg_finite, Finset.sum_add_distrib]
  ring

private theorem avg_scale (c : ℝ) (f : Gate → ℝ) :
    avgGate (fun g => c * f g) = c * avgGate f := by
  simp only [avg_finite, ← Finset.mul_sum]
  ring

private theorem avg_sum {ι : Type} [Fintype ι] (f : ι → Gate → ℝ) :
    avgGate (fun g => ∑ i, f i g) = ∑ i, avgGate (f i) := by
  simp only [avg_finite, ← Finset.sum_div, Finset.sum_comm (s := (Finset.univ : Finset Gate))]

private theorem avg_const (c : ℝ) : avgGate (fun _ => c) = c := by
  simp [avg_finite, Fintype.card_prod, HurwitzEndpointMoment.Gate, HurwitzEndpointMoment.Address]

private theorem rawMoment (q : ℍ[ℝ]) (i j : Fin 4) :
    avgGate (fun g => frame q g i * frame q g j) =
      if i = j then Quaternion.normSq q / 4 else 0 := by
  let e : BilateralRouteMoments.Experiment := ⟨q, (false,false,false), i⟩
  exact ((BilateralRouteMoments.bilateral_route_moments e).1 j).2.2.2.1

private theorem squareLinear (c : Fin 4 → ℝ) (q : ℍ[ℝ]) :
    avgGate (fun g => (∑ i, c i * frame q g i)^2) = (Quaternion.normSq q/4) * ∑ i, c i^2 := by
  have expand (g : Gate) :
      (∑ i, c i * frame q g i)^2 =
        ∑ i, ∑ j, (c i*c j) * (frame q g i * frame q g j) := by
    simp only [sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [expand, avg_sum, avg_scale, rawMoment]
  simp [mul_ite, pow_two, mul_comm, Finset.sum_mul]

def inner (u v : ℍ[ℝ]) (g h : Gate) : ℝ := ∑ i, frame u g i * frame v h i

private theorem independent_pair (u v : ℍ[ℝ]) :
    avgGate (fun g => avgGate (fun h => (inner u v g h)^2)) =
      Quaternion.normSq u * Quaternion.normSq v / 4 := by
  unfold inner
  simp only [squareLinear, avg_scale, avg_sum]
  simp only [pow_two, rawMoment, ↓reduceIte]
  simp
  ring

/-- Predictors and visible contributions may use both gate labels. -/
abbrev Predictor := Gate → Gate → ℝ

/-- The best visible reading stores the midpoint of each hidden endpoint. -/
def optimal (visible : Predictor) (η : ℝ) (m : ℍ[ℝ]) : Predictor :=
  fun g h => visible g h + (η/2) * inner m m g h

/-- The route sign chooses one of two quaternion endpoints before the gates act. -/
def read (visible : Predictor) (η : ℝ) (m d : ℍ[ℝ]) (g h : Gate) (s t : Bool) : ℝ :=
  visible g h + (η/2) * inner (m + sign s • d) (m + sign t • d) g h

private theorem frame_add (m d : ℍ[ℝ]) (a : ℝ) (g : Gate) (i : Fin 4) :
    frame (m + a • d) g i = frame m g i + a * frame d g i := by
  fin_cases i <;> simp [frame, observed, QuaternionQuarticFrame.coord, mul_add, add_mul, smul_eq_mul]

private theorem read_expansion (visible : Predictor) (η : ℝ) (m d : ℍ[ℝ])
    (g h : Gate) (s t : Bool) :
    read visible η m d g h s t = optimal visible η m g h +
      (η/2) * (sign s * inner d m g h + sign t * inner m d g h +
        (sign s * sign t) * inner d d g h) := by
  have term (i : Fin 4) :
      frame (m + sign s • d) g i * frame (m + sign t • d) h i =
        frame m g i * frame m h i + sign s * (frame d g i * frame m h i) +
        sign t * (frame m g i * frame d h i) +
        (sign s * sign t) * (frame d g i * frame d h i) := by
    simp only [frame_add]
    ring
  simp only [read, optimal, inner, term, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

def signMean (f : Bool → Bool → ℝ) : ℝ :=
  (f false false + f false true + f true false + f true true) / 4

private theorem sign_projection (b a c d k : ℝ) :
    signMean (fun s t => (b + k * (sign s*a + sign t*c + sign s*sign t*d))^2) =
      b^2 + k^2 * (a^2+c^2+d^2) := by
  simp [signMean,sign]
  ring

def loss (visible : Predictor) (η : ℝ) (m d : ℍ[ℝ]) (f : Predictor) : ℝ :=
  avgGate (fun g => avgGate (fun h =>
    signMean (fun s t => (read visible η m d g h s t - f g h)^2)))

def excess (f k : Predictor) : ℝ := avgGate (fun g => avgGate (fun h => (k g h - f g h)^2))

private theorem projected (visible f : Predictor) (η : ℝ) (m d : ℍ[ℝ]) (g h : Gate) :
    signMean (fun s t => (read visible η m d g h s t - f g h)^2) =
      (optimal visible η m g h - f g h)^2 + (η/2)^2 *
        ((inner d m g h)^2 + (inner m d g h)^2 + (inner d d g h)^2) := by
  simp only [read_expansion]
  convert sign_projection (optimal visible η m g h - f g h) (inner d m g h)
    (inner m d g h) (inner d d g h) (η/2) using 1
  congr 1
  funext s t
  ring

private theorem split_loss (visible f : Predictor) (η : ℝ) (m d : ℍ[ℝ]) :
    loss visible η m d f = excess f (optimal visible η m) +
      η^2 * (2 * Quaternion.normSq m * Quaternion.normSq d + (Quaternion.normSq d)^2)/16 := by
  simp only [loss, projected, avg_add, avg_scale, independent_pair, excess]
  ring

private theorem avg_nonneg (f : Gate → ℝ) (hf : ∀ g, 0 ≤ f g) : 0 ≤ avgGate f := by
  rw [avg_finite]
  exact div_nonneg (Finset.sum_nonneg (fun g _ => hf g)) (by norm_num)

private theorem avg_zero (f : Gate → ℝ) (hf : ∀ g, 0 ≤ f g) :
    avgGate f = 0 ↔ ∀ g, f g = 0 := by
  rw [avg_finite, div_eq_zero_iff, Finset.sum_eq_zero_iff_of_nonneg (fun g _ => hf g)]
  simp only [Finset.mem_univ, forall_true_left, OfNat.ofNat_ne_zero, or_false]

private theorem excess_nonneg (f k : Predictor) : 0 ≤ excess f k :=
  avg_nonneg _ (fun g => avg_nonneg _ (fun h => sq_nonneg (k g h - f g h)))

private theorem excess_zero (f k : Predictor) : excess f k = 0 ↔ f = k := by
  constructor
  · intro equal
    funext g h
    have row := (avg_zero _ (fun a => avg_nonneg _ (fun b => sq_nonneg (k a b - f a b)))).mp equal g
    have entry := (avg_zero _ (fun b => sq_nonneg (k g b - f g b))).mp row h
    exact (sub_eq_zero.mp ((sq_eq_zero_iff (a := k g h - f g h)).mp entry)).symm
  · rintro rfl
    simp [excess, avg_const]

private theorem route_eq (s : Bool) : halfSum + sign s • halfDifference = endpoint s := by
  cases s <;> simp [halfSum, halfDifference, sign] <;> module

/-- Visible clock contribution and weight, midpoint and route displacement. -/
structure Instrument where
  visible : Predictor
  weight : ℝ
  midpoint : ℍ[ℝ]
  displacement : ℍ[ℝ]

def measuredLoss (e : Instrument) (f : Predictor) : ℝ :=
  loss e.visible e.weight e.midpoint e.displacement f

def best (e : Instrument) : Predictor := optimal e.visible e.weight e.midpoint

def floorLoss (e : Instrument) : ℝ :=
  e.weight^2 * (2 * Quaternion.normSq e.midpoint * Quaternion.normSq e.displacement +
    (Quaternion.normSq e.displacement)^2) / 16

/-- For any visible predictor the excess above the floor is its squared
distance from the unique minimizing prediction on all 64-by-64 gate pairs. -/
def riskLaw (e : Instrument) (risk : Predictor → ℝ) : Prop :=
  (∀ f, risk f = excess f (best e) + floorLoss e ∧ floorLoss e ≤ risk f ∧
    (risk f = floorLoss e ↔ f = best e)) ∧
  (∀ s, halfSum + sign s • halfDifference = endpoint s) ∧
  (e.midpoint = halfSum → e.displacement = halfDifference →
    risk (best e) = 723 * e.weight^2 / 1448^2)

theorem hidden_route_prediction (e : Instrument) : riskLaw e (measuredLoss e) := by
  have split (f : Predictor) : measuredLoss e f = excess f (best e) + floorLoss e :=
    split_loss _ _ _ _ _
  refine ⟨?_, route_eq, ?_⟩
  · intro f
    rw [split]
    exact ⟨rfl, le_add_of_nonneg_left (excess_nonneg _ _),
      by simpa only [add_eq_right] using excess_zero f (best e)⟩
  · intro hm hd
    rw [split, (excess_zero _ _).mpr rfl, zero_add]
    let q : BilateralRouteMoments.Experiment := ⟨halfDifference,(true,true,true),0⟩
    have units := (BilateralRouteMoments.bilateral_route_moments q).2
    rw [floorLoss, hm, hd, units.2.2.1, units.2.2.2.1]
    ring

end D5.S3.Geometry.UnitQuaternions.HiddenRoutePrediction
