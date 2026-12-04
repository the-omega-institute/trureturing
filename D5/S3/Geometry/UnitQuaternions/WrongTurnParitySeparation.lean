/- GID: D5/S3/Geometry/UnitQuaternions/WrongTurnParitySeparation
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/WrongTurnParitySeparation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A fourth native XOR event separates two specified wrong turns under separate prime-clock duration laws. -/
import D5.S3.Geometry.UnitQuaternions.PrimeFlipMountIdentification
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace D5.S3.Geometry.UnitQuaternions.WrongTurnParitySeparation
open MeasureTheory
open PrimeFlipMountIdentification
open PrimeFlipMountIdentification.ChartGate
open PrimeFlipMountIdentification.PrimeMixture
open PrimeFlipMountIdentification.Orientation

/-- Rates use one global order; each of the two candidate charts fits its own dwell law. -/
structure Comparison where
  rates : Triple
  firstLaw : Measure ℝ
  secondLaw : Measure ℝ

/-- The three global one-bit marginals and the probability that the first two reported bits differ. -/
structure Reading where
  i : ℝ
  j : ℝ
  k : ℝ
  parity : ℝ

def admissible (μ : Measure ℝ) : Prop := Integrable (id : ℝ → ℝ) μ ∧ Integrable (fun x : ℝ => x^2) μ

def observation (e : Comparison) (first : Bool) : Reading :=
  let r := e.rates
  let axis : HalfTurnAxis := if first then .i else .j
  let μ := if first then e.firstLaw else e.secondLaw
  let localRates : Triple := if first then r else ⟨r.first,r.second,r.fixed⟩
  let y := mountRead ⟨μ,localRates,axis⟩ true
  let z := mixedEvent μ id r.fixed r.first r.second
    (fun b => (differenceMap axis b).1 ^^ (differenceMap axis b).2.1)
  if first then ⟨y.fixed,y.first,y.second,z⟩ else ⟨y.second,y.fixed,y.first,z⟩

def statistic (r : Triple) (v : Reading) : ℝ :=
  r.second*(r.fixed*v.i+r.first*v.j-r.second*v.k)-
    r.first*(r.fixed+r.first-r.second)*v.parity

def signal (r : Triple) : ℝ := r.second*(r.fixed-r.first)*(r.fixed+r.first-r.second)

private theorem reported_parity (axis : HalfTurnAxis) (which : axis = .i ∨ axis = .j) :
    (fun z : Bits => (differenceMap axis z).1 ^^ (differenceMap axis z).2.1) =
      (fun z : Bits => z.2.2) := by
  funext ⟨i, j, k⟩
  rcases which with rfl | rfl <;> cases i <;> cases j <;> cases k <;> rfl

private theorem parity_mean (μ : Measure ℝ) (r : Triple) (axis : HalfTurnAxis)
    (which : axis = .i ∨ axis = .j) :
    mixedEvent μ id r.fixed r.first r.second
      (fun z => (differenceMap axis z).1 ^^ (differenceMap axis z).2.1) = r.second * M1 μ id := by
  rw [reported_parity axis which]
  exact congrArg Triple.second (prime_flip_mount_identification ⟨μ, r, .i⟩).2.2.1

private theorem i_values (e : Comparison) (h : admissible e.firstLaw) :
    (observation e true).parity = e.rates.second*M1 e.firstLaw id ∧
    statistic e.rates (observation e true) = signal e.rates*M1 e.firstLaw id := by
  let inst : Experiment := ⟨e.firstLaw,e.rates,.i⟩
  have singles := ((prime_flip_mount_identification inst).2.2.2 h.1 h.2).1
  have parity := parity_mean e.firstLaw e.rates .i (Or.inl rfl)
  refine ⟨parity,?_⟩
  change statistic e.rates ⟨(mountRead inst true).fixed,(mountRead inst true).first,
    (mountRead inst true).second,_⟩ = _
  rw [singles]
  simp only [statistic,signal,ite_true,parity,turned,firstMoment,secondMoment,inst]
  ring

private theorem j_values (e : Comparison) (h : admissible e.secondLaw) :
    (observation e false).parity = e.rates.second*M1 e.secondLaw id ∧
    statistic e.rates (observation e false) = 0 := by
  let inst : Experiment := ⟨e.secondLaw,⟨e.rates.first,e.rates.second,e.rates.fixed⟩,.j⟩
  have singles := ((prime_flip_mount_identification inst).2.2.2 h.1 h.2).1
  have parity := parity_mean e.secondLaw e.rates .j (Or.inr rfl)
  refine ⟨parity,?_⟩
  change statistic e.rates ⟨(mountRead inst true).second,(mountRead inst true).fixed,
    (mountRead inst true).first,_⟩ = _
  rw [singles]
  simp only [statistic,Bool.false_eq_true,ite_false,parity,turned,firstMoment,secondMoment,inst]
  ring

private theorem obstructed_calibration (r : Triple) (hc : r.fixed ≠ 0) (ha : r.first ≠ 0)
    (cannot : ∀ x : ℝ, x ≠ 0 → turned r x (x^2) ≠ correct r x) :
    r.fixed*(r.first-r.second)*(r.first+r.second-r.fixed)≠0 := by
  apply mul_ne_zero (mul_ne_zero hc ?_) ?_
  · apply sub_ne_zero.mpr
    intro same
    apply cannot (2*r.first)⁻¹ (inv_ne_zero (mul_ne_zero (by norm_num) ha))
    cases r with
    | mk c a b =>
      change a=b at same
      subst b
      change a≠0 at ha
      unfold turned correct
      congr 1 <;> dsimp <;> field_simp <;> ring
  · apply sub_ne_zero.mpr
    intro sum
    apply cannot r.fixed⁻¹ (inv_ne_zero hc)
    cases r with
    | mk c a b =>
      change a+b=c at sum
      change c≠0 at hc
      unfold turned correct
      congr 1 <;> dsimp <;> field_simp <;> linarith only [sum]

private theorem prime_signal {p q t : ℕ} (hp : p.Prime) (hq : q.Prime) (ht : t.Prime)
    (hpq : p ≠ q) : signal (primeRates p q t) ≠ 0 := by
  let r := primeRates t p q
  have nz (k : ℕ) (hk : k.Prime) : Real.log (k:ℝ)/Real.pi ≠ 0 :=
    div_ne_zero (Real.log_pos (by exact_mod_cast hk.one_lt)).ne' Real.pi_ne_zero
  apply obstructed_calibration r (nz t ht) (nz p hp)
  intro x hx
  let e : Experiment := ⟨Measure.dirac x,r,.i⟩
  have h1 : Integrable (id : ℝ → ℝ) e.duration := integrable_dirac (by simp)
  have h2 : Integrable (fun z : ℝ => z^2) e.duration := integrable_dirac (by simp)
  have h := (prime_flip_mount_identification e).2.2.2 h1 h2
  have moment : firstMoment e = x := by simp [e,firstMoment,M1]
  have square : secondMoment e = x^2 := by simp [e,secondMoment,M2]
  have exc := h.2.2.2.1 ht hp hq hpq rfl (moment ▸ hx) x
  rw [h.1,moment,square] at exc
  exact exc

open D5.S3.TotalVariation.Pinsker (totalVariation)
open Finset

/-- An event read from a law on the observed bits, in ordinary global coordinate order. -/
def readMass (P : Bits → ℝ) : Reading :=
  let E := fun (pred : Bits → Bool) => ∑ z : Bits, if pred z then P z else 0
  ⟨E (fun z => z.1),E (fun z => z.2.1),E (fun z => z.2.2),E (fun z => z.1 ^^ z.2.1)⟩

def vertex (z : Bits) : Reading :=
  let bit := fun b : Bool => if b then (1:ℝ) else 0
  ⟨bit z.1, bit z.2.1, bit z.2.2, bit (z.1 ^^ z.2.1)⟩

private theorem stat_sum (r : Triple) (P : Bits → ℝ) :
    statistic r (readMass P) = ∑ z : Bits, P z * statistic r (vertex z) := by
  simp [statistic,readMass,vertex,Fintype.sum_prod_type]
  ring

/-- The total-variation coefficient is the oscillation of the score on eight observed masks. -/
def scoreSpan (r : Triple) : ℝ :=
  let vals := univ.image (fun z : Bits => statistic r (vertex z))
  vals.max' (univ_nonempty.image _) - vals.min' (univ_nonempty.image _)

private theorem tv_bound (r : Triple) (P Q : Bits → ℝ) (hm : ∑ z,P z = ∑ z,Q z) :
    |statistic r (readMass P)-statistic r (readMass Q)| ≤ scoreSpan r * totalVariation P Q := by
  let w := fun z : Bits => statistic r (vertex z)
  let vals := univ.image w
  let hi := vals.max' (univ_nonempty.image _)
  let lo := vals.min' (univ_nonempty.image _)
  let mid := (hi+lo)/2
  have rad (z : Bits) : |w z-mid| ≤ (hi-lo)/2 := by
    have mem : w z ∈ vals := mem_image_of_mem w (mem_univ z)
    have l := min'_le vals _ mem
    have u := le_max' vals _ mem
    change lo ≤ w z at l
    change w z ≤ hi at u
    apply abs_le.mpr
    dsimp [mid]
    constructor <;> linarith only [l,u]
  have mass : ∑ z,(P z-Q z)=0 := by rw [sum_sub_distrib,hm,sub_self]
  have centered : (∑ z,P z*w z) - (∑ z,Q z*w z) = ∑ z,(P z-Q z)*(w z-mid) := by
    calc
      _ = ∑ z,(P z-Q z)*w z := by simp [sub_mul,sum_sub_distrib]
      _ = (∑ z,(P z-Q z)*w z) - (∑ z,(P z-Q z))*mid := by rw [mass,zero_mul,sub_zero]
      _ = _ := by rw [sum_mul, ←sum_sub_distrib]; apply sum_congr rfl; intro z _; ring
  rw [stat_sum,stat_sum]
  change |(∑ z,P z*w z)-(∑ z,Q z*w z)| ≤ (hi-lo)*totalVariation P Q
  rw [centered]
  calc
    _ ≤ ∑ z,|(P z-Q z)*(w z-mid)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z,|P z-Q z| *((hi-lo)/2) := by
      apply sum_le_sum
      intro z _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (rad z) (abs_nonneg _)
    _ = _ := by rw [←sum_mul]; unfold totalVariation; ring


def comparisonLaw (e : Comparison) (read : Bool → Reading) : Prop :=
  admissible e.firstLaw → admissible e.secondLaw →
    (read true).parity = e.rates.second*M1 e.firstLaw id ∧
    (read false).parity = e.rates.second*M1 e.secondLaw id ∧
    statistic e.rates (read true) = signal e.rates*M1 e.firstLaw id ∧
    statistic e.rates (read false) = 0 ∧
    (∀ {p q t : ℕ}, p.Prime → q.Prime → t.Prime → p ≠ q → e.rates=primeRates p q t →
      M1 e.firstLaw id ≠ 0 → read true ≠ read false) ∧
    (∀ P Q : Bits → ℝ, (∑ z,P z)=(∑ z,Q z) → readMass P=read true → readMass Q=read false →
      |signal e.rates*M1 e.firstLaw id| ≤ scoreSpan e.rates*totalVariation P Q)

/-- The global XOR event calibrates the mean under each specified wrong turn. A linear
contrast eliminates both second moments and every competing second-chart mean. -/
theorem wrong_turn_parity_separation (e : Comparison) : comparisonLaw e (observation e) := by
  intro hi hj
  obtain ⟨ip,isig⟩ := i_values e hi
  obtain ⟨jp,jsig⟩ := j_values e hj
  refine ⟨ip,jp,isig,jsig,?_,?_⟩
  · intro p q t hp hq ht hpq hr hm he
    rw [he,jsig] at isig
    exact (mul_ne_zero (hr ▸ prime_signal hp hq ht hpq) hm) isig.symm
  · intro P Q hm hp hq
    have bound := tv_bound e.rates P Q hm
    simpa only [hp,hq,isig,jsig,sub_zero] using bound

end D5.S3.Geometry.UnitQuaternions.WrongTurnParitySeparation
