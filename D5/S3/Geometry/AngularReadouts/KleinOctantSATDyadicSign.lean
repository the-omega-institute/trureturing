/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATDyadicSign
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATDyadicSign
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Polynomial-precision dyadic unit-column labels suffice to recover all matching counts even if each resulting grid readout incurs absolute error at most a quarter. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATUnitColumn
import D5.S3.Geometry.AngularReadouts.KleinOctantSATSignCounting

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATDyadicSign
set_option autoImplicit false

open KleinOctantSATMatrixReadout KleinOctantSATOneEdgeCancellation KleinOctantSATRootOracle
open KleinOctantSATThresholdSign KleinOctantSATSignCounting KleinOctantSATUnitColumn
variable {q : ℕ}

def resolution (q : ℕ) := 2^(q*q+3)
def fraction (p : Probe q) : ℚ := (p.top:ℚ)/(p.top+p.bottom:ℕ)
def code (p : Probe q) := ⌊fraction p*resolution q⌋₊
def dyadic (p : Probe q) : ℚ := (code p:ℚ)/resolution q

private theorem scale_pos : 0<(resolution q:ℚ) := by unfold resolution; positivity

theorem unit (p : Probe q) : 0≤dyadic p ∧ dyadic p≤1 := by
  have f0 : 0≤fraction p := by unfold fraction; positivity
  have f1 : fraction p≤1 := by
    unfold fraction
    by_cases z : p.top+p.bottom=0
    · simp [z]
    · apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero z) : 0<((p.top+p.bottom:ℕ):ℚ))).2
      simp
  have h := Nat.floor_le (mul_nonneg f0 (scale_pos (q:=q)).le)
  refine ⟨div_nonneg (Nat.cast_nonneg _) scale_pos.le,(div_le_iff₀ scale_pos).2 ?_⟩
  exact h.trans (mul_le_mul_of_nonneg_right f1 scale_pos.le)

theorem code_bound (p : Probe q) : code p≤resolution q := by
  have h := (div_le_iff₀ (scale_pos (q:=q))).mp (unit p).2
  simpa using h

theorem physical_unit (p : Probe q) (v) :
    -1≤KleinOctantSATMatrixReadout.weight (column p.input (dyadic p)) v ∧
    KleinOctantSATMatrixReadout.weight (column p.input (dyadic p)) v≤1 :=
  unit_grid_labels _ (unit p).1 (unit p).2 _

private theorem frac_probe (x : Query q) {N k : ℕ} (hk : k<N) :
    fraction (probe x N k)=center N k := by
  have sum : numerator k+denominator N k=2*N := by unfold numerator denominator; omega
  change (numerator k:ℚ)/((numerator k+denominator N k:ℕ):ℚ)=center N k
  rw [sum]
  simp [numerator,center]

private theorem scale_bound (x : Query q) : 4*((matchings x.1).card:ℚ)<resolution q := by
  have h := binary_bound (count_bound (matchings x.1))
  have lim : 4*(matchings x.1).card<resolution q := by
    unfold resolution
    rw [show q*q+3=q*q+1+2 by omega,pow_add]
    omega
  exact_mod_cast lim

/-- Rounding a single column parameter down to the common dyadic grid shifts the
signed sum up by less than one quarter, independent of the matrix size. -/
theorem rounding (x : Query q) {N k : ℕ} (total : (matchings x.1).card=N) (hk : k<N) :
    let v := value (column x (dyadic (probe x N k)))
    let c := (around x.1 x.2).card-(k:ℚ)-1/2
    c≤v ∧ v<c+1/4 := by
  let p := probe x N k
  have D := scale_pos (q:=q)
  have pos : 0<(N:ℚ) := by exact_mod_cast (show 0<N by omega)
  have f0 : 0≤fraction p := by unfold fraction; positivity
  have lower := Nat.floor_le (mul_nonneg f0 D.le)
  have upper := Nat.lt_floor_add_one (fraction p*resolution q)
  change (code p:ℚ)≤fraction p*resolution q at lower
  change fraction p*resolution q<(code p:ℚ)+1 at upper
  have lo : dyadic p≤fraction p := (div_le_iff₀ D).mpr lower
  have hi : fraction p-dyadic p<1/(resolution q:ℚ) := by
    apply (lt_div_iff₀ D).mpr
    rw [sub_mul,dyadic,div_mul_cancel₀ _ D.ne']
    linarith
  have lim : (1/(resolution q:ℚ))*(N:ℚ)<1/4 := by
    have h := scale_bound x
    rw [total] at h
    rw [one_div_mul_eq_div]
    apply (div_lt_iff₀ D).mpr
    linarith
  have eq := centered x total (by omega) k
  rw [readout,total,←frac_probe x hk] at eq
  dsimp only
  rw [readout,total,←eq]
  change _≤_-(dyadic p)*N ∧ _<_
  constructor
  · linarith [mul_le_mul_of_nonneg_right lo pos.le]
  · have h := (mul_lt_mul_of_pos_right hi pos).trans lim
    linarith [show (fraction p-dyadic p)*N=fraction p*N-dyadic p*N by ring]

/-- The sign of any measurement with this absolute readout accuracy suffices. -/
def measured (read : Query q → ℚ → ℚ) (p : Probe q) := decide (read p.input (dyadic p)<0)

theorem accurate (read : Query q → ℚ → ℚ)
    (err : ∀ p : Probe q, |read p.input (dyadic p)-value (column p.input (dyadic p))|≤1/4) :
    Accurate (measured read) := by
  intro x k hk
  let N := (matchings x.1).card
  let p := probe x N k
  obtain ⟨low,high⟩ := rounding x (N:=N) rfl hk
  obtain ⟨l,r⟩ := abs_le.mp (err p)
  change -(1/4:ℚ)≤read x (dyadic p)-value (column x (dyadic p)) at l
  change read x (dyadic p)-value (column x (dyadic p))≤1/4 at r
  change (around x.1 x.2).card-(k:ℚ)-1/2≤value (column x (dyadic p)) at low
  change value (column x (dyadic p))<(around x.1 x.2).card-(k:ℚ)-1/2+1/4 at high
  simp only [measured,decide_eq_true_eq]
  change read x (dyadic p)<0 ↔ _
  constructor
  · intro neg
    by_contra! no
    have c : (k:ℚ)+1≤(around x.1 x.2).card := by exact_mod_cast no
    linarith
  · intro yes
    have c : ((around x.1 x.2).card:ℚ)≤k := by exact_mod_cast yes
    linarith

theorem measured_count (read : Query q → ℚ → ℚ)
    (err : ∀ p : Probe q, |read p.input (dyadic p)-value (column p.input (dyadic p))|≤1/4)
    (E : Mask q) : (count (measured read) E).1=(matchings E).card :=
  (count_spec (accurate read err) E).1


end D5.S3.Geometry.AngularReadouts.KleinOctantSATDyadicSign
