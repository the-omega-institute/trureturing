/- GID: D5/S3/Observer/Conditioning/QuarterTurnParityNoise
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/QuarterTurnParityNoise
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Near a quarter turn the first noise radius allowing 36 six-bit parity matches is exactly half the contrast displacement. -/
import D5.S3.Observer.Conditioning.NoisyCubeIntegerAgreement
import D5.S3.Observer.Conditioning.SixBitParityPhaseSpectrum

noncomputable section
namespace D5.S3.Observer.Conditioning.QuarterTurnParityNoise
open NonwrappingCubePhaseFits NoisyCubeIntegerAgreement

/-- The parity target contrast is in turns. The offset and each increment are arbitrary phases. -/
structure Preparation where
  x : ℝ
  radius : ℝ
  origin : Phase
  increments : Fin 6 → Phase

/-- Boolean target on the six-bit parity table. -/
def role (x : Word 6) : Bool := decide (x.card % 2 = 1)
/-- The affine circle trial evaluated by the six-bit readout. -/
def trial (p : Preparation) : Trial 6 := ⟨role, p.x, p.origin, p.increments⟩

/-- Number of six-bit parity residuals within the given closed circle window. -/
def observed (p : Preparation) := noisyScore (trial p) p.radius

/-- The fixed quarter-step fit with the midpoint origin appropriate to a given contrast. -/
def quarterFit (x r : ℝ) : Preparation := ⟨x, r, ((x/2-5/8 : ℝ) : Phase), fun _ => ((1/4 : ℝ) : Phase)⟩

private theorem budget (x : ℝ) (lo : 1/5 ≤ x) (hi : x ≤ 2/7) (k j : ℤ)
    (pos : 1 ≤ k) (cap : k ≤ 4) : |4*x-1| ≤ |(k:ℝ)*x-j| := by
  rw [abs_le]
  have lower := le_abs_self ((k:ℝ)*x-j)
  have upper := neg_le_abs ((k:ℝ)*x-j)
  by_cases nonpos : j ≤ 0
  · have hj : (j:ℝ) ≤ 0 := by exact_mod_cast nonpos
    interval_cases k <;> norm_num at lower upper ⊢ <;> constructor <;> linarith
  · have hj : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
    by_cases one : j=1
    · subst j
      interval_cases k <;> norm_num at lower upper ⊢ <;> constructor <;> linarith
    · have two : 2 ≤ (j:ℝ) := by exact_mod_cast (show 2 ≤ j by omega)
      interval_cases k <;> norm_num at lower upper ⊢ <;> constructor <;> linarith

private theorem clearance (p : Preparation) (lo : 1/5 ≤ p.x) (hi : p.x ≤ 2/7)
    (small : p.radius < |4*p.x-1|/8) : separated 6 (trial p).contrast p.radius := by
  have pos (k : ℤ) (h : 1 ≤ k) (h' : k ≤ 4) : 8*p.radius < ‖k • ((p.x : ℝ) : Phase)‖ := by
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul, UnitAddCircle.norm_eq]
    have hmin := budget p.x lo hi k (round ((k:ℝ)*p.x)) h h'
    linarith
  intro _ k nz cap
  norm_num at cap ⊢
  obtain ⟨lower,upper⟩ := abs_le.mp cap
  by_cases h : 0 < k
  · exact pos k (by omega) upper
  · simpa [trial] using pos (-k) (by omega) (by omega)

private theorem digit (x : Word 6) : (if role x then (1:ℤ) else 0) = (x.card % 2 : ℕ) := by
  have bound := Nat.mod_lt x.card (by decide : 0 < 2)
  by_cases h : x.card % 2 = 1
  · simp [role,h]
  · have zero : x.card % 2 = 0 := by omega
    simp [role,zero]

private theorem integer_cap (p : Preparation) (c : ℤ) (e : Fin 6 → ℤ) :
    integerScore (trial p) c e ≤ 35 := by
  classical
  let w : Phase := ((1/5 : ℝ) : Phase)
  let f : SixBitParityPhaseSpectrum.Trial := ⟨w, c • w, fun i => e i • w⟩
  have lifted : integerScore (trial p) c e ≤ SixBitParityPhaseSpectrum.score f := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨_, eq⟩ := Finset.mem_filter.mp hx
    change c + (∑ i ∈ x, e i) = (if role x then (1:ℤ) else 0) at eq
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change c • w + (∑ i ∈ x, e i • w) = ((x.card % 2 : ℕ) : ℤ) • w
    rw [← Finset.sum_smul, ← add_smul, eq, digit]
  have free (k : ℤ) (h : 0 < k) (cap : k < 5) : k • w ≠ 0 := by
    intro vanish
    change k • (((1/5 : ℝ)) : Phase) = 0 at vanish
    rw [← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff] at vanish
    obtain ⟨m,hm⟩ := vanish
    simp only [zsmul_eq_mul,mul_one] at hm
    have eq : 5*m=k := by exact_mod_cast (show (5:ℝ)*m=k by linarith)
    omega
  have bound := (SixBitParityPhaseSpectrum.parity_fit_optimum f).1
  have val : SixBitParityPhaseSpectrum.optimum f.contrast = 35 := by
    simp [SixBitParityPhaseSpectrum.optimum,f,free 2 (by decide) (by decide),free 4 (by decide) (by decide)]
  exact lifted.trans (val ▸ bound)

private def layers : Finset (Word 6) :=
  Finset.univ.filter fun s => s.card = 2 ∨ s.card = 3 ∨ s.card = 6

private theorem layer_size : layers.card = 36 := by decide +kernel


private theorem reaches (x r : ℝ) (lo : 1/5 ≤ x) (hi : x ≤ 2/7)
    (enough : |4*x-1|/8 ≤ r) : 36 ≤ observed (quarterFit x r) := by
  classical
  let u := (x-1/4)/2
  have bound : |u| ≤ (1:ℝ)/2 := by
    dsimp [u]
    rw [abs_le]
    constructor <;> linarith
  have circle : ‖(u : Phase)‖ = |u| :=
    (AddCircle.norm_coe_eq_abs_iff (p:=(1:ℝ)) (by norm_num)).2 (by simpa using bound)
  have value : |u| = |4*x-1|/8 := by
    have eq : u=(4*x-1)/8 := by dsimp [u]; ring
    rw [eq, abs_div]
    norm_num
  have negCircle : ‖((-u : ℝ) : Phase)‖ = |u| := by
    rw [AddCircle.coe_neg, norm_neg, circle]
  have high : ‖((u+1 : ℝ) : Phase)‖ = |u| := by rw [AddCircle.coe_add_period, circle]
  rw [← layer_size]
  change layers.card ≤ (Finset.univ.filter fun a : Word 6 =>
    ‖((x/2-5/8 : ℝ) : Phase) + (∑ _i ∈ a, ((1/4:ℝ) : Phase)) -
      (if role a then (1:ℤ) else 0) • (x : Phase)‖ ≤ r).card
  apply Finset.card_le_card
  intro a ha
  obtain ⟨_, which⟩ := Finset.mem_filter.mp ha
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [Finset.sum_const, ← AddCircle.coe_nsmul, ← AddCircle.coe_add, digit, ← AddCircle.coe_zsmul,
    ← AddCircle.coe_sub, nsmul_eq_mul, zsmul_eq_mul]
  let residue := x/2-5/8 + (a.card:ℝ)*(1/4) - ((a.card % 2 : ℕ):ℝ)*x
  change ‖(residue : Phase)‖ ≤ r
  rcases which with h|h|h
  · have eq : residue = u := by dsimp [residue,u]; rw [h]; norm_num; ring
    rw [eq,circle,value]
    exact enough
  · have eq : residue = -u := by dsimp [residue,u]; rw [h]; norm_num; ring
    rw [eq,negCircle,value]
    exact enough
  · have eq : residue = u+1 := by dsimp [residue,u]; rw [h]; norm_num; ring
    rw [eq,high,value]
    exact enough

/-- Necessary radius for any supplied readout and the sufficient radius at the prescribed fit. -/
def thresholdLaw (read : Preparation → ℕ) (p : Preparation) : Prop :=
  (36 ≤ read p → |4*p.x-1|/8 ≤ p.radius) ∧
    (|4*p.x-1|/8 ≤ p.radius → 36 ≤ read (quarterFit p.x p.radius))

/-- On the closed arc from one fifth to two sevenths, every fit with at least 36 matches
requires the displayed radius. The specified quarter-step fit attains this threshold. -/
theorem parity_noise_threshold (p : Preparation) (lo : 1/5 ≤ p.x) (hi : p.x ≤ 2/7)
    (nonneg : 0 ≤ p.radius) :
    thresholdLaw observed p := by
  constructor
  · intro hp
    by_contra! below
    have compared := (stable_agreement_comparison (⟨trial p,p.radius⟩ : Window 6)
      nonneg (clearance p lo hi below)).1
    obtain ⟨c,e,_,le⟩ := compared
    have cap := integer_cap p c e
    change observed p ≤ integerScore (trial p) c e at le
    omega
  · exact reaches p.x p.radius lo hi

end D5.S3.Observer.Conditioning.QuarterTurnParityNoise
