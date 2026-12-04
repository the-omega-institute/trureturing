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


/-- Distance of the 36 addresses of weights two, three and six in the quarter-step fit. -/
def layerRadius (x : ℝ) : ℝ := ‖(((x-1/4)/2 : ℝ) : Phase)‖

/-- Distance of the other 28 addresses in the same fit. -/
def remainingRadius (x : ℝ) : ℝ := ‖(((x-1/4)/2+1/2 : ℝ) : Phase)‖

def quarterResponseLaw (read : Preparation → ℕ) (p : Preparation) : Prop :=
  read (quarterFit p.x p.radius) =
    (if layerRadius p.x ≤ p.radius then 36 else 0) +
    (if remainingRadius p.x ≤ p.radius then 28 else 0)

private theorem quarter_residue (x r : ℝ) (a : Word 6) :
    ‖(trial (quarterFit x r)).origin + (∑ i∈a, (trial (quarterFit x r)).increments i) -
      value (role a) • (x : Phase)‖ = if a ∈ layers then layerRadius x else remainingRadius x := by
  classical
  let u := (x-1/4)/2
  change ‖((x/2-5/8 : ℝ) : Phase) + (∑ _i∈a, ((1/4 : ℝ) : Phase)) -
    (if role a then (1:ℤ) else 0) • (x : Phase)‖ = _
  rw [Finset.sum_const, ← AddCircle.coe_nsmul, ← AddCircle.coe_add, digit, ← AddCircle.coe_zsmul,
    ← AddCircle.coe_sub, nsmul_eq_mul, zsmul_eq_mul]
  simp only [layers, Finset.mem_filter, Finset.mem_univ, true_and]
  change _ = if a.card=2 ∨ a.card=3 ∨ a.card=6 then ‖(u : Phase)‖ else ‖((u+1/2 : ℝ) : Phase)‖
  have cap := a.card_le_univ
  simp only [Fintype.card_fin] at cap
  generalize hk : a.card=k at cap ⊢
  let residue (j : ℕ) : ℝ := x/2-5/8+(j:ℝ)*(1/4)-((j%2:ℕ):ℝ)*x
  change ‖(residue k : Phase)‖ = _
  have plus (v : ℝ) : ‖((v+1 : ℝ) : Phase)‖=‖(v : Phase)‖ := by rw [AddCircle.coe_add_period]
  have lattice (v : ℝ) : ‖((v-1 : ℝ) : Phase)‖=‖(v : Phase)‖ := by
    convert (plus (v-1)).symm using 2
    congr 1
    ring
  have minus (v : ℝ) : ‖((-v : ℝ) : Phase)‖=‖(v : Phase)‖ := by rw [AddCircle.coe_neg,norm_neg]
  interval_cases k
  · rw [show residue 0=(u+1/2)-1 by dsimp [residue,u]; norm_num; ring, ite_eq_right (by decide)]
    exact lattice (u+1/2)
  · rw [show residue 1=-(u+1/2) by dsimp [residue,u]; norm_num; ring, ite_eq_right (by decide)]
    exact minus (u+1/2)
  · rw [show residue 2=u by dsimp [residue,u]; norm_num; ring, ite_eq_left (by decide)]
  · rw [show residue 3=-u by dsimp [residue,u]; norm_num; ring, ite_eq_left (by decide)]
    exact minus u
  · rw [show residue 4=u+1/2 by dsimp [residue,u]; norm_num; ring, ite_eq_right (by decide)]
  · rw [show residue 5=-(u+1/2)+1 by dsimp [residue,u]; norm_num; ring, ite_eq_right (by decide)]
    exact (plus (-(u+1/2))).trans (minus _)
  · rw [show residue 6=u+1 by dsimp [residue,u]; norm_num; ring, ite_eq_left (by decide)]
    exact plus u

/-- The prescribed quarter-step fit has just two residual distances at every real contrast.
Its closed windows collect the corresponding groups of 36 and 28 addresses. -/
theorem quarter_fit_response (p : Preparation) : quarterResponseLaw observed p := by
  classical
  let fit := quarterFit p.x p.radius
  have row (a : Word 6) : a ∈ retained (trial fit) p.radius ↔
      (if a ∈ layers then layerRadius p.x else remainingRadius p.x) ≤ p.radius := by
    simp only [retained, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_of_eq (congrArg (fun q : ℝ => q ≤ p.radius) (quarter_residue p.x p.radius a))
  have before : (layersᶜ : Finset (Word 6)).card = 28 := by
    rw [Finset.card_compl,layer_size]
    decide
  change (retained (trial fit) p.radius).card =
    (if layerRadius p.x ≤ p.radius then 36 else 0)+(if remainingRadius p.x ≤ p.radius then 28 else 0)
  by_cases h : layerRadius p.x ≤ p.radius <;> by_cases k : remainingRadius p.x ≤ p.radius
  · have all : retained (trial fit) p.radius=Finset.univ := by
      ext a
      rw [row]
      by_cases f : a∈layers <;> simp [f,h,k]
    simp only [all,ite_eq_left h,ite_eq_left k,Finset.card_univ]
    decide
  · have onlyHits : retained (trial fit) p.radius=layers := by
      ext a
      rw [row]
      by_cases f : a∈layers <;> simp [f,h,k]
    simp [onlyHits,layer_size,h,k]
  · have remaining : retained (trial fit) p.radius=layersᶜ := by
      ext a
      rw [row]
      by_cases f : a∈layers <;> simp [f,h,k]
    simp [remaining,before,h,k]
  · have none : retained (trial fit) p.radius=∅ := by
      ext a
      rw [row]
      by_cases f : a∈layers <;> simp [f,h,k]
    simp [none,h,k]

private theorem reaches (x r : ℝ) (lo : 1/5 ≤ x) (hi : x ≤ 2/7)
    (enough : |4*x-1|/8 ≤ r) : 36 ≤ observed (quarterFit x r) := by
  have eq : layerRadius x=|4*x-1|/8 := by
    unfold layerRadius
    rw [(AddCircle.norm_coe_eq_abs_iff (p:=(1:ℝ)) (by norm_num)).2 (by
      rw [abs_le]
      constructor <;> linarith)]
    rw [show (x-1/4)/2=(4*x-1)/8 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<8)]
  have law := quarter_fit_response (quarterFit x r)
  change observed (quarterFit x r) =
    (if layerRadius x ≤ r then 36 else 0) + (if remainingRadius x ≤ r then 28 else 0) at law
  rw [eq,ite_eq_left enough] at law
  omega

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
