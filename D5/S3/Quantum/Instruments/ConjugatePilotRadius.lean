/- GID: D5/S3/Quantum/Instruments/ConjugatePilotRadius
   generality: G
   mirror-B: D5/B/S3/Quantum/Instruments/ConjugatePilotRadius
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact deterministic error radius of four calibrated conjugate pilot minors includes the saturation of the available swap imbalance. -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace D5.S3.Quantum.Instruments.ConjugatePilotRadius
noncomputable section

/-- Positive gains, an arc phase, a pilot phase, and the total mass available for the two directed swaps. -/
structure Setup where
  g : ℝ
  k : ℝ
  α : ℝ
  β : ℝ
  δ : ℝ
  positiveG : 0 < g
  positiveK : 0 < k
  budget : δ ∈ Set.Icc 0 1
  sinPilot : 0 ≤ Real.sin α
  cosPilot : 0 ≤ Real.cos α
  sinSwap : 0 ≤ Real.sin β
  forward : 0 ≤ 1 - δ*(1-Real.cos β)

/-- A stay has mass 1−mass, the two swap atoms have masses (mass±imbalance)/2. -/
structure Law (P : Setup) where
  mass : ℝ
  imbalance : ℝ
  capacity : mass ≤ P.δ
  balance : |imbalance| ≤ mass

abbrev Table := Bool → Bool → ℝ
def realMoment (P : Setup) (l : Law P) := 1-l.mass*(1-Real.cos P.β)
def imagMoment (P : Setup) (l : Law P) := l.imbalance*Real.sin P.β

/-- Determinant of the two-by-two Hermitian moment matrix of the signal mixed with the ±i pilot. -/
def minor (P : Setup) (phase : Bool) (l : Law P) (second minus : Bool) : ℝ :=
  let g := if second then P.k else P.g
  let x := realMoment P l
  let y := if second then -(imagMoment P l) else imagMoment P l
  let s := if phase then Real.sin P.α else -(Real.sin P.α)
  let c := Real.cos P.α
  let re := g*(c*x-s*y)/2
  let im := (g*(s*x+c*y)+(if minus then -1 else 1))/2
  ((1+g)/2)^2 - (re^2+im^2)

private theorem minor_expand (P : Setup) (phase : Bool) (l : Law P) (second minus : Bool) :
    minor P phase l second minus =
  let g := if second then P.k else P.g
  let x := realMoment P l
  let y := imagMoment P l
  let u := (if phase then x*Real.sin P.α else -(x*Real.sin P.α)) +
    (if second then -(y*Real.cos P.α) else y*Real.cos P.α)
  g/2+(1-x^2-y^2)*g^2/4+(if minus then g*u else -(g*u))/2 := by
  cases phase <;> cases second <;> cases minus <;> dsimp [minor] <;>
    first
    | linear_combination (norm := ring_nf) -(P.g^2/4*((realMoment P l)^2+(imagMoment P l)^2))*(Real.sin_sq_add_cos_sq P.α); done
    | linear_combination (norm := ring) -(P.k^2/4*((realMoment P l)^2+(imagMoment P l)^2))*(Real.sin_sq_add_cos_sq P.α)

def pairRead (P : Setup) (w : Law P × Law P) : Table × Table :=
  (minor P true w.1,minor P false w.2)

def Fits (ε : ℝ) (v : Table × Table) : Prop :=
  ∃ report : Table, (∀ a p, |v.1 a p-report a p|≤ε) ∧
    (∀ a p, |v.2 a p-report a p|≤ε)

def signal (P : Setup) := (1-P.δ*(1-Real.cos P.β))*Real.sin P.α
def width (P : Setup) := P.δ*Real.sin P.β*Real.cos P.α
def radius (P : Setup) : ℝ :=
  max (P.g*P.k*signal P/(P.g+P.k))
    (max (P.g*(signal P-width P)/2) (P.k*(signal P-width P)/2))

private theorem interval_test (g k A B ε : ℝ) (hg : 0<g) (hk : 0<k)
    (hA : 0≤A) (hB : 0≤B) :
    (∃ z, |z|≤B ∧ |A+z|≤2*ε/g ∧ |A-z|≤2*ε/k) ↔
    max (g*k*A/(g+k)) (max (g*(A-B)/2) (k*(A-B)/2))≤ε := by
  have sum : 0<g+k := add_pos hg hk
  rw [max_le_iff, max_le_iff, div_le_iff₀ sum]
  constructor
  · rintro ⟨z,hz,hu,hv⟩
    have zz := abs_le.mp hz
    have u := (le_div_iff₀ hg).mp (abs_le.mp hu).2
    have v := (le_div_iff₀ hk).mp (abs_le.mp hv).2
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_right u hk.le,mul_le_mul_of_nonneg_right v hg.le]
    · constructor
      · nlinarith only [u,mul_le_mul_of_nonneg_right zz.1 hg.le]
      · nlinarith only [v,mul_le_mul_of_nonneg_right zz.2 hk.le]
  · rintro ⟨h₁,h₂,h₃⟩
    have he : 0≤ε := by
      by_contra! n
      exact (not_lt_of_ge ((mul_nonneg (mul_nonneg hg.le hk.le) hA).trans h₁)) (mul_neg_of_neg_of_pos n sum)
    have epg : 0≤2*ε/g := by positivity
    have epk : 0≤2*ε/k := by positivity
    have cross : A-2*ε/k ≤ 2*ε/g-A := by
      field_simp [hk.ne',hg.ne']
      nlinarith only [h₁]
    have lB : A-2*ε/k ≤ B := by
      have r : A-B≤2*ε/k := (le_div_iff₀ hk).mpr (by linarith only [h₃])
      linarith
    have Bg : -B ≤ 2*ε/g-A := by
      have r : A-B≤2*ε/g := (le_div_iff₀ hg).mpr (by linarith only [h₂])
      linarith
    let z := max (-B) (A-2*ε/k)
    have floorB : -B≤z := le_max_left _ _
    have floork : A-2*ε/k≤z := le_max_right _ _
    have upperB : z≤B := max_le (by linarith) lB
    have upperg : z≤2*ε/g-A := max_le Bg cross
    -- Intersect the two contrast intervals with the available swap interval.
    let z' := max z (-(2*ε/g)-A)
    have zz : z≤z' := le_max_left _ _
    have lowg : -(2*ε/g)-A≤z' := le_max_right _ _
    have upB : z'≤B := max_le upperB (by linarith)
    have upg : z'≤2*ε/g-A := max_le upperg (by linarith)
    have upk : z'≤A+2*ε/k := max_le (max_le (by linarith) (by linarith)) (by linarith)
    exact ⟨z',abs_le.mpr ⟨by linarith,upB⟩,abs_le.mpr ⟨by linarith,by linarith⟩,
      abs_le.mpr ⟨by linarith,by linarith⟩⟩

private theorem signed_gap (a b r ε : ℝ) (ha : |a-r|≤ε) (hb : |b-r|≤ε) :
    |a-b|≤2*ε := by
  rcases abs_le.mp ha with ⟨_,_⟩
  rcases abs_le.mp hb with ⟨_,_⟩
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private def transverse (P : Setup) := Real.sin P.β*Real.cos P.α

private theorem from_records (P : Setup) (a b : Law P) (ε : ℝ) (h : Fits ε (pairRead P (a,b))) :
    let A := (realMoment P a+realMoment P b)/2*Real.sin P.α
    let z := (a.imbalance-b.imbalance)/2*transverse P
    |A+z|≤2*ε/P.g ∧ |A-z|≤2*ε/P.k := by
  obtain ⟨r,f,t⟩ := h
  have gap (i p : Bool) := abs_le.mp (signed_gap _ _ (r i p) ε (f i p) (t i p))
  have cancel (i : Bool) := And.intro (gap i false) (gap i true)
  have a₁ := cancel false
  have a₂ := cancel true
  simp only [pairRead,minor_expand,imagMoment,Bool.false_eq_true,ite_false,ite_true] at a₁ a₂
  dsimp only [transverse]
  constructor
  · rw [abs_le, le_div_iff₀ P.positiveG, neg_div',div_le_iff₀ P.positiveG]
    constructor <;> nlinarith only [a₁.1.1,a₁.1.2,a₁.2.1,a₁.2.2]
  · rw [abs_le, le_div_iff₀ P.positiveK, neg_div',div_le_iff₀ P.positiveK]
    constructor <;> nlinarith only [a₂.1.1,a₂.1.2,a₂.2.1,a₂.2.2]

private theorem saturated_records (P : Setup) (z ε : ℝ) (hz : |z|≤width P)
    (hu : |signal P+z|≤2*ε/P.g) (hv : |signal P-z|≤2*ε/P.k) :
    ∃ w : Law P × Law P, Fits ε (pairRead P w) := by
  let c := transverse P
  have hc : 0≤c := mul_nonneg P.sinSwap P.cosPilot
  have W : width P=P.δ*c := by unfold width c transverse;ring
  rw [W] at hz
  obtain ⟨b,hb,bc⟩ : ∃ b : ℝ, |b|≤P.δ ∧ b*c=z := by
    rcases hc.eq_or_lt with h | h
    · rw [←h,mul_zero] at hz
      exact ⟨0,by simpa using P.budget.1,by simp [abs_nonpos_iff.mp hz]⟩
    · exact ⟨z/c,by simpa [abs_div,abs_of_pos h,div_le_iff₀ h] using hz,div_mul_cancel₀ _ h.ne'⟩
  let a : Law P := ⟨P.δ,b,le_rfl,hb⟩
  let a' : Law P := ⟨P.δ,-b,le_rfl,by simpa using hb⟩
  let mid (i : Bool) : ℝ :=
    let g := if i then P.k else P.g
    g/2+(1-(realMoment P a)^2-(imagMoment P a)^2)*g^2/4
  have hs : P.g*|signal P+z|/2≤ε := by linarith only [(le_div_iff₀ P.positiveG).mp hu]
  have ht : P.k*|signal P-z|/2≤ε := by linarith only [(le_div_iff₀ P.positiveK).mp hv]
  have gs := P.positiveG.le
  have ks := P.positiveK.le
  have boundG : |P.g*(signal P+z)/2|≤ε := by simpa [abs_div,abs_mul,abs_of_nonneg gs] using hs
  have boundK : |P.k*(signal P-z)/2|≤ε := by simpa [abs_div,abs_mul,abs_of_nonneg ks] using ht
  have transfer {v t : ℝ} (h : |t|≤ε) (e : v=t ∨ v= -t) : |v|≤ε := by
    rcases e with rfl|rfl <;> simpa using h
  have close (phase i p : Bool) :
      |minor P phase (if phase then a else a') i p-mid i|≤ε := by
    cases i
    · apply transfer boundG
      cases phase <;> cases p <;> rw [minor_expand] <;> dsimp [mid,a,a',signal,realMoment,imagMoment]
      all_goals rw [←bc]; dsimp [c,transverse]; first | left;ring_nf;done | right;ring
    · apply transfer boundK
      cases phase <;> cases p <;> rw [minor_expand] <;> dsimp [mid,a,a',signal,realMoment,imagMoment]
      all_goals rw [←bc]; dsimp [c,transverse]; first | left;ring_nf;done | right;ring
  exact ⟨(a,a'),fun i _ => mid i,close true,close false⟩

/-- The two phase signs admit a common four-minor report exactly at and above this radius. -/
theorem sharp_error_radius (P : Setup) (ε : ℝ) :
    (∃ w : Law P × Law P, Fits ε (pairRead P w)) ↔ radius P≤ε := by
  have nonnegA : 0≤signal P := mul_nonneg P.forward P.sinPilot
  have nonnegB : 0≤width P := mul_nonneg (mul_nonneg P.budget.1 P.sinSwap) P.cosPilot
  constructor
  · rintro ⟨⟨a,b⟩,h⟩
    let A := (realMoment P a+realMoment P b)/2*Real.sin P.α
    let z := (a.imbalance-b.imbalance)/2*transverse P
    have minX (l : Law P) : 1-P.δ*(1-Real.cos P.β)≤realMoment P l := by
      unfold realMoment
      linarith only [mul_le_mul_of_nonneg_right l.capacity (sub_nonneg.mpr (Real.cos_le_one P.β))]
    have minA : signal P≤A := by
      apply mul_le_mul_of_nonneg_right _ P.sinPilot
      linarith [minX a,minX b]
    have zBound : |z|≤width P := by
      have hb (l : Law P) := abs_le.mp (l.balance.trans l.capacity)
      have lim : |(a.imbalance-b.imbalance)/2|≤P.δ := abs_le.mpr
        ⟨by linarith [(hb a).1,(hb b).2],by linarith [(hb a).2,(hb b).1]⟩
      dsimp only [z,transverse,width]
      rw [abs_mul,abs_of_nonneg (mul_nonneg P.sinSwap P.cosPilot),mul_assoc]
      exact mul_le_mul_of_nonneg_right lim (mul_nonneg P.sinSwap P.cosPilot)
    have step := (interval_test P.g P.k A (width P) ε P.positiveG P.positiveK
      (nonnegA.trans minA) nonnegB).mp ⟨z,zBound,from_records P a b ε h⟩
    unfold radius
    apply le_trans _ step
    apply max_le_max
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left minA
        (mul_nonneg P.positiveG.le P.positiveK.le)) (add_nonneg P.positiveG.le P.positiveK.le)
    · apply max_le_max <;> apply div_le_div_of_nonneg_right _ (by norm_num) <;>
        apply mul_le_mul_of_nonneg_left (sub_le_sub_right minA _) <;> first | exact P.positiveG.le | exact P.positiveK.le
  · intro h
    obtain ⟨z,hz,hu,hv⟩ := (interval_test P.g P.k (signal P) (width P) ε
      P.positiveG P.positiveK nonnegA nonnegB).mpr h
    exact saturated_records P z ε hz hu hv

end
end D5.S3.Quantum.Instruments.ConjugatePilotRadius
