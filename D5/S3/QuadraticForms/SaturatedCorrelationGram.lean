/- GID: D5/S3/QuadraticForms/SaturatedCorrelationGram
   generality: I
   mirror-B: D5/B/S3/QuadraticForms/SaturatedCorrelationGram
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Actual PSD correlation angular path saturation, two-anchor clone locking, cross-plane observation inversion and full locked Gram reconstruction with exact two-rank increment. -/
import D5.S3.QuadraticForms.RationalGramAnchor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Matrix
open scoped Matrix
set_option autoImplicit false
namespace D5.S3.QuadraticForms.SaturatedCorrelationGram

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pair (G : Matrix ι ι ℝ) (x y : ι → ℝ) : ℝ := x ⬝ᵥ (G *ᵥ y)
def basis (i : ι) : ι → ℝ := Pi.single i 1

omit [DecidableEq ι] in
theorem pair_add_left (G : Matrix ι ι ℝ) (x y z : ι → ℝ) :
    pair G (x+y) z = pair G x z + pair G y z := by
  simp [pair, add_dotProduct]

omit [DecidableEq ι] in
theorem pair_add_right (G : Matrix ι ι ℝ) (x y z : ι → ℝ) :
    pair G x (y+z) = pair G x y + pair G x z := by
  simp [pair, Matrix.mulVec_add, dotProduct_add]

omit [DecidableEq ι] in
theorem pair_sub_left (G : Matrix ι ι ℝ) (x y z : ι → ℝ) :
    pair G (x-y) z = pair G x z - pair G y z := by
  simp [pair, sub_dotProduct]

omit [DecidableEq ι] in
theorem pair_sub_right (G : Matrix ι ι ℝ) (x y z : ι → ℝ) :
    pair G x (y-z) = pair G x y - pair G x z := by
  simp [pair, Matrix.mulVec_sub, dotProduct_sub]

omit [DecidableEq ι] in
theorem pair_smul_left (G : Matrix ι ι ℝ) (r : ℝ) (x y : ι → ℝ) :
    pair G (r • x) y = r * pair G x y := by
  simp [pair, smul_dotProduct, smul_eq_mul]

omit [DecidableEq ι] in
theorem pair_smul_right (G : Matrix ι ι ℝ) (r : ℝ) (x y : ι → ℝ) :
    pair G x (r • y) = r * pair G x y := by
  simp [pair, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

theorem pair_basis (G : Matrix ι ι ℝ) (i j : ι) :
    pair G (basis i) (basis j) = G i j := by
  simp [pair, basis]

theorem pair_basis_left (G : Matrix ι ι ℝ) (i : ι) (y : ι → ℝ) :
    pair G (basis i) y = (G *ᵥ y) i := by
  simp [pair, basis]

omit [DecidableEq ι] in
theorem pair_nonneg {G : Matrix ι ι ℝ} (hG : G.PosSemidef) (x : ι → ℝ) :
    0 ≤ pair G x x := by
  simpa [pair] using hG.dotProduct_mulVec_nonneg x

omit [DecidableEq ι] in
theorem pair_symm {G : Matrix ι ι ℝ} (hG : G.PosSemidef) (x y : ι → ℝ) :
    pair G x y = pair G y x := by
  simpa [pair] using hG.isHermitian.star_dotProduct_mulVec_comm x y

omit [DecidableEq ι] in
theorem pair_zero_right {G : Matrix ι ι ℝ} (hG : G.PosSemidef) {y : ι → ℝ}
    (hy : pair G y y = 0) (x : ι → ℝ) : pair G x y = 0 := by
  have h := hG.dotProduct_mulVec_zero_iff.mp (by simpa [pair] using hy)
  simp [pair, h]

omit [DecidableEq ι] in
theorem pair_cauchy {G : Matrix ι ι ℝ} (hG : G.PosSemidef) (x y : ι → ℝ) :
    (pair G x y)^2 ≤ pair G x x * pair G y y := by
  by_cases hy : pair G y y = 0
  · simp [hy, pair_zero_right hG hy x]
  · have ht : 0 < pair G y y := lt_of_le_of_ne (pair_nonneg hG y) (Ne.symm hy)
    let a := pair G y y
    let b := pair G x y
    have hz := pair_nonneg hG (a • x - b • y)
    have he : pair G (a • x - b • y) (a • x - b • y) =
        a * (pair G x x * a - b^2) := by
      simp only [pair_sub_left, pair_sub_right, pair_smul_left, pair_smul_right,
        pair_symm hG y x]
      dsimp [a,b]
      ring
    rw [he] at hz
    have h := nonneg_of_mul_nonneg_right hz ht
    dsimp [a,b] at h
    linarith

theorem column_lock {G : Matrix ι ι ℝ} (hG : G.PosSemidef)
    (p q v : ι) (a b c : ℝ)
    (hpp : G p p = 1) (hqq : G q q = 1) (hvv : G v v = 1)
    (hpq : G p q = c) (hvp : G v p = a+b*c) (hvq : G v q = a*c+b)
    (hn : a^2+2*a*b*c+b^2=1) :
    ∀ i, G i v = a*G i p+b*G i q := by
  let r := basis v - (a • basis p + b • basis q)
  have hpq' : G q p = c := by
    calc G q p = pair G (basis q) (basis p) := (pair_basis _ _ _).symm
      _ = pair G (basis p) (basis q) := pair_symm hG _ _
      _ = c := (pair_basis _ _ _).trans hpq
  have hpv : G p v = a+b*c := by
    rw [← pair_basis G p v, pair_symm hG, pair_basis, hvp]
  have hqv : G q v = a*c+b := by
    rw [← pair_basis G q v, pair_symm hG, pair_basis, hvq]
  have hr : pair G r r = 0 := by
    simp only [r, pair_sub_left, pair_sub_right, pair_add_left, pair_add_right,
      pair_smul_left, pair_smul_right, pair_basis, hpp,hqq,hvv,hpq,hpq',hvp,hvq,hpv,hqv]
    nlinarith [hn]
  intro i
  have h := pair_zero_right hG hr (basis i)
  simp only [r, pair_sub_right, pair_add_right, pair_smul_right, pair_basis] at h
  linarith


def Correlation (G : Matrix ι ι ℝ) : Prop :=
  G.PosSemidef ∧ ∀ i, G i i = 1

theorem correlation_symm {G : Matrix ι ι ℝ} (hG : Correlation G) (i j : ι) :
    G i j = G j i := by
  rw [← pair_basis G i j, pair_symm hG.1, pair_basis]

theorem correlation_bounds {G : Matrix ι ι ℝ} (hG : Correlation G) (i j : ι) :
    -1 ≤ G i j ∧ G i j ≤ 1 := by
  have h := pair_cauchy hG.1 (basis i) (basis j)
  simp only [pair_basis, hG.2, one_mul] at h
  constructor <;> nlinarith

noncomputable def angle (G : Matrix ι ι ℝ) (i j : ι) : ℝ := Real.arccos (G i j)

theorem cos_angle {G : Matrix ι ι ℝ} (hG : Correlation G) (i j : ι) :
    Real.cos (angle G i j) = G i j :=
  Real.cos_arccos (correlation_bounds hG i j).1 (correlation_bounds hG i j).2

omit [Fintype ι] [DecidableEq ι] in
theorem angle_nonneg (G : Matrix ι ι ℝ) (i j : ι) : 0 ≤ angle G i j :=
  Real.arccos_nonneg _

omit [Fintype ι] [DecidableEq ι] in
theorem angle_le_pi (G : Matrix ι ι ℝ) (i j : ι) : angle G i j ≤ Real.pi :=
  Real.arccos_le_pi _

theorem angle_triangle {G : Matrix ι ι ℝ} (hG : Correlation G) (i j k : ι) :
    angle G i k ≤ angle G i j + angle G j k := by
  let a := angle G i j
  let b := angle G j k
  have ca : Real.cos a = G i j := cos_angle hG i j
  have cb : Real.cos b = G j k := cos_angle hG j k
  let r := basis i - Real.cos a • basis j
  let t := basis k - Real.cos b • basis j
  have hr : pair G r r = (Real.sin a)^2 := by
    simp only [r, pair_sub_left, pair_sub_right, pair_smul_left, pair_smul_right,
      pair_basis, hG.2, correlation_symm hG j i, ← ca]
    nlinarith [Real.sin_sq_add_cos_sq a]
  have ht : pair G t t = (Real.sin b)^2 := by
    simp only [t, pair_sub_left, pair_sub_right, pair_smul_left, pair_smul_right,
      pair_basis, hG.2, correlation_symm hG k j, ← cb]
    nlinarith [Real.sin_sq_add_cos_sq b]
  have hrt : pair G r t = G i k - Real.cos a * Real.cos b := by
    simp only [r,t,pair_sub_left,pair_sub_right,pair_smul_left,pair_smul_right,
      pair_basis,hG.2, ← ca, ← cb]
    ring
  have hsq := pair_cauchy hG.1 r t
  rw [hr,ht,hrt] at hsq
  have hsa := Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg G i j) (angle_le_pi G i j)
  have hsb := Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg G j k) (angle_le_pi G j k)
  change 0 ≤ Real.sin a at hsa
  change 0 ≤ Real.sin b at hsb
  have hs : 0 ≤ Real.sin a * Real.sin b := mul_nonneg hsa hsb
  have hl : Real.cos a * Real.cos b - Real.sin a * Real.sin b ≤ G i k := by
    by_contra! hh
    have hp := mul_pos_of_neg_of_neg
      (show G i k - Real.cos a*Real.cos b + Real.sin a*Real.sin b < 0 by linarith)
      (show G i k - Real.cos a*Real.cos b - Real.sin a*Real.sin b < 0 by linarith)
    nlinarith [hsq]
  rw [← Real.cos_add] at hl
  by_cases he : a+b ≤ Real.pi
  · have h0 : 0 ≤ a+b := add_nonneg (angle_nonneg G i j) (angle_nonneg G j k)
    have h := Real.arccos_le_arccos hl
    rw [Real.arccos_cos h0 he] at h
    exact h
  · exact (angle_le_pi G i k).trans (le_of_not_ge he)

omit [Fintype ι] [DecidableEq ι] in
theorem angle_eq_of_cos {G : Matrix ι ι ℝ} {i j : ι} {x : ℝ}
    (hx0 : 0 ≤ x) (hxπ : x ≤ Real.pi) (h : G i j = Real.cos x) :
    angle G i j = x := by rw [angle,h,Real.arccos_cos hx0 hxπ]

/-- The actual correlation-matrix angular path estimate, with arbitrary repeated vertices. -/
theorem path_upper {G : Matrix ι ι ℝ} (hG : Correlation G)
    (f : ℕ → ι) (a : ℕ → ℝ) (m : ℕ)
    (hmono : Monotone a)
    (hedge : ∀ j < m, a (j+1)-a j ≤ Real.pi ∧ G (f j) (f (j+1)) = Real.cos (a (j+1)-a j))
    (i d : ℕ) (hid : i+d ≤ m) :
    angle G (f i) (f (i+d)) ≤ a (i+d)-a i := by
  induction d with
  | zero =>
      simp [angle, hG.2]
  | succ d ih =>
      have hi : i+d ≤ m := by omega
      have hj : i+d < m := by omega
      have hd := ih hi
      obtain ⟨hp,he⟩ := hedge (i+d) hj
      have h0 : 0 ≤ a (i+d+1)-a (i+d) := sub_nonneg.mpr (hmono (by omega))
      have heq := angle_eq_of_cos h0 hp he
      have ht := angle_triangle hG (f i) (f (i+d)) (f (i+d+1))
      rw [heq] at ht
      have hsum : angle G (f i) (f (i+d+1)) ≤ a (i+d+1)-a i := by linarith
      simpa only [Nat.add_succ] using hsum

/-- Saturation on a literal Gram path determines the two endpoint correlations exactly. -/
theorem saturated_path_angles {G : Matrix ι ι ℝ} (hG : Correlation G)
    (f : ℕ → ι) (a : ℕ → ℝ) (m : ℕ)
    (hmono : Monotone a) (ha0 : a 0 = 0)
    (ham : a m ≤ Real.pi)
    (hedge : ∀ j < m, a (j+1)-a j ≤ Real.pi ∧ G (f j) (f (j+1)) = Real.cos (a (j+1)-a j))
    (hend : G (f 0) (f m) = Real.cos (a m))
    (j : ℕ) (hj : j ≤ m) :
    angle G (f 0) (f j) = a j ∧ angle G (f j) (f m) = a m-a j := by
  have hm0 : 0 ≤ a m := ha0 ▸ hmono (Nat.zero_le m)
  have he := angle_eq_of_cos hm0 ham hend
  have hleft := path_upper hG f a m hmono hedge 0 j (by omega)
  simp only [Nat.zero_add,ha0,sub_zero] at hleft
  have hright := path_upper hG f a m hmono hedge j (m-j) (by omega)
  have hsum : j+(m-j)=m := by omega
  rw [hsum] at hright
  have ht := angle_triangle hG (f 0) (f j) (f m)
  rw [he] at ht
  constructor <;> linarith

theorem saturated_path_entries {G : Matrix ι ι ℝ} (hG : Correlation G)
    (f : ℕ → ι) (a : ℕ → ℝ) (m : ℕ)
    (hmono : Monotone a) (ha0 : a 0 = 0)
    (ham : a m ≤ Real.pi)
    (hedge : ∀ j < m, a (j+1)-a j ≤ Real.pi ∧ G (f j) (f (j+1)) = Real.cos (a (j+1)-a j))
    (hend : G (f 0) (f m) = Real.cos (a m))
    (j : ℕ) (hj : j ≤ m) :
    G (f 0) (f j) = Real.cos (a j) ∧ G (f j) (f m) = Real.cos (a m-a j) := by
  obtain ⟨h1,h2⟩ := saturated_path_angles hG f a m hmono ha0 ham hedge hend j hj
  constructor
  · rw [← cos_angle hG,h1]
  · rw [← cos_angle hG,h2]


/-- The forced column is the exact two-endpoint linear combination, not just two observed entries. -/
theorem angular_column_lock {G : Matrix ι ι ℝ} (hG : Correlation G)
    (p q v : ι) (θ φ : ℝ) (hs : Real.sin θ ≠ 0)
    (hpq : G p q = Real.cos θ) (hvp : G v p = Real.cos φ)
    (hvq : G v q = Real.cos (θ-φ)) :
    ∀ i, G i v =
      (Real.cos φ - (Real.sin φ / Real.sin θ)*Real.cos θ)*G i p +
      (Real.sin φ / Real.sin θ)*G i q := by
  let b := Real.sin φ / Real.sin θ
  let a := Real.cos φ - b*Real.cos θ
  have hbs : b*Real.sin θ = Real.sin φ := div_mul_cancel₀ _ hs
  have hab : a+b*Real.cos θ = Real.cos φ := by dsimp [a]; ring
  have hsin : 1-Real.cos θ^2 = Real.sin θ^2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hbc : a*Real.cos θ+b = Real.cos (θ-φ) := by
    calc a*Real.cos θ+b = (a+b*Real.cos θ)*Real.cos θ + b*(1-Real.cos θ^2) := by ring
      _ = Real.cos φ*Real.cos θ + b*Real.sin θ^2 := by rw [hab,hsin]
      _ = Real.cos (θ-φ) := by rw [Real.cos_sub,pow_two,← mul_assoc,hbs]; ring
  have hn : a^2+2*a*b*Real.cos θ+b^2=1 := by
    calc a^2+2*a*b*Real.cos θ+b^2 =
        (a+b*Real.cos θ)^2 + b^2*(1-Real.cos θ^2) := by ring
      _ = Real.cos φ^2 + (b*Real.sin θ)^2 := by rw [hab,hsin,mul_pow]
      _ = 1 := by rw [hbs]; nlinarith [Real.sin_sq_add_cos_sq φ]
  exact column_lock hG.1 p q v a b (Real.cos θ) (hG.2 p) (hG.2 q) (hG.2 v)
    hpq (hvp.trans hab.symm) (hvq.trans hbc.symm) hn

theorem saturated_path_column {G : Matrix ι ι ℝ} (hG : Correlation G)
    (f : ℕ → ι) (a : ℕ → ℝ) (m : ℕ)
    (hmono : Monotone a) (ha0 : a 0 = 0)
    (ham0 : 0 < a m) (ham : a m < Real.pi)
    (hedge : ∀ j < m, a (j+1)-a j ≤ Real.pi ∧ G (f j) (f (j+1)) = Real.cos (a (j+1)-a j))
    (hend : G (f 0) (f m) = Real.cos (a m))
    (j : ℕ) (hj : j ≤ m) (i : ι) :
    G i (f j) =
      (Real.cos (a j) - (Real.sin (a j)/Real.sin (a m))*Real.cos (a m))*G i (f 0) +
      (Real.sin (a j)/Real.sin (a m))*G i (f m) := by
  obtain ⟨h1,h2⟩ := saturated_path_entries hG f a m hmono ha0 ham.le hedge hend j hj
  exact angular_column_lock hG (f 0) (f m) (f j) (a m) (a j)
    (Real.sin_pos_of_pos_of_lt_pi ham0 ham).ne' hend
    ((correlation_symm hG _ _).trans h1) h2 i

/-- The second unit plane direction represented as an actual linear combination of Gram columns. -/
noncomputable def axis (p q : ι) (θ : ℝ) : ι → ℝ :=
  (Real.sin θ)⁻¹ • (basis q - Real.cos θ • basis p)

theorem axis_orthonormal {G : Matrix ι ι ℝ} (hG : Correlation G)
    (p q : ι) (θ : ℝ) (hs : Real.sin θ ≠ 0) (hpq : G p q = Real.cos θ) :
    pair G (basis p) (basis p) = 1 ∧
    pair G (axis p q θ) (axis p q θ) = 1 ∧
    pair G (basis p) (axis p q θ) = 0 := by
  have hqp := (correlation_symm hG q p).trans hpq
  have h1 : pair G (basis p) (basis p) = 1 := by rw [pair_basis,hG.2]
  refine ⟨h1,?_,?_⟩
  · simp only [axis,pair_smul_left,pair_smul_right,pair_sub_left,pair_sub_right,
      pair_basis,hG.2,hpq,hqp]
    field_simp [hs]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  · simp only [axis,pair_smul_right,pair_sub_right,pair_basis,hG.2,hpq,mul_one,sub_self,mul_zero]

/-- Lock a unit column by its two plane observations. The anchors need not be endpoints. -/
theorem orthonormal_clone_lock {G : Matrix ι ι ℝ} (hG : Correlation G)
    (x y : ι → ℝ) (hx : pair G x x = 1) (hy : pair G y y = 1) (hxy : pair G x y = 0)
    (l r v : ι) (α β η : ℝ) (hd : Real.sin (β-α) ≠ 0)
    (hl : ∀ i, G i l = Real.cos α*pair G (basis i) x + Real.sin α*pair G (basis i) y)
    (hr : ∀ i, G i r = Real.cos β*pair G (basis i) x + Real.sin β*pair G (basis i) y)
    (hvl : G v l = Real.cos (η-α)) (hvr : G v r = Real.cos (η-β)) :
    ∀ i, G i v = Real.cos η*pair G (basis i) x + Real.sin η*pair G (basis i) y := by
  let A := pair G (basis v) x - Real.cos η
  let B := pair G (basis v) y - Real.sin η
  have h1 : Real.cos α*A+Real.sin α*B=0 := by
    have h := (hl v).symm.trans hvl
    rw [Real.cos_sub] at h
    dsimp [A,B]
    linarith
  have h2 : Real.cos β*A+Real.sin β*B=0 := by
    have h := (hr v).symm.trans hvr
    rw [Real.cos_sub] at h
    dsimp [A,B]
    linarith
  have hdet : Real.cos α*Real.sin β-Real.cos β*Real.sin α ≠ 0 := by
    rw [Real.sin_sub] at hd
    convert hd using 1
    ring
  have ha : A=0 := by
    have h : (Real.cos α*Real.sin β-Real.cos β*Real.sin α)*A=0 := by
      linear_combination Real.sin β*h1-Real.sin α*h2
    exact (mul_eq_zero.mp h).resolve_left hdet
  have hb : B=0 := by
    have h : (Real.cos α*Real.sin β-Real.cos β*Real.sin α)*B=0 := by
      linear_combination Real.cos α*h2-Real.cos β*h1
    exact (mul_eq_zero.mp h).resolve_left hdet
  have hA : pair G (basis v) x = Real.cos η := sub_eq_zero.mp ha
  have hB : pair G (basis v) y = Real.sin η := sub_eq_zero.mp hb
  have hyx : pair G y x = 0 := (pair_symm hG.1 _ _).trans hxy
  have hvx : pair G x (basis v) = Real.cos η := (pair_symm hG.1 _ _).trans hA
  have hvy : pair G y (basis v) = Real.sin η := (pair_symm hG.1 _ _).trans hB
  let z := basis v - (Real.cos η • x + Real.sin η • y)
  have hz : pair G z z = 0 := by
    simp only [z,pair_sub_left,pair_sub_right,pair_add_left,pair_add_right,
      pair_smul_left,pair_smul_right,pair_basis,hG.2,hA,hB,hvx,hvy,hx,hy,hxy,hyx]
    nlinarith [Real.sin_sq_add_cos_sq η]
  intro i
  have h := pair_zero_right hG.1 hz (basis i)
  simp only [z,pair_sub_right,pair_add_right,pair_smul_right,pair_basis] at h
  linarith

/-- A path anchor, expressed in the Gram plane's orthonormal linear coordinates. -/
theorem angular_plane_column {G : Matrix ι ι ℝ} (hG : Correlation G)
    (p q v : ι) (θ φ : ℝ) (hs : Real.sin θ ≠ 0)
    (hpq : G p q = Real.cos θ) (hvp : G v p = Real.cos φ)
    (hvq : G v q = Real.cos (θ-φ)) :
    ∀ i, G i v = Real.cos φ*pair G (basis i) (basis p) +
        Real.sin φ*pair G (basis i) (axis p q θ) := by
  intro i
  rw [angular_column_lock hG p q v θ φ hs hpq hvp hvq i]
  simp only [axis,pair_smul_right,pair_sub_right,pair_basis,div_eq_mul_inv]
  ring

/-- Actual arbitrary interior two-anchor observations lock every entry of the clone. -/
theorem saturated_anchor_clone {G : Matrix ι ι ℝ} (hG : Correlation G)
    (p q l r v : ι) (θ α β η : ℝ)
    (hs : Real.sin θ ≠ 0) (hd : Real.sin (β-α) ≠ 0)
    (hpq : G p q = Real.cos θ)
    (hlp : G l p = Real.cos α) (hlq : G l q = Real.cos (θ-α))
    (hrp : G r p = Real.cos β) (hrq : G r q = Real.cos (θ-β))
    (hvl : G v l = Real.cos (η-α)) (hvr : G v r = Real.cos (η-β)) :
    ∀ i, G i v = Real.cos η*pair G (basis i) (basis p) +
        Real.sin η*pair G (basis i) (axis p q θ) := by
  obtain ⟨hx,hy,hxy⟩ := axis_orthonormal hG p q θ hs hpq
  exact orthonormal_clone_lock hG (basis p) (axis p q θ) hx hy hxy l r v α β η hd
    (angular_plane_column hG p q l θ α hs hpq hlp hlq)
    (angular_plane_column hG p q r θ β hs hpq hrp hrq) hvl hvr



/-- A true Gram-column identity extends to every linear combination of columns. -/
theorem pair_replace_column (G : Matrix ι ι ℝ) (v : ι) (z : ι → ℝ)
    (h : ∀ i, G i v = pair G (basis i) z) (w : ι → ℝ) :
    pair G w (basis v) = pair G w z := by
  have he : G *ᵥ basis v = G *ᵥ z := by
    funext i
    rw [← pair_basis_left,← pair_basis_left,pair_basis,h]
  simp [pair,he]

/-- The cross-edge between two forced leaves is the true overlap of their plane axes. -/
theorem common_plane_cross {G : Matrix ι ι ℝ} (hG : Correlation G)
    (t x y : ι → ℝ) (htt : pair G t t = 1)
    (htx : pair G t x = 0) (hty : pair G t y = 0)
    (v w : ι) (α β : ℝ)
    (hv : ∀ i, G i v = Real.cos α*pair G (basis i) t + Real.sin α*pair G (basis i) x)
    (hw : ∀ i, G i w = Real.cos β*pair G (basis i) t + Real.sin β*pair G (basis i) y) :
    G v w = Real.cos α*Real.cos β + Real.sin α*Real.sin β*pair G x y := by
  let V := Real.cos α • t + Real.sin α • x
  let W := Real.cos β • t + Real.sin β • y
  have hV : ∀ i, G i v = pair G (basis i) V := by
    intro i
    simpa [V,pair_add_right,pair_smul_right] using hv i
  have hW : ∀ i, G i w = pair G (basis i) W := by
    intro i
    simpa [W,pair_add_right,pair_smul_right] using hw i
  calc G v w = pair G (basis v) (basis w) := (pair_basis _ _ _).symm
    _ = pair G (basis v) W := pair_replace_column G w W hW _
    _ = pair G W (basis v) := pair_symm hG.1 _ _
    _ = pair G W V := pair_replace_column G v V hV _
    _ = pair G V W := pair_symm hG.1 _ _
    _ = Real.cos α*Real.cos β + Real.sin α*Real.sin β*pair G x y := by
      have hxt := (pair_symm hG.1 x t).trans htx
      simp only [V,W,pair_add_left,pair_add_right,pair_smul_left,pair_smul_right,
        htt,hty,hxt]
      ring

/-- Given the observed cross-edge, the exact axis correlation, including zero, is recovered. -/
theorem common_plane_cross_inverse {G : Matrix ι ι ℝ} (hG : Correlation G)
    (t x y : ι → ℝ) (htt : pair G t t = 1)
    (htx : pair G t x = 0) (hty : pair G t y = 0)
    (v w : ι) (α β r : ℝ) (hs : Real.sin α*Real.sin β ≠ 0)
    (hv : ∀ i, G i v = Real.cos α*pair G (basis i) t + Real.sin α*pair G (basis i) x)
    (hw : ∀ i, G i w = Real.cos β*pair G (basis i) t + Real.sin β*pair G (basis i) y)
    (hvw : G v w = Real.cos α*Real.cos β + Real.sin α*Real.sin β*r) :
    pair G x y = r := by
  have h := (common_plane_cross hG t x y htt htx hty v w α β hv hw).symm.trans hvw
  have h' : (Real.sin α*Real.sin β)*(pair G x y-r)=0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hs)


/-- Full graph-local consumer: a saturated path and two attachment edges force the clone column. -/
theorem saturated_path_clone {G : Matrix ι ι ℝ} (hG : Correlation G)
    (f : ℕ → ι) (a : ℕ → ℝ) (m : ℕ)
    (hmono : Monotone a) (ha0 : a 0 = 0)
    (ham0 : 0 < a m) (ham : a m < Real.pi)
    (hedge : ∀ j < m, a (j+1)-a j ≤ Real.pi ∧ G (f j) (f (j+1)) = Real.cos (a (j+1)-a j))
    (hend : G (f 0) (f m) = Real.cos (a m))
    (j k : ℕ) (hj : j ≤ m) (hk : k ≤ m)
    (hd : Real.sin (a k-a j) ≠ 0)
    (v : ι) (η : ℝ) (hvj : G v (f j) = Real.cos (η-a j))
    (hvk : G v (f k) = Real.cos (η-a k)) :
    ∀ i, G i v = Real.cos η*pair G (basis i) (basis (f 0)) +
        Real.sin η*pair G (basis i) (axis (f 0) (f m) (a m)) := by
  obtain ⟨hj1,hj2⟩ := saturated_path_entries hG f a m hmono ha0 ham.le hedge hend j hj
  obtain ⟨hk1,hk2⟩ := saturated_path_entries hG f a m hmono ha0 ham.le hedge hend k hk
  exact saturated_anchor_clone hG (f 0) (f m) (f j) (f k) v (a m) (a j) (a k) η
    (Real.sin_pos_of_pos_of_lt_pi ham0 ham).ne' hd hend
    ((correlation_symm hG _ _).trans hj1) hj2
    ((correlation_symm hG _ _).trans hk1) hk2 hvj hvk

/-- The master-copy gadget forces an exact repeated anchor without an observed equality edge. -/
theorem saturated_path_clone_zero {G : Matrix ι ι ℝ} (hG : Correlation G)
    (f : ℕ → ι) (a : ℕ → ℝ) (m : ℕ)
    (hmono : Monotone a) (ha0 : a 0 = 0)
    (ham0 : 0 < a m) (ham : a m < Real.pi)
    (hedge : ∀ j < m, a (j+1)-a j ≤ Real.pi ∧ G (f j) (f (j+1)) = Real.cos (a (j+1)-a j))
    (hend : G (f 0) (f m) = Real.cos (a m))
    (j k : ℕ) (hj : j ≤ m) (hk : k ≤ m)
    (hd : Real.sin (a k-a j) ≠ 0)
    (v : ι) (hvj : G v (f j) = Real.cos (-a j))
    (hvk : G v (f k) = Real.cos (-a k)) :
    ∀ i, G i v = G i (f 0) := by
  have h := saturated_path_clone hG f a m hmono ha0 ham0 ham hedge hend j k hj hk hd v 0
    (by simpa only [zero_sub] using hvj) (by simpa only [zero_sub] using hvk)
  intro i
  simpa [pair_basis] using h i

section RankBridge
open D5.S3.QuadraticForms.RationalGramAnchor

abbrev MasterIndex (ι : Type*) := Fin 1 ⊕ (Fin 1 ⊕ ι)

noncomputable def twoAnchor (B : Matrix ι ι ℝ) : Matrix (MasterIndex ι) (MasterIndex ι) ℝ :=
  separated (separated B)

omit [DecidableEq ι] in
theorem twoAnchor_rank (B : Matrix ι ι ℝ) : (twoAnchor B).rank = 2+B.rank := by
  rw [twoAnchor,separated_rank,separated_rank]
  omega

omit [DecidableEq ι] in
theorem separated_psd_iff (B : Matrix ι ι ℝ) : (separated B).PosSemidef ↔ B.PosSemidef := by
  simpa [separated,attach] using (attach_psd_iff B (0 : Matrix (Fin 1) ι ℝ))

omit [DecidableEq ι] in
theorem twoAnchor_psd_iff (B : Matrix ι ι ℝ) : (twoAnchor B).PosSemidef ↔ B.PosSemidef := by
  rw [twoAnchor,separated_psd_iff,separated_psd_iff]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

noncomputable def extendGram (B : Matrix ι ι ℝ) (L : Matrix κ (MasterIndex ι) ℝ) : Matrix κ κ ℝ :=
  L * twoAnchor B * L.transpose

omit [DecidableEq κ] in
theorem extendGram_recover (B : Matrix ι ι ℝ) (L : Matrix κ (MasterIndex ι) ℝ)
    (R : Matrix (MasterIndex ι) κ ℝ) (h : R*L=1) :
    R * extendGram B L * R.transpose = twoAnchor B := by
  calc
    R*extendGram B L*R.transpose = (R*L)*twoAnchor B*(R*L).transpose := by
      simp [extendGram,Matrix.transpose_mul,Matrix.mul_assoc]
    _ = twoAnchor B := by rw [h]; simp

omit [DecidableEq κ] in
theorem extendGram_rank (B : Matrix ι ι ℝ) (L : Matrix κ (MasterIndex ι) ℝ)
    (R : Matrix (MasterIndex ι) κ ℝ) (h : R*L=1) :
    (extendGram B L).rank = 2+B.rank := by
  have h₁ : (extendGram B L).rank ≤ (twoAnchor B).rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have h₂ : (twoAnchor B).rank ≤ (extendGram B L).rank := by
    rw [← extendGram_recover B L R h]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  rw [le_antisymm h₁ h₂,twoAnchor_rank]

omit [DecidableEq κ] in
theorem extendGram_psd_iff (B : Matrix ι ι ℝ) (L : Matrix κ (MasterIndex ι) ℝ)
    (R : Matrix (MasterIndex ι) κ ℝ) (h : R*L=1) :
    (extendGram B L).PosSemidef ↔ B.PosSemidef := by
  constructor
  · intro hp
    have hp' := hp.mul_mul_conjTranspose_same R
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,extendGram_recover B L R h] at hp'
    exact (twoAnchor_psd_iff B).mp hp'
  · intro hp
    have hp' := ((twoAnchor_psd_iff B).mpr hp).mul_mul_conjTranspose_same L
    simpa [extendGram,Matrix.conjTranspose_eq_transpose_of_trivial] using hp'

def masterT : MasterIndex ι := Sum.inl 0
def masterU : MasterIndex ι := Sum.inr (Sum.inl 0)
def oldIndex (i : ι) : MasterIndex ι := Sum.inr (Sum.inr i)

/-- The actual left inverse obtained from the master anchor and every plane terminal. -/
noncomputable def terminalLeft (t q : κ) (f : ι → κ) (c s : ℝ) :
    Matrix (MasterIndex ι) κ ℝ :=
  Sum.elim (fun _ => basis t) (Sum.elim
    (fun _ => s⁻¹ • (basis q - c • basis t))
    (fun i => s⁻¹ • (basis (f i) - c • basis t)))

omit [Fintype ι] in
theorem terminalLeft_inverse (L : Matrix κ (MasterIndex ι) ℝ)
    (t q : κ) (f : ι → κ) (c s : ℝ) (hs : s ≠ 0)
    (ht : L t = basis (masterT : MasterIndex ι))
    (hq : L q = c • basis (masterT : MasterIndex ι) + s • basis (masterU : MasterIndex ι))
    (hf : ∀ i, L (f i) = c • basis (masterT : MasterIndex ι) + s • basis (oldIndex i)) :
    terminalLeft t q f c s * L = 1 := by
  ext i j
  cases i with
  | inl i =>
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      change (basis t) ⬝ᵥ (fun k => L k j) = (1 : Matrix (MasterIndex ι) (MasterIndex ι) ℝ) (Sum.inl 0) j
      simp [basis,ht,masterT,Matrix.one_apply,Pi.single_apply,eq_comm]
  | inr i =>
      cases i with
      | inl i =>
          have hi : i = 0 := Subsingleton.elim _ _
          subst i
          change (s⁻¹ • (basis q - c • basis t)) ⬝ᵥ (fun k => L k j) =
            (1 : Matrix (MasterIndex ι) (MasterIndex ι) ℝ) (Sum.inr (Sum.inl 0)) j
          simp only [smul_dotProduct,sub_dotProduct,basis,single_dotProduct,one_mul,smul_eq_mul]
          rw [show L q j = (c • basis (masterT : MasterIndex ι) + s • basis (masterU : MasterIndex ι)) j from congrFun hq j,
              show L t j = basis (masterT : MasterIndex ι) j from congrFun ht j]
          simp [basis,masterT,masterU,Matrix.one_apply,hs,Pi.single_apply,eq_comm]
      | inr i =>
          change (s⁻¹ • (basis (f i) - c • basis t)) ⬝ᵥ (fun k => L k j) =
            (1 : Matrix (MasterIndex ι) (MasterIndex ι) ℝ) (Sum.inr (Sum.inr i)) j
          simp only [smul_dotProduct,sub_dotProduct,basis,single_dotProduct,one_mul,smul_eq_mul]
          rw [show L (f i) j = (c • basis (masterT : MasterIndex ι) + s • basis (oldIndex i)) j from congrFun (hf i) j,
              show L t j = basis (masterT : MasterIndex ι) j from congrFun ht j]
          simp [basis,masterT,oldIndex,Matrix.one_apply,hs,Pi.single_apply,eq_comm]

/-- The exact rank and PSD statement on the actual coefficient table forced by the terminal graph. -/
theorem terminal_extend_iff_rank (B : Matrix ι ι ℝ) (L : Matrix κ (MasterIndex ι) ℝ)
    (t q : κ) (f : ι → κ) (c s : ℝ) (hs : s ≠ 0)
    (ht : L t = basis (masterT : MasterIndex ι))
    (hq : L q = c • basis (masterT : MasterIndex ι) + s • basis (masterU : MasterIndex ι))
    (hf : ∀ i, L (f i) = c • basis (masterT : MasterIndex ι) + s • basis (oldIndex i)) :
    ((extendGram B L).PosSemidef ↔ B.PosSemidef) ∧ (extendGram B L).rank = 2+B.rank := by
  have h := terminalLeft_inverse L t q f c s hs ht hq hf
  exact ⟨extendGram_psd_iff B L _ h,extendGram_rank B L _ h⟩


omit [DecidableEq ι] [DecidableEq κ] in
/-- When the graph has forced all columns and the recovered two-axis Gram, no other entries remain. -/
theorem full_locked_gram {G : Matrix κ κ ℝ} (hG : G.PosSemidef)
    (B : Matrix ι ι ℝ) (L : Matrix κ (MasterIndex ι) ℝ) (R : Matrix (MasterIndex ι) κ ℝ)
    (haxes : R*G*R.transpose = twoAnchor B)
    (hlock : G*(L*R).transpose = G) :
    G = extendGram B L := by
  have hsym : G.transpose = G := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq
  have hl : L*R*G=G := by
    have h := congrArg Matrix.transpose hlock
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,hsym] using h
  calc
    G = (L*R)*G*(L*R).transpose := by rw [hl,hlock]
    _ = L*(R*G*R.transpose)*L.transpose := by simp [Matrix.transpose_mul,Matrix.mul_assoc]
    _ = extendGram B L := by rw [haxes]; rfl

omit [DecidableEq κ] in
/-- The completed locked fiber has exactly the recovered Gram rank and PSD equivalence. -/
theorem full_locked_rank {G : Matrix κ κ ℝ} (hG : G.PosSemidef)
    (B : Matrix ι ι ℝ) (L : Matrix κ (MasterIndex ι) ℝ) (R : Matrix (MasterIndex ι) κ ℝ)
    (haxes : R*G*R.transpose = twoAnchor B)
    (hlock : G*(L*R).transpose = G) (hleft : R*L=1) :
    B.PosSemidef ∧ G.rank=2+B.rank := by
  have h := full_locked_gram hG B L R haxes hlock
  refine ⟨(extendGram_psd_iff B L R hleft).mp (h ▸ hG),?_⟩
  rw [h,extendGram_rank B L R hleft]

end RankBridge

end D5.S3.QuadraticForms.SaturatedCorrelationGram
