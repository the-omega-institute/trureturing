/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPSeamCollar
   generality: G
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPSeamCollar
   mirror-E: none(waiver:hyperideal-shared-face-collar)
   anchors: []
   utility: none
   digest: Exact two-sided Gram seam isometry and open metric collar at strict hyperideal face points. -/

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

open scoped Matrix
namespace D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPSeamCollar
open Matrix

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coefficient form of a tetrahedron relative to a labelled face.
The second coordinate is the coefficient of the vertex opposite the face. -/
def gram (A : Matrix ι ι ℝ) (a : ι → ℝ) (c : ℝ)
    (p q : (ι → ℝ) × ℝ) : ℝ :=
  p.1 ⬝ᵥ (A *ᵥ q.1) + p.2 * (a ⬝ᵥ q.1) +
    q.2 * (a ⬝ᵥ p.1) + c * p.2 * q.2

/-- The canonical orthogonal projection into the shared face. -/
def projection (A : Matrix ι ι ℝ) (a : ι → ℝ) (p : (ι → ℝ) × ℝ) : ι → ℝ :=
  p.1 + p.2 • (A⁻¹ *ᵥ a)

/-- Coefficient of squared normal displacement after eliminating tangent coordinates. -/
def normalSq (A : Matrix ι ι ℝ) (a : ι → ℝ) (c : ℝ) : ℝ :=
  c - (a ⬝ᵥ (A⁻¹ *ᵥ a))

private theorem A_solver (A : Matrix ι ι ℝ) (hA : IsUnit A.det) (a : ι → ℝ) :
    A *ᵥ (A⁻¹ *ᵥ a) = a := by
  rw [mulVec_mulVec, mul_nonsing_inv _ hA, one_mulVec]

/-- A Schur decomposition of the *literal* Gram form, including mixed pairs. -/
theorem gram_split (A : Matrix ι ι ℝ) (hA : IsUnit A.det) (hs : Aᵀ = A)
    (a : ι → ℝ) (c : ℝ) (p q : (ι → ℝ) × ℝ) :
    gram A a c p q =
      projection A a p ⬝ᵥ (A *ᵥ projection A a q) + normalSq A a c * p.2 * q.2 := by
  let k := A⁻¹ *ᵥ a
  have hk : A *ᵥ k = a := A_solver A hA a
  have hk' : k ᵥ* A = a := by rw [← hs, vecMul_transpose, hk]
  have hcross : k ⬝ᵥ (A *ᵥ q.1) = a ⬝ᵥ q.1 := by
    rw [dotProduct_mulVec, hk']
  have hcomm : p.1 ⬝ᵥ a = a ⬝ᵥ p.1 := dotProduct_comm _ _
  have hcomm' : k ⬝ᵥ a = a ⬝ᵥ k := dotProduct_comm _ _
  unfold gram projection normalSq
  change _ = (p.1 + p.2 • k) ⬝ᵥ (A *ᵥ (q.1 + q.2 • k)) + (c - a ⬝ᵥ k) * p.2 * q.2
  simp only [mulVec_add, mulVec_smul, hk, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hcross, hcomm, hcomm']
  ring

/-- The seam map, specified by the positive ratio of the normal lengths.
The minus sign is essential: paired inside half-chambers are on opposite sides. -/
def across (A : Matrix ι ι ℝ) (a b : ι → ℝ) (r : ℝ) (p : (ι → ℝ) × ℝ) :
    (ι → ℝ) × ℝ :=
  (projection A a p - (-r * p.2) • (A⁻¹ *ᵥ b), -r * p.2)

theorem across_face (A : Matrix ι ι ℝ) (a b x : ι → ℝ) (r : ℝ) :
    across A a b r (x, 0) = (x, 0) := by simp [across, projection]

theorem across_projection (A : Matrix ι ι ℝ) (a b : ι → ℝ) (r : ℝ)
    (p : (ι → ℝ) × ℝ) :
    projection A b (across A a b r p) = projection A a p := by
  simp [projection, across]

theorem across_switches_side (A : Matrix ι ι ℝ) (a b : ι → ℝ) (r : ℝ)
    (hr : 0 < r) (p : (ι → ℝ) × ℝ) :
    (0 < (across A a b r p).2 ↔ p.2 < 0) ∧
    ((across A a b r p).2 < 0 ↔ 0 < p.2) := by
  change (0 < -r * p.2 ↔ p.2 < 0) ∧ (-r * p.2 < 0 ↔ 0 < p.2)
  rw [neg_mul]
  constructor
  · constructor
    · intro h
      by_contra! hp
      linarith [mul_nonneg hr.le hp]
    · intro h
      linarith [mul_neg_of_pos_of_neg hr h]
  · constructor
    · intro h
      by_contra! hp
      linarith [mul_nonpos_of_nonneg_of_nonpos hr.le hp]
    · intro h
      linarith [mul_pos hr h]

theorem across_inverse (A : Matrix ι ι ℝ) (a b : ι → ℝ) (r s : ℝ)
    (hrs : s*r = 1) (p : (ι → ℝ) × ℝ) :
    across A b a s (across A a b r p) = p := by
  have hh : -s * (-r * p.2) = p.2 := by
    calc
      _ = (s*r)*p.2 := by ring
      _ = _ := by rw [hrs, one_mul]
  change (projection A b (across A a b r p) - (-s * (-r * p.2)) • (A⁻¹ *ᵥ a),
    -s * (-r * p.2)) = p
  rw [across_projection, hh]
  simp [projection]

/-- The opposite-side ambient Gram isometry extends the identity on the face,
rather than merely comparing lengths of points already on the face. -/
theorem across_gram (A : Matrix ι ι ℝ) (hA : IsUnit A.det) (hs : Aᵀ = A)
    (a b : ι → ℝ) (c d r : ℝ)
    (hr : normalSq A b d * r^2 = normalSq A a c)
    (p q : (ι → ℝ) × ℝ) :
    gram A b d (across A a b r p) (across A a b r q) = gram A a c p q := by
  rw [gram_split A hA hs, gram_split A hA hs, across_projection, across_projection]
  congr 1
  change normalSq A b d * (-r * p.2) * (-r * q.2) =
    normalSq A a c * p.2 * q.2
  rw [← hr]
  ring

/-- Positive Schur complements supply the canonical scale with no extra witness. -/
theorem positive_scale (q₁ q₂ : ℝ) (h₁ : 0 < q₁) (h₂ : 0 < q₂) :
    0 < Real.sqrt (q₁ / q₂) ∧ q₂ * (Real.sqrt (q₁ / q₂))^2 = q₁ := by
  have h : 0 < q₁ / q₂ := div_pos h₁ h₂
  refine ⟨Real.sqrt_pos.mpr h, ?_⟩
  rw [Real.sq_sqrt h.le, mul_comm, div_mul_cancel₀ _ h₂.ne']

/-- Full Gram in a split labelling, with the final index the opposite vertex. -/
def fullGram (A : Matrix ι ι ℝ) (a : ι → ℝ) (c : ℝ) :
    Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  fromBlocks A (of fun i _ => a i) (of fun _ j => a j) (of fun _ _ => c)

/-- Direct conversion of actual full and facial determinant data into the
normal-length scalar, fixing its sign without a separately assumed normal. -/
theorem fullGram_det (A : Matrix ι ι ℝ) (hA : IsUnit A.det)
    (a : ι → ℝ) (c : ℝ) :
    (fullGram A a c).det = A.det * normalSq A a c := by
  let B : Matrix ι Unit ℝ := of fun i _ => a i
  let C : Matrix Unit ι ℝ := of fun _ j => a j
  let D : Matrix Unit Unit ℝ := of fun _ _ => c
  let L : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ := fromBlocks 1 0 (-(C*A⁻¹)) 1
  have hl : L.det = 1 := by
    dsimp [L]
    rw [det_fromBlocks_zero₁₂, det_one, det_one, one_mul]
  have hz : C-(C*A⁻¹)*A = 0 := by
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hA, Matrix.mul_one, sub_self]
  have hp : L * fullGram A a c = fromBlocks A B 0 (D-C*A⁻¹*B) := by
    change fromBlocks 1 0 (-(C*A⁻¹)) 1 * fromBlocks A B C D = _
    rw [fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.neg_mul, neg_add_eq_sub, hz]
  have hd := congrArg Matrix.det hp
  rw [det_mul, hl, one_mul, det_fromBlocks_zero₂₁, det_unique (n := Unit)] at hd
  rw [hd]
  unfold normalSq
  rw [Matrix.mul_assoc]
  simp only [Matrix.sub_apply, mul_apply, Matrix.mulVec, dotProduct]
  rfl

theorem normalSq_pos_of_det (A : Matrix ι ι ℝ) (hA : A.det < 0)
    (a : ι → ℝ) (c : ℝ) (hG : (fullGram A a c).det < 0) :
    0 < normalSq A a c := by
  rw [fullGram_det A (isUnit_iff_ne_zero.mpr hA.ne) a c] at hG
  by_contra! h
  exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hA.le h)) hG

def faceGram3 (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1,-x,-y; -x,1,-z; -y,-z,1]

theorem faceGram3_symm (x y z : ℝ) : (faceGram3 x y z)ᵀ = faceGram3 x y z := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Hyperideal face minors are strictly negative, including arbitrarily
short positive edge lengths: the three given values are length coshes. -/
theorem faceGram3_det_neg (x y z : ℝ) (hx : 1 < x) (hy : 1 < y) (hz : 1 < z) :
    (faceGram3 x y z).det < 0 := by
  have e : (faceGram3 x y z).det = 1-x^2-y^2-z^2-2*x*y*z := by
    rw [det_fin_three]
    simp [faceGram3]
    ring
  rw [e]
  have hxyz : 0 < x*y*z := by positivity
  nlinarith only [hx, sq_nonneg (x-1), sq_nonneg y, sq_nonneg z, hxyz]

/-- One genuine ambient seam bridge in each direction, from the two
negative full Gram determinants and the actual shared facial determinant. -/
theorem determinant_controlled_collar (A : Matrix ι ι ℝ) (hA : A.det < 0)
    (hs : Aᵀ = A) (a b : ι → ℝ) (c d : ℝ)
    (hG : (fullGram A a c).det < 0) (hH : (fullGram A b d).det < 0) :
    ∃ r : ℝ, 0 < r ∧
      (∀ x, across A a b r (x,0) = (x,0)) ∧
      (∀ p, 0 < (across A a b r p).2 ↔ p.2 < 0) ∧
      (∀ p, across A b a r⁻¹ (across A a b r p) = p) ∧
      (∀ q, across A a b r (across A b a r⁻¹ q) = q) ∧
      (∀ p q, gram A b d (across A a b r p) (across A a b r q) = gram A a c p q) := by
  obtain ⟨hr, hrr⟩ := positive_scale _ _
    (normalSq_pos_of_det A hA a c hG) (normalSq_pos_of_det A hA b d hH)
  exact ⟨_, hr, fun x => across_face A a b x _,
    fun p => (across_switches_side A a b _ hr p).1,
    fun p => across_inverse A a b _ _ (inv_mul_cancel₀ hr.ne') p,
    fun q => across_inverse A b a _ _ (mul_inv_cancel₀ hr.ne') q,
    across_gram A (isUnit_iff_ne_zero.mpr hA.ne) hs a b c d _ hrr⟩

/-- Strict truncation/support inequalities except the sign of the omitted
coordinate, so the region extends to a two-sided ambient neighborhood. -/
def collarMargin (A : Matrix ι ι ℝ) (a : ι → ℝ) (c : ℝ) :
    Set ((ι → ℝ) × ℝ) :=
  {p | (∀ i, 0 < p.1 i) ∧ (∀ i, (A *ᵥ p.1) i + p.2*a i < 0) ∧
       a ⬝ᵥ p.1 + c*p.2 < 0 ∧ gram A a c p p < 0}

theorem continuous_across (A : Matrix ι ι ℝ) (a b : ι → ℝ) (r : ℝ) :
    Continuous (across A a b r) := by
  unfold across
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    change Continuous (fun p : (ι → ℝ) × ℝ =>
      p.1 i + p.2*(A⁻¹ *ᵥ a) i - (-r*p.2)*(A⁻¹ *ᵥ b) i)
    fun_prop
  · fun_prop

omit [DecidableEq ι] in
theorem isOpen_collarMargin (A : Matrix ι ι ℝ) (a : ι → ℝ) (c : ℝ) :
    IsOpen (collarMargin A a c) := by
  have hp : IsOpen ({p : (ι → ℝ) × ℝ | ∀ i, 0 < p.1 i}) := by
    have he : ({p : (ι → ℝ) × ℝ | ∀ i, 0 < p.1 i}) =
        ⋂ i, {p : (ι → ℝ) × ℝ | 0 < p.1 i} := by ext; simp
    rw [he]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (by fun_prop))
  have hA (i : ι) : Continuous (fun p : (ι → ℝ) × ℝ => (A *ᵥ p.1) i) := by
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ (fun j _ => by fun_prop)
  have hq : IsOpen ({p : (ι → ℝ) × ℝ | ∀ i, (A *ᵥ p.1) i+p.2*a i < 0}) := by
    have he : ({p : (ι → ℝ) × ℝ | ∀ i, (A *ᵥ p.1) i+p.2*a i < 0}) =
        ⋂ i, {p : (ι → ℝ) × ℝ | (A *ᵥ p.1) i+p.2*a i < 0} := by ext; simp
    rw [he]
    exact isOpen_iInter_of_finite (fun i =>
      isOpen_lt ((hA i).add (by fun_prop)) continuous_const)
  have hdot : Continuous (fun p : (ι → ℝ) × ℝ => a ⬝ᵥ p.1) := by
    simp only [dotProduct]
    exact continuous_finsetSum _ (fun i _ => by fun_prop)
  have hg : Continuous (fun p : (ι → ℝ) × ℝ => p.1 ⬝ᵥ (A *ᵥ p.1)) := by
    simp only [dotProduct]
    exact continuous_finsetSum _ (fun i _ =>
      ((continuous_apply i).comp continuous_fst).mul (hA i))
  have hr := isOpen_lt (hdot.add (by fun_prop :
    Continuous (fun p : (ι → ℝ) × ℝ => c*p.2))) (continuous_const (y := (0 : ℝ)))
  have hs : IsOpen ({p : (ι → ℝ) × ℝ | gram A a c p p < 0}) := by
    apply isOpen_lt _ continuous_const
    unfold gram
    exact ((hg.add (continuous_snd.mul hdot)).add (continuous_snd.mul hdot)).add (by fun_prop)
  exact hp.inter (hq.inter (hr.inter hs))

/-- Normalized radial hyperboloid distance readout, literally part of the
Gram coordinate model. -/
def radialCosh (A : Matrix ι ι ℝ) (a : ι → ℝ) (c : ℝ)
    (p q : (ι → ℝ) × ℝ) : ℝ :=
  -gram A a c p q / (Real.sqrt (-gram A a c p p) * Real.sqrt (-gram A a c q q))

/-- Every strict face point has an actual open two-sided neighborhood in
Gram coordinates. The two physical half-neighborhoods, not just points
on the seam, have identical radial metric after unfolding. -/
theorem open_metric_collar (A : Matrix ι ι ℝ) (hA : A.det < 0)
    (hs : Aᵀ = A) (a b : ι → ℝ) (c d : ℝ)
    (hG : (fullGram A a c).det < 0) (hH : (fullGram A b d).det < 0)
    (x : ι → ℝ) (hx : (x,0) ∈ collarMargin A a c) (hx' : (x,0) ∈ collarMargin A b d) :
    ∃ r : ℝ, ∃ U : Set ((ι → ℝ) × ℝ), 0 < r ∧ IsOpen U ∧ (x,0) ∈ U ∧
      (∀ y, across A a b r (y,0) = (y,0)) ∧
      (∀ p, across A b a r⁻¹ (across A a b r p) = p) ∧
      (∀ q, across A a b r (across A b a r⁻¹ q) = q) ∧
      (∀ p ∈ U, p ∈ collarMargin A a c ∧ across A a b r p ∈ collarMargin A b d ∧
        (0 ≤ (across A a b r p).2 ↔ p.2 ≤ 0)) ∧
      (∀ p q, radialCosh A b d (across A a b r p) (across A a b r q) =
        radialCosh A a c p q) := by
  obtain ⟨r,hr,hf,_,hi,hj,hg⟩ := determinant_controlled_collar A hA hs a b c d hG hH
  refine ⟨r, collarMargin A a c ∩ (across A a b r) ⁻¹' collarMargin A b d, hr,
    (isOpen_collarMargin A a c).inter
      ((isOpen_collarMargin A b d).preimage (continuous_across A a b r)),
    ⟨hx, ?_⟩, hf, hi, hj, ?_, ?_⟩
  · change across A a b r (x,0) ∈ collarMargin A b d
    rw [hf]
    exact hx'
  · intro p hp
    refine ⟨hp.1,hp.2,?_⟩
    change 0 ≤ -r*p.2 ↔ p.2 ≤ 0
    rw [neg_mul, neg_nonneg]
    exact ⟨fun h => nonpos_of_mul_nonpos_right h hr,
      fun h => mul_nonpos_of_nonneg_of_nonpos hr.le h⟩
  · intro p q
    unfold radialCosh
    rw [hg, hg, hg]

/-- For a literal hyperideal side face the barycentric center is a strict
point on both sides, without an additional geometric witness. -/
theorem face_center_margin (x y z : ℝ) (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (a : Fin 3 → ℝ) (c : ℝ) (ha : ∀ i, a i < 0) :
    ((fun _ => 1 : Fin 3 → ℝ), 0) ∈ collarMargin (faceGram3 x y z) a c := by
  have hb : a 0 < 0 := ha 0
  have hc : a 1 < 0 := ha 1
  have hd : a 2 < 0 := ha 2
  change (∀ i : Fin 3, (0 : ℝ) < 1) ∧
    (∀ i, (faceGram3 x y z *ᵥ (fun _ => 1)) i + 0*a i < 0) ∧
    a ⬝ᵥ (fun _ => 1) + c*0 < 0 ∧
    gram (faceGram3 x y z) a c ((fun _ => 1),0) ((fun _ => 1),0) < 0
  refine ⟨fun _ => zero_lt_one, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, faceGram3] <;> linarith
  · simp [dotProduct, Fin.sum_univ_succ]
    linarith
  · simp [gram, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, faceGram3]
    linarith

/-- One ambient continuation of the literal pre-existing face-metric
identity, for two hyperideal raw coefficient blocks. The face center
is automatically strict; more generally use open_metric_collar at
any strict face point. -/
theorem actual_hyperideal_face_center_collar (x y z : ℝ)
    (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (a b : Fin 3 → ℝ) (ha : ∀ i, a i < 0) (hb : ∀ i, b i < 0)
    (hG : (fullGram (faceGram3 x y z) a 1).det < 0)
    (hH : (fullGram (faceGram3 x y z) b 1).det < 0) :
    ∃ r : ℝ, ∃ U : Set ((Fin 3 → ℝ) × ℝ), 0 < r ∧ IsOpen U ∧
      ((fun _ => 1),0) ∈ U ∧
      (∀ p ∈ U, p ∈ collarMargin (faceGram3 x y z) a 1 ∧
        across (faceGram3 x y z) a b r p ∈ collarMargin (faceGram3 x y z) b 1 ∧
        (0 ≤ (across (faceGram3 x y z) a b r p).2 ↔ p.2 ≤ 0)) ∧
      (∀ p q, radialCosh (faceGram3 x y z) b 1
          (across (faceGram3 x y z) a b r p) (across (faceGram3 x y z) a b r q) =
        radialCosh (faceGram3 x y z) a 1 p q) := by
  obtain ⟨r,U,hr,hu,hc,_,_,_,hp,hq⟩ := open_metric_collar (faceGram3 x y z)
    (faceGram3_det_neg x y z hx hy hz) (faceGram3_symm x y z) a b 1 1 hG hH _
    (face_center_margin x y z hx hy hz a 1 ha)
    (face_center_margin x y z hx hy hz b 1 hb)
  exact ⟨r,U,hr,hu,hc,hp,hq⟩

private def splitLabels : Fin 3 ⊕ Unit ≃ Fin 4 :=
  (Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans finSumFinEquiv

private def physicalLengthGram (x o a b d e : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,-x,-a,-d; -x,1,-b,-e; -a,-b,1,-o; -d,-e,-o,1]

/-- Identifies the full facial block determinant with the actual physical
corner polynomial, rather than attaching the cosine to the wrong labels.
The polynomial on the right is exactly -CFMPPhysicalCorner.gramMinus
in the order of two physical faces about edge (0,1). -/
theorem fullGram_eq_physicalCorner (x o a b d e : ℝ) :
    (fullGram (faceGram3 x a b) ![-d,-e,-o] 1).det =
    -(x^2+o^2+a^2+b^2+d^2+e^2-1 - (x*o)^2 - (a*e)^2 - (b*d)^2 +
      2*(x*a*b+x*d*e+o*a*d+o*b*e+x*b*o*d+x*e*o*a+a*b*d*e)) := by
  have hsplit : (physicalLengthGram x o a b d e).submatrix splitLabels splitLabels =
      fullGram (faceGram3 x a b) ![-d,-e,-o] 1 := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · fin_cases i <;> fin_cases j <;> rfl
    · cases j
      fin_cases i <;> rfl
    · cases i
      fin_cases j <;> rfl
    · cases i; cases j; rfl
  rw [← hsplit, det_submatrix_equiv_self, det_succ_row_zero]
  simp only [Fin.sum_univ_succ, det_fin_three]
  norm_num [physicalLengthGram, Matrix.submatrix_apply, Fin.succAbove]
  ring

end
end D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPSeamCollar



