/- GID: D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64PayloadGramImage
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/RationalPreparation/Klein64PayloadGramImage
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: For every payload multiplicity the trace-normalized rational Gram image of two rows is classified, and only three and four coordinates give the four-coordinate image. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.QuadraticForms.LegendreThreeSquares
import D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64RationalPureReachability
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64PayloadGramImage

open Matrix
open scoped BigOperators Matrix Quaternion
open D5.S3.QuadraticForms.LegendreThreeSquares (rational_ternary_iff)
open D5.S3.Quantum.Entanglement.Marginals.RationalQubitMixedEndpoint (four_rational_squares)

set_option autoImplicit false

/-- The two sheets carry rational payload rows indexed by `Fin k`. -/
abbrev Payload (k : ℕ) := Fin k → ℚ

/-- The Gram matrix of the two rows before trace normalization. -/
def gram {k : ℕ} (u v : Payload k) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![u ⬝ᵥ u, u ⬝ᵥ v; u ⬝ᵥ v, v ⬝ᵥ v]

/-- The coordinates are twice the off-diagonal entry and the difference of the diagonal
entries of the trace-normalized Gram matrix. -/
def Projects {k : ℕ} (u v : Payload k) (x z : ℚ) : Prop :=
  let G := gram u v
  0 < G.trace ∧ x = 2 * G 0 1 / G.trace ∧ z = (G 0 0 - G 1 1) / G.trace

/-- A rational rank-one preparation is a pair of rows with positive Gram trace. -/
def PurePreparable (k : ℕ) (x z : ℚ) : Prop :=
  ∃ u v : Payload k, Projects u v x z

/-- The radial deficit of a disk point. -/
def deficit (x z : ℚ) : ℚ := 1 - x ^ 2 - z ^ 2

/-- The Gram image at multiplicity `k` equals the four-coordinate image. -/
def SamePureImage (k : ℕ) : Prop :=
  ∀ x z : ℚ, PurePreparable k x z ↔ PurePreparable 4 x z

private theorem projects_iff {k : ℕ} (u v : Payload k) (x z : ℚ) :
    Projects u v x z ↔
      let t := (u ⬝ᵥ u) + (v ⬝ᵥ v)
      0 < t ∧ x * t = 2 * (u ⬝ᵥ v) ∧ z * t = (u ⬝ᵥ u) - (v ⬝ᵥ v) := by
  simp only [Projects, Matrix.trace, Fin.sum_univ_two]
  let t := (u ⬝ᵥ u) + (v ⬝ᵥ v)
  change (0 < t ∧ x = 2 * (u ⬝ᵥ v) / t ∧ z = ((u ⬝ᵥ u) - (v ⬝ᵥ v)) / t) ↔ _
  exact and_congr_right fun ht => and_congr (eq_div_iff ht.ne') (eq_div_iff ht.ne')

private theorem deficit_mul_trace_sq {k : ℕ} {u v : Payload k} {x z : ℚ}
    (h : Projects u v x z) :
    deficit x z * ((u ⬝ᵥ u) + (v ⬝ᵥ v)) ^ 2 =
      4 * ((u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2) := by
  obtain ⟨_, hx, hz⟩ := (projects_iff u v x z).mp h
  let t := (u ⬝ᵥ u) + (v ⬝ᵥ v)
  calc
    deficit x z * t ^ 2 = t ^ 2 - (x * t) ^ 2 - (z * t) ^ 2 := by
      unfold deficit
      ring
    _ = _ := by
      rw [hx, hz]
      dsimp only [t]
      ring

/-- Every rational Gram preparation lies in the closed disk. -/
private theorem purePreparable_le_disk {k : ℕ} {x z : ℚ} (h : PurePreparable k x z) :
    x ^ 2 + z ^ 2 ≤ 1 := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨ht, _, _⟩ := (projects_iff u v x z).mp huv
  have hcs : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
    simpa [dotProduct, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hprod := deficit_mul_trace_sq huv
  have hnonneg : 0 ≤ deficit x z * ((u ⬝ᵥ u) + (v ⬝ᵥ v)) ^ 2 := by
    rw [hprod]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr hcs)
  have hdef := nonneg_of_mul_nonneg_left hnonneg (pow_pos ht 2)
  unfold deficit at hdef
  linarith only [hdef]

/-- At `z = -1` the only preparable point uses the second row alone. -/
private theorem purePreparable_neg_one_iff {k : ℕ} (hk : 0 < k) (x : ℚ) :
    PurePreparable k x (-1) ↔ x = 0 := by
  constructor
  · intro h
    have hdisk := purePreparable_le_disk h
    exact sq_eq_zero_iff.mp (by nlinarith only [hdisk, sq_nonneg x])
  · rintro rfl
    cases k with
    | zero => exact (Nat.lt_irrefl 0 hk).elim
    | succ k =>
      let v : Payload (k + 1) := vecCons 1 0
      refine ⟨0, v, (projects_iff 0 v 0 (-1)).mpr ?_⟩
      norm_num [v, cons_dotProduct_cons]

/-- A representation of the deficit by a payload tail gives a preparation with one
additional coordinate. -/
private theorem purePreparable_of_tail {k : ℕ} {x z : ℚ} (w : Payload k)
    (hw : w ⬝ᵥ w = deficit x z) : PurePreparable (k + 1) x z := by
  by_cases hz : z = -1
  · subst z
    have hx : x = 0 := sq_eq_zero_iff.mp (by
      unfold deficit at hw
      nlinarith only [hw, (by simpa using dotProduct_star_self_nonneg w : 0 ≤ w ⬝ᵥ w), sq_nonneg x])
    exact (purePreparable_neg_one_iff (Nat.succ_pos k) x).mpr hx
  · let u := vecCons (1 + z) (0 : Payload k)
    let v := vecCons x w
    have htrace : (1 + z) * (1 + z) + (x * x + w ⬝ᵥ w) = 2 * (1 + z) := by
      rw [hw, deficit]
      ring
    have ht : 0 < 2 * (1 + z) := by
      apply lt_of_le_of_ne
      · nlinarith only [htrace, sq_nonneg (1 + z), sq_nonneg x, (by simpa using dotProduct_star_self_nonneg w : 0 ≤ w ⬝ᵥ w)]
      · intro heq
        exact hz (by linarith only [heq])
    refine ⟨u, v, (projects_iff u v x z).mpr ?_⟩
    simp only [u, v, cons_dotProduct_cons, zero_dotProduct, add_zero]
    rw [htrace]
    refine ⟨ht, by ring, ?_⟩
    rw [hw, deficit]
    ring

private theorem purePreparable_one_iff (x z : ℚ) :
    PurePreparable 1 x z ↔ deficit x z = 0 := by
  constructor
  · rintro ⟨u, v, h⟩
    obtain ⟨ht, _, _⟩ := (projects_iff u v x z).mp h
    have heq := deficit_mul_trace_sq h
    have hdet : (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2 = 0 := by
      simp only [dotProduct, Fin.sum_univ_one]
      ring
    rw [hdet, mul_zero] at heq
    exact (mul_eq_zero.mp heq).resolve_right (pow_ne_zero 2 ht.ne')
  · intro h
    exact purePreparable_of_tail (0 : Payload 0) (by simp [h])

private theorem purePreparable_two_iff (x z : ℚ) :
    PurePreparable 2 x z ↔ ∃ r : ℚ, deficit x z = r ^ 2 := by
  constructor
  · rintro ⟨u, v, h⟩
    obtain ⟨ht, _, _⟩ := (projects_iff u v x z).mp h
    let t := (u ⬝ᵥ u) + (v ⬝ᵥ v)
    refine ⟨2 * (u 0 * v 1 - u 1 * v 0) / t, ?_⟩
    rw [div_pow, eq_div_iff (pow_ne_zero 2 (show t ≠ 0 from ht.ne'))]
    calc
      deficit x z * t ^ 2 = 4 * ((u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2) :=
        deficit_mul_trace_sq h
      _ = _ := by
        simp only [dotProduct, Fin.sum_univ_two]
        ring
  · rintro ⟨r, hr⟩
    apply purePreparable_of_tail (![r] : Payload 1)
    simp [dotProduct, hr, pow_two]

/-- Appending zero payload coordinates preserves the normalized Gram coordinates. -/
private theorem purePreparable_mono {m k : ℕ} {x z : ℚ} (hmk : m ≤ k)
    (h : PurePreparable m x z) : PurePreparable k x z := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hmk
  obtain ⟨u, v, huv⟩ := h
  let pad (w : Payload m) : Payload (m + n) := Fin.append w (fun _ => 0)
  have hdot (w w' : Payload m) : (pad w ⬝ᵥ pad w') = (w ⬝ᵥ w') := by
    simp [pad, dotProduct, Fin.sum_univ_add]
  exact ⟨pad u, pad v, (projects_iff _ _ _ _).mpr (by
    simpa only [hdot] using (projects_iff u v x z).mp huv)⟩

private theorem purePreparable_ge_five_iff {k : ℕ} (hk : 5 ≤ k) (x z : ℚ) :
    PurePreparable k x z ↔ x ^ 2 + z ^ 2 ≤ 1 := by
  refine ⟨purePreparable_le_disk, ?_⟩
  intro h
  have hdef : 0 ≤ deficit x z := by
    unfold deficit
    linarith only [h]
  obtain ⟨a, b, c, d, hsq⟩ := four_rational_squares (deficit x z) hdef
  apply purePreparable_mono hk
  apply purePreparable_of_tail (![a, b, c, d] : Payload 4)
  simpa [dotProduct, Fin.sum_univ_four, pow_two, add_assoc] using hsq

/-! ### Three coordinates: the cross-product construction -/

private abbrev Vec3 := Fin 3 → ℚ

private def normSq3 (a : Vec3) : ℚ := a ⬝ᵥ a

private theorem normSq3_eq_three_squares (a : Vec3) :
    normSq3 a = (a 0) ^ 2 + (a 1) ^ 2 + (a 2) ^ 2 := by
  rw [normSq3, vec3_dotProduct]
  ring

private theorem normSq3_nonneg (a : Vec3) : 0 ≤ normSq3 a := by
  rw [normSq3_eq_three_squares]
  positivity

private theorem normSq3_smul (c : ℚ) (a : Vec3) : normSq3 (c • a) = c ^ 2 * normSq3 a := by
  simp only [normSq3, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

private theorem normSq3_add (a b : Vec3) :
    normSq3 (a + b) = normSq3 a + 2 * (a ⬝ᵥ b) + normSq3 b := by
  simp only [normSq3, add_dotProduct, dotProduct_add, dotProduct_comm b a]
  ring

private def total3 (a b : Vec3) : ℚ := normSq3 a + normSq3 b

private def projects3 (a b : Vec3) (x z : ℚ) : Prop :=
  total3 a b ≠ 0 ∧
    2 * (a ⬝ᵥ b) / total3 a b = x ∧
    (normSq3 a - normSq3 b) / total3 a b = z

/-- The normalized cross product represents the deficit. -/
private theorem deficit_eq_normSq3_cross {a b : Vec3} {x z : ℚ} (h : projects3 a b x z) :
    1 - x ^ 2 - z ^ 2 = normSq3 ((2 / total3 a b) • (a ⨯₃ b)) := by
  obtain ⟨hL, rfl, rfl⟩ := h
  have hcross : normSq3 (a ⨯₃ b) = normSq3 a * normSq3 b - (a ⬝ᵥ b) ^ 2 := by
    rw [normSq3, cross_dot_cross, dotProduct_comm b a, sq]
    rfl
  rw [normSq3_smul, hcross]
  field_simp [hL]
  unfold total3
  ring

/-- A rational vector perpendicular to `n`, with the first basis vector as fallback. -/
private def perpendicular (n : Vec3) : Vec3 :=
  if n 0 = 0 ∧ n 1 = 0 then ![1, 0, 0] else ![-n 1, n 0, 0]

private theorem dot_perpendicular (n : Vec3) : n ⬝ᵥ perpendicular n = 0 := by
  unfold perpendicular
  split
  · next h =>
      rw [vec3_dotProduct]
      change n 0 * 1 + n 1 * 0 + n 2 * 0 = 0
      simp [h.1]
  · rw [vec3_dotProduct]
    change n 0 * (-n 1) + n 1 * n 0 + n 2 * 0 = 0
    ring

private theorem perpendicular_ne_zero (n : Vec3) : perpendicular n ≠ 0 := by
  unfold perpendicular
  split
  · intro h
    have h₀ := congrFun h (0 : Fin 3)
    norm_num at h₀
  · next h =>
      intro heq
      have h₀ : -n 1 = 0 := congrFun heq (0 : Fin 3)
      have h₁ : n 0 = 0 := congrFun heq (1 : Fin 3)
      exact h ⟨h₁, neg_eq_zero.mp h₀⟩

/-- A nonzero row perpendicular to `n` gives the coordinates by the cross product. -/
private theorem projects3_of_perpendicular {a n : Vec3} {x z : ℚ} (ha : a ≠ 0)
    (hperp : n ⬝ᵥ a = 0) (hdef : 1 - x ^ 2 - z ^ 2 = normSq3 n) (hz : -1 < z) :
    projects3 a ((1 + z)⁻¹ • (x • a + n ⨯₃ a)) x z := by
  let b := (1 + z)⁻¹ • (x • a + n ⨯₃ a)
  have hz₀ : 1 + z ≠ 0 := ne_of_gt (by linarith only [hz])
  have ha₀ : normSq3 a ≠ 0 := fun h => ha (dotProduct_self_eq_zero.mp h)
  have hcross : normSq3 (n ⨯₃ a) = normSq3 n * normSq3 a := by
    rw [normSq3, cross_dot_cross, hperp, zero_mul, sub_zero]
    rfl
  have hab : a ⬝ᵥ b = x * normSq3 a / (1 + z) := by
    simp only [b, dotProduct_smul, dotProduct_add, dot_cross_self, add_zero, smul_eq_mul,
      normSq3]
    ring
  have hb : normSq3 b = ((1 - z) / (1 + z)) * normSq3 a := by
    calc
      normSq3 b = ((1 + z)⁻¹) ^ 2 * (x ^ 2 + normSq3 n) * normSq3 a := by
        dsimp only [b]
        rw [normSq3_smul, normSq3_add, normSq3_smul, smul_dotProduct, dot_cross_self,
          smul_zero, mul_zero, add_zero, hcross]
        ring
      _ = _ := by
        rw [← hdef]
        field_simp [hz₀]
        ring
  have hL : total3 a b = 2 * normSq3 a / (1 + z) := by
    rw [total3, hb]
    field_simp [hz₀]
    ring
  have hL₀ : total3 a b ≠ 0 := by
    rw [hL]
    exact div_ne_zero (mul_ne_zero (by norm_num) ha₀) hz₀
  refine ⟨hL₀, (div_eq_iff hL₀).2 ?_, (div_eq_iff hL₀).2 ?_⟩
  · rw [hab, hL]
    ring
  · rw [hb, hL]
    field_simp [hz₀]
    ring

private theorem projects3_south_pole : projects3 0 ![1, 0, 0] 0 (-1) := by
  norm_num [projects3, total3, normSq3_eq_three_squares]

private theorem image3_iff (x z : ℚ) :
    (∃ a b : Vec3, projects3 a b x z) ↔ ∃ n : Vec3, 1 - x ^ 2 - z ^ 2 = normSq3 n := by
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨_, deficit_eq_normSq3_cross h⟩
  · rintro ⟨n, h⟩
    have hz : -1 ≤ z := by
      by_contra! hbelow
      have hprod := mul_pos (show 0 < -1 - z by linarith only [hbelow])
        (show 0 < 1 - z by linarith only [hbelow])
      nlinarith only [h, normSq3_nonneg n, sq_nonneg x, hprod]
    rcases lt_or_eq_of_le hz with habove | heq
    · exact ⟨perpendicular n, _, projects3_of_perpendicular (perpendicular_ne_zero n)
        (dot_perpendicular n) h habove⟩
    · subst z
      have hx : x = 0 := sq_eq_zero_iff.mp (by
        nlinarith only [h, normSq3_nonneg n, sq_nonneg x])
      subst x
      exact ⟨0, ![1, 0, 0], projects3_south_pole⟩

private theorem three_projects_iff (a b : Payload 3) (x z : ℚ) :
    Projects a b x z ↔ projects3 a b x z := by
  rw [projects_iff]
  change (0 < total3 a b ∧ _ ∧ _) ↔ total3 a b ≠ 0 ∧ _ ∧ _
  have ht : 0 ≤ total3 a b :=
    add_nonneg (by simpa using dotProduct_star_self_nonneg a : 0 ≤ a ⬝ᵥ a)
      (by simpa using dotProduct_star_self_nonneg b : 0 ≤ b ⬝ᵥ b)
  constructor
  · rintro ⟨h, hx, hz⟩
    exact ⟨h.ne', (div_eq_iff h.ne').2 hx.symm, (div_eq_iff h.ne').2 hz.symm⟩
  · rintro ⟨h, hx, hz⟩
    exact ⟨lt_of_le_of_ne ht (Ne.symm h), ((div_eq_iff h).1 hx).symm,
      ((div_eq_iff h).1 hz).symm⟩

private theorem purePreparable_three_iff (x z : ℚ) :
    PurePreparable 3 x z ↔ ∃ i j l : ℚ, deficit x z = i ^ 2 + j ^ 2 + l ^ 2 := by
  simp only [PurePreparable, three_projects_iff, image3_iff]
  constructor
  · rintro ⟨n, h⟩
    exact ⟨n 0, n 1, n 2, h.trans (normSq3_eq_three_squares n)⟩
  · rintro ⟨i, j, l, h⟩
    exact ⟨![i, j, l], (show 1 - x ^ 2 - z ^ 2 = i ^ 2 + j ^ 2 + l ^ 2 from h).trans
      (normSq3_eq_three_squares ![i, j, l]).symm⟩

/-! ### Four coordinates: the quaternion criterion -/

private def quaternion (a : Payload 4) : ℍ[ℚ] := ⟨a 0, a 1, a 2, a 3⟩

private theorem quaternion_norm (a : Payload 4) :
    Quaternion.normSq (quaternion a) = a ⬝ᵥ a := by
  simp only [quaternion, Quaternion.normSq_def', dotProduct, Fin.sum_univ_four]
  ring

private theorem quaternion_dot (a b : Payload 4) :
    (quaternion b * star (quaternion a)).re = a ⬝ᵥ b := by
  simp [quaternion, dotProduct, Fin.sum_univ_four]
  ring

open private Klein64RationalPureReachability.PureCoordinates.projects
  Klein64RationalPureReachability.PureCoordinates.image_iff
  from D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64RationalPureReachability in
private theorem purePreparable_four_iff (x z : ℚ) :
    PurePreparable 4 x z ↔ ∃ i j l : ℚ, deficit x z = i ^ 2 + j ^ 2 + l ^ 2 := by
  constructor
  · rintro ⟨a, b, h⟩
    obtain ⟨ht, hx, hz⟩ := (projects_iff a b x z).mp h
    obtain ⟨i, j, l, hs⟩ :=
      (Klein64RationalPureReachability.PureCoordinates.image_iff x z).mp
        ⟨quaternion a, quaternion b, by
          simpa only [Klein64RationalPureReachability.PureCoordinates.projects,
            quaternion_norm, quaternion_dot] using
            And.intro ht.ne' (And.intro hx.symm hz.symm)⟩
    exact ⟨i, j, l, by rw [deficit]; linarith only [hs]⟩
  · intro h
    exact purePreparable_mono (by decide : 3 ≤ 4) ((purePreparable_three_iff x z).mpr h)

/-- Without payload coordinates no point is preparable: the Gram trace vanishes. -/
private theorem not_purePreparable_zero (x z : ℚ) : ¬ PurePreparable 0 x z := by
  rintro ⟨u, v, h⟩
  have h1 := h.1
  simp [gram, Matrix.trace, dotProduct] at h1

/-- The rational rank-one Gram image at every payload multiplicity. No coordinate gives the
empty set, one coordinate gives the rational unit circle, two give the points whose deficit is a rational square,
three and four give the points whose deficit is a sum of three rational squares, and five or
more give the entire closed rational disk. -/
theorem pure_image_classification :
    (∀ x z : ℚ, ¬ PurePreparable 0 x z) ∧
    (∀ x z : ℚ, PurePreparable 1 x z ↔ deficit x z = 0) ∧
    (∀ x z : ℚ, PurePreparable 2 x z ↔ ∃ r : ℚ, deficit x z = r ^ 2) ∧
    (∀ k : ℕ, (k = 3 ∨ k = 4) → ∀ x z : ℚ,
      PurePreparable k x z ↔ ∃ i j l : ℚ, deficit x z = i ^ 2 + j ^ 2 + l ^ 2) ∧
    (∀ k : ℕ, 5 ≤ k → ∀ x z : ℚ, PurePreparable k x z ↔ x ^ 2 + z ^ 2 ≤ 1) := by
  refine ⟨not_purePreparable_zero, purePreparable_one_iff, purePreparable_two_iff, ?_,
    fun k hk => purePreparable_ge_five_iff hk⟩
  rintro k (rfl | rfl)
  · exact purePreparable_three_iff
  · exact purePreparable_four_iff

/-! ### Separating points -/

private theorem four_half_zero : PurePreparable 4 (1/2) 0 :=
  (purePreparable_four_iff _ _).mpr ⟨1/2, 1/2, 1/2, by norm_num [deficit]⟩

private theorem not_one_half_zero : ¬ PurePreparable 1 (1/2) 0 := by
  norm_num [purePreparable_one_iff, deficit]

private theorem not_two_half_zero : ¬ PurePreparable 2 (1/2) 0 := by
  rw [purePreparable_two_iff]
  rintro ⟨t, ht⟩
  apply Nat.prime_three.not_isSquare
  apply Rat.isSquare_ofNat_iff.mp
  refine ⟨2*t, ?_⟩
  norm_num [deficit] at ht
  nlinarith only [ht]

/-- The deficit `15/16` at `(0, 1/4)` is not a sum of three rational squares. -/
private theorem not_four_zero_quarter : ¬ PurePreparable 4 0 (1/4) := by
  rw [purePreparable_four_iff]
  rintro ⟨i, j, l, h⟩
  refine (rational_ternary_iff 15).mp ⟨4*i, 4*j, 4*l, ?_⟩ ⟨0, 1, by norm_num⟩
  unfold deficit at h
  push_cast
  linear_combination -16 * h

/-- Exactly three and four payload coordinates give the rational rank-one Gram image of four
coordinates. -/
theorem samePureImage_iff (k : ℕ) :
    SamePureImage k ↔ k = 3 ∨ k = 4 := by
  constructor
  · intro hImage
    by_contra hne
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ 5 ≤ k := by omega
    rcases hcases with rfl | rfl | rfl | hlarge
    · exact not_purePreparable_zero _ _ ((hImage _ _).mpr four_half_zero)
    · exact not_one_half_zero ((hImage _ _).mpr four_half_zero)
    · exact not_two_half_zero ((hImage _ _).mpr four_half_zero)
    · exact not_four_zero_quarter
        ((hImage _ _).mp ((purePreparable_ge_five_iff hlarge _ _).mpr (by norm_num)))
  · rintro (rfl | rfl) x z
    · rw [purePreparable_three_iff, purePreparable_four_iff]
    · exact Iff.rfl

end D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64PayloadGramImage
