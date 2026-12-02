/- GID: D5/S3/Quantum/Information/RecordWriting/ThreeRecordReflectionGeometry
   generality: I
   mirror-B: none(waiver:included-in-sharp-three-record-cost-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Reflection geometry on the eight joint configurations of three binary records. -/

import D5.S3.LinearAlgebra.RootSystem.ExceptionalEight
import D5.S3.Quantum.Information.RecordWriting.TwoRegister
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.Fintype
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The eight-point RMS root polytope for three classical binary records. -/

set_option autoImplicit false

open scoped BigOperators RealInnerProductSpace

namespace D5.S3.Quantum.Information.RecordWriting.EightPointReflection

private abbrev Vec := Fin 8 → ℝ

private abbrev IntVec := Fin 8 → ℤ

private def signInt (p : Finset (Fin 8)) (i : Fin 8) : ℤ :=
  if i ∈ p then 1 else -1

private def spikeInt (i j k : Fin 8) : ℤ :=
  2 * ((if k = i then 1 else 0) - (if k = j then 1 else 0))

private def rootsInt : Finset IntVec :=
  ((Finset.univ : Finset (Fin 8)).powersetCard 4).image signInt ∪
    (Finset.univ : Finset (Fin 8)).offDiag.image (fun ij => spikeInt ij.1 ij.2)

private theorem mem_rootsInt_iff (x : IntVec) :
    x ∈ rootsInt ↔ (∃ p : Finset (Fin 8), p.card = 4 ∧ signInt p = x) ∨
      ∃ i j : Fin 8, i ≠ j ∧ spikeInt i j = x := by
  simp [rootsInt, Finset.mem_offDiag, Prod.exists]

private def bits (i : Fin 8) (a : Fin 3) : Bool := i.val.testBit a.val

private def coordinateInt (a : Fin 3) (i : Fin 8) : ℤ :=
  if bits i a then -1 else 1

private def readInt (a : Fin 3) (x : IntVec) : ℤ := ∑ i, coordinateInt a i * x i

-- The subsystem consists of precisely the doubled E8 roots with zero coordinate sum.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem rootsInt_intoE8 : ∀ z ∈ rootsInt,
    OmegaMath.ExceptionalEight.code (OmegaMath.ExceptionalEight.indexOf z) = z ∧
      (∑ i, z i) = 0 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem rootsInt_fromE8 : ∀ k : Fin 240,
    (∑ i, OmegaMath.ExceptionalEight.code k i) = 0 →
      OmegaMath.ExceptionalEight.code k ∈ rootsInt := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem support_certificate : ∀ x ∈ rootsInt, (∑ a, |readInt a x|) ≤ 12 := by
  decide +kernel

private theorem bits_injective : Function.Injective bits := by
  change ∀ i j : Fin 8, bits i = bits j → i = j
  decide +kernel

noncomputable section

/-- Label a point by its three binary coordinates, starting with the low bit. -/
private def cubeEquiv : Fin 8 ≃ (Fin 3 → Bool) :=
  Equiv.ofBijective bits <| (Fintype.bijective_iff_injective_and_card bits).2
    ⟨bits_injective, by norm_num [Fintype.card_pi_const]⟩

private def toReal (x : IntVec) : Vec := fun i => (x i : ℝ)

/-- The sign vector of the positive set `p`. It is balanced when `p.card = 4`. -/
private def balancedSign (p : Finset (Fin 8)) (i : Fin 8) : ℝ :=
  if i ∈ p then 1 else -1

/-- The root `2(eᵢ - eⱼ)` for distinct positions. -/
private def spike (i j k : Fin 8) : ℝ :=
  2 * ((if k = i then 1 else 0) - (if k = j then 1 else 0))

private theorem cast_sign (p : Finset (Fin 8)) : toReal (signInt p) = balancedSign p := by
  funext i
  by_cases hi : i ∈ p <;> simp [toReal, signInt, balancedSign, hi]

private theorem cast_spike (i j : Fin 8) : toReal (spikeInt i j) = spike i j := by
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;>
    norm_num [toReal, spikeInt, spike, hi, hj]

/-- The balanced signs and the ordered spikes of the eight-point representation. -/
private def roots : Set Vec := toReal '' (rootsInt : Set IntVec)

private theorem mem_roots_iff (x : Vec) :
    x ∈ roots ↔ (∃ p : Finset (Fin 8), p.card = 4 ∧ balancedSign p = x) ∨
      ∃ i j : Fin 8, i ≠ j ∧ spike i j = x := by
  change (∃ z : IntVec, z ∈ rootsInt ∧ toReal z = x) ↔ _
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases (mem_rootsInt_iff z).mp hz with ⟨p, hp, rfl⟩ | ⟨i, j, hij, rfl⟩
    · exact Or.inl ⟨p, hp, (cast_sign p).symm⟩
    · exact Or.inr ⟨i, j, hij, (cast_spike i j).symm⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨i, j, hij, rfl⟩)
    · exact ⟨signInt p, (mem_rootsInt_iff _).mpr (Or.inl ⟨p, hp, rfl⟩), cast_sign p⟩
    · exact ⟨spikeInt i j, (mem_rootsInt_iff _).mpr (Or.inr ⟨i, j, hij, rfl⟩), cast_spike i j⟩

/-- The normalized real Euclidean product, with squared norm equal to mean square. -/
private def rmsInner : Vec →ₗ[ℝ] Vec →ₗ[ℝ] ℝ :=
  (8 : ℝ)⁻¹ • dotProductBilin ℝ ℝ

private theorem rmsInner_apply (x y : Vec) : rmsInner x y = (∑ i, x i * y i) / 8 := by
  change (8 : ℝ)⁻¹ * (∑ i, x i * y i) = _
  ring

/-- Comparison with the Euclidean-space normalization used by the bath model. -/
private theorem rmsInner_eq_euclidean (x y : Vec) :
    rmsInner x y = ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫ / 8 := by
  rw [rmsInner_apply, EuclideanSpace.inner_toLp_toLp]
  change (∑ i, x i * y i) / 8 = (∑ i, y i * star (x i)) / 8
  simp only [star_trivial]
  exact congrArg (fun z : ℝ => z / 8) (Finset.sum_congr rfl (fun i _ => mul_comm (x i) (y i)))

private theorem rmsInner_comm (x y : Vec) : rmsInner x y = rmsInner y x := by
  simp only [rmsInner_apply]
  exact congrArg (fun z : ℝ => z / 8) (Finset.sum_congr rfl (fun i _ => mul_comm (x i) (y i)))

private theorem rmsInner_nonneg (x : Vec) : 0 ≤ rmsInner x x := by
  rw [rmsInner_apply]
  exact div_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)) (by norm_num)

private theorem rmsInner_sign_self (p : Finset (Fin 8)) :
    rmsInner (balancedSign p) (balancedSign p) = 1 := by
  have hi (i : Fin 8) : balancedSign p i * balancedSign p i = 1 := by
    by_cases h : i ∈ p <;> norm_num [balancedSign, h]
  simp only [rmsInner_apply, hi, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- Move the value at `i` to position `e i`. -/
private def relabel (e : Equiv.Perm (Fin 8)) : Vec →ₗ[ℝ] Vec where
  toFun x i := x (e.symm i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] private theorem relabel_apply (e : Equiv.Perm (Fin 8)) (x : Vec) (i : Fin 8) :
    relabel e x i = x (e.symm i) := rfl

private theorem relabel_rmsInner (e : Equiv.Perm (Fin 8)) (x y : Vec) :
    rmsInner (relabel e x) (relabel e y) = rmsInner x y := by
  simp only [rmsInner_apply, relabel_apply]
  rw [e.symm.sum_comp (fun i => x i * y i)]

private theorem relabel_inverse (e : Equiv.Perm (Fin 8)) (x : Vec) :
    relabel e (relabel e.symm x) = x := by
  funext i
  simp

private theorem relabel_sign (e : Equiv.Perm (Fin 8)) (p : Finset (Fin 8)) :
    relabel e (balancedSign p) = balancedSign (p.map e.toEmbedding) := by
  funext i
  simp [balancedSign, Finset.mem_map_equiv]

private theorem relabel_spike (e : Equiv.Perm (Fin 8)) (i j : Fin 8) :
    relabel e (spike i j) = spike (e i) (e j) := by
  funext k
  have hi : e.symm k = i ↔ k = e i :=
    ⟨fun h => by rw [← h, e.apply_symm_apply], fun h => by rw [h, e.symm_apply_apply]⟩
  have hj : e.symm k = j ↔ k = e j :=
    ⟨fun h => by rw [← h, e.apply_symm_apply], fun h => by rw [h, e.symm_apply_apply]⟩
  simp only [relabel_apply, spike, hi, hj]

private theorem relabel_mem_roots (e : Equiv.Perm (Fin 8)) {x : Vec} (hx : x ∈ roots) :
    relabel e x ∈ roots := by
  apply (mem_roots_iff _).mpr
  rcases (mem_roots_iff _).mp hx with ⟨p, hp, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact Or.inl ⟨p.map e.toEmbedding, (Finset.card_map _).trans hp,
      (relabel_sign e p).symm⟩
  · exact Or.inr ⟨e i, e j, e.injective.ne hij, (relabel_spike e i j).symm⟩

private def signProjection (s : Vec) : Vec →ₗ[ℝ] Vec := (rmsInner s).smulRight s

/-- Orthogonal reflection with unit RMS normal `s`. -/
private def reflect (s : Vec) : Vec →ₗ[ℝ] Vec := LinearMap.id - (2 : ℝ) • signProjection s

private theorem reflect_apply (s x : Vec) (i : Fin 8) :
    reflect s x i = x i - 2 * rmsInner s x * s i := by
  change x i - 2 * (rmsInner s x * s i) = _
  ring

private def intoE8 (x : Vec) : OmegaMath.ExceptionalEight.Ambient :=
  WithLp.toLp 2 (fun i => x i / 2)

private theorem intoE8_mem_roots_iff (x : Vec) :
    x ∈ roots ↔ intoE8 x ∈ OmegaMath.ExceptionalEight.roots ∧ (∑ i, x i) = 0 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨hcode, hsum⟩ := rootsInt_intoE8 z hz
    exact ⟨(OmegaMath.ExceptionalEight.mem_roots_iff_code z).mpr hcode, by
      unfold toReal
      exact_mod_cast hsum⟩
  · rintro ⟨hx, hsum⟩
    obtain ⟨k, hk⟩ := OmegaMath.ExceptionalEight.mem_roots.mp hx
    have hreal : toReal (OmegaMath.ExceptionalEight.code k) = x := by
      funext i
      have hi := congrArg (fun y : OmegaMath.ExceptionalEight.Ambient => y i) hk
      change (OmegaMath.ExceptionalEight.code k i : ℝ) / 2 = x i / 2 at hi
      change (OmegaMath.ExceptionalEight.code k i : ℝ) = x i
      linarith only [hi]
    refine ⟨_, rootsInt_fromE8 k ?_, hreal⟩
    rw [← hreal] at hsum
    unfold toReal at hsum
    exact_mod_cast hsum

private theorem reflect_mem_roots (p : Finset (Fin 8)) (hp : p.card = 4) {x : Vec} (hx : x ∈ roots) :
    reflect (balancedSign p) x ∈ roots := by
  let s := balancedSign p
  have hs : s ∈ roots := (mem_roots_iff s).mpr (Or.inl ⟨p, hp, rfl⟩)
  have hS := (intoE8_mem_roots_iff s).mp hs
  have hX := (intoE8_mem_roots_iff x).mp hx
  have hinner : ⟪intoE8 s, intoE8 x⟫ = 2 * rmsInner s x := by
    simp only [rmsInner_apply, intoE8, EuclideanSpace.inner_toLp_toLp, star_trivial]
    rw [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  apply (intoE8_mem_roots_iff (reflect s x)).mpr
  constructor
  · have hreflect := OmegaMath.ExceptionalEight.root_reflection hS.1 hX.1
    convert hreflect using 1
    rw [hinner]
    ext i
    change reflect s x i / 2 = x i / 2 - (2 * rmsInner s x) * (s i / 2)
    rw [reflect_apply]
    ring
  · simp only [reflect_apply, Finset.sum_sub_distrib, ← Finset.mul_sum, hS.2, hX.2,
      mul_zero, sub_zero]

/-- The convex hull of the 126 roots. -/
private def K : Set Vec := convexHull ℝ roots

private theorem relabel_mem_K (e : Equiv.Perm (Fin 8)) {x : Vec} (hx : x ∈ K) : relabel e x ∈ K :=
  convexHull_min (t := relabel e ⁻¹' K)
    (fun _ hz => subset_convexHull ℝ roots (relabel_mem_roots e hz))
    ((convex_convexHull ℝ roots).linear_preimage (relabel e)) hx

private theorem reflect_mem_K (p : Finset (Fin 8)) (hp : p.card = 4) {x : Vec} (hx : x ∈ K) :
    reflect (balancedSign p) x ∈ K :=
  convexHull_min (t := reflect (balancedSign p) ⁻¹' K)
    (fun _ hz => subset_convexHull ℝ roots (reflect_mem_roots p hp hz))
    ((convex_convexHull ℝ roots).linear_preimage (reflect (balancedSign p))) hx

/-- The three readout signs, using Chung's repository convention `sign false = 1`. -/
private def coordinateSign (a : Fin 3) (i : Fin 8) : ℝ := TwoRegister.sign (cubeEquiv i a)

private theorem coordinateSign_cast (a : Fin 3) (i : Fin 8) :
    (coordinateInt a i : ℝ) = coordinateSign a i := by
  change (coordinateInt a i : ℝ) = TwoRegister.sign (bits i a)
  cases h : bits i a <;> norm_num [coordinateInt, TwoRegister.sign, h]

private theorem cast_read (a : Fin 3) (z : IntVec) :
    (readInt a z : ℝ) = 8 * rmsInner (coordinateSign a) (toReal z) := by
  simp only [readInt, Int.cast_sum, Int.cast_mul, coordinateSign_cast, rmsInner_apply, toReal]
  ring

/-- The sum of the three absolute RMS correlations, permitting independent readout signs. -/
private def coordinateSupport (x : Vec) : ℝ := ∑ a, |rmsInner (coordinateSign a) x|

private theorem coordinateSupport_roots {x : Vec} (hx : x ∈ roots) :
    coordinateSupport x ≤ 3 / 2 := by
  rcases hx with ⟨z, hz, rfl⟩
  have h : ((∑ a, |readInt a z| : ℤ) : ℝ) ≤ 12 := by
    exact_mod_cast support_certificate z hz
  simp only [Int.cast_sum, Int.cast_abs, cast_read, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8), ← Finset.mul_sum] at h
  change 8 * coordinateSupport (toReal z) ≤ 12 at h
  linarith

/-- The sharp upper bound on simultaneous correlation with the three coordinate signs. -/
private theorem coordinateSupport_le {x : Vec} (hx : x ∈ K) : coordinateSupport x ≤ 3 / 2 := by
  apply convexHull_min (t := {y | coordinateSupport y ≤ 3 / 2})
    (fun _ hz => coordinateSupport_roots hz) _ hx
  intro u hu v hv a b ha hb hab
  change coordinateSupport u ≤ 3 / 2 at hu
  change coordinateSupport v ≤ 3 / 2 at hv
  change coordinateSupport (a • u + b • v) ≤ 3 / 2
  have hcombo : coordinateSupport (a • u + b • v) ≤
      a * coordinateSupport u + b * coordinateSupport v := by
    unfold coordinateSupport
    simp only [map_add, map_smul, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
      (abs_add_le (a * rmsInner (coordinateSign j) u) (b * rmsInner (coordinateSign j) v))
  calc
    _ ≤ a * coordinateSupport u + b * coordinateSupport v := hcombo
    _ ≤ a * (3 / 2) + b * (3 / 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
    _ = 3 / 2 := by rw [← add_mul, hab, one_mul]

/-- Subtract the shared-sign projection from the projection onto odd pair values. -/
private def matchingProjection (e : Equiv.Perm (Fin 8)) (s : Vec) : Vec →ₗ[ℝ] Vec :=
  (1 / 2 : ℝ) • (LinearMap.id - relabel e) - signProjection s

/-- The homogeneous bath step `I - rQ`. -/
private def damp (e : Equiv.Perm (Fin 8)) (s : Vec) (r : ℝ) : Vec →ₗ[ℝ] Vec :=
  LinearMap.id - r • matchingProjection e s

private theorem rmsInner_matchingProjection (e : Equiv.Perm (Fin 8)) (s x y : Vec) :
    rmsInner x (matchingProjection e s y) =
      (rmsInner x y - rmsInner x (relabel e y)) / 2 -
        rmsInner s y * rmsInner x s := by
  change rmsInner x ((1 / 2 : ℝ) • (y - relabel e y) - rmsInner s y • s) = _
  simp only [map_sub, map_smul, smul_eq_mul]
  ring

/-- The image lies in the antisymmetric matching space orthogonal to the shared sign.
The residual is orthogonal to that entire space. -/
private theorem matchingProjection_orthogonal (e : Equiv.Perm (Fin 8))
    (he : Function.Involutive e) (p : Finset (Fin 8))
    (hs : relabel e (balancedSign p) = -balancedSign p) (x : Vec) :
    let s := balancedSign p
    let q := matchingProjection e s x
    relabel e q = -q ∧ rmsInner s q = 0 ∧
      ∀ y : Vec, relabel e y = -y → rmsInner s y = 0 → rmsInner y (x - q) = 0 := by
  let s := balancedSign p
  change relabel e s = -s at hs
  change relabel e (matchingProjection e s x) = -matchingProjection e s x ∧
    rmsInner s (matchingProjection e s x) = 0 ∧
    ∀ y : Vec, relabel e y = -y → rmsInner s y = 0 →
      rmsInner y (x - matchingProjection e s x) = 0
  have hsymmetric : e.symm = e := by
    apply Equiv.ext
    intro i
    apply e.injective
    rw [e.apply_symm_apply, he i]
  have hswap : relabel e (relabel e x) = x := by
    calc
      _ = relabel e (relabel e.symm x) := by rw [hsymmetric]
      _ = x := relabel_inverse e x
  have hodd : rmsInner s (relabel e x) = -rmsInner s x := by
    calc
      _ = rmsInner (relabel e (relabel e.symm s)) (relabel e x) := by rw [relabel_inverse]
      _ = rmsInner (relabel e.symm s) x := relabel_rmsInner e _ _
      _ = _ := by rw [hsymmetric, hs, map_neg, LinearMap.neg_apply]
  refine ⟨?_, ?_, ?_⟩
  · change relabel e ((1 / 2 : ℝ) • (x - relabel e x) - rmsInner s x • s) =
      -((1 / 2 : ℝ) • (x - relabel e x) - rmsInner s x • s)
    rw [map_sub, map_smul, map_sub, hswap, map_smul, hs]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  · rw [rmsInner_matchingProjection, hodd, show rmsInner s s = 1 from rmsInner_sign_self p]
    ring
  · intro y hy hz
    have hmove : rmsInner y (relabel e x) = -rmsInner y x := by
      calc
        _ = rmsInner (relabel e (relabel e.symm y)) (relabel e x) := by rw [relabel_inverse]
        _ = rmsInner (relabel e.symm y) x := relabel_rmsInner e _ _
        _ = _ := by rw [hsymmetric, hy, map_neg, LinearMap.neg_apply]
    have hys : rmsInner y s = 0 := (rmsInner_comm y s).trans hz
    rw [map_sub, rmsInner_matchingProjection, hmove, hys]
    ring

/-- At rate sum two the bath map is the sign reflection followed by the pair swap. -/
private theorem damp_two (e : Equiv.Perm (Fin 8)) (s : Vec) (hs : relabel e s = -s) (x : Vec) :
    damp e s 2 x = relabel e (reflect s x) := by
  change x - (2 : ℝ) • ((1 / 2 : ℝ) • (x - relabel e x) - rmsInner s x • s) =
    relabel e (x - (2 : ℝ) • (rmsInner s x • s))
  rw [map_sub, map_smul, map_smul, hs]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

/-- The closed range of rate sums `[0,2]` preserves K. -/
private theorem damp_mem_K (e : Equiv.Perm (Fin 8)) (p : Finset (Fin 8)) (hp : p.card = 4)
    (hs : relabel e (balancedSign p) = -balancedSign p) {r : ℝ}
    (hr₀ : 0 ≤ r) (hr₂ : r ≤ 2) {x : Vec} (hx : x ∈ K) :
    damp e (balancedSign p) r x ∈ K := by
  let s := balancedSign p
  have htwo : damp e s 2 x ∈ K := by
    rw [damp_two e s hs]
    exact relabel_mem_K e (reflect_mem_K p hp hx)
  have hmix : damp e s r x =
      (1 - r / 2) • x + (r / 2) • damp e s 2 x := by
    funext i
    change x i - r * matchingProjection e s x i =
      (1 - r / 2) * x i + (r / 2) * (x i - 2 * matchingProjection e s x i)
    ring
  rw [hmix]
  exact (convex_convexHull ℝ roots) hx htwo (by linarith) (by linarith) (by ring)

/-- The same rate range gives a contraction in squared RMS norm. -/
private theorem damp_rmsInner_le (e : Equiv.Perm (Fin 8)) (he : Function.Involutive e)
    (p : Finset (Fin 8)) (hs : relabel e (balancedSign p) = -balancedSign p)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₂ : r ≤ 2) (x : Vec) :
    rmsInner (damp e (balancedSign p) r x) (damp e (balancedSign p) r x) ≤ rmsInner x x := by
  let s := balancedSign p
  let q := matchingProjection e s x
  let u := x - q
  have hproj := matchingProjection_orthogonal e he p hs x
  have hqu : rmsInner q u = 0 := hproj.2.2 q hproj.1 hproj.2.1
  have huq : rmsInner u q = 0 := (rmsInner_comm u q).trans hqu
  have hsq (t : ℝ) : rmsInner (u + t • q) (u + t • q) =
      rmsInner u u + t ^ 2 * rmsInner q q := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, huq, hqu]
    ring
  have hd : damp e s r x = u + (1 - r) • q := by
    funext i
    change x i - r * q i = x i - q i + (1 - r) * q i
    ring
  have hx : u + (1 : ℝ) • q = x := by
    simp [u]
  have ht : (1 - r) ^ 2 ≤ 1 := by
    have h := mul_nonneg hr₀ (sub_nonneg.mpr hr₂)
    nlinarith
  calc
    _ = rmsInner u u + (1 - r) ^ 2 * rmsInner q q := by rw [hd, hsq]
    _ ≤ rmsInner u u + (1 : ℝ) ^ 2 * rmsInner q q := by
      simpa only [one_pow] using
        add_le_add_right (mul_le_mul_of_nonneg_right ht (rmsInner_nonneg q)) (rmsInner u u)
    _ = _ := by rw [← hsq, hx]

end

end D5.S3.Quantum.Information.RecordWriting.EightPointReflection
