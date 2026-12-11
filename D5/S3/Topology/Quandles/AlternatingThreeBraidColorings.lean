/- GID: D5/S3/Topology/Quandles/AlternatingThreeBraidColorings
   generality: G
   mirror-B: D5/B/S3/Topology/Quandles/AlternatingThreeBraidColorings
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [lake/module/D5.S3.Topology.Quandles.AffineClosedColoringSpectrum]
   utility: none
   digest: Closed colorings of an alternating three-strand affine braid are counted by a polynomial gcd. -/
import D5.S3.Topology.Quandles.AffineClosedColoringSpectrum

/-! # Closed colorings of an alternating three-strand affine braid -/

open scoped BigOperators Quandles

namespace D5.S3.Topology.Quandles.AlternatingThreeBraidColorings

open D5.S3.Topology.QuandleMarkovColoring
open D5.S3.Quantum.Algebra.Knot.WeightedPathArtinRepresentation
open D5.S3.Topology.Quandles.AffineClosedColoringSpectrum (affineQuandle)
open Polynomial

variable {K : Type*} [Field K]

/-- The positive first crossing after the negative second crossing. -/
def alternatingWord : Artin 3 :=
  PresentedGroup.of (0 : Fin 2) * (PresentedGroup.of (1 : Fin 2))⁻¹

noncomputable section

private def trace (t : Kˣ) : K := 1 - (t : K) - (↑t⁻¹ : K)

private def reducedAction (t : Kˣ) : Module.End K (K × K) where
  toFun w := (w.2, -w.1 + trace t * w.2)
  map_add' u v := by
    apply Prod.ext
    · rfl
    · change -(u.1 + v.1) + trace t * (u.2 + v.2) =
        (-u.1 + trace t * u.2) + (-v.1 + trace t * v.2)
      ring
  map_smul' a w := by
    apply Prod.ext
    · rfl
    · change -(a * w.1) + trace t * (a * w.2) = a * (-w.1 + trace t * w.2)
      ring

private def coordinates (t : Kˣ) : (Fin 3 → K) ≃ K × (K × K) where
  toFun c := (c 1, c 0 - c 1, (t : K) * (c 2 - c 0))
  invFun p := ![p.1 + p.2.1, p.1, p.1 + p.2.1 + (↑t⁻¹ : K) * p.2.2]
  left_inv c := by
    funext i
    fin_cases i
    · simp
    · rfl
    · simp
  right_inv p := by
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> simp

private theorem action_on_colors (t : Kˣ) (c : Fin 3 → K) :
    letI := affineQuandle (LinearEquiv.smulOfUnit (M := K) t)
    braidAction K 3 alternatingWord c =
      ![c 0 + (t : K) * (c 2 - c 0), c 0, c 2 + (↑t⁻¹ : K) * (c 1 - c 2)] := by
  let := affineQuandle (LinearEquiv.smulOfUnit (M := K) t)
  let b : Fin 3 → K :=
    Function.update (Function.update c 1 (c 2)) 2 (c 2 + (↑t⁻¹ : K) * (c 1 - c 2))
  rw [alternatingWord, map_mul, map_inv, Equiv.Perm.mul_apply]
  unfold braidAction
  rw [PresentedGroup.toGroup.of, PresentedGroup.toGroup.of]
  change Function.update (Function.update b 0 (b 0 + (t : K) * (b 1 - b 0))) 1 (b 0) = _
  funext i
  fin_cases i <;> simp [b]

private theorem action_in_coordinates (t : Kˣ) (c : Fin 3 → K) :
    letI := affineQuandle (LinearEquiv.smulOfUnit (M := K) t)
    coordinates t (braidAction K 3 alternatingWord c) =
      ((coordinates t c).1 + (coordinates t c).2.1, reducedAction t (coordinates t c).2) := by
  let := affineQuandle (LinearEquiv.smulOfUnit (M := K) t)
  rw [action_on_colors]
  have h : (t : K) * (↑t⁻¹ : K) = 1 := by simp
  apply Prod.ext
  · simp [coordinates]
  · apply Prod.ext
    · simp [coordinates, reducedAction]
    · simp only [coordinates, Equiv.coe_fn_mk, reducedAction, LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, trace]
      linear_combination (c 1 - c 0) * h

private def geometricSum (t : Kˣ) (n : ℕ) : Module.End K (K × K) :=
  ∑ j ∈ Finset.range n, reducedAction t ^ j

private theorem power_in_coordinates (t : Kˣ) (c : Fin 3 → K) (n : ℕ) :
    letI := affineQuandle (LinearEquiv.smulOfUnit (M := K) t)
    coordinates t (braidAction K 3 (alternatingWord ^ n) c) =
      ((coordinates t c).1 + (geometricSum t n (coordinates t c).2).1,
        (reducedAction t ^ n) (coordinates t c).2) := by
  let := affineQuandle (LinearEquiv.smulOfUnit (M := K) t)
  induction n with
  | zero => simp [geometricSum]
  | succ n ih =>
    have hs : geometricSum t (n + 1) = geometricSum t n + reducedAction t ^ n :=
      Finset.sum_range_succ _ _
    rw [pow_succ', map_mul, Equiv.Perm.mul_apply, action_in_coordinates, ih, hs]
    simp only [LinearMap.add_apply, Prod.fst_add, add_assoc]
    rw [pow_succ', Module.End.mul_apply]

private theorem fixed_iff (t : Kˣ) (n : ℕ) (c : Fin 3 → K) :
    letI := affineQuandle (LinearEquiv.smulOfUnit (M := K) t)
    braidAction K 3 (alternatingWord ^ n) c = c ↔
      geometricSum t n (coordinates t c).2 = 0 := by
  let := affineQuandle (LinearEquiv.smulOfUnit (M := K) t)
  let p := coordinates t c
  have hg := congrArg (fun L : Module.End K (K × K) => L p.2)
    (mul_geom_sum (reducedAction t) n)
  change ((reducedAction t - 1) * geometricSum t n) p.2 =
    (reducedAction t ^ n - 1) p.2 at hg
  simp only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply] at hg
  rw [← (coordinates t).injective.eq_iff, power_in_coordinates]
  change (p.1 + (geometricSum t n p.2).1, (reducedAction t ^ n) p.2) = p ↔ _
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h
    have h₂ : (reducedAction t ^ n) p.2 = p.2 := congrArg Prod.snd h
    have hz : (geometricSum t n p.2).1 = 0 := add_eq_left.mp h₁
    have hR : reducedAction t (geometricSum t n p.2) = geometricSum t n p.2 := by
      rw [h₂, sub_self] at hg
      exact sub_eq_zero.mp hg
    exact Prod.ext hz ((congrArg Prod.fst hR).trans hz)
  · intro h
    change geometricSum t n p.2 = 0 at h
    rw [h, map_zero, sub_self] at hg
    exact Prod.ext (by simp [h]) (sub_eq_zero.mp hg.symm)

private def closedColoringEquiv (t : Kˣ) (n : ℕ) :
    letI := affineQuandle (LinearEquiv.smulOfUnit (M := K) t)
    ClosedColorings K (alternatingWord ^ n) ≃ K × LinearMap.ker (geometricSum t n) := by
  letI := affineQuandle (LinearEquiv.smulOfUnit (M := K) t)
  let e : ClosedColorings K (alternatingWord ^ n) ≃
      {p : K × (K × K) // p.2 ∈ LinearMap.ker (geometricSum t n)} :=
    (coordinates t).subtypeEquiv (fixed_iff t n)
  exact e.trans {
    toFun := fun p => (p.1.1, ⟨p.1.2, p.2⟩)
    invFun := fun p => ⟨(p.1, p.2.1), p.2.2⟩ }

/-- The quadratic of the action on the two color differences. -/
def differencePolynomial (t : Kˣ) : K[X] := X ^ 2 - C (trace t) * X + 1

private theorem differencePolynomial_natDegree (t : Kˣ) :
    (differencePolynomial t).natDegree = 2 := by
  have h : (C (trace t) * X).natDegree < 2 :=
    by simpa using (natDegree_C_mul_X_pow_le (trace t) 1).trans_lt (show 1 < 2 by decide)
  have hd : (X ^ 2 - C (trace t) * X : K[X]).natDegree = 2 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using h), natDegree_X_pow]
  rw [differencePolynomial, natDegree_add_eq_left_of_natDegree_lt, hd]
  simp [hd]

private theorem differencePolynomial_ne_zero (t : Kˣ) : differencePolynomial t ≠ 0 := by
  intro h
  have hd := differencePolynomial_natDegree t
  simp [h] at hd

private theorem aeval_differencePolynomial (t : Kˣ) :
    aeval (reducedAction t) (differencePolynomial t) = 0 := by
  simp only [differencePolynomial, map_add, map_sub, map_mul, map_one,
    aeval_X, aeval_C, pow_two]
  apply LinearMap.ext
  intro w
  simp only [LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.one_apply, Module.algebraMap_end_apply, LinearMap.zero_apply]
  apply Prod.ext
  · change (-w.1 + trace t * w.2) - trace t * w.2 + w.1 = 0
    ring
  · change (-w.2 + trace t * (-w.1 + trace t * w.2)) -
      trace t * (-w.1 + trace t * w.2) + w.2 = 0
    ring

/-- The cyclic vector (0,1) and its first image (1,τ) span the difference space. -/
private theorem cyclic_difference (t : Kˣ) :
    ∃ E : AdjoinRoot (differencePolynomial t) ≃ₗ[K] K × K,
      ∀ (g : K[X]) z, E (AdjoinRoot.mk (differencePolynomial t) g * z) =
        (aeval (reducedAction t) g) (E z) := by
  let f := differencePolynomial t
  let v : K × K := (0, 1)
  let eval : AdjoinRoot f →ₐ[K] Module.End K (K × K) :=
    Ideal.Quotient.liftₐ _ (aeval (reducedAction t)) (by
      intro a ha
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [map_mul, aeval_differencePolynomial, zero_mul])
  have eval_mk (a : K[X]) : eval (AdjoinRoot.mk f a) = aeval (reducedAction t) a := rfl
  let L := (LinearMap.applyₗ (R := K) v).comp eval.toLinearMap
  have L_apply (z : AdjoinRoot f) : L z = eval z v := rfl
  have hs : Function.Surjective L := by
    intro w
    refine ⟨AdjoinRoot.mk f (C w.1 * X + C (w.2 - w.1 * trace t)), ?_⟩
    rw [L_apply, eval_mk, map_add, map_mul, aeval_C, aeval_C, aeval_X]
    simp only [LinearMap.add_apply, Module.End.mul_apply, Module.algebraMap_end_apply]
    apply Prod.ext
    · change w.1 * (1 : K) + (w.2 - w.1 * trace t) * 0 = w.1
      ring
    · change w.1 * (-0 + trace t * 1) + (w.2 - w.1 * trace t) * 1 = w.2
      ring
  let : Module.Finite K (AdjoinRoot f) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis (differencePolynomial_ne_zero t)).basis
  have hd : Module.finrank K (AdjoinRoot f) = Module.finrank K (K × K) := by
    change Module.finrank K (K[X] ⧸ Ideal.span {f}) = _
    rw [finrank_quotient_span_eq_natDegree, Module.finrank_prod]
    simp [f, differencePolynomial_natDegree]
  refine ⟨LinearEquiv.ofBijective L
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs, hs⟩, ?_⟩
  intro g z
  change L (AdjoinRoot.mk f g * z) = (aeval (reducedAction t) g) (L z)
  rw [L_apply, map_mul, eval_mk, Module.End.mul_apply, L_apply]

/-- The kernel of multiplication by g modulo f is represented by multiples of f/gcd(f,g),
with the remaining polynomial parameter taken modulo gcd(f,g). -/
private theorem quotient_multiplication_kernel (f g : K[X]) (hf : f ≠ 0) :
    Module.finrank K (LinearMap.ker (LinearMap.mulLeft K (AdjoinRoot.mk f g))) =
      (IsBezout.gcd f g).natDegree := by
  let d := IsBezout.gcd f g
  obtain ⟨h, hfh⟩ : d ∣ f := IsBezout.gcd_dvd_left f g
  obtain ⟨k, hgk⟩ : d ∣ g := IsBezout.gcd_dvd_right f g
  have hd : d ≠ 0 := by intro H; apply hf; simp [hfh, H]
  have hh : h ≠ 0 := by intro H; apply hf; simp [hfh, H]
  have ann (x : K[X]) : f ∣ g * x ↔ h ∣ x := by
    constructor
    · intro hx
      obtain ⟨a, b, hab⟩ := IsBezout.gcd_eq_sum f g
      change a * f + b * g = d at hab
      have hc : f ∣ d * x := by
        rw [← hab, add_mul]
        exact dvd_add (by rw [mul_comm a f, mul_assoc]; exact dvd_mul_right _ _)
          (by rw [mul_assoc, mul_comm b]; exact hx.trans (dvd_mul_right _ _))
      exact (mul_dvd_mul_iff_left hd).mp (hfh ▸ hc)
    · rintro ⟨y, rfl⟩
      refine ⟨k * y, ?_⟩
      rw [hfh, hgk]
      ring
  let I : Ideal K[X] := Ideal.span {f}
  let L : K[X] →ₗ[K[X]] (K[X] ⧸ I) := h • I.mkQ
  have L_apply (x : K[X]) : L x = Ideal.Quotient.mk I (h * x) := rfl
  have kerL : LinearMap.ker L = Ideal.span {d} := by
    ext x
    change L x = 0 ↔ x ∈ (Ideal.span {d} : Ideal K[X])
    rw [L_apply, Ideal.Quotient.eq_zero_iff_mem]
    change h * x ∈ (Ideal.span {f} : Ideal K[X]) ↔ x ∈ (Ideal.span {d} : Ideal K[X])
    rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton, hfh, mul_comm d h,
      mul_dvd_mul_iff_left hh]
  have rangeL : (LinearMap.range L).restrictScalars K =
      LinearMap.ker (LinearMap.mulLeft K (Ideal.Quotient.mk I g)) := by
    ext z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    change (∃ y, L y = Ideal.Quotient.mk I x) ↔
      Ideal.Quotient.mk I g * Ideal.Quotient.mk I x = 0
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    change (∃ y, L y = Ideal.Quotient.mk I x) ↔ g * x ∈ (Ideal.span {f} : Ideal K[X])
    rw [Ideal.mem_span_singleton, ann]
    constructor
    · rintro ⟨y, hy⟩
      rw [L_apply, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem] at hy
      have hy' : f ∣ h * y - x := Ideal.mem_span_singleton.mp hy
      have hhf : h ∣ f := ⟨d, hfh.trans (mul_comm d h)⟩
      exact (dvd_iff_dvd_of_dvd_sub (hhf.trans hy')).mp (dvd_mul_right h y)
    · rintro ⟨y, rfl⟩
      exact ⟨y, L_apply y⟩
  change Module.finrank K (LinearMap.ker (LinearMap.mulLeft K (Ideal.Quotient.mk I g))) = _
  rw [← rangeL]
  change Module.finrank K (LinearMap.range L) = _
  rw [← (L.quotKerEquivRange.restrictScalars K).finrank_eq, kerL,
    finrank_quotient_span_eq_natDegree]

private theorem geometricSum_kernel_finrank (t : Kˣ) (n : ℕ) :
    Module.finrank K (LinearMap.ker (geometricSum t n)) =
      (IsBezout.gcd (differencePolynomial t) (∑ j ∈ Finset.range n, X ^ j)).natDegree := by
  let f := differencePolynomial t
  let g : K[X] := ∑ j ∈ Finset.range n, X ^ j
  have hg : aeval (reducedAction t) g = geometricSum t n := by
    simp [g, geometricSum, map_sum, map_pow]
  obtain ⟨E, hE⟩ := cyclic_difference t
  have he (z : AdjoinRoot f) : z ∈ LinearMap.ker (LinearMap.mulLeft K (AdjoinRoot.mk f g)) ↔
      E z ∈ LinearMap.ker (geometricSum t n) := by
    rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.mulLeft_apply, ← hg, ← hE,
      ← E.map_zero, E.injective.eq_iff]
  have hmap : (LinearMap.ker (LinearMap.mulLeft K (AdjoinRoot.mk f g))).map E.toLinearMap =
      LinearMap.ker (geometricSum t n) := by
    ext w
    obtain ⟨z, rfl⟩ := E.surjective w
    rw [Submodule.mem_map_equiv, E.symm_apply_apply, he]
  have hr := (E.ofSubmodules _ _ hmap).finrank_eq
  rw [← hr, quotient_multiplication_kernel f g (differencePolynomial_ne_zero t)]

/-- Exact closed-coloring count for every natural power of the alternating three-strand word. -/
theorem coloring_count_eq [Finite K] (t : Kˣ) (n : ℕ) :
    letI := affineQuandle (LinearEquiv.smulOfUnit (M := K) t)
    coloringCount K ⟨⟨3, by decide⟩, alternatingWord ^ n⟩ =
      Nat.card K ^ (1 + (IsBezout.gcd (differencePolynomial t)
        (∑ j ∈ Finset.range n, X ^ j)).natDegree) := by
  let := affineQuandle (LinearEquiv.smulOfUnit (M := K) t)
  unfold coloringCount
  rw [Nat.card_congr (closedColoringEquiv t n), Nat.card_prod,
    Module.natCard_eq_pow_finrank (K := K) (V := LinearMap.ker (geometricSum t n)),
    geometricSum_kernel_finrank, pow_add, pow_one]

private theorem closedColorings_card_eq_full_iff [Finite K] (t : Kˣ) (n : ℕ) :
    letI := affineQuandle (LinearEquiv.smulOfUnit (M := K) t)
    coloringCount K ⟨⟨3, by decide⟩, alternatingWord ^ n⟩ = Nat.card K ^ 3 ↔
      braidAction K 3 alternatingWord ^ n = 1 := by
  let := affineQuandle (LinearEquiv.smulOfUnit (M := K) t)
  have hcard : Nat.card (Fin 3 → K) = Nat.card K ^ 3 := by
    simp [Nat.card_fun]
  rw [← hcard]
  have he := Nat.bijective_iff_injective_and_card
    (Subtype.val : ClosedColorings K (alternatingWord ^ n) → (Fin 3 → K))
  rw [show coloringCount K ⟨⟨3, by decide⟩, alternatingWord ^ n⟩ =
    Nat.card (ClosedColorings K (alternatingWord ^ n)) from rfl]
  constructor
  · intro h
    have hs := (he.mpr ⟨Subtype.val_injective, h⟩).surjective
    apply Equiv.ext
    intro c
    obtain ⟨⟨c', hc'⟩, rfl⟩ := hs c
    simpa only [← map_pow, Equiv.Perm.one_apply] using hc'
  · intro h
    refine (he.mp ⟨Subtype.val_injective, fun c => ⟨⟨c, ?_⟩, rfl⟩⟩).2
    rw [map_pow, h, Equiv.Perm.one_apply]

/-- The positive count sequence has precisely the multiples of the Artin action's order as periods. -/
theorem coloring_count_period_iff [Finite K] (t : Kˣ) (k : ℕ) :
    letI := affineQuandle (LinearEquiv.smulOfUnit (M := K) t)
    (∀ n > 0, coloringCount K ⟨⟨3, by decide⟩, alternatingWord ^ (n + k)⟩ =
      coloringCount K ⟨⟨3, by decide⟩, alternatingWord ^ n⟩) ↔
      orderOf (braidAction K 3 alternatingWord) ∣ k := by
  let := affineQuandle (LinearEquiv.smulOfUnit (M := K) t)
  let M := braidAction K 3 alternatingWord
  let m := orderOf M
  have hm : M ^ m = 1 := pow_orderOf_eq_one M
  have hmpos : 0 < m := orderOf_pos_iff.mpr (isOfFinOrder_of_finite M)
  rw [orderOf_dvd_iff_pow_eq_one]
  change _ ↔ M ^ k = 1
  constructor
  · intro h
    have hfull := (closedColorings_card_eq_full_iff t m).mpr hm
    have hp := (closedColorings_card_eq_full_iff t (m + k)).mp ((h m hmpos).trans hfull)
    change M ^ (m + k) = 1 at hp
    simpa only [pow_add, hm, one_mul] using hp
  · intro hk n _
    unfold coloringCount
    apply Nat.card_congr ((Equiv.refl (Fin 3 → K)).subtypeEquiv ?_)
    intro c
    change braidAction K 3 (alternatingWord ^ (n + k)) c = c ↔
      braidAction K 3 (alternatingWord ^ n) c = c
    rw [map_pow, map_pow]
    change (M ^ (n + k)) c = c ↔ (M ^ n) c = c
    rw [pow_add, hk, mul_one]


private theorem gcd_square_degree (L g : K[X]) (hL : Prime L) (hdeg : L.natDegree = 1)
    [Decidable (L ^ 2 ∣ g)] [Decidable (L ∣ g)] :
    (IsBezout.gcd (L ^ 2) g).natDegree =
      if L ^ 2 ∣ g then 2 else if L ∣ g then 1 else 0 := by
  let d := IsBezout.gcd (L ^ 2) g
  obtain ⟨r, hr, ha⟩ := (dvd_prime_pow hL 2).mp (IsBezout.gcd_dvd_left (L ^ 2) g)
  have deg : d.natDegree = r := by
    rw [natDegree_eq_of_degree_eq (degree_eq_degree_of_associated ha), natDegree_pow]
    simp [hdeg]
  have test (i : ℕ) (hi : i ≤ 2) : L ^ i ∣ g ↔ i ≤ r := by
    constructor
    · intro h
      have hd : L ^ i ∣ d := IsBezout.dvd_gcd (pow_dvd_pow _ hi) h
      exact (pow_dvd_pow_iff hL.ne_zero hL.not_isUnit).mp (hd.trans ha.dvd)
    · intro h
      exact ((pow_dvd_pow L h).trans ha.symm.dvd).trans (IsBezout.gcd_dvd_right _ _)
  have h1 : L ∣ g ↔ 1 ≤ r := by simpa using test 1 (by decide)
  change d.natDegree = if L ^ 2 ∣ g then 2 else if L ∣ g then 1 else 0
  rw [deg]
  split_ifs with h₂ h₁
  · have := (test 2 le_rfl).mp h₂
    omega
  · have := mt (test 2 le_rfl).mpr h₂
    have := h1.mp h₁
    omega
  · have := mt h1.mpr h₁
    omega

private def geometricPolynomial (K : Type*) [Field K] (n : ℕ) : K[X] :=
  ∑ j ∈ Finset.range n, X ^ j

private theorem sub_one_dvd_geom_iff {p : ℕ} [CharP K p] (n : ℕ) :
    (X - 1 : K[X]) ∣ geometricPolynomial K n ↔ p ∣ n := by
  rw [← C_1, dvd_iff_isRoot, IsRoot, geometricPolynomial, eval_geom_sum, one_geom_sum,
    CharP.cast_eq_zero_iff K p]

private theorem sub_one_sq_dvd_geom_odd {p : ℕ} [Fact p.Prime] [CharP K p]
    (hp : 2 < p) (n : ℕ) : (X - 1 : K[X]) ^ 2 ∣ geometricPolynomial K n ↔ p ∣ n := by
  constructor
  · intro h
    exact (sub_one_dvd_geom_iff (K := K) n).mp ((dvd_pow_self _ (by decide)) |>.trans h)
  · intro h
    let L : K[X] := X - 1
    have h₀ : L ≠ 0 := by simpa [L] using (X_sub_C_ne_zero (1 : K))
    have h' : L ^ p ∣ X ^ n - 1 := by
      simp only [L, sub_pow_char (p := p), one_pow]
      exact dvd_pow_sub_one_of_dvd h
    have h'' : L ^ 3 ∣ geometricPolynomial K n * L := by
      rw [geometricPolynomial, show L = X - 1 from rfl, geom_sum_mul]
      exact (pow_dvd_pow L hp).trans h'
    rw [pow_succ, mul_dvd_mul_iff_right h₀] at h''
    exact h''

private theorem sub_one_sq_dvd_geom_two [CharP K 2] (n : ℕ) :
    (X - 1 : K[X]) ^ 2 ∣ geometricPolynomial K n ↔ 4 ∣ n := by
  let L : K[X] := X - 1
  have hp : Prime L := by simpa [L] using (irreducible_X_sub_C (1 : K)).prime
  have hmul (m : ℕ) : geometricPolynomial K (2 * m) = L * geometricPolynomial K m ^ 2 := by
    apply mul_right_cancel₀ hp.ne_zero
    calc
      geometricPolynomial K (2 * m) * L = (X : K[X]) ^ (2 * m) - 1 := geom_sum_mul _ _
      _ = ((X : K[X]) ^ m - 1) ^ 2 := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        rw [sub_pow_char (p := 2), one_pow, ← pow_mul, Nat.mul_comm m 2]
      _ = (L * geometricPolynomial K m ^ 2) * L := by
        rw [show (X : K[X]) ^ m - 1 = geometricPolynomial K m * L from (geom_sum_mul _ _).symm]
        ring
  have step (m : ℕ) : L ^ 2 ∣ geometricPolynomial K (2 * m) ↔ 2 ∣ m := by
    rw [hmul m, pow_two, mul_dvd_mul_iff_left hp.ne_zero]
    rw [hp.dvd_pow_iff_dvd (by decide)]
    exact sub_one_dvd_geom_iff m
  constructor
  · intro h
    have hn : 2 ∣ n := (sub_one_dvd_geom_iff (K := K) n).mp
      ((dvd_pow_self L (by decide)).trans h)
    obtain ⟨m, rfl⟩ := hn
    have hm := (step m).mp h
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mpr hm
  · intro h
    obtain ⟨m, rfl⟩ := (show 2 ∣ n from (by decide : 2 ∣ 4).trans h)
    apply (step m).mpr
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h

/-- The repeated root 1 gives the characteristic-two middle count and the odd-characteristic jump. -/
theorem coloring_count_trace_two [Finite K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (t : Kˣ) (ht : 1 - (t : K) - (↑t⁻¹ : K) = 2) (n : ℕ) :
    letI := affineQuandle (LinearEquiv.smulOfUnit (M := K) t)
    coloringCount K ⟨⟨3, by decide⟩, alternatingWord ^ n⟩ =
      if p = 2 then
        if 4 ∣ n then Nat.card K ^ 3 else if 2 ∣ n then Nat.card K ^ 2 else Nat.card K
      else if p ∣ n then Nat.card K ^ 3 else Nat.card K := by
  let := affineQuandle (LinearEquiv.smulOfUnit (M := K) t)
  classical
  have hf : differencePolynomial t = (X - 1 : K[X]) ^ 2 := by
    rw [differencePolynomial, trace, ht, map_ofNat]
    ring
  rw [coloring_count_eq]
  have hprime : Prime (X - 1 : K[X]) := by simpa using (irreducible_X_sub_C (1 : K)).prime
  have hdegree : (X - 1 : K[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : K)
  have hg : (IsBezout.gcd (differencePolynomial t) (geometricPolynomial K n)).natDegree =
      if (X - 1 : K[X]) ^ 2 ∣ geometricPolynomial K n then 2 else if (X - 1 : K[X]) ∣ geometricPolynomial K n then 1 else 0 := by
    simpa only [hf] using gcd_square_degree (X - 1 : K[X]) (geometricPolynomial K n) hprime hdegree
  change Nat.card K ^ (1 + (IsBezout.gcd (differencePolynomial t) (geometricPolynomial K n)).natDegree) = _
  rw [hg]
  by_cases hc : p = 2
  · subst p
    simp only [sub_one_sq_dvd_geom_two, sub_one_dvd_geom_iff (p := 2), ite_true]
    split_ifs <;> simp
  · have hp : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hc)
    simp only [sub_one_sq_dvd_geom_odd hp, sub_one_dvd_geom_iff (p := p), hc, ite_false]
    split_ifs <;> simp

private theorem neg_one_dvd_pow_sub_one_iff (hneg : (-1 : K) ≠ 1) (n : ℕ) :
    (X - C (-1) : K[X]) ∣ X ^ n - 1 ↔ 2 ∣ n := by
  rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero,
    neg_one_pow_eq_one_iff_even hneg, even_iff_two_dvd]

private theorem neg_one_dvd_geom_iff (hneg : (-1 : K) ≠ 1) (n : ℕ) :
    (X - C (-1) : K[X]) ∣ geometricPolynomial K n ↔ 2 ∣ n := by
  have hcop := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hneg).isUnit
  rw [C_1] at hcop
  rw [← neg_one_dvd_pow_sub_one_iff hneg, ← geom_sum_mul]
  exact hcop.dvd_mul_right_iff.symm

private theorem neg_one_sq_dvd_geom_iff {p : ℕ} [Fact p.Prime] [CharP K p]
    (hneg : (-1 : K) ≠ 1) (hp : p ≠ 2) (n : ℕ) :
    (X - C (-1) : K[X]) ^ 2 ∣ geometricPolynomial K n ↔ 2 ∣ n ∧ p ∣ n := by
  let L : K[X] := X - C (-1)
  have hcop := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hneg).isUnit
  rw [C_1] at hcop
  constructor
  · intro h
    refine ⟨(neg_one_dvd_geom_iff hneg n).mp ((dvd_pow_self L (by decide)).trans h), ?_⟩
    by_contra hn
    have hs : (X ^ n - 1 : K[X]).Separable := separable_X_pow_sub_C' p n 1 hn one_ne_zero
    have hd : L ^ 2 ∣ X ^ n - 1 := by
      rw [← geom_sum_mul]
      exact h.trans (dvd_mul_right _ _)
    have hm := le_emultiplicity_of_pow_dvd hd
    have hbound := emultiplicity_le_one_of_separable (not_isUnit_X_sub_C (-1 : K)) hs
    exact (by decide : ¬ (2 : ℕ∞) ≤ 1) (hm.trans hbound)
  · rintro ⟨he, m, rfl⟩
    have hnp : ¬ 2 ∣ p := by
      intro hd
      rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp hd with hn | hn
      · contradiction
      · exact hp hn.symm
    have hm := (Nat.prime_two.dvd_mul.mp he).resolve_left hnp
    have hdiv := (neg_one_dvd_pow_sub_one_iff hneg m).mpr hm
    have hpow : L ^ p ∣ X ^ (p * m) - 1 := by
      rw [Nat.mul_comm p m, pow_mul, ← one_pow p, ← sub_pow_char (p := p)]
      exact pow_dvd_pow_of_dvd hdiv p
    have hs : L ^ 2 ∣ X ^ (p * m) - 1 :=
      (pow_dvd_pow L (Fact.out : p.Prime).two_le).trans hpow
    rw [← geom_sum_mul] at hs
    exact hcop.pow_left.dvd_of_dvd_mul_right hs

/-- In odd characteristic, the repeated root −1 contributes at even powers. -/
theorem coloring_count_trace_neg_two [Finite K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (hp : p ≠ 2) (t : Kˣ) (ht : 1 - (t : K) - (↑t⁻¹ : K) = -2) (n : ℕ) :
    letI := affineQuandle (LinearEquiv.smulOfUnit (M := K) t)
    coloringCount K ⟨⟨3, by decide⟩, alternatingWord ^ n⟩ =
      if 2 ∣ n then if p ∣ n then Nat.card K ^ 3 else Nat.card K ^ 2 else Nat.card K := by
  let := affineQuandle (LinearEquiv.smulOfUnit (M := K) t)
  classical
  have hneg : (-1 : K) ≠ 1 := by
    intro h
    have htwo : (2 : K) = 0 := by linear_combination -h
    have hp₂ := (CharP.cast_eq_zero_iff K p 2).mp (by exact_mod_cast htwo)
    rcases (Nat.dvd_prime Nat.prime_two).mp hp₂ with h | h
    · exact (Fact.out : p.Prime).ne_one h
    · exact hp h
  have hf : differencePolynomial t = (X - C (-1) : K[X]) ^ 2 := by
    rw [differencePolynomial, trace, ht, map_neg, map_ofNat, map_neg, map_one]
    ring
  rw [coloring_count_eq]
  have hg : (IsBezout.gcd (differencePolynomial t) (geometricPolynomial K n)).natDegree =
      if (X - C (-1) : K[X]) ^ 2 ∣ geometricPolynomial K n then 2
      else if (X - C (-1) : K[X]) ∣ geometricPolynomial K n then 1 else 0 := by
    simpa only [hf] using gcd_square_degree (X - C (-1 : K)) (geometricPolynomial K n)
      (irreducible_X_sub_C _).prime (natDegree_X_sub_C _)
  change Nat.card K ^ (1 + (IsBezout.gcd (differencePolynomial t) (geometricPolynomial K n)).natDegree) = _
  rw [hg]
  simp only [neg_one_sq_dvd_geom_iff hneg hp, neg_one_dvd_geom_iff hneg]
  by_cases he : 2 ∣ n <;> by_cases hpn : p ∣ n <;> simp [he, hpn]


variable {L : Type*} [Field L] [Algebra K L]

private theorem eval_sum_eq_zero_iff (a : L) (ha : a ≠ 1) (n : ℕ) :
    (∑ j ∈ Finset.range n, a ^ j) = 0 ↔ a ^ n = 1 := by
  rw [show a ^ n = 1 ↔ a ^ n - 1 = 0 from sub_eq_zero.symm, ← geom_sum_mul, mul_eq_zero]
  simp [sub_ne_zero.mpr ha]

/-- For a separable difference polynomial, the count jumps to the full cube exactly
at multiples of the order of either root in an extension field. -/
theorem coloring_count_separable [Finite K] (t : Kˣ) (n : ℕ)
    (a : L) (hsep : (differencePolynomial t).Separable)
    (ha : ((differencePolynomial t).map (algebraMap K L)).IsRoot a) :
    letI := affineQuandle (LinearEquiv.smulOfUnit (M := K) t)
    coloringCount K ⟨⟨3, by decide⟩, alternatingWord ^ n⟩ =
      if orderOf a ∣ n then Nat.card K ^ 3 else Nat.card K := by
  let := affineQuandle (LinearEquiv.smulOfUnit (M := K) t)
  let f := differencePolynomial t
  let g : K[X] := ∑ j ∈ Finset.range n, X ^ j
  let d := IsBezout.gcd f g
  let i := algebraMap K L
  let u := i (1 - (t : K) - (↑t⁻¹ : K))
  have hf : f.map i = X ^ 2 - C u * X + 1 := by
    simp only [f, differencePolynomial, trace, Polynomial.map_add, Polynomial.map_sub,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
    rfl
  change (f.map i).IsRoot a at ha
  rw [hf, IsRoot, eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C, eval_one] at ha
  have ha0 : a ≠ 0 := by
    intro h
    simp [h] at ha
  have hu : u = a + a⁻¹ := by
    apply mul_right_cancel₀ ha0
    rw [add_mul, inv_mul_cancel₀ ha0, ← pow_two]
    linear_combination -ha
  have hfac : f.map i = (X - C a) * (X - C a⁻¹) := by
    have hC : (C a * C a⁻¹ : L[X]) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ ha0, map_one]
    rw [hf, hu, map_add]
    linear_combination -hC
  have hdist : a ≠ a⁻¹ := by
    intro h
    have hs := hsep.map (f := i)
    change (f.map i).Separable at hs
    have hsf := hs.squarefree
    rw [hfac, ← h] at hsf
    exact (not_isUnit_X_sub_C a) (hsf _ dvd_rfl)
  have ha1 : a ≠ 1 := by intro h; simp [h] at hdist
  have hb1 : a⁻¹ ≠ 1 := by simpa using ha1
  have hg : g.map i = (∑ j ∈ Finset.range n, X ^ j : L[X]) := by
    simp [g, Polynomial.map_sum]
  have root_iff (x : L) (hx : x ≠ 1) :
      (X - C x : L[X]) ∣ g.map i ↔ x ^ n = 1 := by
    rw [hg, dvd_iff_isRoot, IsRoot, eval_geom_sum, eval_sum_eq_zero_iff x hx]
  rw [coloring_count_eq]
  change Nat.card K ^ (1 + d.natDegree) = _
  by_cases h : orderOf a ∣ n
  · have hpow := orderOf_dvd_iff_pow_eq_one.mp h
    have hpow' : (a⁻¹) ^ n = 1 := by simp [inv_pow, hpow]
    have hcop := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hdist).isUnit
    have hdiv : f ∣ g := (Polynomial.map_dvd_map' i).mp (hfac ▸
      hcop.mul_dvd ((root_iff a ha1).mpr hpow) ((root_iff a⁻¹ hb1).mpr hpow'))
    have ha' : Associated d f :=
      associated_of_dvd_dvd (IsBezout.gcd_dvd_left _ _) (IsBezout.dvd_gcd dvd_rfl hdiv)
    have hd := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated ha')
    rw [hd]
    simp [h, f, differencePolynomial_natDegree]
  · have hpow := mt orderOf_dvd_iff_pow_eq_one.mpr h
    have hd : d.natDegree = 0 := by
      by_contra hdeg
      have hf0 : f.map i ≠ 0 := by rw [hfac]; exact mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
      have hsplit : (f.map i).Splits := by rw [hfac]; exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)
      have hdiv : d.map i ∣ f.map i := Polynomial.map_dvd i (IsBezout.gcd_dvd_left f g)
      obtain ⟨b, hb⟩ := (hsplit.of_dvd hf0 hdiv).exists_eval_eq_zero (by
        apply degree_ne_of_natDegree_ne
        rw [natDegree_map]
        exact hdeg)
      have hbf : IsRoot (f.map i) b := eval_eq_zero_of_dvd_of_eval_eq_zero hdiv hb
      have hbg : IsRoot (g.map i) b := eval_eq_zero_of_dvd_of_eval_eq_zero
        (Polynomial.map_dvd i (IsBezout.gcd_dvd_right f g)) hb
      rw [hfac, IsRoot, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C, mul_eq_zero,
        sub_eq_zero, sub_eq_zero] at hbf
      rcases hbf with hb' | hb'
      · rw [hb'] at hbg
        exact hpow ((root_iff a ha1).mp (dvd_iff_isRoot.mpr hbg))
      · rw [hb'] at hbg
        have hpow' := (root_iff a⁻¹ hb1).mp (dvd_iff_isRoot.mpr hbg)
        exact hpow (by simpa [inv_pow] using hpow')
    simp [h, hd]

end
end D5.S3.Topology.Quandles.AlternatingThreeBraidColorings
