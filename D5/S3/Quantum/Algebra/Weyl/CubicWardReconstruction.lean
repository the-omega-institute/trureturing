/- GID: D5/S3/Quantum/Algebra/Weyl/CubicWardReconstruction
   generality: G
   mirror-B: D5/B/S3/Quantum/Algebra/Weyl/CubicWardReconstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Commuting cubic unitary defects admit exact simultaneous reconstruction. -/

module

public import D5.S3.Quantum.Algebra.Weyl.CubicWeylProjectionContact

/-!
# Reconstruction from two cubic Ward defects

The joint fixed projection vanishes, so the quadratic defect polynomial gives
a two-sided inverse. The two measured defects determine a unique element exactly
when they are compatible. An arbitrary pair splits into its reconstructed pair
and the explicit complementary residual. These are algebraic identities; no norm
or Hilbert space structure is assumed.
-/

@[expose] public section

noncomputable section

namespace D5.S3.Quantum.Algebra.Weyl.CubicWardReconstruction

open CubicWeylProjectionContact

variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

omit [Algebra ℂ A] [StarModule ℂ A] in
private theorem cubic_star (U : A) (hU : U ^ 3 = 1) (uU : U ∈ unitary A) :
    star U = U ^ 2 := by
  calc
    star U = star U * U ^ 3 := by rw [hU, mul_one]
    _ = (star U * U) * U ^ 2 := by noncomm_ring
    _ = U ^ 2 := by rw [uU.1, one_mul]

/-- Exact inversion, compatibility, unique recovery and the complementary
residual formula for left multiplication by two commuting cubic Ward defects. -/
theorem cubic_ward_reconstruction (U V : A)
    (hU : U ^ 3 = 1) (hV : V ^ 3 = 1)
    (uU : U ∈ unitary A) (uV : V ∈ unitary A) (hUV : Commute U V)
    (hP : spectralProjection U 1 * spectralProjection V 1 = 0) :
    let a := 1 - U
    let b := 1 - V
    let D := star a * a + star b * b
    let G := (1 / 2 : ℂ) • (1 : A) - (1 / 18 : ℂ) • D
    G * D = 1 ∧ D * G = 1 ∧
    (∀ p q : A, b * p = a * q ↔ ∃! z : A, a * z = p ∧ b * z = q) ∧
    (∀ p q : A, b * p = a * q →
      a * (G * (star a * p + star b * q)) = p ∧
      b * (G * (star a * p + star b * q)) = q) ∧
    (∀ p q : A,
      a * (G * (star a * p + star b * q)) +
        star b * (G * (b * p - a * q)) = p ∧
      b * (G * (star a * p + star b * q)) -
        star a * (G * (b * p - a * q)) = q) := by
  let a := 1 - U
  let b := 1 - V
  let D := star a * a + star b * b
  let G := (1 / 2 : ℂ) • (1 : A) - (1 / 18 : ℂ) • D
  change G * D = 1 ∧ D * G = 1 ∧ _
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hpoly, _⟩ :=
    joint_invariant_defect_spec U V hU hV uU uV hUV
  change spectralProjection U 1 * spectralProjection V 1 =
    1 - (1 / 2 : ℂ) • D + (1 / 18 : ℂ) • D ^ 2 at hpoly
  rw [hP] at hpoly
  have hinv : (1 / 2 : ℂ) • D - (1 / 18 : ℂ) • D ^ 2 = 1 := by
    calc
      _ = 1 - (1 - (1 / 2 : ℂ) • D + (1 / 18 : ℂ) • D ^ 2) := by abel
      _ = 1 := by rw [← hpoly, sub_zero]
  have hGD : G * D = 1 := by
    calc
      G * D = (1 / 2 : ℂ) • D - (1 / 18 : ℂ) • D ^ 2 := by
        simp only [G, sub_mul, smul_mul_assoc, one_mul, pow_two]
      _ = 1 := hinv
  have hDG : D * G = 1 := by
    calc
      D * G = (1 / 2 : ℂ) • D - (1 / 18 : ℂ) • D ^ 2 := by
        simp only [G, mul_sub, mul_smul_comm, mul_one, pow_two]
      _ = 1 := hinv
  have hab : Commute a b :=
    (Commute.one_left b).sub_left ((Commute.one_right U).sub_right hUV)
  have hsab : Commute (star a) b := by
    dsimp only [a, b]
    rw [star_sub, star_one, cubic_star U hU uU]
    exact (Commute.one_left (1 - V)).sub_left
      ((Commute.one_right (U ^ 2)).sub_right (hUV.pow_left 2))
  have habs : Commute a (star b) := by
    simpa only [star_star] using hsab.star_star
  have hna : Commute (star a) a := by
    change star (1 - U) * (1 - U) = (1 - U) * star (1 - U)
    simp only [star_sub, star_one, sub_mul, mul_sub, one_mul, mul_one, uU.1, uU.2]
    abel
  have hnb : Commute (star b) b := by
    change star (1 - V) * (1 - V) = (1 - V) * star (1 - V)
    simp only [star_sub, star_one, sub_mul, mul_sub, one_mul, mul_one, uV.1, uV.2]
    abel
  have hDa : Commute D a :=
    (hna.mul_left (Commute.refl a)).add_left (habs.symm.mul_left hab.symm)
  have hDb : Commute D b :=
    (hsab.mul_left hab).add_left (hnb.mul_left (Commute.refl b))
  have hDs : star D = D := by simp only [D, star_add, star_mul, star_star]
  have hDsa : Commute D (star a) := by simpa only [hDs] using hDa.star_star
  have hDsb : Commute D (star b) := by simpa only [hDs] using hDb.star_star
  have hsolve (x : A) : D * (G * x) = x := by rw [← mul_assoc, hDG, one_mul]
  have hcancel {x y : A} (h : D * x = D * y) : x = y := by
    have hh := congrArg (fun t => G * t) h
    simpa only [← mul_assoc, hGD, one_mul] using hh
  have hblock (p q : A) :
      a * (G * (star a * p + star b * q)) +
        star b * (G * (b * p - a * q)) = p ∧
      b * (G * (star a * p + star b * q)) -
        star a * (G * (b * p - a * q)) = q := by
    let z := G * (star a * p + star b * q)
    let w := G * (b * p - a * q)
    have hz : D * z = star a * p + star b * q := hsolve _
    have hw : D * w = b * p - a * q := hsolve _
    change a * z + star b * w = p ∧ b * z - star a * w = q
    constructor
    · apply hcancel
      calc
        D * (a * z + star b * w) = a * (D * z) + star b * (D * w) := by
          rw [mul_add, ← mul_assoc D a, hDa.eq, mul_assoc,
            ← mul_assoc D (star b), hDsb.eq, mul_assoc]
        _ = D * p := by
          rw [hz, hw]
          simp only [D, mul_add, mul_sub, add_mul, ← mul_assoc]
          rw [← hna.eq, habs.eq]
          abel
    · apply hcancel
      calc
        D * (b * z - star a * w) = b * (D * z) - star a * (D * w) := by
          rw [mul_sub, ← mul_assoc D b, hDb.eq, mul_assoc,
            ← mul_assoc D (star a), hDsa.eq, mul_assoc]
        _ = D * q := by
          rw [hz, hw]
          simp only [D, mul_add, mul_sub, add_mul, ← mul_assoc]
          rw [← hsab.eq, ← hnb.eq]
          abel
  have hexp (p q : A) (hc : b * p = a * q) :
      a * (G * (star a * p + star b * q)) = p ∧
      b * (G * (star a * p + star b * q)) = q := by
    simpa only [sub_eq_zero.mpr hc, mul_zero, add_zero, sub_zero] using hblock p q
  have hrecover (z : A) : G * (star a * (a * z) + star b * (b * z)) = z := by
    calc
      _ = G * (D * z) := by simp only [D, add_mul, mul_assoc]
      _ = z := by rw [← mul_assoc, hGD, one_mul]
  refine ⟨hGD, hDG, ?_, hexp, hblock⟩
  intro p q
  constructor
  · intro hc
    refine ⟨G * (star a * p + star b * q), hexp p q hc, ?_⟩
    intro z hz
    calc
      z = G * (star a * (a * z) + star b * (b * z)) := (hrecover z).symm
      _ = G * (star a * p + star b * q) := by rw [hz.1, hz.2]
  · rintro ⟨z, hz, _⟩
    change b * p = a * q
    calc
      b * p = b * (a * z) := by rw [hz.1]
      _ = a * (b * z) := by rw [← mul_assoc, hab.symm.eq, mul_assoc]
      _ = a * q := by rw [hz.2]

end D5.S3.Quantum.Algebra.Weyl.CubicWardReconstruction
