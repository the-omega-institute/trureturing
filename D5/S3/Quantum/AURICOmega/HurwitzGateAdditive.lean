/- GID: D5/S3/Quantum/AURICOmega/HurwitzGateAdditive
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/HurwitzGateAdditive
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Signed one-to-two Hurwitz gate identities present the group of two cyclic turns for additive readings. -/

import D5.S3.Quantum.AURICOmega.HurwitzGateRelation
import Mathlib.Tactic.Abel

/-! Additive readings of signed one-to-two Hurwitz gate identities. -/

namespace D5.S3.Quantum.AURICOmega.HurwitzGateAdditive

open HurwitzGateRelation

set_option autoImplicit false

/-- An additive reading respects every ordered one-to-two identity of signed actions. -/
def IsAdditiveReading {A : Type*} [AddCommGroup A] (f : Gate → A) : Prop :=
  ∀ t b a, rel t b a = true → f t = f b + f a

/-- The two cyclic turns, in the order left factor, right factor. -/
def turnPair (g : Gate) : ZMod 3 × ZMod 3 :=
  (leftTurn g, rightTurn g)

private def inverseGate (g : Gate) : Gate := 63 - g

private def representative (g : Gate) : Gate :=
  if leftTurn g = 1 then
    if rightTurn g = 1 then 0 else 1
  else
    if rightTurn g = 1 then 62 else 63

/-- Each entry gives the auxiliary gates `(p,a,b,c,d)` for four triangles. -/
private def witnesses : Array (Gate × Gate × Gate × Gate × Gate) := #[
  (0, 0, 0, 0, 0), (1, 1, 1, 1, 1),
  (4, 28, 49, 42, 31), (5, 29, 40, 51, 30),
  (2, 26, 41, 52, 31), (3, 27, 48, 45, 30),
  (3, 27, 40, 54, 29), (2, 26, 49, 47, 28),
  (8, 21, 35, 35, 21), (9, 18, 36, 36, 18),
  (9, 17, 60, 34, 23), (8, 16, 37, 37, 22),
  (9, 17, 34, 34, 23), (8, 16, 59, 37, 22),
  (16, 32, 59, 13, 38), (17, 33, 60, 10, 39),
  (8, 11, 37, 37, 22), (9, 10, 39, 20, 58),
  (9, 9, 36, 18, 63), (11, 8, 38, 21, 56),
  (10, 10, 33, 20, 63), (8, 8, 35, 21, 62),
  (8, 32, 61, 19, 38), (9, 33, 58, 20, 39),
  (40, 43, 5, 30, 51), (41, 42, 7, 28, 50),
  (1, 26, 26, 47, 52), (0, 27, 27, 45, 54),
  (1, 28, 28, 42, 55), (0, 29, 29, 46, 51),
  (0, 30, 30, 43, 53), (1, 31, 31, 44, 50),
  (8, 11, 22, 37, 59), (9, 10, 20, 20, 39),
  (10, 9, 23, 36, 57), (8, 8, 21, 21, 35),
  (9, 9, 18, 18, 36), (11, 11, 16, 16, 37),
  (8, 16, 59, 37, 22), (9, 17, 60, 34, 23),
  (24, 27, 6, 45, 51), (25, 26, 4, 47, 50),
  (1, 28, 55, 42, 28), (0, 30, 53, 43, 30),
  (1, 31, 50, 44, 31), (0, 27, 54, 45, 27),
  (0, 29, 51, 46, 29), (1, 26, 52, 47, 26),
  (24, 27, 5, 54, 43), (25, 26, 7, 52, 42),
  (1, 31, 44, 44, 31), (0, 29, 46, 46, 29),
  (1, 26, 47, 47, 26), (0, 30, 43, 43, 30),
  (0, 27, 45, 45, 27), (1, 28, 42, 42, 28),
  (11, 13, 22, 32, 61), (10, 12, 39, 17, 60),
  (9, 12, 23, 34, 60), (8, 13, 38, 19, 61),
  (9, 10, 39, 20, 58), (8, 11, 22, 37, 59),
  (62, 62, 62, 62, 62), (63, 63, 63, 63, 63)]

private def triangle (x a b : Gate) : Bool :=
  rel (inverseGate x) a b || rel (inverseGate x) b a

private theorem inverseSquares :
    ∀ g, rel g (inverseGate g) (inverseGate g) = true ∧
      rel (inverseGate g) g g = true := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 0 in
private theorem witnessValid : ∀ g : Gate,
    let (p, a, b, c, d) := witnesses[g.val]!
    triangle g a b && triangle p c d &&
      triangle (representative g) a c && triangle p b d = true := by
  decide +kernel

private theorem representative_turns :
    ∀ g, turnPair (representative g) = turnPair g := by
  decide +kernel

private theorem representative_cases :
    ∀ g, representative g = 0 ∨ representative g = 1 ∨
      representative g = inverseGate 0 ∨ representative g = inverseGate 1 := by
  decide +kernel

private theorem inverse_reading {A : Type*} [AddCommGroup A] {f : Gate → A}
    (hf : IsAdditiveReading f) (g : Gate) : f (inverseGate g) = -f g := by
  have h₁ := hf g _ _ (inverseSquares g).1
  have h₂ := hf (inverseGate g) _ _ (inverseSquares g).2
  apply eq_neg_of_add_eq_zero_left
  apply add_left_cancel (a := f g)
  calc
    f g + (f (inverseGate g) + f g) = (f g + f g) + f (inverseGate g) := by abel
    _ = f (inverseGate g) + f (inverseGate g) := by rw [← h₂]
    _ = f g + 0 := by rw [← h₁, add_zero]

private theorem triangle_reading {A : Type*} [AddCommGroup A] {f : Gate → A}
    (hf : IsAdditiveReading f) {x a b : Gate} (h : triangle x a b = true) :
    f x + f a + f b = 0 := by
  have hneg : -f x = f a + f b := by
    rw [← inverse_reading hf x]
    simp only [triangle, Bool.or_eq_true] at h
    rcases h with h | h
    · exact hf _ _ _ h
    · rw [add_comm]
      exact hf _ _ _ h
  rw [add_assoc, ← hneg, add_neg_cancel]

private theorem reading_eq_representative {A : Type*} [AddCommGroup A] {f : Gate → A}
    (hf : IsAdditiveReading f) (g : Gate) : f g = f (representative g) := by
  have h := witnessValid g
  rcases he : witnesses[g.val]! with ⟨p, a, b, c, d⟩
  rw [he] at h
  simp only [Bool.and_eq_true] at h
  have h₁ := triangle_reading hf h.1.1.1
  have h₂ := triangle_reading hf h.1.1.2
  have h₃ := triangle_reading hf h.1.2
  have h₄ := triangle_reading hf h.2
  apply add_right_cancel (b := f p + f a + f b + f c + f d)
  calc
    _ = (f g + f a + f b) + (f p + f c + f d) := by abel
    _ = 0 + 0 := by rw [h₁, h₂]
    _ = (f (representative g) + f a + f c) + (f p + f b + f d) := by rw [h₃, h₄]
    _ = _ := by abel

private theorem three_zsmul_reading {A : Type*} [AddCommGroup A] {f : Gate → A}
    (hf : IsAdditiveReading f) (g : Gate) : (3 : ℤ) • f g = 0 := by
  have h := hf (inverseGate g) _ _ (inverseSquares g).2
  rw [inverse_reading hf g] at h
  calc
    (3 : ℤ) • f g = f g + (f g + f g) := by abel
    _ = f g + -f g := by rw [← h]
    _ = 0 := add_neg_cancel _

private def cyclicLift {A : Type*} [AddCommGroup A] (u : A)
    (hu : (3 : ℤ) • u = 0) : ZMod 3 →+ A :=
  ZMod.lift 3 ⟨
    { toFun := (· • u)
      map_zero' := zero_zsmul u
      map_add' := fun m n => add_zsmul u m n }, hu⟩

private theorem cyclicLift_one {A : Type*} [AddCommGroup A] (u : A)
    (hu : (3 : ℤ) • u = 0) : cyclicLift u hu 1 = u := by
  change cyclicLift u hu ((1 : ℤ) : ZMod 3) = u
  rw [cyclicLift, ZMod.lift_coe]
  exact one_zsmul u

/-- Coordinates in the basis `(1,1), (1,-1)` of the turn group. -/
private def basisCoordinates : (ZMod 3 × ZMod 3) →+ (ZMod 3 × ZMod 3) where
  toFun x := (2 * (x.1 + x.2), 2 * (x.1 - x.2))
  map_zero' := by simp
  map_add' x y := by
    apply Prod.ext <;> simp [mul_add, mul_sub] <;> abel

private theorem basisCoordinates_cases :
    basisCoordinates (turnPair 0) = (1, 0) ∧
      basisCoordinates (turnPair 1) = (0, 1) ∧
      turnPair (inverseGate 0) = -turnPair 0 ∧
      turnPair (inverseGate 1) = -turnPair 1 := by
  decide +kernel

private theorem basis_spans : ∀ x : ZMod 3 × ZMod 3, ∃ m n : Fin 3,
    x = m.val • turnPair 0 + n.val • turnPair 1 := by
  decide +kernel

private theorem additive_turnPair : IsAdditiveReading turnPair := by
  intro t b a h
  obtain ⟨hl, hr⟩ := turns_add t b a h
  exact Prod.ext hl hr

/-- Every abelian-valued signed additive reading factors uniquely through the two turns. -/
theorem additiveReading_iff_existsUnique_turnFactor {A : Type*} [AddCommGroup A]
    (f : Gate → A) : IsAdditiveReading f ↔
      ∃! φ : (ZMod 3 × ZMod 3) →+ A, ∀ g, f g = φ (turnPair g) := by
  constructor
  · intro hf
    let φ := ((cyclicLift (f 0) (three_zsmul_reading hf 0)).coprod
      (cyclicLift (f 1) (three_zsmul_reading hf 1))).comp basisCoordinates
    have h₀ : φ (turnPair 0) = f 0 := by
      simp [φ, basisCoordinates_cases.1, AddMonoidHom.coprod_apply, cyclicLift_one]
    have h₁ : φ (turnPair 1) = f 1 := by
      simp [φ, basisCoordinates_cases.2.1, AddMonoidHom.coprod_apply, cyclicLift_one]
    have hφ (g : Gate) : f g = φ (turnPair g) := by
      conv_lhs => rw [reading_eq_representative hf g]
      rw [← representative_turns g]
      rcases representative_cases g with h | h | h | h
      · rw [h, h₀]
      · rw [h, h₁]
      · rw [h, inverse_reading hf, basisCoordinates_cases.2.2.1, map_neg, h₀]
      · rw [h, inverse_reading hf, basisCoordinates_cases.2.2.2, map_neg, h₁]
    refine ⟨φ, hφ, ?_⟩
    intro ψ hψ
    apply AddMonoidHom.ext
    intro x
    obtain ⟨m, n, rfl⟩ := basis_spans x
    simp only [map_add, map_nsmul, ← hφ, ← hψ 0, ← hψ 1]
  · rintro ⟨φ, hf, _⟩ t b a h
    rw [hf t, hf b, hf a, additive_turnPair t b a h, map_add]

end D5.S3.Quantum.AURICOmega.HurwitzGateAdditive
