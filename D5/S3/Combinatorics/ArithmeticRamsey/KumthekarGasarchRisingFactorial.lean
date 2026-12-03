/- GID: D5/S3/Combinatorics/ArithmeticRamsey/KumthekarGasarchRisingFactorial
   generality: G
   mirror-B: D5/B/S3/Combinatorics/ArithmeticRamsey/KumthekarGasarchRisingFactorial
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The least positive interval length forcing a monochromatic solution to x - y = z(z + 1) in two colors is twenty-one. -/
module

namespace KumthekarGasarch

private theorem sameColor {a b c : Bool} (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem forcedAtTwentyOne (color : Nat → Bool) :
    ∃ x y z : Nat, (1 ≤ x ∧ x ≤ 21) ∧ (1 ≤ y ∧ y ≤ 21) ∧ (1 ≤ z ∧ z ≤ 21) ∧
      x - y = z * (z + 1) ∧ color x = color y ∧ color y = color z := by
  apply Classical.byContradiction
  intro avoid
  have excludes {x y z : Nat} (hx : 1 ≤ x ∧ x ≤ 21) (hy : 1 ≤ y ∧ y ≤ 21)
      (hz : 1 ≤ z ∧ z ≤ 21) (equation : x - y = z * (z + 1)) :
      ¬ (color x = color y ∧ color y = color z) :=
    fun ⟨hxy, hyz⟩ => avoid ⟨x, y, z, hx, hy, hz, equation, hxy, hyz⟩
  have h3 : color 3 ≠ color 1 := fun h =>
    excludes (x := 3) (y := 1) (z := 1) (by decide) (by decide) (by decide) rfl ⟨h, rfl⟩
  have h15_ne : color 15 ≠ color 3 := fun h =>
    excludes (x := 15) (y := 3) (z := 3) (by decide) (by decide) (by decide) rfl ⟨h, rfl⟩
  have h15 : color 15 = color 1 := sameColor h15_ne h3.symm
  have h17 : color 17 ≠ color 1 := fun h =>
    excludes (x := 17) (y := 15) (z := 1) (by decide) (by decide) (by decide) rfl
      ⟨h.trans h15.symm, h15⟩
  by_cases h9 : color 9 = color 1
  · have h2 : color 2 ≠ color 1 := fun h =>
      excludes (x := 15) (y := 9) (z := 2) (by decide) (by decide) (by decide) rfl
        ⟨h15.trans h9.symm, h9.trans h.symm⟩
    have h11 : color 11 ≠ color 1 := fun h =>
      excludes (x := 11) (y := 9) (z := 1) (by decide) (by decide) (by decide) rfl
        ⟨h.trans h9.symm, h9⟩
    exact excludes (x := 17) (y := 11) (z := 2) (by decide) (by decide) (by decide) rfl
      ⟨sameColor h17 h11, sameColor h11 h2⟩
  · have h9_eq : color 9 = color 3 := sameColor h9 h3
    have h2_ne : color 2 ≠ color 3 := fun h =>
      excludes (x := 9) (y := 3) (z := 2) (by decide) (by decide) (by decide) rfl
        ⟨h9_eq, h.symm⟩
    have h21 : color 21 ≠ color 3 := fun h =>
      excludes (x := 21) (y := 9) (z := 3) (by decide) (by decide) (by decide) rfl
        ⟨h.trans h9_eq.symm, h9_eq⟩
    exact excludes (x := 21) (y := 15) (z := 2) (by decide) (by decide) (by decide) rfl
      ⟨sameColor h21 h15_ne, sameColor h15_ne h2_ne⟩

private def Red (t : Nat) : Prop :=
  (1 ≤ t ∧ t ≤ 2) ∨ (5 ≤ t ∧ t ≤ 6) ∨ (15 ≤ t ∧ t ≤ 16) ∨ (19 ≤ t ∧ t ≤ 20)

private instance (t : Nat) : Decidable (Red t) := by
  unfold Red
  infer_instance

private def avoidingColor (t : Nat) : Bool := decide (Red t)

private theorem avoidsUpToTwenty {x y z : Nat}
    (hx : 1 ≤ x ∧ x ≤ 20) (hy : 1 ≤ y ∧ y ≤ 20) (hz : 1 ≤ z)
    (equation : x - y = z * (z + 1))
    (hxy : avoidingColor x = avoidingColor y) (hyz : avoidingColor y = avoidingColor z) :
    False := by
  have hsmall : z < 4 := by
    by_cases h : 4 ≤ z
    · have hgap : 4 * 5 ≤ z * (z + 1) := Nat.mul_le_mul h (by omega)
      omega
    · omega
  have hcases : z = 1 ∨ z = 2 ∨ z = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · have hyred : Red y := of_decide_eq_true (hyz.trans (by decide))
    have hxred : Red x := of_decide_eq_true (hxy.trans (hyz.trans (by decide)))
    change x - y = 2 at equation
    unfold Red at hxred hyred
    omega
  · have hyred : Red y := of_decide_eq_true (hyz.trans (by decide))
    have hxred : Red x := of_decide_eq_true (hxy.trans (hyz.trans (by decide)))
    change x - y = 6 at equation
    unfold Red at hxred hyred
    omega
  · have hyblue : ¬ Red y := of_decide_eq_false (hyz.trans (by decide))
    have hxblue : ¬ Red x := of_decide_eq_false (hxy.trans (hyz.trans (by decide)))
    change x - y = 12 at equation
    unfold Red at hxblue hyblue
    omega

/-- The least positive interval length forcing a monochromatic solution to
`x - y = z * (z + 1)` in two colors is 21. Variables may repeat. -/
public theorem risingFactorialRadoNumber :
    let forced (n : Nat) := ∀ color : Nat → Bool,
      ∃ x y z : Nat, (1 ≤ x ∧ x ≤ n) ∧ (1 ≤ y ∧ y ≤ n) ∧ (1 ≤ z ∧ z ≤ n) ∧
        x - y = z * (z + 1) ∧ color x = color y ∧ color y = color z
    forced 21 ∧ ∀ n : Nat, 0 < n → n < 21 → ¬ forced n := by
  refine ⟨forcedAtTwentyOne, ?_⟩
  intro n _ hn forced
  obtain ⟨x, y, z, hx, hy, hz, equation, hxy, hyz⟩ := forced avoidingColor
  exact avoidsUpToTwenty ⟨hx.1, by omega⟩ ⟨hy.1, by omega⟩ hz.1 equation hxy hyz

end KumthekarGasarch

