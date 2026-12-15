import NativeRatioReach
namespace NativeRatioClasses
open NativeRatioReach Relation
noncomputable section

def link (E η x y : ℝ) := 0 ≤ x ∧ 0 ≤ y ∧
  ∃ r, possible x 1 E η r ∧ possible y 1 E η r

theorem chain {E η x y : ℝ} (he : 0 ≤ E) (ht : 0 ≤ η) (hu : η < 1)
    (hx : 0 ≤ x) (xy : x ≤ y) (p : 0 < 2*E+η*x) :
    EqvGen (link E η) x y := by
  let d := 2*E+η*x
  have step (a b : ℝ) (ha : x ≤ a) (ab : a ≤ b) (hb : b ≤ a+d) :
      EqvGen (link E η) a b := by
    have l := hx.trans ha
    have r := l.trans ab
    refine .rel _ _ ⟨l,r,(overlap a b 1 1 E η l r one_ne_zero one_ne_zero he ht hu).mpr ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr ab)]
    unfold d at hb
    linarith [mul_le_mul_of_nonneg_left (by linarith : x ≤ a+b) ht]
  obtain ⟨n,h⟩ := exists_nat_gt ((y-x)/d)
  have bound := (div_lt_iff₀ p).mp h
  have aux (k : ℕ) : ∀ z : ℝ, x ≤ z → z ≤ x+k*d → EqvGen (link E η) x z := by
    induction k with
    | zero =>
      intro z l r
      simp at r
      rw [le_antisymm l r]
      exact .refl _
    | succ k ih =>
      intro z l r
      rw [Nat.cast_succ] at r
      rcases le_total z (x+k*d) with a|a
      · exact ih z l a
      · have t : x ≤ x+k*d := le_add_of_nonneg_right (mul_nonneg (by positivity) p.le)
        exact .trans _ _ _ (ih _ t le_rfl) (step _ _ t a (by linarith))
  exact aux n y xy (by linarith)

theorem classification {E η x y : ℝ} (he : 0 ≤ E) (ht : 0 ≤ η) (hu : η < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    EqvGen (link E η) x y ↔ x = y ∨ 0 < E ∨ (0 < η ∧ 0 < x ∧ 0 < y) := by
  constructor
  · intro h
    by_cases a : 0 < E
    · exact Or.inr (Or.inl a)
    have z : E = 0 := by linarith
    subst E
    clear hx hy
    induction h with
    | rel i j h =>
      obtain ⟨l,r,p⟩ := h
      have w := (overlap i j 1 1 0 η l r one_ne_zero one_ne_zero he ht hu).mp p
      rw [abs_le] at w
      by_cases e : i = j
      · exact Or.inl e
      right; right
      have k : 0 < η := by
        by_contra! t
        rw [show η = 0 by linarith] at w
        exact e (by linarith)
      refine ⟨k,?_,?_⟩
      · by_contra! t
        rw [show i = 0 by linarith] at w
        have : 0 < j := by by_contra! b; exact e (by linarith)
        nlinarith
      · by_contra! t
        rw [show j = 0 by linarith] at w
        have : 0 < i := by by_contra! b; exact e (by linarith)
        nlinarith
    | refl => exact Or.inl rfl
    | symm _ _ _ ih => rcases ih with e|b|⟨k,l,r⟩ <;> simp_all
    | trans _ _ _ _ _ ih jh =>
      rcases ih with e|b|⟨k,l,r⟩ <;> rcases jh with f|c|⟨m,n,o⟩ <;> simp_all
  · rintro (rfl|a|⟨a,b,c⟩)
    · exact .refl _
    · rcases le_total x y with h|h
      · exact chain he ht hu hx h (by positivity)
      · exact .symm _ _ (chain he ht hu hy h (by positivity))
    · rcases le_total x y with h|h
      · exact chain he ht hu hx h (by positivity)
      · exact .symm _ _ (chain he ht hu hy h (by positivity))

theorem nontransitive : link 1 0 0 2 ∧ link 1 0 2 4 ∧ ¬ link 1 0 0 4 := by
  have e (x y : ℝ) (a : 0 ≤ x) (b : 0 ≤ y) : link 1 0 x y ↔ |x-y| ≤ 2 := by
    unfold link
    rw [overlap _ _ _ _ _ _ a b one_ne_zero one_ne_zero zero_le_one le_rfl zero_lt_one]
    simp [a,b]
  rw [e 0 2 (by norm_num) (by norm_num),e 2 4 (by norm_num) (by norm_num),
    e 0 4 (by norm_num) (by norm_num)]
  norm_num

#print axioms classification
#print axioms nontransitive
#print axioms chain
end
end NativeRatioClasses
