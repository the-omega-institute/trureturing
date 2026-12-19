/- GID: D5/S3/Combinatorics/NonBacktracking/Tricyclic/DartQuadratic
   generality: S
   mirror-B: D5/B/S3/Combinatorics/NonBacktracking/Tricyclic/DartQuadratic
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Regrouping the dart resistance numerator by unoriented edges gives the tabulated form. -/

import D5.S3.Combinatorics.NonBacktracking.Tricyclic.CoreInverse

/-! The finite rational certificates are compatible with the real expanded-chain formula. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.NonBacktracking.Tricyclic

open scoped BigOperators

private theorem sum_darts {R : Type*} [AddCommMonoid R] (c : Core) (g : Dart c → R) :
    (∑ a, g a) = ∑ e : Edge c, ∑ o : Fin 2, g (dart c e o) := by
  rw [← (dartEquiv c).sum_comp g, Fintype.sum_prod_type]
  rfl

private theorem dartEdge_dart (c : Core) (e : Edge c) (o : Fin 2) :
    dartEdge c (dart c e o) = e :=
  congrArg Prod.fst ((dartEquiv c).left_inv (e, o))

theorem sum_dartLength (c : Core) (x : Edge c → ℕ) :
    (∑ a, dartLength c x a) = 2 * ∑ e, x e := by
  rw [sum_darts c, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp [dartLength, dartEdge_dart, two_mul]

private def resistanceBlock (c : Core) (e f : Edge c) : ℚ :=
  ∑ o : Fin 2, ∑ p : Fin 2, resistance (inverseWitness c) (dart c e o) (dart c f p)

private theorem coefficient_eq_block (c : Core) (e f : Edge c) :
    coefficient c e f = (if e = f then 2 else 0) + resistanceBlock c e f := by
  by_cases h : e = f
  · subst f
    simp only [coefficient, ite_true, diagonal_resistance, resistanceBlock, Fin.sum_univ_two]
    unfold resistance
    ring
  · simp [coefficient, h, resistanceBlock, offDiagonal_resistance c e f h]

/-- The square term collects the two equal dart lengths on each edge. The factor one half
counts each pair of distinct darts once in the full square sum. -/
theorem quadratic_eq_dart_resistance (c : Core) (x : Edge c → ℚ) :
    W c x =
      (∑ e, x e ^ 2) +
        (∑ a : Dart c, ∑ b : Dart c, resistance (inverseWitness c) a b *
          x (dartEdge c a) * x (dartEdge c b)) / 2 := by
  have hdarts :
      (∑ a : Dart c, ∑ b : Dart c, resistance (inverseWitness c) a b *
          x (dartEdge c a) * x (dartEdge c b)) =
        ∑ e, ∑ f, resistanceBlock c e f * x e * x f := by
    simp_rw [sum_darts c, dartEdge_dart]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_comm]
    simp only [resistanceBlock, Finset.sum_mul]
  have hdiag :
      (∑ e, ∑ f, (if e = f then (2 : ℚ) else 0) * x e * x f) =
        2 * ∑ e, x e ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  simp only [W, hdarts, coefficient_eq_block, add_mul, Finset.sum_add_distrib, hdiag]
  ring

/-- Casting the certified rational solution yields the real fundamental inverse. -/
theorem inverseWitness_cast_eq (c : Core) :
    (inverseWitness c).map (Rat.castHom ℝ) = ((fundamental c).map (Rat.castHom ℝ))⁻¹ := by
  apply (Matrix.inv_eq_right_inv ?_).symm
  rw [← Matrix.map_mul, fundamental_mul_inverseWitness, Matrix.map_one]
  all_goals simp

theorem fundamental_cast (c : Core) :
    (fundamental c).map (Rat.castHom ℝ) =
      1 - (transition c).map (Rat.castHom ℝ) +
        Matrix.of (fun _ _ => (1 : ℝ) / (Fintype.card (Dart c) : ℝ)) := by
  ext i j
  change (((1 : Matrix (Dart c) (Dart c) ℚ) i j - transition c i j +
      1 / (2 * (endpoints c).size : ℕ) : ℚ) : ℝ) =
    (1 : Matrix (Dart c) (Dart c) ℝ) i j - (transition c i j : ℝ) +
      1 / (Fintype.card (Dart c) : ℝ)
  push_cast
  simp [Matrix.one_apply]
  split <;> simp_all

/-- Subtracting half the total dart length turns the homogeneous numerator into
the binomial-plus-interaction numerator of the expanded-chain hitting-time formula. -/
theorem quadratic_eq_real_dart_numerator (c : Core) (x : Edge c → ℕ) :
    ((W c (fun e => x e) : ℚ) : ℝ) - (↑(∑ a, dartLength c x a) : ℝ) / 2 =
      (∑ a, (dartLength c x a : ℝ) * ((dartLength c x a : ℝ) - 1) / 2) +
        (∑ a : Dart c, ∑ b : Dart c, (dartLength c x a : ℝ) * (dartLength c x b : ℝ) *
          resistance ((1 - (transition c).map (Rat.castHom ℝ) +
            Matrix.of (fun _ _ => (1 : ℝ) / (Fintype.card (Dart c) : ℝ)))⁻¹) a b) / 2 := by
  rw [← fundamental_cast]
  have hcast (a b : Dart c) :
      ((resistance (inverseWitness c) a b : ℚ) : ℝ) =
        resistance (((fundamental c).map (Rat.castHom ℝ))⁻¹) a b := by
    rw [← inverseWitness_cast_eq]
    change ((resistance (inverseWitness c) a b : ℚ) : ℝ) = _
    push_cast [resistance]
    rfl
  have hquadratic := congrArg (fun t : ℚ => (t : ℝ))
    (quadratic_eq_dart_resistance c (fun e => (x e : ℚ)))
  push_cast at hquadratic
  simp_rw [hcast] at hquadratic
  have hinteraction :
      (∑ a : Dart c, ∑ b : Dart c,
        resistance (((fundamental c).map (Rat.castHom ℝ))⁻¹) a b *
          (x (dartEdge c a) : ℝ) * (x (dartEdge c b) : ℝ)) =
        ∑ a : Dart c, ∑ b : Dart c, (dartLength c x a : ℝ) * (dartLength c x b : ℝ) *
          resistance (((fundamental c).map (Rat.castHom ℝ))⁻¹) a b := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    unfold dartLength
    ring
  have hbinomial :
      (∑ a, (dartLength c x a : ℝ) * ((dartLength c x a : ℝ) - 1) / 2) =
        ∑ e, ((x e : ℝ) ^ 2 - (x e : ℝ)) := by
    rw [sum_darts c]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [dartLength, dartEdge_dart, Fin.sum_univ_two]
    ring
  rw [sum_dartLength, hbinomial, Finset.sum_sub_distrib]
  push_cast
  rw [hquadratic, hinteraction]
  ring

end D5.S3.Combinatorics.NonBacktracking.Tricyclic
