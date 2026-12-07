/- GID: D5/S3/Arith/Lattices/Golay/LeechCubicRotation
   generality: I
   mirror-B: D5/B/S3/Arith/Lattices/Golay/LeechCubicRotation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An explicit cubic Hadamard rotation preserves the integer Golay Leech lattice. -/

import D5.S3.Arith.Lattices.Golay.RealLeech

/-! An explicit order-three rotation on the original integer Golay Leech lattice. -/

open scoped BigOperators

namespace D5.S3.Arith.Lattices.Golay.LeechCubicRotation
open GolayEncoder IntegerLeech

set_option maxRecDepth 65536

/-- Ordered tetrads in the literal polynomial encoder's coordinate convention. -/
def tetrad : Fin 6 → Fin 4 → Fin 24 :=
  ![![0, 1, 2, 3], ![6, 5, 13, 8], ![7, 10, 11, 18],
    ![4, 15, 17, 20], ![14, 16, 22, 19], ![9, 12, 21, 23]]

private def location : Fin 24 → Fin 6 × Fin 4 :=
  ![(0,0), (0,1), (0,2), (0,3), (3,0), (1,1), (1,0), (2,0),
    (1,3), (5,0), (2,1), (2,2), (5,1), (1,2), (4,0), (3,1),
    (4,1), (3,2), (2,3), (4,3), (3,3), (5,2), (4,2), (5,3)]

/-- The matrix acts on column vectors; its real action is divided by two. -/
def hadamard : Fin 4 → Fin 4 → ℤ :=
  ![![-1,-1,-1,-1], ![1,-1,-1,1], ![1,1,-1,-1], ![1,-1,1,-1]]

private def numerator (x : IntVector) (i : Fin 24) : ℤ :=
  ∑ j : Fin 4, hadamard (location i).2 j * x (tetrad (location i).1 j)

/-- The explicit real linear rotation on the existing real coordinate space. -/
noncomputable def cubic : RealLeech.Space →ₗ[ℝ] RealLeech.Space where
  toFun x i := (∑ j : Fin 4,
    (hadamard (location i).2 j : ℝ) * x (tetrad (location i).1 j)) / 2
  map_add' x y := by
    ext i
    simp [mul_add, Finset.sum_add_distrib, add_div]
  map_smul' r x := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_left_comm _ r]
    rw [← Finset.mul_sum]
    ring

private def eight : IntVector := fun i => if i = 0 then 8 else 0
private def difference (k : Fin 24) : IntVector :=
  fun i => 4 * ((if i = k then 1 else 0) - (if i = 0 then 1 else 0))
private def column (j : Fin 12) : IntVector := fun i => 2 * (generator i j).val
private def glue : IntVector := fun i => 1 - 4 * (if i = 0 then 1 else 0)

private theorem column_sum (j : Fin 12) : (∑ i, column j i) = 16 := by
  fin_cases j <;> decide +kernel

private theorem glue_sum : (∑ i, glue i) = 20 := by decide +kernel

/-- The original congruences construct the generating family, with arbitrary
integer coefficients. No enumeration of messages or integer matrix inversion
is used in this spanning argument. -/
private theorem admissible_mem_generated
    (K : Submodule ℤ IntVector) (h8 : eight ∈ K)
    (hd : ∀ i, difference i ∈ K) (hc : ∀ j, column j ∈ K) (ht : glue ∈ K)
    {x : IntVector} (hx : Admissible code x) : x ∈ K := by
  classical
  obtain ⟨m, hm, a, ha, hca, hs⟩ := (representation code x).mp hx
  obtain ⟨u, hu⟩ := hca
  let ε : Fin 12 → ℤ := fun j => (u j).val
  let w : IntVector := fun i => ∑ j, ε j * (generator i j).val
  have hw : red w = encode u := by
    ext i
    change ((∑ j, ε j * (generator i j).val : ℤ) : F2) =
      ∑ j, generator i j * u j
    simp [ε, mul_comm]
  have hav (i : Fin 24) : (a i - w i) % 2 = 0 := by
    have he : ((a i - w i : ℤ) : F2) = 0 := by
      have hi := congrFun (hu.symm.trans hw.symm) i
      change (a i : F2) = (w i : F2) at hi
      simp [hi]
    exact Int.dvd_iff_emod_eq_zero.mp
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (a i - w i) 2).mp he)
  let z : IntVector := fun i => (a i - w i) / 2 + m * (if i = 0 then 1 else 0)
  have hdecomp (i : Fin 24) : x i = m * glue i + 2 * w i + 4 * z i := by
    rw [ha i]
    have := hav i
    dsimp [glue, z]
    split_ifs <;> simp only [mul_one, mul_zero] <;> omega
  have hcol : (∑ j, ε j • column j : IntVector) = fun i => 2 * w i := by
    ext i
    simp [column, w, Finset.mul_sum, mul_left_comm]
  have hw_sum : 2 * (∑ i, w i) = 16 * ∑ j, ε j := by
    have he := congrArg (fun v : IntVector => ∑ i, v i) hcol
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
    rw [Finset.sum_comm] at he
    simp_rw [← Finset.mul_sum, column_sum] at he
    simpa [Finset.mul_sum, mul_comm] using he.symm
  have hsum : (∑ i, x i) = 20 * m + 2 * (∑ i, w i) + 4 * ∑ i, z i := by
    simp_rw [hdecomp]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, glue_sum]
    ring
  have hz_even : (∑ i, z i) % 2 = 0 := by
    rw [hsum, hw_sum] at hs
    omega
  have hz : (fun i => 4 * z i : IntVector) =
      (∑ i, z i • difference i) + ((∑ i, z i) / 2) • eight := by
    ext k
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      difference, eight, mul_sub, mul_ite, mul_one, mul_zero,
      Finset.sum_sub_distrib]
    by_cases hk : k = 0
    · subst k
      simp [← Finset.sum_mul]
      omega
    · simp [hk]
      ring
  have hzin : (fun i => 4 * z i : IntVector) ∈ K := by
    rw [hz]
    exact K.add_mem (K.sum_mem (fun i _ => K.smul_mem _ (hd i))) (K.smul_mem _ h8)
  have hxin : x = m • glue + (∑ j, ε j • column j) + (fun i => 4 * z i) := by
    rw [hcol]
    ext i
    exact hdecomp i
  rw [hxin]
  exact K.add_mem (K.add_mem (K.smul_mem _ ht)
    (K.sum_mem (fun j _ => K.smul_mem _ (hc j)))) hzin

private def image (x : IntVector) : IntVector := fun i => numerator x i / 2

/-- Finite witnesses use the original parity, quotient codeword and sum. -/
private def Certificate (x : IntVector) (p : ℤ) (n : ℕ) (q : ℤ) : Prop :=
  (∀ i, numerator x i = 2 * image x i) ∧ (p = 0 ∨ p = 1) ∧
  (∀ i, image x i % 2 = p) ∧
  (∀ i, (((image x i - p) / 2 : ℤ) : F2) = encode (message n) i) ∧
  (∑ i, image x i) = 4 * p + 8 * q

private theorem certificate_mem {x : IntVector} {p : ℤ} {n : ℕ} {q : ℤ}
    (h : Certificate x p n q) : cubic (RealLeech.castLinear x) ∈ RealLeech.lattice := by
  obtain ⟨he, hp, hy, hc, hs⟩ := h
  refine (RealLeech.mem_lattice _).mpr ⟨image x, ?_, ?_⟩
  · refine ⟨p, hp, hy, ?_, ?_⟩
    · have hc' : red (fun i => (image x i - p) / 2) = encode (message n) := funext hc
      rw [hc']
      exact ⟨message n, rfl⟩
    · rw [hs]
      rcases hp with rfl | rfl <;> omega
  · ext i
    change (image x i : ℝ) = (∑ j : Fin 4,
      (hadamard (location i).2 j : ℝ) * (x (tetrad (location i).1 j) : ℝ)) / 2
    have hi := congrArg (fun z : ℤ => (z : ℝ)) (he i)
    simp only [numerator, Int.cast_sum, Int.cast_mul, Int.cast_ofNat] at hi
    linarith

private theorem eight_certificate : Certificate eight 0 0 1 := by
  unfold Certificate
  decide +kernel

private def difference_message : Fin 24 → ℕ :=
  ![0,0,0,0,725,5,5,165,5,1317,165,165,1317,5,2853,725,2853,725,
    165,2853,725,1317,2853,1317]
private def difference_quotient : Fin 24 → ℤ :=
  ![0,-1,-1,-1,0,-1,0,0,-1,0,-1,-1,-1,-1,0,-1,-1,-1,-1,-1,-1,-1,-1,-1]

private theorem difference_certificate (i : Fin 24) :
    Certificate (difference i) 0 (difference_message i) (difference_quotient i) := by
  unfold Certificate
  fin_cases i <;> decide +kernel

private def column_parity : Fin 12 → ℤ := ![0,0,0,1,0,0,0,0,0,0,0,0]
private def column_message : Fin 12 → ℕ := ![163,1,163,171,80,2624,176,2624,48,2160,1136,112]
private def column_quotient : Fin 12 → ℤ := ![0,-1,-1,-1,-1,-1,-1,-1,-1,-1,-2,-2]

private theorem column_certificate (j : Fin 12) :
    Certificate (column j) (column_parity j) (column_message j) (column_quotient j) := by
  unfold Certificate
  fin_cases j <;> decide +kernel

private theorem glue_certificate : Certificate glue 0 10 (-2) := by
  unfold Certificate
  decide +kernel

/-- The explicitly ordered sextet rotation preserves the actual Golay Leech
lattice, proved by spanning from its original unbounded integer congruences. -/
theorem cubic_mem_lattice (x : RealLeech.Space) (hx : x ∈ RealLeech.lattice) :
    cubic x ∈ RealLeech.lattice := by
  obtain ⟨a, ha, rfl⟩ := (RealLeech.mem_lattice x).mp hx
  let K := RealLeech.lattice.comap ((cubic.restrictScalars ℤ).comp RealLeech.castLinear)
  exact admissible_mem_generated K (certificate_mem eight_certificate)
    (fun i => certificate_mem (difference_certificate i))
    (fun j => certificate_mem (column_certificate j)) (certificate_mem glue_certificate) ha

/-- The same explicit rotation satisfies the cyclotomic polynomial. -/
theorem cubic_cyclotomic (x : RealLeech.Space) : x + cubic x + cubic (cubic x) = 0 := by
  ext i
  fin_cases i <;>
    norm_num [cubic, hadamard, location, tetrad, Fin.sum_univ_succ] <;> ring

/-- Three applications give the identity on the whole ambient real space. -/
theorem cubic_cube (x : RealLeech.Space) : cubic (cubic (cubic x)) = x := by
  have h := congrArg cubic (cubic_cyclotomic x)
  simp only [map_add, map_zero] at h
  have h' := cubic_cyclotomic x
  ext i
  have hi := congrFun h i
  have hi' := congrFun h' i
  simp only [Pi.add_apply, Pi.zero_apply] at hi hi'
  linarith

#print axioms cubic_mem_lattice
#print axioms cubic_cyclotomic
#print axioms cubic_cube

end D5.S3.Arith.Lattices.Golay.LeechCubicRotation
