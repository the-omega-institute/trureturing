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

private def tetradEquiv : Fin 24 ≃ Fin 6 × Fin 4 where
  toFun := location
  invFun p := tetrad p.1 p.2
  left_inv i := by fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨b, j⟩; fin_cases b <;> fin_cases j <;> rfl

private theorem sum_tetrad (f : Fin 24 → ℝ) :
    (∑ i, f i) = ∑ b : Fin 6, ∑ j : Fin 4, f (tetrad b j) := by
  calc
    _ = ∑ p : Fin 6 × Fin 4, f (tetrad p.1 p.2) :=
      Fintype.sum_equiv tetradEquiv _ _ (fun i =>
        congrArg f (tetradEquiv.left_inv i).symm)
    _ = _ := Fintype.sum_prod_type (fun p : Fin 6 × Fin 4 => f (tetrad p.1 p.2))

private theorem cubic_tetrad (x : RealLeech.Space) (b : Fin 6) (j : Fin 4) :
    cubic x (tetrad b j) =
      (∑ k : Fin 4, (hadamard j k : ℝ) * x (tetrad b k)) / 2 := by
  change (∑ k : Fin 4, (hadamard (location (tetrad b j)).2 k : ℝ) *
    x (tetrad (location (tetrad b j)).1 k)) / 2 = _
  have h := tetradEquiv.right_inv (b, j)
  change location (tetrad b j) = (b, j) at h
  rw [h]

/-- The literal ordered block operator is an isometry for the dot-over-eight pairing. -/
theorem cubic_pairing (x y : RealLeech.Space) :
    RealLeech.pairing (cubic x) (cubic y) = RealLeech.pairing x y := by
  change (1 / 8 : ℝ) * (∑ i, cubic x i * cubic y i) =
    (1 / 8 : ℝ) * (∑ i, x i * y i)
  congr 1
  rw [sum_tetrad, sum_tetrad]
  apply Finset.sum_congr rfl
  intro b _
  simp_rw [cubic_tetrad]
  norm_num [hadamard, Fin.sum_univ_succ]
  ring

/-- The defect of the actual cubic map scales the complete pairing by three. -/
theorem defect_pairing (x y : RealLeech.Space) :
    RealLeech.pairing (x - cubic x) (y - cubic y) = 3 * RealLeech.pairing x y := by
  have hcyc : cubic (cubic y) = -y - cubic y := by
    have h := cubic_cyclotomic y
    ext i
    have hi := congrFun h i
    simp only [Pi.add_apply, Pi.zero_apply, Pi.sub_apply, Pi.neg_apply] at hi ⊢
    linarith
  have h := cubic_pairing x (cubic y)
  rw [hcyc] at h
  simp only [map_sub, map_neg, LinearMap.sub_apply] at h ⊢
  rw [cubic_pairing] at h ⊢
  linarith

/-- A two-coordinate signed short vector, in the original integer coordinates. -/
def shortVector (i j : Fin 24) (a b : ℤ) : IntVector :=
  fun k => (if k = i then 4 * a else 0) + (if k = j then 4 * b else 0)

private theorem short_admissible (i j : Fin 24) (a b : ℤ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    Admissible code (shortVector i j a b) := by
  classical
  refine ⟨0, Or.inl rfl, ?_, ?_, ?_⟩
  · intro k
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [shortVector] <;> split_ifs <;> norm_num
  · have hz : red (fun k => (shortVector i j a b k - 0) / 2) = 0 := by
      funext k
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp only [red, shortVector, sub_zero, Pi.zero_apply] <;>
        split_ifs <;> decide +kernel
    rw [hz]
    exact code.zero_mem
  · simp only [shortVector, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, mul_zero]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

private theorem short_square (i j : Fin 24) (hij : i ≠ j) (a b : ℤ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    RealLeech.pairing (RealLeech.castLinear (shortVector i j a b))
      (RealLeech.castLinear (shortVector i j a b)) = 4 := by
  classical
  have hs : ∀ k, (shortVector i j a b k : ℝ) ^ 2 =
      (if k = i then 16 else 0) + (if k = j then 16 else 0) := by
    intro k
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      by_cases hki : k = i <;> by_cases hkj : k = j <;>
      simp_all [shortVector] <;> norm_num
  change (1 / 8 : ℝ) * (∑ k, (shortVector i j a b k : ℝ) *
    (shortVector i j a b k : ℝ)) = 4
  simp_rw [← pow_two, hs]
  simp [Finset.sum_add_distrib]
  norm_num

/-- Every signed two-coordinate short vector is in the actual lattice with square
four; its defect remains in that lattice and has square twelve. -/
theorem short_probe (i j : Fin 24) (hij : i ≠ j) (a b : ℤ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    let x := RealLeech.castLinear (shortVector i j a b)
    x ∈ RealLeech.lattice ∧ RealLeech.pairing x x = 4 ∧
      x - cubic x ∈ RealLeech.lattice ∧
      RealLeech.pairing (x - cubic x) (x - cubic x) = 12 := by
  dsimp only
  have hm := (RealLeech.mem_lattice _).mpr
    ⟨shortVector i j a b, short_admissible i j a b ha hb, rfl⟩
  have hn := short_square i j hij a b ha hb
  exact ⟨hm, hn, RealLeech.lattice.sub_mem hm (cubic_mem_lattice _ hm),
    by rw [defect_pairing, hn]; norm_num⟩

/-- Disjoint coordinate supports remain orthogonal after the actual defect map. -/
theorem defect_orthogonal (x y : RealLeech.Space)
    (h : ∀ i, x i = 0 ∨ y i = 0) :
    RealLeech.pairing (x - cubic x) (y - cubic y) = 0 := by
  rw [defect_pairing]
  have hz : RealLeech.pairing x y = 0 := by
    change (1 / 8 : ℝ) * (∑ i, x i * y i) = 0
    have hs : ∀ i, x i * y i = 0 := fun i => by
      rcases h i with hi | hi <;> simp [hi]
    simp [hs]
  rw [hz, mul_zero]

/-- The defect lattice has sharp minimum squared norm twelve. -/
theorem defect_minimum :
    (∀ x : RealLeech.Space, x ∈ RealLeech.lattice → x ≠ 0 →
      12 ≤ RealLeech.pairing (x - cubic x) (x - cubic x)) ∧
    (∃ x : RealLeech.Space, x ∈ RealLeech.lattice ∧ x ≠ 0 ∧
      RealLeech.pairing (x - cubic x) (x - cubic x) = 12) := by
  constructor
  · intro x hx hn
    obtain ⟨a, ha, rfl⟩ := (RealLeech.mem_lattice x).mp hx
    have han : a ≠ 0 := by intro hz; apply hn; rw [hz, map_zero]
    have hl := minimum_norm.1 a ha han
    have hl' : (32 : ℤ) ≤ squareSum a := by
      unfold scaledSquare at hl
      have h32 : (32 : ℚ) ≤ (squareSum a : ℚ) := by linarith
      exact_mod_cast h32
    have he : RealLeech.pairing (RealLeech.castLinear a) (RealLeech.castLinear a) =
        (squareSum a : ℝ) / 8 := by
      simp [RealLeech.pairing, DirectLeechDuality.B, RealLeech.castLinear,
        squareSum, pow_two, dotProduct]
      ring
    rw [defect_pairing, he]
    have : (32 : ℝ) ≤ (squareSum a : ℝ) := by exact_mod_cast hl'
    linarith
  · let x := RealLeech.castLinear (shortVector 0 1 1 1)
    have hp := short_probe 0 1 (by decide) 1 1 (Or.inl rfl) (Or.inl rfl)
    refine ⟨x, hp.1, ?_, hp.2.2.2⟩
    intro hz
    have hn := hp.2.1
    change RealLeech.pairing x x = 4 at hn
    rw [hz, map_zero] at hn
    norm_num at hn

#print axioms cubic_pairing
#print axioms defect_pairing
#print axioms short_probe
#print axioms defect_orthogonal
#print axioms defect_minimum

#print axioms cubic_mem_lattice
#print axioms cubic_cyclotomic
#print axioms cubic_cube

end D5.S3.Arith.Lattices.Golay.LeechCubicRotation
