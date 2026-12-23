/- GID: D5/S3/Quantum/AURICOmega/Klein64KleinLoopLifts
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64KleinLoopLifts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The Klein relation classifies the signed lifts of marked native quaternion gate pairs. -/

import D5.S3.Quantum.AURICOmega.HurwitzGateRelation

/-! The signed Klein word on real unit quaternions and the finite counts over native Hurwitz
representatives. Coordinate certificates are transported to the real operator predicates
before counting the marked gate pairs. -/

open scoped Quaternion

namespace D5.S3.Quantum.AURICOmega.Klein64KleinLoopLifts

open NativeCyclicSpinObstruction (axisI axisJ axisK)

abbrev U := unitary ℍ[ℝ]

/-- The normalized conjugated horizontal map. -/
private def verticalConjugate (h u w q : U) : U := w * q * (h*u*h⁻¹)⁻¹

private theorem geometric_relation (h u w : U) :
    (∀ q : U, verticalConjugate h u w q = u⁻¹ * q * w) ↔
    ((w = u⁻¹ ∨ w = -u⁻¹) ∧ h*u = u*h) := by
  let k := h*u*h⁻¹
  change (∀ q : U, w*q*k⁻¹ = u⁻¹*q*w) ↔ _
  rw [QuaternionModelAutomorphism.mul_mul_eq_mul_mul_iff]
  have hc : k = u ↔ h*u = u*h := by
    dsimp [k]
    exact mul_inv_eq_iff_eq_mul
  constructor
  · rintro (⟨a,b⟩ | ⟨a,b⟩)
    · refine ⟨Or.inl a.symm, hc.mp ?_⟩
      exact inv_injective (b.symm.trans a.symm)
    · have c : w = -u⁻¹ := by rw [a, neg_neg]
      refine ⟨Or.inr c, hc.mp ?_⟩
      exact inv_injective (neg_injective (b.symm.trans c))
  · rintro ⟨a,b⟩
    rw [hc.mpr b]
    rcases a with e|e
    · exact Or.inl ⟨e.symm,e⟩
    · exact Or.inr ⟨by rw [e,neg_neg],e⟩

/-- A throat and its inverse on the group of unit quaternions. -/
def A (x y q : U) : U := x*q⁻¹*y⁻¹
def Ainv (x y q : U) : U := y⁻¹*q⁻¹*x
def B (u v q : U) : U := u*q*v⁻¹
def Binv (u v q : U) : U := u⁻¹*q*v

private theorem inverse_horizontal (u v q : U) : Binv u v (B u v q) = q := by
  unfold B Binv
  group

private theorem normalized_word (x y u v q : U) :
    A x y (B u v (Ainv x y (q*x))) * x⁻¹ =
      verticalConjugate (x*y) u (x*v*x⁻¹) q := by
  unfold A B Ainv verticalConjugate
  group

private theorem signed_operator_relation (x y u v : U) :
    (∀ q : U, A x y (B u v (Ainv x y q)) = Binv u v q) ↔
    ((x*v*x⁻¹ = u⁻¹ ∨ x*v*x⁻¹ = -u⁻¹) ∧ (x*y)*u = u*(x*y)) := by
  rw [← geometric_relation]
  constructor
  · intro eq q
    rw [← normalized_word, eq]
    unfold Binv
    group
  · intro eq q
    have e := eq (q*x⁻¹)
    rw [← normalized_word] at e
    have qx : q*x⁻¹*x = q := by group
    rw [qx] at e
    calc
      A x y (B u v (Ainv x y q)) =
        (A x y (B u v (Ainv x y q)) * x⁻¹)*x := by group
      _ = _ := by rw [e]; unfold Binv; group

/-- Equality to the negative inverse is the obstructed projective alternative. -/
private theorem negative_geometric_relation (h u w : U) :
    (∀ q : U, verticalConjugate h u w q = -(u⁻¹*q*w)) ↔
    ((w = u⁻¹ ∨ w = -u⁻¹) ∧ h*u = -(u*h)) := by
  let k := h*u*h⁻¹
  change (∀ q : U, w*q*k⁻¹ = -(u⁻¹*q*w)) ↔ _
  conv_lhs => simp only [← neg_mul]
  rw [QuaternionModelAutomorphism.mul_mul_eq_mul_mul_iff]
  have hc : k = -u ↔ h*u = -(u*h) := by
    dsimp [k]
    rw [mul_inv_eq_iff_eq_mul, neg_mul]
  constructor
  · rintro (⟨a,b⟩ | ⟨a,b⟩)
    · refine ⟨Or.inr a.symm, hc.mp ?_⟩
      apply inv_injective
      simpa using b.symm.trans a.symm
    · have c : w = u⁻¹ := (neg_injective a).symm
      refine ⟨Or.inl c, hc.mp ?_⟩
      apply inv_injective
      have e := congrArg Neg.neg (b.symm.trans c)
      simpa using e
  · rintro ⟨a,b⟩
    rw [hc.mpr b]
    rcases a with e|e
    · right; subst w; simp
    · left; subst w; simp

set_option maxHeartbeats 500000 in
-- Normalizing the negative equality also elaborates the unitary negation instance.
private theorem negative_operator_relation (x y u v : U) :
    (∀ q : U, A x y (B u v (Ainv x y q)) = -Binv u v q) ↔
    ((x*v*x⁻¹ = u⁻¹ ∨ x*v*x⁻¹ = -u⁻¹) ∧ (x*y)*u = -(u*(x*y))) := by
  rw [← negative_geometric_relation]
  constructor
  · intro eq q
    rw [← normalized_word, eq, neg_mul]
    unfold Binv
    congr 1
    group
  · intro eq q
    have e := eq (q*x⁻¹)
    rw [← normalized_word] at e
    have qx : q*x⁻¹*x = q := by group
    rw [qx] at e
    calc
      A x y (B u v (Ainv x y q)) =
        (A x y (B u v (Ainv x y q)) * x⁻¹)*x := by group
      _ = _ := by rw [e, neg_mul]; unfold Binv; congr 1; group

/-- Choose the positive or negative linear representative. -/
def liftSign (negative : Bool) (q : U) : U := if negative then -q else q

/-- Apply the marked word A B A⁻¹ B, with the rightmost operator acting first. -/
def loopWord (x y u v q : U) : U := A x y (B u v (Ainv x y (B u v q)))

/-- The pointwise Klein relation with its specified central sign. -/
def loop (negative : Bool) (x y u v : U) : Prop :=
  ∀ q : U, loopWord x y u v q = liftSign negative q

private theorem loop_order (negative : Bool) (x y u v : U) :
    loop negative x y u v ↔
      (x * v * x⁻¹ = u⁻¹ ∨ x * v * x⁻¹ = -u⁻¹) ∧
        (x * y) * u = liftSign negative (u * (x * y)) := by
  have criterion : loop negative x y u v ↔
      ∀ q : U, A x y (B u v (Ainv x y q)) = liftSign negative (Binv u v q) := by
    constructor
    · intro h q
      have hq := h (Binv u v q)
      have e : B u v (Binv u v q) = q := by unfold B Binv; group
      unfold loopWord at hq
      rwa [e] at hq
    · intro h q
      simpa only [loopWord, inverse_horizontal] using h (B u v q)
  rw [criterion]
  cases negative
  · exact signed_operator_relation x y u v
  · exact negative_operator_relation x y u v

/-- The marked relation holds with the chosen sign exactly when the right factor matches
projectively and the throat commutator is the corresponding central unit. -/
theorem loop_iff (negative : Bool) (x y u v : U) :
    (∀ q : U, loopWord x y u v q = liftSign negative q) ↔
      (x * v * x⁻¹ = u⁻¹ ∨ x * v * x⁻¹ = -u⁻¹) ∧
        (x * y) * u * (x * y)⁻¹ * u⁻¹ = liftSign negative 1 := by
  change loop negative x y u v ↔ _
  rw [loop_order]
  apply and_congr_right
  intro _
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  cases negative <;> simp [liftSign, neg_mul]

/-- Independent changes of either linear lift leave the full marked word unchanged. -/
theorem loop_sign_invariant (e f : Bool) (x y u v q : U) :
    loopWord (liftSign e x) y (liftSign f u) v q = loopWord x y u v q := by
  cases e <;> cases f <;> simp [loopWord, liftSign, A, Ainv, B, neg_mul, mul_neg]

private theorem real_cyclic (a b : ℍ[ℚ]) : (a * b).re = (b * a).re := by
  simp only [Quaternion.re_mul]
  ring

private theorem real_conjugate (g a : ℍ[ℚ]) (hg : g ≠ 0) :
    (g * a * g⁻¹).re = a.re := by
  rw [real_cyclic (g * a) g⁻¹, ← mul_assoc, inv_mul_cancel₀ hg, one_mul]

private theorem real_zero_of_anticommute {a b : ℍ[ℚ]} (hb : b ≠ 0)
    (h : a * b = -(b * a)) : a.re = 0 := by
  have eq : a = -(b * a * b⁻¹) := by
    calc
      a = a * b * b⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hb, mul_one]
      _ = -(b * a * b⁻¹) := by rw [h, neg_mul]
  have e := congrArg (fun q : ℍ[ℚ] => q.re) eq
  change a.re = -(b * a * b⁻¹).re at e
  rw [real_conjugate _ _ hb] at e
  linarith

/-- The negative obstruction has a geometric test on all nonzero rational quaternions. -/
private theorem anticommutation_iff (a b : ℍ[ℚ]) (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b = -(b * a) ↔ a.re = 0 ∧ b.re = 0 ∧
      a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK = 0 := by
  constructor
  · intro h
    have ea := real_zero_of_anticommute hb h
    have eb := real_zero_of_anticommute ha (by rw [h, neg_neg])
    refine ⟨ea, eb, ?_⟩
    have e := congrArg (fun q : ℍ[ℚ] => q.re) h
    change (a * b).re = -(b * a).re at e
    simp only [Quaternion.re_mul, ea, eb] at e
    linarith
  · rintro ⟨ea, eb, dot⟩
    apply Quaternion.ext <;>
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg, ea, eb] <;>
      linarith

/-- The positive obstruction test is vanishing of the three vector cross-product coordinates. -/
private theorem commutation_iff (a b : ℍ[ℚ]) :
    a * b = b * a ↔
      a.imJ * b.imK = a.imK * b.imJ ∧ a.imK * b.imI = a.imI * b.imK ∧
      a.imI * b.imJ = a.imJ * b.imI := by
  constructor
  · intro h
    have i := congrArg (fun q : ℍ[ℚ] => q.imI) h
    have j := congrArg (fun q : ℍ[ℚ] => q.imJ) h
    have k := congrArg (fun q : ℍ[ℚ] => q.imK) h
    simp only [Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] at i j k
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨i,j,k⟩
    apply Quaternion.ext <;>
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
      linarith

abbrev Label:= Fin 12
/-- Rational representatives obtained from the coordinate axes and native Hurwitz rotors. -/
def native (i : Label) : ℍ[ℚ] := ![1,axisI,axisJ,axisK,HurwitzGateRelation.rotor 0,
  HurwitzGateRelation.rotor 1,HurwitzGateRelation.rotor 2,HurwitzGateRelation.rotor 3,
  HurwitzGateRelation.rotor 4,HurwitzGateRelation.rotor 5,HurwitzGateRelation.rotor 6,
  HurwitzGateRelation.rotor 7] i

private def coords (i : Label) : ℍ[ℤ] :=
  ![⟨2,0,0,0⟩,⟨0,2,0,0⟩,⟨0,0,2,0⟩,⟨0,0,0,2⟩,
    ⟨1,1,1,1⟩,⟨1,1,1,-1⟩,⟨1,1,-1,1⟩,⟨1,1,-1,-1⟩,
    ⟨1,-1,1,1⟩,⟨1,-1,1,-1⟩,⟨1,-1,-1,1⟩,⟨1,-1,-1,-1⟩] i

private def half (a : ℍ[ℤ]) : ℍ[ℚ] :=
  ⟨(a.re : ℚ) / 2, (a.imI : ℚ) / 2, (a.imJ : ℚ) / 2, (a.imK : ℚ) / 2⟩

private theorem native_coords (i : Label) : native i = half (coords i) := by
  fin_cases i <;> first | rfl | (apply Quaternion.ext <;> decide +kernel)

private theorem nonzero (i : Label) : native i ≠ 0 := by
  intro h
  have norms : ∀ k : Label, Quaternion.normSq (native k) = 1 := by decide +kernel
  have e := norms i
  rw [h, map_zero] at e
  exact zero_ne_one e

private def pos (a b : ℍ[ℤ]) : Bool := decide
  (a.imJ * b.imK = a.imK * b.imJ ∧ a.imK * b.imI = a.imI * b.imK ∧
   a.imI * b.imJ = a.imJ * b.imI)

private def negSign (a b : ℍ[ℤ]) : Bool := decide
  (a.re = 0 ∧ b.re = 0 ∧ a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK = 0)

private theorem pos_correct (i j : Label) :
    pos (coords i) (coords j) = true ↔ native i * native j = native j * native i := by
  rw [commutation_iff, native_coords, native_coords]
  simp only [pos, decide_eq_true_eq, half]
  simp only [div_mul_div_comm, div_left_inj' (by norm_num : (2:ℚ)*2 ≠ 0), ← Int.cast_mul,
    Int.cast_inj]

private theorem neg_correct (i j : Label) :
    negSign (coords i) (coords j) = true ↔ native i * native j = -(native j * native i) := by
  rw [anticommutation_iff _ _ (nonzero i) (nonzero j), native_coords, native_coords]
  simp only [negSign, decide_eq_true_eq, half]
  constructor <;> rintro ⟨x,y,z⟩ <;> refine ⟨?_,?_,?_⟩ <;> field_simp at * <;>
    first | exact_mod_cast x | exact_mod_cast y | exact_mod_cast z

/-- Index zero is the central class, indices one to three are the coordinate axes,
and indices four to eleven are the half-integral classes. -/
def classCounts (h : Label) : ℕ × ℕ × ℕ :=
  if h.val = 0 then (12, 12, 0) else if h.val < 4 then (4, 2, 2) else (3, 3, 0)

private def coordinateCounts (h : Label) : ℕ × ℕ × ℕ :=
  let a := coords h
  ((Finset.univ.filter (fun u => pos a (coords u) || negSign a (coords u))).card,
   (Finset.univ.filter (fun u => pos a (coords u))).card,
   (Finset.univ.filter (fun u => negSign a (coords u))).card)

private theorem coordinate_counts (h : Label) : coordinateCounts h = classCounts h := by
  fin_cases h <;> decide +kernel

private def almost (a b : ℍ[ℤ]) : Bool :=
  decide (a.re=b.re ∧ a.imI=b.imI ∧ a.imJ=b.imJ ∧ a.imK=b.imK)

private theorem almost_iff (a b : ℍ[ℤ]) : almost a b = true ↔ a=b := by
  simp only [almost, decide_eq_true_eq]
  exact ⟨fun ⟨r,i,j,k⟩ => Quaternion.ext _ _ r i j k, fun h => h ▸ ⟨rfl,rfl,rfl,rfl⟩⟩

private def quarter (p : ℍ[ℤ]) : ℍ[ℚ] :=
  ⟨(p.re:ℚ)/4,(p.imI:ℚ)/4,(p.imJ:ℚ)/4,(p.imK:ℚ)/4⟩

private theorem quarter_inj : Function.Injective quarter := by
  intro a b h
  apply Quaternion.ext
  all_goals
    first | exact (by
      have e := congrArg (fun q : ℍ[ℚ] => q.re) h
      simpa [quarter] using e) | exact (by
      have e := congrArg (fun q : ℍ[ℚ] => q.imI) h
      simpa [quarter] using e) | exact (by
      have e := congrArg (fun q : ℍ[ℚ] => q.imJ) h
      simpa [quarter] using e) | exact (by
      have e := congrArg (fun q : ℍ[ℚ] => q.imK) h
      simpa [quarter] using e)

private theorem half_mul (a b : ℍ[ℤ]) : half a * half b = quarter (a*b) := by
  apply Quaternion.ext <;> simp [half,quarter] <;> ring

private theorem quarter_double (a : ℍ[ℤ]) : quarter (a+a) = half a := by
  apply Quaternion.ext <;> simp [half,quarter] <;> ring

private theorem quarter_neg (a : ℍ[ℤ]) : quarter (-a) = -quarter a := by
  apply Quaternion.ext <;> simp [quarter, neg_div]

private def matchesProduct (i j h : Label) : Bool :=
  let p := coords i * coords j
  let t := coords h + coords h
  almost p t || almost p (-t)

private theorem matches_native (i j h : Label) :
    matchesProduct i j h = true ↔
      native i * native j = native h ∨ native i * native j = -native h := by
  simp only [matchesProduct, Bool.or_eq_true, almost_iff, native_coords, half_mul]
  rw [← quarter_double (coords h), ← quarter_neg, quarter_inj.eq_iff, quarter_inj.eq_iff]

private def multiplicity (i h : Label) :=
  (Finset.univ.filter fun j => matchesProduct i j h).card

private theorem each_product_once (i h : Label) : multiplicity i h = 1 := by
  fin_cases i <;> decide +revert +kernel

/-- Embed a rational quaternion coordinatewise into the real quaternions. -/
def realify (p : ℍ[ℚ]) : ℍ[ℝ] := ⟨p.re, p.imI, p.imJ, p.imK⟩

private theorem realify_mul (p q : ℍ[ℚ]) : realify (p*q) = realify p * realify q := by
  ext <;> simp [realify, sub_eq_add_neg]
private theorem realify_neg (p : ℍ[ℚ]) : realify (-p) = -realify p := by ext <;> simp [realify]
private theorem realify_injective : Function.Injective realify := by
  intro p q h
  apply Quaternion.ext
  · exact Rat.cast_injective (congrArg (fun q : ℍ[ℝ] => q.re) h)
  · exact Rat.cast_injective (congrArg (fun q : ℍ[ℝ] => q.imI) h)
  · exact Rat.cast_injective (congrArg (fun q : ℍ[ℝ] => q.imJ) h)
  · exact Rat.cast_injective (congrArg (fun q : ℍ[ℝ] => q.imK) h)

/-- The four axes and eight native rotors as unit quaternions. -/
noncomputable def unit (i : Label) : U :=
  ⟨realify (native i), UnitQuaternionClosedSubgroup.mem_unitary_of_normSq (by
    have norms : ∀ k : Label, Quaternion.normSq (native k) = 1 := by decide +kernel
    have h := congrArg (fun x : ℚ => (x : ℝ)) (norms i)
    simpa [Quaternion.normSq_def', realify] using h)⟩

private theorem pos_unit (h u : Label) :
    pos (coords h) (coords u) = true ↔ unit h * unit u = unit u * unit h := by
  rw [pos_correct]
  change _ ↔ (⟨_,_⟩ : U) * ⟨_,_⟩ = ⟨_,_⟩ * ⟨_,_⟩
  rw [Subtype.ext_iff]
  change _ ↔ realify (native h) * realify (native u) = realify (native u) * realify (native h)
  rw [← realify_mul, ← realify_mul, realify_injective.eq_iff]

private theorem neg_unit (h u : Label) :
    negSign (coords h) (coords u) = true ↔ unit h * unit u = -(unit u * unit h) := by
  rw [neg_correct, Subtype.ext_iff]
  change _ ↔ realify (native h) * realify (native u) = -(realify (native u) * realify (native h))
  rw [← realify_mul, ← realify_mul, ← realify_neg, realify_injective.eq_iff]

private theorem matches_units (i j h : Label) :
    matchesProduct i j h = true ↔ unit i * unit j = unit h ∨ unit i * unit j = -unit h := by
  rw [matches_native, Subtype.ext_iff, Subtype.ext_iff]
  change _ ↔ realify (native i) * realify (native j) = realify (native h) ∨
    realify (native i) * realify (native j) = -realify (native h)
  rw [← realify_mul, ← realify_neg, realify_injective.eq_iff, realify_injective.eq_iff]

/-- Unit quaternions representing the same projective point. -/
def SameClass (a b : U) : Prop := a = b ∨ a = -b

private theorem class_of_mul_left {a b : U} (c : U) :
    SameClass (c * a) (c * b) ↔ SameClass a b := by
  simp only [SameClass, ← mul_neg, mul_right_inj]

private theorem class_of_mul_right {a b : U} (c : U) :
    SameClass (a * c) (b * c) ↔ SameClass a b := by
  simp only [SameClass, ← neg_mul, mul_left_inj]

private theorem class_symm {a b : U} : SameClass a b → SameClass b a := by
  rintro (h | h)
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h, neg_neg])

private theorem class_trans {a b c : U}
    (hab : SameClass a b) (hbc : SameClass b c) : SameClass a c := by
  rcases hab with (hab | hab) <;> rcases hbc with (hbc | hbc) <;>
    simp only [SameClass, hab, hbc, neg_neg, true_or, or_true]

private theorem double_injective (a b : ℍ[ℤ]) (h : a + a = b + b) : a = b := by
  apply Quaternion.ext
  · have e := congrArg (fun q : ℍ[ℤ] => q.re) h
    simp only [Quaternion.re_add] at e
    omega
  · have e := congrArg (fun q : ℍ[ℤ] => q.imI) h
    simp only [Quaternion.imI_add] at e
    omega
  · have e := congrArg (fun q : ℍ[ℤ] => q.imJ) h
    simp only [Quaternion.imJ_add] at e
    omega
  · have e := congrArg (fun q : ℍ[ℤ] => q.imK) h
    simp only [Quaternion.imK_add] at e
    omega

private theorem unit_distinct (i j : Label) (h : SameClass (unit i) (unit j)) : i = j := by
  have check : ∀ i j : Label,
      (almost (coords i) (coords j) || almost (coords i) (-coords j)) = true → i = j := by
    decide +kernel
  apply check
  simp only [Bool.or_eq_true, almost_iff]
  have e (k : Label) : realify (native k) = realify (quarter (coords k + coords k)) := by
    rw [quarter_double, native_coords]
  rcases h with (h | h)
  · left
    have h' := congrArg Subtype.val h
    change realify (native i) = realify (native j) at h'
    rw [e, e, realify_injective.eq_iff, quarter_inj.eq_iff] at h'
    exact double_injective _ _ h'
  · right
    have h' := congrArg Subtype.val h
    change realify (native i) = -realify (native j) at h'
    rw [e, e, ← realify_neg, ← quarter_neg, realify_injective.eq_iff, quarter_inj.eq_iff,
      neg_add] at h'
    exact double_injective _ _ h'

private theorem product_closed (x y : Label) :
    ∃ h : Label, SameClass (unit x * unit y) (unit h) := by
  have cert (i j : Label) : ∃ h : Label, matchesProduct i j h = true := by
    fin_cases i <;> decide +revert +kernel
  obtain ⟨h, hh⟩ := cert x y
  exact ⟨h, (matches_units x y h).mp hh⟩

/-- The fibre of the product of the two projective throat factors. -/
noncomputable def throatFibre (h : Label) : Finset (Label × Label) := by
  classical
  exact Finset.univ.filter fun p => SameClass (unit p.1 * unit p.2) (unit h)

open Classical in
private theorem product_one (x h : Label) :
    (Finset.univ.filter fun y => SameClass (unit x * unit y) (unit h)).card = 1 := by
  classical
  rw [show (Finset.univ.filter fun y => SameClass (unit x * unit y) (unit h)) =
      Finset.univ.filter (fun y => matchesProduct x y h = true) by
    ext y
    rw [Finset.mem_filter, Finset.mem_filter, matches_units, SameClass]]
  exact each_product_once x h

private theorem throat_fibre_card (h : Label) : (throatFibre h).card = 12 := by
  classical
  rw [show throatFibre h =
      Finset.univ.biUnion (fun x => (Finset.univ.filter fun y =>
        SameClass (unit x * unit y) (unit h)).map (Function.Embedding.sectR x Label)) by
    ext ⟨x, y⟩
    simp [throatFibre]]
  rw [Finset.card_biUnion]
  · simp [product_one]
  · intro x _ y _ hxy
    apply Finset.disjoint_left.mpr
    intro p hx hy
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hx
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hy
    exact hxy (congrArg Prod.fst (ha.trans hb.symm))

private def rightFibre (x u v : Label) : Prop :=
  SameClass (unit x * unit v * (unit x)⁻¹) (unit u)⁻¹

private theorem right_exists (x u : Label) : ∃ v : Label, rightFibre x u v := by
  classical
  obtain ⟨k, hk⟩ := product_closed u x
  have hc : (Finset.univ.filter fun v => SameClass (unit k * unit v) (unit x)).card = 1 :=
    product_one k x
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 <
    (Finset.univ.filter fun v => SameClass (unit k * unit v) (unit x)).card)
  have hkv := (Finset.mem_filter.mp hv).2
  have hx : SameClass (unit u * (unit x * unit v)) (unit x) := by
    rw [← mul_assoc]
    exact class_trans ((class_of_mul_right (unit v)).mpr hk) hkv
  refine ⟨v, ?_⟩
  change SameClass (unit x * unit v * (unit x)⁻¹) (unit u)⁻¹
  rw [← class_of_mul_left (unit u), ← mul_assoc, mul_inv_cancel]
  simpa only [mul_inv_cancel] using (class_of_mul_right (unit x)⁻¹).mpr hx

private theorem right_unique {x u v w : Label} (hv : rightFibre x u v)
    (hw : rightFibre x u w) : v = w := by
  apply unit_distinct
  exact (class_of_mul_left (unit x)).mp
    ((class_of_mul_right (unit x)⁻¹).mp (class_trans hv (class_symm hw)))

open Classical in
private theorem right_card (x u : Label) (P : Prop) :
    (Finset.univ.filter fun v => rightFibre x u v ∧ P).card = if P then 1 else 0 := by
  classical
  by_cases hp : P
  · obtain ⟨v, hv⟩ := right_exists x u
    have he : (Finset.univ.filter fun w => rightFibre x u w ∧ P) = {v} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => right_unique h.1 hv, fun h => h.symm ▸ ⟨hv, hp⟩⟩
    rw [he, Finset.card_singleton, ite_eq_left hp]
  · simp [hp]

private theorem order_class (negative : Bool) {a b : U} (u : U) (h : SameClass a b) :
    a * u = liftSign negative (u * a) ↔ b * u = liftSign negative (u * b) := by
  rcases h with (rfl | h)
  · rfl
  rw [h]
  cases negative <;> simp [liftSign, neg_mul, mul_neg, neg_eq_iff_eq_neg]

private theorem native_loop_iff (negative : Bool) (x y h u v : Label)
    (hh : SameClass (unit x * unit y) (unit h)) :
    loop negative (unit x) (unit y) (unit u) (unit v) ↔
      rightFibre x u v ∧ unit h * unit u = liftSign negative (unit u * unit h) := by
  rw [loop_order, order_class negative (unit u) hh]
  rfl

private noncomputable def horizontalCount (accept : Label → Label → Prop) : ℕ := by
  classical
  exact ∑ u : Label, (Finset.univ.filter fun v => accept u v).card

open Classical in
private theorem horizontal_count (x : Label) (P : Label → Prop)
    (accept : Label → Label → Prop) (h : ∀ u v, accept u v ↔ rightFibre x u v ∧ P u) :
    horizontalCount accept = ((Finset.univ : Finset Label).filter P).card := by
  classical
  unfold horizontalCount
  simp_rw [h, right_card]
  exact Finset.sum_boole P Finset.univ

/-- The numbers of projective, liftable projective and obstructed horizontal choices. -/
noncomputable def horizontalChoices (x y : Label) : ℕ × ℕ × ℕ :=
  (horizontalCount (fun u v =>
    loop false (unit x) (unit y) (unit u) (unit v) ∨ loop true (unit x) (unit y) (unit u) (unit v)),
   horizontalCount (fun u v => loop false (unit x) (unit y) (unit u) (unit v)),
   horizontalCount (fun u v => loop true (unit x) (unit y) (unit u) (unit v)))

/-- Signed horizontal choices count each independent choice of the linear sign. -/
noncomputable def signedChoices (x y : Label) : ℕ :=
  ∑ sign : Bool, horizontalCount (fun u v =>
    loop false (unit x) (unit y) (liftSign sign (unit u)) (unit v))

/-- The fixed-throat counts are determined by the projective class of the throat product. -/
theorem fixed_throat_counts (x y h : Label)
    (hh : SameClass (unit x * unit y) (unit h)) :
    horizontalChoices x y = classCounts h ∧ signedChoices x y = 2 * (classCounts h).2.1 := by
  classical
  have hp (u v : Label) := native_loop_iff false x y h u v hh
  have hn (u v : Label) := native_loop_iff true x y h u v hh
  simp only [liftSign, Bool.false_eq_true, ↓reduceIte] at hp hn
  have hl := horizontal_count x (fun u => pos (coords h) (coords u) = true)
    (fun u v => loop false (unit x) (unit y) (unit u) (unit v))
    (fun u v => by rw [hp, pos_unit])
  have hj := horizontal_count x (fun u =>
      (pos (coords h) (coords u) || negSign (coords h) (coords u)) = true)
    (fun u v => loop false (unit x) (unit y) (unit u) (unit v) ∨
      loop true (unit x) (unit y) (unit u) (unit v))
    (fun u v => by rw [hp, hn, Bool.or_eq_true, pos_unit, neg_unit, and_or_left])
  have ho := horizontal_count x (fun u => negSign (coords h) (coords u) = true)
    (fun u v => loop true (unit x) (unit y) (unit u) (unit v))
    (fun u v => by rw [hn, neg_unit])
  have rows : horizontalChoices x y = classCounts h := by
    rw [horizontalChoices, hl, hj, ho, ← coordinate_counts]
    unfold coordinateCounts
    congr
  have signed : signedChoices x y =
      2 * horizontalCount (fun u v => loop false (unit x) (unit y) (unit u) (unit v)) := by
    have sign_eq (b : Bool) :
        (fun u v => loop false (unit x) (unit y) (liftSign b (unit u)) (unit v)) =
          fun u v => loop false (unit x) (unit y) (unit u) (unit v) := by
      funext u v
      unfold loop
      have word_eq (q : U) :
          loopWord (unit x) (unit y) (liftSign b (unit u)) (unit v) q =
            loopWord (unit x) (unit y) (unit u) (unit v) q :=
        loop_sign_invariant false b (unit x) (unit y) (unit u) (unit v) q
      simp only [word_eq]
    simp_rw [signedChoices, sign_eq]
    simp
  refine ⟨rows, ?_⟩
  rw [signed, ← rows]
  rfl

/-- Sum the horizontal counts over the actual marked decompositions of the selected
projective throat classes. -/
noncomputable def frameChoices (classes : Finset Label) : ℕ × ℕ × ℕ :=
  (∑ h ∈ classes, ∑ p ∈ throatFibre h, (horizontalChoices p.1 p.2).1,
   ∑ h ∈ classes, ∑ p ∈ throatFibre h, (horizontalChoices p.1 p.2).2.1,
   ∑ h ∈ classes, ∑ p ∈ throatFibre h, (horizontalChoices p.1 p.2).2.2)

/-- Every throat class has twelve marked decompositions. Summing the three horizontal
counts with those multiplicities gives the fixed-frame totals. -/
theorem fixed_frame_counts (classes : Finset Label) :
    (∀ h : Label, (throatFibre h).card = 12) ∧
    frameChoices classes =
      (∑ h ∈ classes, 12 * (classCounts h).1,
       ∑ h ∈ classes, 12 * (classCounts h).2.1,
       ∑ h ∈ classes, 12 * (classCounts h).2.2) ∧
    frameChoices Finset.univ = (576, 504, 72) := by
  classical
  have weighted (coord : ℕ × ℕ × ℕ → ℕ) (h : Label) :
      (∑ p ∈ throatFibre h, coord (horizontalChoices p.1 p.2)) =
        12 * coord (classCounts h) := by
    calc
      _ = ∑ _p ∈ throatFibre h, coord (classCounts h) := by
        apply Finset.sum_congr rfl
        intro p hp
        have hclass : SameClass (unit p.1 * unit p.2) (unit h) := (Finset.mem_filter.mp hp).2
        exact congrArg coord (fixed_throat_counts p.1 p.2 h hclass).1
      _ = _ := by simp [throat_fibre_card]
  have frame (s : Finset Label) : frameChoices s =
      (∑ h ∈ s, 12 * (classCounts h).1,
       ∑ h ∈ s, 12 * (classCounts h).2.1,
       ∑ h ∈ s, 12 * (classCounts h).2.2) := by
    simp only [frameChoices, weighted (fun c => c.1), weighted (fun c => c.2.1),
      weighted (fun c => c.2.2)]
  exact ⟨throat_fibre_card, frame classes, (frame Finset.univ).trans (by decide +kernel)⟩

end D5.S3.Quantum.AURICOmega.Klein64KleinLoopLifts
