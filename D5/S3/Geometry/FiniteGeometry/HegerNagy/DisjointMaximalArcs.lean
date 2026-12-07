/- GID: D5/S3/Geometry/FiniteGeometry/HegerNagy/DisjointMaximalArcs
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/HegerNagy/DisjointMaximalArcs
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Disjoint maximal degree-four arcs in every even-order projective plane PG(2,q). -/

import D5.S3.Geometry.FiniteGeometry.HegerNagy.BinaryCertificates
import D5.S3.Geometry.FiniteGeometry.HegerNagy.ProjectiveConstruction
import D5.S3.Geometry.FiniteGeometry.HegerNagy.TranslationExistence

section Order16

set_option autoImplicit false

namespace HegerNagy

open ArcArithmetic Polynomial

private abbrev multiply16 := multiply 16 19 4

private def norm16 (delta x y : Nat) : Nat :=
  (multiply16 x x ^^^ multiply16 x y) ^^^ multiply16 delta (multiply16 y y)

private def projectivityCheck (delta a b : Nat) : Bool :=
  let span := subgroup a b
  (List.range 16).all fun x =>
    (List.range 16).all fun y =>
      if span.contains (norm16 delta x y) && (y ^^^ 1 != 0) then
        span.all fun h =>
          norm16 delta (x ^^^ 1) y != multiply16 h (multiply16 (y ^^^ 1) (y ^^^ 1))
      else true

set_option maxRecDepth 4096 in
private theorem correctedCheck : projectivityCheck 8 2 13 = true := rfl

private noncomputable abbrev modulus := binaryPolynomial 4 19

private theorem modulus_spec : Irreducible modulus ∧ modulus.natDegree = 4 :=
  irreducible_of_modulusCheck (by decide) rfl

private instance : Fact (Irreducible modulus) := ⟨modulus_spec.1⟩

private abbrev Model := AdjoinRoot modulus

private instance : CharP Model 2 :=
  charP_of_injective_ringHom (AdjoinRoot.of modulus).injective 2

private noncomputable abbrev root : Model := AdjoinRoot.root modulus

private theorem mk_decode (n a : Nat) :
    AdjoinRoot.mk modulus (decode (X : (ZMod 2)[X]) n a) = decode root n a := by
  simp [decode, map_sum, apply_ite, AdjoinRoot.mk_X]

private theorem coeff_decode (n a i : Nat) :
    (decode (X : (ZMod 2)[X]) n a).coeff i = if i < n ∧ a.testBit i then 1 else 0 := by
  simp only [decode, finsetSum_coeff]
  by_cases hi : i < n
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
    · cases a.testBit i <;> simp [hi]
    · intro j _ hji
      split <;> simp [Ne.symm hji]
  · simp only [hi, false_and, ite_false]
    apply Finset.sum_eq_zero
    intro j hj
    have hij : i ≠ j := fun he => hi (he ▸ Finset.mem_range.mp hj)
    split <;> simp [hij]

private theorem decode_nonzero {a : Nat} (ha : a < 16) (ha0 : a ≠ 0) :
    decode root 4 a ≠ 0 := by
  have haTop : a.log2 < 4 := (Nat.log2_lt ha0).mpr ha
  obtain ⟨hlo, hhi⟩ := (Nat.log2_eq_iff ha0).mp (rfl : a.log2 = a.log2)
  have hbit := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hlo hhi
  rw [← mk_decode]
  apply AdjoinRoot.mk_ne_zero_of_natDegree_lt
  · rw [Monic, leadingCoeff, modulus_spec.2]
    change (decode (X : (ZMod 2)[X]) 5 19).coeff 4 = 1
    rw [coeff_decode]
    rfl
  · intro hz
    have hcoeff := congrArg (fun p : (ZMod 2)[X] => p.coeff a.log2) hz
    simp [coeff_decode, haTop, hbit] at hcoeff
  · rw [modulus_spec.2]
    apply Nat.lt_succ_of_le
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_decode]
    simp [show ¬ i < 4 by omega]

private theorem finrank_model : Module.finrank (ZMod 2) Model = 4 :=
  (AdjoinRoot.powerBasis modulus_spec.1.ne_zero).finrank.trans modulus_spec.2

private noncomputable instance : Fintype Model :=
  Fintype.ofEquiv _ (AdjoinRoot.powerBasis modulus_spec.1.ne_zero).basis.equivFun.symm.toEquiv

private theorem card_model : Nat.card Model = 16 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_model, Nat.card_zmod]
  rfl

private theorem reduce16_sound {a : Nat} (ha : a < 16) :
    reduceStep 16 19 a < 16 ∧ decode root 4 (reduceStep 16 19 a) = root * decode root 4 a := by
  have hbound : reduceStep 16 19 a < 16 := by
    interval_cases a <;> decide
  refine ⟨hbound, ?_⟩
  have hshift : decode root 5 (a * 2) = root * decode root 4 a := by
    simpa [Nat.shiftLeft_eq] using decode_shift root 4 a 1
  have hroot : decode root 5 19 = 0 := (mk_decode 5 19).symm.trans AdjoinRoot.mk_self
  rw [← decode_extend root hbound (by decide : 4 ≤ 5)]
  simp only [reduceStep]
  split
  · rw [decode_xor, hroot, add_zero, hshift]
  · exact hshift

private theorem multiply_sound (fuel : Nat) {a b : Nat} (ha : a < 16) (hb : b < 2 ^ fuel) :
    multiply 16 19 fuel a b < 16 ∧
      decode root 4 (multiply 16 19 fuel a b) = decode root 4 a * decode root fuel b := by
  induction fuel generalizing a b with
  | zero =>
    have : b = 0 := by simpa using hb
    simp [multiply, this, decode_zero]
  | succ fuel ih =>
    rw [multiply]
    split
    · rename_i h
      simp [h, decode_zero]
    · have hb' : b / 2 < 2 ^ fuel := (Nat.div_lt_iff_lt_mul (by decide)).2
        (by simpa [pow_succ] using hb)
      obtain ⟨hrange, hreduce⟩ := reduce16_sound ha
      obtain ⟨hlt, heq⟩ := ih hrange hb'
      rw [decode_append root fuel b, Nat.testBit_zero]
      split
      · rename_i odd
        refine ⟨Nat.xor_lt_two_pow (n := 4) ha hlt, ?_⟩
        rw [decode_xor, heq, hreduce]
        simp only [odd, decide_true, ite_true, mul_add, mul_one]
        ring
      · rename_i even
        refine ⟨hlt, ?_⟩
        rw [heq, hreduce]
        simp only [even, decide_false, Bool.false_eq_true, ite_false, zero_add]
        ring

private theorem trace_sound (fuel : Nat) {a : Nat} (ha : a < 16) :
    decode root 4 (ArcArithmetic.trace 16 19 4 fuel a) =
      ∑ i ∈ Finset.range fuel, decode root 4 a ^ (2 ^ i) := by
  induction fuel generalizing a with
  | zero => simp [ArcArithmetic.trace, decode_zero]
  | succ fuel ih =>
    obtain ⟨hs, he⟩ := multiply_sound 4 ha ha
    rw [ArcArithmetic.trace, decode_xor, ih hs, he, ← pow_two, Finset.sum_range_succ']
    simp only [pow_zero, pow_one, pow_succ', pow_mul]
    rw [add_comm]

private theorem model_decode_injective : Function.Injective (fun a : Fin 16 => decode root 4 a.val) := by
  intro a b h
  apply Fin.ext
  by_contra hne
  have hxor : a.val ^^^ b.val ≠ 0 := by
    intro hz
    apply hne
    have heq := congrArg (fun n : Nat => n ^^^ b.val) hz
    simpa [Nat.xor_assoc] using heq
  apply decode_nonzero (Nat.xor_lt_two_pow (n := 4) a.isLt b.isLt) hxor
  change decode root 4 a.val = decode root 4 b.val at h
  change decode root 4 (a.val.xor b.val) = 0
  rw [decode_xor, h, CharTwo.add_self_eq_zero]

private theorem model_decode_surjective :
    Function.Surjective (fun a : Fin 16 => decode root 4 a.val) :=
  ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨model_decode_injective, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_fin, card_model]⟩).2

private noncomputable def modelIso : Model ≃ₐ[ZMod 2] GaloisField 2 4 :=
  GaloisField.algEquivGaloisField 2 4 card_model

/-- Decode a mask using the image of the root of the binary polynomial with mask 19. -/
private noncomputable def order16Elem (a : Nat) : GaloisField 2 4 :=
  modelIso (decode root 4 a)

private theorem elem_injective {a b : Nat} (ha : a < 16) (hb : b < 16)
    (h : order16Elem a = order16Elem b) : a = b :=
  congrArg Fin.val (model_decode_injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩)
    (modelIso.injective h))

private theorem elem_surjective (x : GaloisField 2 4) :
    ∃ a : Nat, a < 16 ∧ order16Elem a = x := by
  obtain ⟨a, ha⟩ := model_decode_surjective (modelIso.symm x)
  exact ⟨a.val, a.isLt, (congrArg modelIso ha).trans (modelIso.apply_symm_apply x)⟩

private theorem elem_zero : order16Elem 0 = 0 := by
  rw [order16Elem, decode_zero, map_zero]

private theorem elem_one : order16Elem 1 = 1 := by
  rw [order16Elem, decode_one root (by decide), map_one]

private theorem elem_xor (a b : Nat) :
    order16Elem (a ^^^ b) = order16Elem a + order16Elem b := by
  change modelIso (decode root 4 (a.xor b)) = _
  rw [decode_xor, map_add, order16Elem, order16Elem]

private theorem mul16_sound {a b : Nat} (ha : a < 16) (hb : b < 16) :
    multiply16 a b < 16 ∧ order16Elem (multiply16 a b) = order16Elem a * order16Elem b := by
  obtain ⟨hlt, heq⟩ := multiply_sound 4 ha hb
  exact ⟨hlt, (congrArg modelIso heq).trans (map_mul modelIso _ _)⟩

private theorem norm16_sound {delta x y : Nat} (hd : delta < 16) (hx : x < 16) (hy : y < 16) :
    norm16 delta x y < 16 ∧
      order16Elem (norm16 delta x y) = coordinateNorm (order16Elem delta) (order16Elem x)
        (order16Elem y) := by
  obtain ⟨hxx, hxx'⟩ := mul16_sound hx hx
  obtain ⟨hxy, hxy'⟩ := mul16_sound hx hy
  obtain ⟨hyy, hyy'⟩ := mul16_sound hy hy
  obtain ⟨hdyy, hdyy'⟩ := mul16_sound hd hyy
  refine ⟨Nat.xor_lt_two_pow (n := 4) (Nat.xor_lt_two_pow hxx hxy) hdyy, ?_⟩
  rw [norm16, elem_xor, elem_xor, hxx', hxy', hdyy', hyy', coordinateNorm, pow_two, pow_two]

private theorem span_bound {a b k : Nat} (ha : a < 16) (hb : b < 16) (hk : k ∈ subgroup a b) :
    k < 16 := by
  simp only [subgroup, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · decide
  · exact ha
  · exact hb
  · exact Nat.xor_lt_two_pow (n := 4) ha hb

private theorem map_span (a b : Nat) :
    (subgroup a b).map order16Elem =
      [0, order16Elem a, order16Elem b, order16Elem a + order16Elem b] := by
  simp only [subgroup, List.map_cons, List.map_nil, elem_zero]
  change [0, order16Elem a, order16Elem b, order16Elem (a ^^^ b)] = _
  rw [elem_xor]

private theorem projectivityCheck_sound {delta a b : Nat}
    (hd : delta < 16) (ha : a < 16) (hb : b < 16) (hc : projectivityCheck delta a b = true) :
    ProjectivityCertificate (order16Elem delta) (fourSpan (order16Elem a) (order16Elem b)) := by
  intro x y hn hz h hh
  obtain ⟨i, hi, rfl⟩ := elem_surjective x
  obtain ⟨j, hj, rfl⟩ := elem_surjective y
  rw [mem_fourSpan, ← map_span] at hn hh
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hh
  obtain ⟨hn_lt, hn_eq⟩ := norm16_sound hd hi hj
  obtain ⟨s, hs, hs_eq⟩ := List.mem_map.mp (hn_eq.symm ▸ hn)
  have hn_mem : norm16 delta i j ∈ subgroup a b := by
    rwa [← elem_injective (span_bound ha hb hs) hn_lt hs_eq]
  have hj_ne : j ^^^ 1 ≠ 0 := by
    intro hzero
    apply hz
    rw [← elem_one, ← elem_xor, hzero, elem_zero]
  unfold projectivityCheck at hc
  have hp := List.all_eq_true.mp (List.all_eq_true.mp hc i (List.mem_range.mpr hi))
    j (List.mem_range.mpr hj)
  have hp_guard : ((subgroup a b).contains (norm16 delta i j) && (j ^^^ 1 != 0)) = true := by
    simp only [Bool.and_eq_true]
    exact ⟨List.contains_iff_mem.mpr hn_mem, bne_iff_ne.mpr hj_ne⟩
  simp only [hp_guard, ite_true] at hp
  have hmask := bne_iff_ne.mp (List.all_eq_true.mp hp k hk)
  have hOne : 1 < 2 ^ 4 := by decide
  have hx_shift := Nat.xor_lt_two_pow (n := 4) hi hOne
  have hy_shift := Nat.xor_lt_two_pow (n := 4) hj hOne
  obtain ⟨hn'_lt, hn'_eq⟩ := norm16_sound hd hx_shift hj
  obtain ⟨hsq_lt, hsq_eq⟩ := mul16_sound hy_shift hy_shift
  obtain ⟨hr_lt, hr_eq⟩ := mul16_sound (span_bound ha hb hk) hsq_lt
  intro heq
  apply hmask
  apply elem_injective hn'_lt hr_lt
  simpa only [hn'_eq, hr_eq, hsq_eq, elem_xor, elem_one, ← pow_two] using heq

/-- The subgroup spanned over the binary prime field by masks 2 and 13. -/
private noncomputable def order16Subgroup : AddSubgroup (GaloisField 2 4) :=
  fourSpan (order16Elem 2) (order16Elem 13)

private theorem trace_delta : absTrace (GaloisField 2 4) (order16Elem 8) = 1 := by
  unfold absTrace order16Elem
  have hAlgebra : instAlgebraZModGaloisField 2 4 = ZMod.algebra (GaloisField 2 4) 2 :=
    Subsingleton.elim _ _
  rw [← hAlgebra, Algebra.trace_eq_of_algEquiv modelIso]
  apply (algebraMap (ZMod 2) Model).injective
  rw [FiniteField.algebraMap_trace_eq_sum_pow, finrank_model, Nat.card_zmod, ← trace_sound 4
    (by decide : 8 < 16), show ArcArithmetic.trace 16 19 4 4 8 = 1 from rfl,
    decode_one root (by decide), map_one]

/-- The concrete order-16 hypotheses of the corrected projectivity theorem. -/
private theorem order16_certificate :
    absTrace (GaloisField 2 4) (order16Elem 8) = 1 ∧
      Nat.card order16Subgroup = 4 ∧
      ProjectivityCertificate (order16Elem 8) order16Subgroup := by
  refine ⟨trace_delta, ?_, projectivityCheck_sound (by decide) (by decide) (by decide) correctedCheck⟩
  apply card_fourSpan
  · intro h
    exact (by decide : 2 ≠ 0) (elem_injective (by decide) (by decide) (h.trans elem_zero.symm))
  · intro h
    exact (by decide : 13 ≠ 0) (elem_injective (by decide) (by decide) (h.trans elem_zero.symm))
  · intro h
    exact (by decide : 2 ≠ 13) (elem_injective (by decide) (by decide) h)

/-- Two disjoint maximal degree-four arcs in the projective plane over GF(16). -/
private theorem hasDisjointFourArcs_order16 : HasDisjointFourArcs (GaloisField 2 4) :=
  hasDisjointFourArcs_of_projectivity order16_certificate.1 order16Subgroup
    order16_certificate.2.1 order16_certificate.2.2

end HegerNagy

end Order16

section CertificateAssembly

set_option autoImplicit false

namespace HegerNagy

noncomputable section

/-- Existence transfers to any finite-field model of the same order. -/
private theorem HasDisjointFourArcs.of_same_order {F G : Type*} [Field F] [Field G]
    [Finite F] [Finite G] (h : HasDisjointFourArcs F) (hcard : Nat.card F = Nat.card G) :
    HasDisjointFourArcs G := by
  let := Fintype.ofFinite F
  let := Fintype.ofFinite G
  apply h.of_ringEquiv (FiniteField.ringEquivOfCardEq ?_)
  simpa only [Nat.card_eq_fintype_card] using hcard

/-- The compiled large-field trace theorem supplies the norm-arc construction. -/
private theorem hasDisjointFourArcs_large {F : Type*} [Field F] [Finite F] [CharP F 2]
    (hcard : 65536 ≤ Nat.card F) : HasDisjointFourArcs F := by
  let := Fintype.ofFinite F
  obtain ⟨a, b, hc⟩ := ArcTrace.exists_translation_certificate_large
    (Nat.card_eq_fintype_card (α := F) ▸ hcard)
  have hmem (x : F) : x ∈ ArcArithmetic.fourSpan a b ↔ x ∈ ArcTrace.spanPair a b := by
    rw [ArcArithmetic.mem_fourSpan]
    simp [ArcTrace.spanPair]
  have hcardH : Nat.card (ArcArithmetic.fourSpan a b) = 4 := by
    change Nat.card ↥(ArcArithmetic.fourSpan a b : Set F) = 4
    rw [Nat.card_coe_set_eq,
      show (ArcArithmetic.fourSpan a b : Set F) = (ArcTrace.spanPair a b : Set F) from
        Set.ext hmem,
      Set.ncard_coe_finset]
    exact hc.1
  apply hasDisjointFourArcs_of_translation _ _ hcardH hcardH
  intro h hh k hk
  obtain ⟨hne, htrace⟩ := hc.2 h ((hmem h).mp hh) k ((hmem k).mp hk)
  refine ⟨?_, ?_⟩
  · intro he
    exact hne (by rw [add_assoc, he, CharTwo.add_self_eq_zero])
  · simpa only [ArcTrace.obstruction, ArcTrace.tr, add_assoc] using htrace

/-- The checked translated witnesses cover exponents 5 through 15. -/
private theorem hasDisjointFourArcs_finite {F : Type*} [Field F] [Finite F]
    (m : ℕ) (hmin : 5 ≤ m) (hmax : m ≤ 15) (hc : Nat.card F = 2 ^ m) :
    HasDisjointFourArcs F := by
  obtain ⟨H, K, hH, hK, _, _, hcert⟩ := ArcArithmetic.finiteTranslationCertificate m hmin hmax
  have hArc : HasDisjointFourArcs (GaloisField 2 m) := by
    apply hasDisjointFourArcs_of_translation H K hH hK
    unfold TranslationCertificate absTrace
    have he : instAlgebraZModGaloisField 2 m = ZMod.algebra (GaloisField 2 m) 2 :=
      Subsingleton.elim _ _
    rw [← he]
    exact hcert
  exact hArc.of_same_order ((GaloisField.card 2 m (by omega : m ≠ 0)).trans hc.symm)

/-- The all-orders assertion with the order-16 existence as its sole supplied case. -/
private theorem hasDisjointFourArcs_of_order16 {F : Type*} [Field F] [Finite F]
    (m : ℕ) (hmin : 4 ≤ m) (hc : Nat.card F = 2 ^ m)
    (h16 : HasDisjointFourArcs (GaloisField 2 4)) : HasDisjointFourArcs F := by
  by_cases he : m = 4
  · exact h16.of_same_order (by rw [hc, he, GaloisField.card 2 4 (by decide : 4 ≠ 0)])
  by_cases hmid : m ≤ 15
  · exact hasDisjointFourArcs_finite m (by omega) hmid hc
  · have hG := GaloisField.card 2 m (by omega : m ≠ 0)
    have hlarge : 65536 ≤ Nat.card (GaloisField 2 m) := by
      rw [hG]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 16 ≤ m)
    exact (hasDisjointFourArcs_large hlarge).of_same_order (hG.trans hc.symm)

end

end HegerNagy

end CertificateAssembly

section Conjecture45

set_option autoImplicit false

namespace HegerNagy

/-- Héger–Nagy, Conjecture 4.5, in the Desarguesian projective plane over every
finite field of order 2^m with m ≥ 4. -/
private theorem conjecture45_pow {F : Type*} [Field F] [Finite F]
    (m : ℕ) (hm : 4 ≤ m) (hcard : Nat.card F = 2 ^ m) :
    HasDisjointFourArcs F :=
  hasDisjointFourArcs_of_order16 m hm hcard hasDisjointFourArcs_order16

/-- Héger–Nagy, Conjecture 4.5, for every finite field of even order at least 16. -/
theorem conjecture45 (F : Type*) [Field F] [Finite F]
    (heven : Even (Nat.card F)) (horder : 16 ≤ Nat.card F) : HasDisjointFourArcs F := by
  let := Fintype.ofFinite F
  obtain ⟨p, _, n, hp, hcard⟩ := FiniteField.card' F
  rw [← Nat.card_eq_fintype_card] at hcard
  have hdvd : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow
    (hcard ▸ (even_iff_two_dvd.mp heven))
  have hp2 : p = 2 := hp.even_iff.mp (even_iff_two_dvd.mpr hdvd)
  subst p
  apply conjecture45_pow (n : ℕ) _ hcard
  by_contra! hn
  have hlt : 2 ^ (n : ℕ) < 2 ^ 4 := Nat.pow_lt_pow_right (by decide) hn
  omega

end HegerNagy

end Conjecture45
