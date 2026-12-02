/- GID: D5/S3/Zeros/GRH/New/Data/InertCyclotomicFrobenius
   generality: G
   mirror-B: D5/B/S3/Zeros/GRH/New/Data/InertCyclotomicFrobenius
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Frobenius and complex conjugation on the integers of a cyclotomic compositum at inert primes. -/

-- The cyclotomic and integral-generator arguments use the compact construction in New.Data.Different.
-- Apache 2.0 license, notice and attribution: docs/reports/third-party/grh-lean/
import D5.S3.Zeros.GRH.New.Data.WeilDataOfE

/-! Frobenius on integral elements of a cyclotomic compositum at an inert prime. -/

set_option autoImplicit false

universe u

open NumberField Polynomial IsCyclotomicExtension IsAlgClosed cyclotomic jacobiSym
open scoped Algebra IntermediateField
open IntermediateField Ideal RingOfIntegers QuadField NeZero ZMod

noncomputable section

namespace InertCyclotomicFrobenius

variable {d N : ℕ} [PrimeSevenModEight d] [NeZero N]

local notation "E" => CyclotomicField N (QuadField d)

private lemma integers_generated (hcop : N.Coprime d) {z : 𝓞 (E)} (hz : IsPrimitiveRoot z N) :
    (𝓞 (QuadField d))[z] = ⊤ := by
  have hz' := hz.map_of_injective RingOfIntegers.coe_injective
  have : IsCyclotomicExtension _ ℚ ℚ⟮z.val⟯ :=
    hz'.intermediateField_adjoin_isCyclotomicExtension _
  have h := IsPrimitiveRoot.coe_submonoidClass_iff (ζ := AdjoinSimple.gen ℚ _).1 hz'
  have hz0 : (cyclotomic N (𝓞 (E))).eval z = 0 := hz.isRoot_cyclotomic (NeZero.pos N)
  have hzint : algebraMap (𝓞 ℚ⟮z.val⟯) (𝓞 (E)) h.toInteger = z :=
    RingOfIntegers.coe_injective rfl
  let y := (cyclotomic N (𝓞 (E))).derivative.eval z
  have hdiv : y ∣ (N : 𝓞 (E)) := by
    have hd := congr($((cyclotomic.dvd_X_pow_sub_one N _).choose_spec).derivative.eval z * z)
    simp [hz0, derivative_pow, mul_assoc] at hd
    rw [← pow_succ, Nat.sub_add_cancel (NeZero.pos N), hz.pow_eq_one, mul_one] at hd
    exact ⟨_, by simpa [y, mul_assoc] using hd⟩
  let a := algebraMap (𝓞 (QuadField d)) (𝓞 (E)) (QuadField.sqrtNegDInt d)
  have ha : a ∣ (d : 𝓞 (E)) := by
    refine dvd_neg.mp ⟨a, ?_⟩
    simpa [a, pow_two] using congr(algebraMap (𝓞 (QuadField d)) (𝓞 (E))
      $(QuadField.sqrtNegDInt_sq d)).symm
  have hcop' := hcop.symm.cast.mono ha hdiv
  have hdiff := (cyclotomic_eq_minpoly h (NeZero.pos N)).trans (minpoly_coe h.toInteger) ▸
    conductor_mul_differentIdeal _ ℚ _ _ (adjoin_primitive_root_eq_top h)
  refine (differentIdeal_eq_span_of_dvd (QuadField d) (y := y) (adjoin_primitive_root_eq_top hz')
    (cyclotomic N _) ?_ ?_ (.trans ?_
      (IsDedekindDomain.map_differentIdeal_dvd_differentIdeal ℤ _ _ (𝓞 ℚ⟮z.val⟯) ?_))).2
  all_goals
    simp_all [y, a, isCoprime_span_singleton_iff, ← derivative_map, ← eval_map_apply,
      ← eval_map_algebraMap, conductor_eq_top_of_adjoin_eq_top, Rat.adjoin_singleton_eq_top, (QuadField.different_eq_span_and_adjoin_c₀ d).1]


private lemma cyclotomic_irreducible (hcop : N.Coprime d) :
    Irreducible (cyclotomic N (QuadField d)) := by
  let M := cycloField d
  have hζ := zeta_spec N M (CyclotomicField N M)
  exact (monic ..).irreducible_of_irreducible_map
    (QuadField.nonempty_algHom_of_isPrimitiveRoot _ (zeta_spec _ ℚ M)).1 _ (by simpa using
    ((associated_of_dvd_of_natDegree_le (minpoly.dvd _ _ (aeval_zeta ..)) (monic ..).ne_zero (by
      simpa [← Module.finrank_mul_finrank ℚ M, (hζ.powerBasis _).finrank, ↓Rat.finrank d, pos,
        natDegree_cyclotomic] using
        totient_mul_totient_le_finrank _ _ hcop hζ ((zeta_spec _ ℚ M).map_of_injective
          (algebraMap ..).injective))).irreducible (minpoly.irreducible (.of_finite ..))))

private def toCyclotomic : E →ₐ[ℚ] cycloField (N * d) :=
  have hζ : IsPrimitiveRoot (zeta (N * d) ℚ (cycloField (N * d))) (N * d) := zeta_spec ..
  have hpos := Nat.mul_pos (NeZero.pos N) (Fact.out : d.Prime).pos
  let := (QuadField.nonempty_algHom_of_isPrimitiveRoot d (hζ.pow hpos rfl)).toAlgebra
  (SplittingField.lift _ (by simp [cyclotomic_eq_prod_X_sub_primitiveRoots
    (hζ.pow hpos (mul_comm N d))])).toRatAlgHom

private instance : IsAbelianGalois ℚ (E) :=
  (isAbelianGalois {N * d} ..).of_algHom toCyclotomic

private instance : IsTotallyComplex (E) := isTotallyComplex_of_algebra (QuadField d) _

private lemma construct_automorphism (hcop : N.Coprime d) {u : ℤ} (hu : IsCoprime u (N : ℤ)) :
    ∃ σ : E ≃ₐ[QuadField d] E,
    σ (zeta N (QuadField d) (E)) = (zeta N (QuadField d) (E)) ^ u := by
  let z := zeta N (QuadField d) (E)
  have hz : IsPrimitiveRoot z N := zeta_spec N (QuadField d) (E)
  let e := autEquivPow (E) (cyclotomic_irreducible hcop)
  have hwUnit : IsUnit (u : ZMod N) := (coe_int_isUnit_iff_isCoprime u N).2 hu.symm
  let w := hwUnit.unit
  use e.symm w
  have hpow := (hz.autToPow_spec (QuadField d) (e.symm w)).symm
  change (e.symm w) z = z ^ u
  change (e.symm w) z = z ^ (((e (e.symm w) : (ZMod N)ˣ) : ZMod N).val) at hpow
  rw [e.apply_symm_apply] at hpow
  rw [hpow, ← zpow_natCast]
  have hw : (w : ZMod N) = (u : ZMod N) := hwUnit.unit_spec
  simp [hw, coe_intCast, Int.emod_def]
  rw [zpow_sub₀ (hz.ne_zero (NeZero.ne N))]
  rw [(hz.zpow_eq_one_iff_dvd _).2 (dvd_mul_right _ _), div_one]


/-- Complex conjugation on the integers of the compositum of the quadratic and cyclotomic fields. -/
def conjugation : 𝓞 E ≃+* 𝓞 E := starRingAut

/-- At an odd inert prime coprime to the cyclotomic conductor, the automorphism with exponent
`-p^e` composed with conjugation induces the `e`-fold Frobenius in every characteristic-`p`
target, for every odd `e`. -/
theorem exists_partner_frobenius (hNd : N.Coprime d) {p e : ℕ} [Fact p.Prime]
    (hpN : p.Coprime N) (hp2 : p ≠ 2) (hinert : chiK d p = -1) (he : Odd e) :
    ∃ σ : E ≃ₐ[QuadField d] E,
      σ (zeta N (QuadField d) (E)) = (zeta N (QuadField d) (E)) ^ (-(p : ℤ) ^ e) ∧
      ∀ (R : Type u) [CommRing R] [CharP R p] (f : 𝓞 (E) →+* R) (a : 𝓞 (E)),
        f (RingOfIntegers.mapRingHom σ.toRingHom (conjugation a)) = f a ^ p ^ e := by
  have hpN' : IsCoprime (p : ℤ) (N : ℤ) := by exact_mod_cast hpN
  obtain ⟨σ, hσ⟩ := construct_automorphism hNd (IsCoprime.neg_left (hpN'.pow_left))
  refine ⟨σ, hσ, ?_⟩
  intro R _ _ f a
  change f (RingOfIntegers.mapRingHom σ.toRingHom (star a)) = f a ^ p ^ e
  let g : 𝓞 (E) →+* R := f.comp ((RingOfIntegers.mapRingHom σ.toRingHom).comp (starRingEnd _))
  let F : 𝓞 (E) →+* R := (iterateFrobenius R p e).comp f
  let j : 𝓞 (QuadField d) →+* 𝓞 (E) := algebraMap _ _
  let zf := zeta N (QuadField d) (E)
  have hzf := zeta_spec N (QuadField d) (E)
  let z := hzf.toInteger
  have hz : IsPrimitiveRoot z N := hzf.toInteger_isPrimitiveRoot
  have hc : g (j (c₀ d)) = F (j (c₀ d)) := by
    have hmap (x : 𝓞 (QuadField d)) : RingOfIntegers.mapRingHom σ.toRingHom (star (j x)) = j (star x) := by
      apply RingOfIntegers.coe_injective
      change σ (star (algebraMap (QuadField d) (E) x.val)) =
        algebraMap (QuadField d) (E) (star x.val)
      rw [← map_star_CM, AlgEquiv.commutes]
    change f (RingOfIntegers.mapRingHom σ.toRingHom (star (j (c₀ d)))) = (f.comp j) (c₀ d) ^ p ^ e
    rw [hmap]
    apply (QuadField.eq_map_c₀_pow_iff hp2 (f.comp j) e _).2
    simp [hinert, he.neg_one_pow, sqrtNegDInt, map_sub, map_mul, map_ofNat]
    ring
  have hzmap : g z = F z := by
    have hzstar : (star z : 𝓞 (E)).val = zf⁻¹ := by
      exact IsCMField.complexConj_torsion _ ⟨(hz.isUnit (NeZero.ne N)).unit,
        (hz.isUnit_unit (NeZero.ne N)).isOfFinOrder (NeZero.ne N)⟩
    have hσz : RingOfIntegers.mapRingHom σ.toRingHom (star z) = z ^ p ^ e := by
      apply RingOfIntegers.coe_injective
      change σ (star z).val = zf ^ p ^ e
      rw [hzstar, map_inv₀]
      change (σ zf)⁻¹ = _
      rw [hσ, zpow_neg, inv_inv, ← Int.natCast_pow, zpow_natCast]
    change f (RingOfIntegers.mapRingHom σ.toRingHom (star z)) = f z ^ p ^ e
    rw [hσz, map_pow]
  change g a = F a
  have ha : a ∈ Algebra.adjoin ℤ ((j '' {c₀ d}) ∪ {z} : Set (𝓞 (E))) := by
    apply (Algebra.adjoin_eq_adjoin_union ℤ _ _ (different_eq_span_and_adjoin_c₀ d).2).le
    rw [integers_generated hNd hz]
    trivial
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨_, rfl, rfl⟩ | hx
    · exact hc
    · simpa [Set.mem_singleton_iff.1 hx] using hzmap
  | algebraMap n => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | mul x y _ _ hx hy => simp [hx, hy]

end InertCyclotomicFrobenius
