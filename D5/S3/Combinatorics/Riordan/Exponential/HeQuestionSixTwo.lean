/- GID: D5/S3/Combinatorics/Riordan/Exponential/HeQuestionSixTwo
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Riordan/Exponential/HeQuestionSixTwo
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite-order classes and finite embeddings for He's exponential multiple Riordan group. -/

import D5.S3.Combinatorics.Riordan.Exponential.ExponentialArrays
import D5.S3.Combinatorics.Riordan.Exponential.FiniteGroupEmbedding
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.TransferInstance

section

set_option autoImplicit false

namespace RiordanAverage.Coordinates

variable {ℓ : ℕ}

/-- Averaging over the cyclic subgroup gives a conjugator with trivial parameters. -/
private theorem finiteOrder_diagonal_normal_form (x : Coordinates ℓ) (hx : IsOfFinOrder x) :
    ∃ c : Coordinates ℓ, parameters c = 1 ∧
      MulAut.conj c x = diagonal (parameters x) := by
  let K := Subgroup.zpowers x
  let : Finite K := hx.finite_zpowers
  obtain ⟨c, hc, h⟩ := exists_conjugator K.subtype
  refine ⟨c⁻¹, by simp [hc], ?_⟩
  simpa only [MulAut.conj_apply, inv_inv, Subgroup.subtype_apply]
    using h ⟨x, Subgroup.mem_zpowers x⟩

/-- Within a finite-order class, the unique diagonal tuple is the parameter tuple. -/
private theorem isConj_diagonal_iff (x : Coordinates ℓ) (hx : IsOfFinOrder x)
    (u : Fin (ℓ + 1) → Units ℂ) :
    IsConj x (diagonal u) ↔ parameters x = u := by
  constructor
  · intro h
    simpa only [parameters_diagonal] using isConj_iff_eq.mp (parameters.map_isConj h)
  · rintro rfl
    obtain ⟨c, _, hc⟩ := finiteOrder_diagonal_normal_form x hx
    exact isConj_iff.mpr ⟨c, hc⟩
private theorem finiteOrder_isConj_iff_parameters (x y : Coordinates ℓ)
    (hx : IsOfFinOrder x) (hy : IsOfFinOrder y) :
    IsConj x y ↔ parameters x = parameters y := by
  constructor
  · intro h
    exact isConj_iff_eq.mp (parameters.map_isConj h)
  · intro h
    exact ((isConj_diagonal_iff x hx _).mpr h).trans
      (((isConj_diagonal_iff y hy _).mpr rfl).symm)
/-- The parameter homomorphism preserves the order of each finite-order element. -/
private theorem orderOf_eq_orderOf_parameters (x : Coordinates ℓ) (hx : IsOfFinOrder x) :
    orderOf x = orderOf (parameters x) := by
  obtain ⟨c, _, hc⟩ := finiteOrder_diagonal_normal_form x hx
  calc
    orderOf x = orderOf (MulAut.conj c x) := ((MulAut.conj c).orderOf_eq x).symm
    _ = orderOf (diagonal (parameters x)) := congrArg orderOf hc
    _ = orderOf (parameters x) := orderOf_injective diagonal diagonal_injective _

/-- The order is the least common multiple of the common slope and block constant orders. -/
private theorem finiteOrder_orderOf_eq_lcm (x : Coordinates ℓ) (hx : IsOfFinOrder x) :
    orderOf x = Finset.univ.lcm (fun i => orderOf (parameters x i)) :=
  (orderOf_eq_orderOf_parameters x hx).trans (Pi.orderOf (parameters x))

private theorem isOfFinOrder_diagonal_iff (u : Fin (ℓ + 1) → Units ℂ) :
    IsOfFinOrder (diagonal u) ↔ ∀ i, IsOfFinOrder (u i) := by
  simp only [← orderOf_pos_iff, orderOf_injective diagonal diagonal_injective,
    Pi.orderOf u, Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff,
    Finset.mem_univ, true_implies]
/-- Finite embeddability is equivalent to commutativity and the generator bound. -/
private theorem exists_embedding_iff_commutative_and_rank_le {H : Type*} [Group H] [Finite H] :
    (∃ f : H →* Coordinates ℓ, Function.Injective f) ↔
      (∀ a b : H, a * b = b * a) ∧ Group.rank H ≤ ℓ + 1 := by
  rw [exists_embedding_iff_parameters]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun a b => hf ?_, RiordanEmbedding.rank_le_of_embedding (ℓ + 1) f hf⟩
    rw [map_mul, map_mul, mul_comm]
  · rintro ⟨hcomm, hr⟩
    let : CommGroup H := { (inferInstance : Group H) with mul_comm := hcomm }
    exact RiordanEmbedding.exists_embedding_of_rank_le hr
end RiordanAverage.Coordinates

end

open PowerSeries
open RiordanInterleave

namespace RiordanPaper

open RiordanAverage (Coordinates)

variable {ℓ : ℕ} [NeZero ℓ]

/-- Slot zero is the common substitution slope. The other slots are the
constant coefficients of the multipliers in residue order. -/
noncomputable def parameters : ExponentialRaw ℓ →* (Fin (ℓ + 1) → Units ℂ) :=
  Coordinates.parameters.comp ExponentialRaw.coordinatesEquiv.symm.toMonoidHom

/-- The array with compressed symbols `(cᵣ, ω X)` in residue `r`. -/
noncomputable def diagonal : (Fin (ℓ + 1) → Units ℂ) →* ExponentialRaw ℓ :=
  ExponentialRaw.coordinatesEquiv.toMonoidHom.comp Coordinates.diagonal

private theorem weighted_diagonal_entry (w : ℕ → ℂ) (hw : ∀ n, w n ≠ 0)
    (a b : ℂ) (n k : ℕ) :
    RiordanWeighted.entry w (C a) (b • X) n k =
      if n = k then a * b ^ k else 0 := by
  rw [RiordanWeighted.entry, smul_eq_C_mul, mul_pow, ← map_pow, ← mul_assoc,
    ← map_mul, coeff_C_mul_X_pow]
  split_ifs with h
  · subst n
    rw [div_self (hw k), one_mul]
  · rw [mul_zero]

private theorem compress_diagonal (u : Fin (ℓ + 1) → Units ℂ) (r : Fin ℓ) (n k : ℕ) :
    compress (diagonal u : ExponentialRaw ℓ).val r n k =
      if n = k then (u r.succ : ℂ) * (u 0 : ℂ) ^ k else 0 := by
  change compress (encode (Coordinates.diagonal u)) r n k = _
  rw [compress_encode, Coordinates.multiplier_diagonal, Coordinates.substitution_diagonal]
  exact weighted_diagonal_entry (weight r) (weight_ne_zero r) _ _ n k

private theorem diagonal_entries (u : Fin (ℓ + 1) → Units ℂ) (n k : ℕ) :
    (diagonal u : ExponentialRaw ℓ).val n k =
      if n = k then (u (residue (ℓ := ℓ) n).succ : ℂ) * (u 0 : ℂ) ^ (n / ℓ) else 0 := by
  by_cases hnk : n = k
  · subst k
    have h := compress_diagonal u (residue (ℓ := ℓ) n) (n / ℓ) (n / ℓ)
    simpa only [compress, index_residue, ite_eq_left rfl] using h
  · rw [ite_eq_right hnk]
    by_cases hr : residue (ℓ := ℓ) n = residue k
    · have hdiv : n / ℓ ≠ k / ℓ := by
        intro h
        apply hnk
        calc
          n = index (residue (ℓ := ℓ) n) (n / ℓ) := (index_residue n).symm
          _ = index (residue (ℓ := ℓ) k) (k / ℓ) := by rw [hr, h]
          _ = k := index_residue k
      have h := compress_diagonal u (residue (ℓ := ℓ) n) (n / ℓ) (k / ℓ)
      rw [compress, index_residue, hr, index_residue, ite_eq_right hdiv] at h
      exact h
    · have hperiod : Periodic ℓ (diagonal u : ExponentialRaw ℓ).val :=
        encode_periodic (Coordinates.diagonal u)
      exact hperiod (fun he => hr (Fin.ext he))

@[simp] private theorem parameters_diagonal (u : Fin (ℓ + 1) → Units ℂ) :
    parameters (diagonal u) = u := by
  change Coordinates.parameters
    (ExponentialRaw.toCoordinates (ExponentialRaw.ofCoordinates (Coordinates.diagonal u))) = u
  rw [ExponentialRaw.toCoordinates_ofCoordinates, Coordinates.parameters_diagonal]
private theorem map_isConj_iff {A B : Type*} [Group A] [Group B]
    (e : A ≃* B) (x y : A) : IsConj (e x) (e y) ↔ IsConj x y :=
  ⟨fun h => by simpa using e.symm.toMonoidHom.map_isConj h,
    e.toMonoidHom.map_isConj⟩

private theorem exists_raw_conjugator {H : Type*} [Group H] [Finite H]
    (f : H →* ExponentialRaw ℓ) :
    ∃ C : ExponentialRaw ℓ, parameters C = 1 ∧
      ∀ a : H, C⁻¹ * f a * C = diagonal (parameters (f a)) := by
  let e : Coordinates ℓ ≃* ExponentialRaw ℓ := ExponentialRaw.coordinatesEquiv
  obtain ⟨c, hc, h⟩ := Coordinates.exists_conjugator (e.symm.toMonoidHom.comp f)
  refine ⟨e c, ?_, fun a => ?_⟩
  · change Coordinates.parameters (e.symm (e c)) = 1
    simpa using hc
  · change (e c)⁻¹ * f a * e c =
        e (Coordinates.diagonal (Coordinates.parameters (e.symm (f a))))
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_mul, map_inv,
      e.apply_symm_apply] using congrArg e (h a)

private theorem finite_subgroup_simultaneous_diagonalization (K : Subgroup (ExponentialRaw ℓ))
    [Finite K] :
    ∃ C : ExponentialRaw ℓ, parameters C = 1 ∧
      ∀ D : K, C⁻¹ * D.val * C = diagonal (parameters D.val) :=
  exists_raw_conjugator K.subtype

private theorem isConj_diagonal_iff (D : ExponentialRaw ℓ) (hD : IsOfFinOrder D)
    (u : Fin (ℓ + 1) → Units ℂ) : IsConj D (diagonal u) ↔ parameters D = u := by
  let e : ExponentialRaw ℓ ≃* Coordinates ℓ := ExponentialRaw.coordinatesEquiv.symm
  have h : IsOfFinOrder (e D) := by
    rw [← orderOf_pos_iff, e.orderOf_eq]
    exact hD.orderOf_pos
  have he : e (diagonal u) = Coordinates.diagonal u :=
    e.apply_symm_apply _
  rw [← map_isConj_iff e, he]
  exact RiordanAverage.Coordinates.isConj_diagonal_iff _ h u
private theorem finiteOrder_orderOf_eq_lcm (D : ExponentialRaw ℓ) (hD : IsOfFinOrder D) :
    orderOf D = Finset.univ.lcm (fun i => orderOf (parameters D i)) := by
  let e : ExponentialRaw ℓ ≃* Coordinates ℓ := ExponentialRaw.coordinatesEquiv.symm
  have h : IsOfFinOrder (e D) := by
    rw [← orderOf_pos_iff, e.orderOf_eq]
    exact hD.orderOf_pos
  exact (e.orderOf_eq D).symm.trans (RiordanAverage.Coordinates.finiteOrder_orderOf_eq_lcm _ h)

private theorem isOfFinOrder_diagonal_iff (u : Fin (ℓ + 1) → Units ℂ) :
    IsOfFinOrder (diagonal u) ↔ ∀ i, IsOfFinOrder (u i) := by
  let e : Coordinates ℓ ≃* ExponentialRaw ℓ := ExponentialRaw.coordinatesEquiv
  rw [show diagonal u = e (Coordinates.diagonal u) from rfl, ← orderOf_pos_iff,
    e.orderOf_eq, orderOf_pos_iff, RiordanAverage.Coordinates.isOfFinOrder_diagonal_iff]

private theorem exists_embedding_iff {H : Type*} [Group H] [Finite H] :
    (∃ f : H →* ExponentialRaw ℓ, Function.Injective f) ↔
      (∀ a b : H, a * b = b * a) ∧ Group.rank H ≤ ℓ + 1 := by
  let e : Coordinates ℓ ≃* ExponentialRaw ℓ := ExponentialRaw.coordinatesEquiv
  rw [← RiordanAverage.Coordinates.exists_embedding_iff_commutative_and_rank_le (ℓ := ℓ)]
  exact ⟨fun ⟨f, hf⟩ => ⟨e.symm.toMonoidHom.comp f, e.symm.injective.comp hf⟩,
    fun ⟨f, hf⟩ => ⟨e.toMonoidHom.comp f, e.injective.comp hf⟩⟩

/-- The raw matrix representative and exact order for each finite-order conjugacy class. -/
private theorem finiteOrder_normal_form (D : ExponentialRaw ℓ) (hD : IsOfFinOrder D) :
    (∃! u : Fin (ℓ + 1) → Units ℂ, IsConj D (diagonal u)) ∧
    (∀ i, IsOfFinOrder (parameters D i)) ∧
    orderOf D = Finset.univ.lcm (fun i => orderOf (parameters D i)) := by
  have h := (isConj_diagonal_iff D hD _).mpr rfl
  refine ⟨⟨parameters D, h, fun u hu => ((isConj_diagonal_iff D hD u).mp hu).symm⟩,
    (isOfFinOrder_diagonal_iff _).mp ?_, finiteOrder_orderOf_eq_lcm D hD⟩
  exact h.isOfFinOrder hD

/-- The generalized Riordan symbols of one residue, with substitution composition reversed
relative to matrix multiplication. -/
private noncomputable def blockCoordinates (r : Fin ℓ) : Coordinates ℓ →* Coordinates 1 where
  toFun x := ⟨x.substitution, fun _ => x.multiplier r, x.substitution_zero,
    x.substitution_linear, fun _ => x.multiplier_unit r⟩
  map_one' := Coordinates.ext rfl rfl
  map_mul' _ _ := Coordinates.ext rfl rfl

private noncomputable def compressionEntries (r : Fin ℓ) (x : Coordinates 1) : Raw ℂ :=
  RiordanWeighted.entry (weight r) (x.multiplier 0) x.substitution

omit [NeZero ℓ] in
private theorem compressionEntries_injective (r : Fin ℓ) :
    Function.Injective (compressionEntries r) := by
  intro x y h
  have hxy := RiordanWeighted.entry_injective (weight r) (weight_ne_zero r)
    (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr (x.multiplier_unit 0))) h
  apply Coordinates.ext hxy.2
  funext i
  rw [Subsingleton.elim i 0]
  exact hxy.1

/-- The actual matrices of the generalized Riordan group with weights `(ℓn+r)!`. -/
def Compression (r : Fin ℓ) := Set.range (compressionEntries r)

private noncomputable def compressionEquiv (r : Fin ℓ) : Coordinates 1 ≃ Compression r :=
  Equiv.ofInjective (compressionEntries r) (compressionEntries_injective r)

noncomputable instance (r : Fin ℓ) : Group (Compression r) :=
  (compressionEquiv r).symm.group

/-- The generalized Riordan group has ordinary matrix multiplication. -/
private noncomputable def compressionMulEquiv (r : Fin ℓ) : Coordinates 1 ≃* Compression r :=
  { compressionEquiv r with
    map_mul' x y := by
      change compressionEquiv r (x * y) =
        compressionEquiv r ((compressionEquiv r).symm (compressionEquiv r x) *
          (compressionEquiv r).symm (compressionEquiv r y))
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] }
/-- Compression of a multiple array as a homomorphism of raw matrix groups. -/
noncomputable def compression (r : Fin ℓ) : ExponentialRaw ℓ →* Compression r :=
  (compressionMulEquiv r).toMonoidHom.comp
    ((blockCoordinates r).comp ExponentialRaw.coordinatesEquiv.symm.toMonoidHom)
noncomputable def compressionParameters (r : Fin ℓ) : Compression r →* (Fin 2 → Units ℂ) :=
  Coordinates.parameters.comp (compressionMulEquiv r).symm.toMonoidHom

private noncomputable def compressionDiagonal (r : Fin ℓ) (u : Fin 2 → Units ℂ) :
    Compression r := compressionMulEquiv r (Coordinates.diagonal u)
omit [NeZero ℓ] in
private theorem compressionDiagonal_finite_iff (r : Fin ℓ) (u : Fin 2 → Units ℂ) :
    IsOfFinOrder (compressionDiagonal r u) ↔ ∀ i, IsOfFinOrder (u i) := by
  rw [compressionDiagonal, ← orderOf_pos_iff, (compressionMulEquiv r).orderOf_eq,
    orderOf_pos_iff, RiordanAverage.Coordinates.isOfFinOrder_diagonal_iff]

omit [NeZero ℓ] in
private theorem compression_finiteOrder_isConj_iff (r : Fin ℓ) (B C : Compression r)
    (hB : IsOfFinOrder B) (hC : IsOfFinOrder C) :
    IsConj B C ↔ compressionParameters r B = compressionParameters r C := by
  let e := (compressionMulEquiv r).symm
  have hB' := e.toMonoidHom.isOfFinOrder hB
  have hC' := e.toMonoidHom.isOfFinOrder hC
  rw [← map_isConj_iff e]
  exact RiordanAverage.Coordinates.finiteOrder_isConj_iff_parameters _ _ hB' hC'

omit [NeZero ℓ] in
private theorem compression_finiteOrder_normal_form (r : Fin ℓ) (B : Compression r)
    (hB : IsOfFinOrder B) :
    IsConj B (compressionDiagonal r (compressionParameters r B)) ∧
      (∀ i, IsOfFinOrder (compressionParameters r B i)) := by
  let e := (compressionMulEquiv r).symm
  have h := (RiordanAverage.Coordinates.isConj_diagonal_iff (e B) (e.toMonoidHom.isOfFinOrder hB) _).mpr rfl
  have hc : IsConj B (compressionDiagonal r (compressionParameters r B)) := by
    change IsConj B (e.symm (Coordinates.diagonal (Coordinates.parameters (e B))))
    simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
      e.symm.toMonoidHom.map_isConj h
  exact ⟨hc, (compressionDiagonal_finite_iff _ _).mp (hc.isOfFinOrder hB)⟩

private theorem compressionParameters_apply (r : Fin ℓ) (D : ExponentialRaw ℓ) :
    compressionParameters r (compression r D) =
      Fin.cases (parameters D 0) (fun _ => parameters D r.succ) := by
  change Coordinates.parameters
    ((compressionMulEquiv r).symm (compressionMulEquiv r (blockCoordinates r D.toCoordinates))) = _
  rw [MulEquiv.symm_apply_apply]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · apply Units.ext
    simp only [Fin.cases_zero, Coordinates.parameters_zero]
    rfl
  · apply Units.ext
    simp only [Fin.cases_succ, Coordinates.parameters_succ]
    rfl

/-- A tuple of finite-order compression classes comes from one multiple array exactly when
the slopes agree. The multiplier constants remain indexed by residue. -/
private theorem finiteOrder_compression_classes_iff (B : ∀ r : Fin ℓ, Compression r)
    (hB : ∀ r, IsOfFinOrder (B r)) :
    (∃ D : ExponentialRaw ℓ, IsOfFinOrder D ∧ ∀ r, IsConj (compression r D) (B r)) ↔
      ∃ ω : Units ℂ, ∀ r, compressionParameters r (B r) 0 = ω := by
  constructor
  · rintro ⟨D, hD, h⟩
    refine ⟨parameters D 0, fun r => ?_⟩
    have he := (compression_finiteOrder_isConj_iff r _ _
      ((compression r).isOfFinOrder hD) (hB r)).mp (h r)
    simpa only [compressionParameters_apply, Fin.cases_zero] using (congrFun he 0).symm
  · rintro ⟨ω, hω⟩
    let u : Fin (ℓ + 1) → Units ℂ :=
      Fin.cases ω (fun r => compressionParameters r (B r) 1)
    have hu : ∀ i, IsOfFinOrder (u i) := by
      intro i
      refine Fin.cases ?_ (fun r => ?_) i
      · change IsOfFinOrder ω
        rw [← hω 0]
        exact (compression_finiteOrder_normal_form 0 (B 0) (hB 0)).2 0
      · exact (compression_finiteOrder_normal_form r (B r) (hB r)).2 1
    have hD := (isOfFinOrder_diagonal_iff u).mpr hu
    refine ⟨diagonal u, hD, fun r => ?_⟩
    apply (compression_finiteOrder_isConj_iff r _ _
      ((compression r).isOfFinOrder hD) (hB r)).mpr
    rw [compressionParameters_apply, parameters_diagonal]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (hω r).symm
    · rw [show j = 0 from Subsingleton.elim j 0]
      rfl
/-- He, arXiv:2611.17748v1, Question 6.2, for the raw exponential matrix group.
The statement also holds for one residue. -/
theorem question6_2 :
    (∀ (K : Subgroup (ExponentialRaw ℓ)) [Finite K],
      ∃ C : ExponentialRaw ℓ, parameters C = 1 ∧ ∀ (D : K) (n k : ℕ),
        (C⁻¹ * D.val * C).val n k =
          if n = k then (parameters D.val (residue (ℓ := ℓ) n).succ : ℂ) *
            (parameters D.val 0 : ℂ) ^ (n / ℓ) else 0) ∧
    (∀ D : ExponentialRaw ℓ, IsOfFinOrder D →
      (∃! u : Fin (ℓ + 1) → Units ℂ, IsConj D (diagonal u)) ∧
      (∀ i, IsOfFinOrder (parameters D i)) ∧
      orderOf D = Finset.univ.lcm (fun i => orderOf (parameters D i))) ∧
    (∀ u : Fin (ℓ + 1) → Units ℂ, IsOfFinOrder (diagonal u : ExponentialRaw ℓ) ↔
      ∀ i, IsOfFinOrder (u i)) ∧
    (∀ (B : ∀ r : Fin ℓ, Compression r), (∀ r, IsOfFinOrder (B r)) →
      ((∃ D : ExponentialRaw ℓ, IsOfFinOrder D ∧ ∀ r, IsConj (compression r D) (B r)) ↔
        ∃ ω : Units ℂ, ∀ r, compressionParameters r (B r) 0 = ω)) ∧
    (∀ (H : Type*) [Group H] [Finite H],
      (∃ f : H →* ExponentialRaw ℓ, Function.Injective f) ↔
        (∀ a b : H, a * b = b * a) ∧ Group.rank H ≤ ℓ + 1) := by
  refine ⟨?_, finiteOrder_normal_form, isOfFinOrder_diagonal_iff,
    finiteOrder_compression_classes_iff, fun H _ _ => exists_embedding_iff (H := H)⟩
  intro K _
  obtain ⟨C, hC, h⟩ := finite_subgroup_simultaneous_diagonalization K
  refine ⟨C, hC, fun D n k => ?_⟩
  rw [h D, diagonal_entries]
end RiordanPaper
