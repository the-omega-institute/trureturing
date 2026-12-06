/- GID: D5/S3/Combinatorics/MarkedBinaryFlows/CodeCut
   generality: G
   mirror-B: D5/B/S3/Combinatorics/MarkedBinaryFlows/CodeCut
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rational flattening rank for the raw two-replica signed table of any finite binary linear code. -/

module

public import D5.S3.Combinatorics.MarkedBinaryFlows.CutRank

public section

/-!
# Signed cut rank of a binary code

The quotient by the two supported subcodes determines the matching blocks.
Inside a block, the only two-sided exponent is the cross pairing between
opposite replicas of the supported subcodes.
-/

namespace D5.Combinatorics.SignedCutRank
namespace CodeCut

variable {A C : Type*} [AddCommGroup A] [Module F₂ A]
    [AddCommGroup C] [Module F₂ C]
variable (L : Submodule F₂ (A × C))

/-- Projection of a codeword to its left coordinate. -/
def leftProj : L →ₗ[F₂] A := (LinearMap.fst F₂ A C).comp L.subtype

/-- Projection of a codeword to its right coordinate. -/
def rightProj : L →ₗ[F₂] C := (LinearMap.snd F₂ A C).comp L.subtype

/-- The codewords supported on the left. -/
abbrev LA : Submodule F₂ L := (rightProj L).ker

/-- The codewords supported on the right. -/
abbrev LC : Submodule F₂ L := (leftProj L).ker

@[local simp] private lemma leftProj_apply (p : L) : leftProj L p = p.val.1 := rfl
@[local simp] private lemma rightProj_apply (p : L) : rightProj L p = p.val.2 := rfl

@[local simp] private lemma leftProj_right (v : LC L) : leftProj L v.val = 0 := v.property
@[local simp] private lemma rightProj_left (u : LA L) : rightProj L u.val = 0 := u.property

private theorem supported_disjoint : Disjoint (LA L) (LC L) := by
  apply Submodule.disjoint_def.mpr
  intro p hpA hpC
  exact Subtype.ext (Prod.ext (LinearMap.mem_ker.mp hpC) (LinearMap.mem_ker.mp hpA))

/-- The common quotient left after shortening on either side. -/
abbrev D := L ⧸ (LA L ⊔ LC L)

/-- A linear section of the common quotient, chosen from its surjectivity. -/
noncomputable def sectionMap : D L →ₗ[F₂] L :=
  (((LA L ⊔ LC L).mkQ).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (LA L ⊔ LC L).mkQ_surjective)).choose

@[simp] theorem quotient_section (d : D L) :
    (LA L ⊔ LC L).mkQ (sectionMap L d) = d :=
  LinearMap.congr_fun
    (((LA L ⊔ LC L).mkQ).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (LA L ⊔ LC L).mkQ_surjective)).choose_spec d

private lemma mkQ_eq_zero_of_mem {E : Type*} [AddCommGroup E] [Module F₂ E]
    {S : Submodule F₂ E} {p : E} (hp : p ∈ S) : S.mkQ p = 0 := by
  apply LinearMap.mem_ker.mp
  rwa [Submodule.ker_mkQ]

/-- Every codeword consists of a quotient lift and two supported words. -/
private theorem exists_decomposition (p : L) :
    ∃ (d : D L) (u : LA L) (v : LC L), p = sectionMap L d + u.val + v.val := by
  let d := (LA L ⊔ LC L).mkQ p
  have hm : p - sectionMap L d ∈ LA L ⊔ LC L := by
    have hzero : (LA L ⊔ LC L).mkQ (p - sectionMap L d) = 0 := by
      rw [map_sub, quotient_section]
      exact sub_self d
    simpa only [Submodule.ker_mkQ] using LinearMap.mem_ker.mpr hzero
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hm
  refine ⟨d, ⟨u, hu⟩, ⟨v, hv⟩, ?_⟩
  change p = sectionMap L d + u + v
  rw [add_assoc, huv]
  abel

/-- The left-to-right cross pairing, induced by the given form on the code. -/
def cross (Q : LinearMap.BilinForm F₂ L) : LA L →ₗ[F₂] LC L →ₗ[F₂] F₂ :=
  (LinearMap.comp Q (LA L).subtype).compl₂ (LC L).subtype

@[local simp] private lemma cross_apply (Q : LinearMap.BilinForm F₂ L) (u : LA L) (v : LC L) :
    cross L Q u v = Q u.val v.val := rfl

/-- The exponent of the original sign on two codewords. -/
def exponent (Q : LinearMap.BilinForm F₂ L) (p q : L) : F₂ :=
  Q p p + Q q q + Q p q

/-- The raw matrix, with zero entries where either replica is outside the code. -/
noncomputable def rawMatrix (Q : LinearMap.BilinForm F₂ L) :
    Matrix (A × A) (C × C) ℚ := by
  classical
  exact fun a c =>
    if hp : (a.1, c.1) ∈ L then
      if hq : (a.2, c.2) ∈ L then
        sign (exponent L Q ⟨(a.1, c.1), hp⟩ ⟨(a.2, c.2), hq⟩)
      else 0
    else 0

private theorem finrank_quotient [Finite A] [Finite C] :
    Module.finrank F₂ (D L) =
      Module.finrank F₂ L - Module.finrank F₂ (LA L) - Module.finrank F₂ (LC L) := by
  let : Module.Finite F₂ L := Module.Finite.of_finite
  have h := (LA L ⊔ LC L).finrank_quotient_add_finrank
  have hsupports := Submodule.finrank_sup_add_finrank_inf_eq (LA L) (LC L)
  rw [(supported_disjoint L).eq_bot, finrank_bot, add_zero] at hsupports
  change Module.finrank F₂ (D L) + Module.finrank F₂ ↥(LA L ⊔ LC L) = _ at h
  rw [Nat.sub_sub, ← hsupports, ← h, Nat.add_sub_cancel]

private lemma side_injective {E W : Type*} [AddCommGroup E] [Module F₂ E]
    [AddCommGroup W] [Module F₂ W] (f : E →ₗ[F₂] W) {S U : Submodule F₂ E}
    (hker : f.ker ≤ S) (hU : U ≤ S) (hd : Disjoint U f.ker)
    {s : (E ⧸ S) →ₗ[F₂] E} (hs : ∀ d, S.mkQ (s d) = d) :
    Function.Injective (fun i : (E ⧸ S) × U => f (s i.1 + i.2.val)) := by
  rintro ⟨d, u⟩ ⟨e, v⟩ h
  change f (s d + u.val) = f (s e + v.val) at h
  have hk : (s d + u.val) - (s e + v.val) ∈ f.ker := by
    rw [LinearMap.mem_ker, map_sub, h, sub_self]
  have hq := mkQ_eq_zero_of_mem (hker hk)
  rw [map_sub, map_add, map_add, hs, hs, mkQ_eq_zero_of_mem (hU u.property),
    mkQ_eq_zero_of_mem (hU v.property), add_zero, add_zero] at hq
  have hde := sub_eq_zero.mp hq
  subst e
  have hf : f u.val = f v.val := by
    simpa only [map_add, add_right_inj] using h
  have hv : u.val - v.val ∈ f.ker := by
    rw [LinearMap.mem_ker, map_sub, hf, sub_self]
  have huv := Submodule.disjoint_def.mp hd _ (U.sub_mem u.property v.property) hv
  exact Prod.ext rfl (Subtype.ext (sub_eq_zero.mp huv))

private noncomputable def leftCoord (i : D L × LA L) : A :=
  leftProj L (sectionMap L i.1 + i.2.val)

private noncomputable def rightCoord (j : D L × LC L) : C :=
  rightProj L (sectionMap L j.1 + j.2.val)

private lemma leftCoord_injective : Function.Injective (leftCoord L) :=
  side_injective (leftProj L) le_sup_right le_sup_left (supported_disjoint L)
    (quotient_section L)

private lemma rightCoord_injective : Function.Injective (rightCoord L) :=
  side_injective (rightProj L) le_sup_left le_sup_right (supported_disjoint L).symm
    (quotient_section L)

private def replicaEncode {E U W : Type*} (f : E × U → W)
    (i : (E × E) × (U × U)) : W × W :=
  (f (i.1.1, i.2.1), f (i.1.2, i.2.2))

private lemma replicaEncode_injective {E U W : Type*} {f : E × U → W}
    (hf : Function.Injective f) : Function.Injective (replicaEncode f) := by
  intro i j h
  have h₁ := hf (congrArg Prod.fst h)
  have h₂ := hf (congrArg Prod.snd h)
  apply Prod.ext
  · exact Prod.ext (congrArg (fun p : E × U => p.1) h₁)
      (congrArg (fun p : E × U => p.1) h₂)
  · exact Prod.ext (congrArg (fun p : E × U => p.2) h₁)
      (congrArg (fun p : E × U => p.2) h₂)

/-- Realize a row state by its two original left coordinates. -/
noncomputable def rowEncode : ((D L × D L) × (LA L × LA L)) → A × A :=
  replicaEncode (leftCoord L)

/-- Realize a column state by its two original right coordinates. -/
noncomputable def colEncode : ((D L × D L) × (LC L × LC L)) → C × C :=
  replicaEncode (rightCoord L)

private noncomputable def partialInverse {I W : Type*} (f : I → W) (w : W) :
    Option I := by
  classical
  exact if h : ∃ i, f i = w then some h.choose else none

private lemma partialInverse_eq_some_iff {I W : Type*} {f : I → W}
    (hf : Function.Injective f) {i : I} {w : W} :
    partialInverse f w = some i ↔ f i = w := by
  classical
  unfold partialInverse
  split
  · rename_i h
    exact ⟨fun hi => (congrArg f (Option.some.inj hi)).symm.trans h.choose_spec,
      fun hi => congrArg some (hf (h.choose_spec.trans hi.symm))⟩
  · rename_i h
    constructor
    · intro hi
      cases hi
    · intro hi
      exact (h ⟨i, hi⟩).elim

/-- Decode a raw row in the image of the row encoder, leaving other rows empty. -/
noncomputable def rowDecode : A × A → Option ((D L × D L) × (LA L × LA L)) :=
  partialInverse (rowEncode L)

/-- Decode a raw column in the image of the column encoder. -/
noncomputable def colDecode : C × C → Option ((D L × D L) × (LC L × LC L)) :=
  partialInverse (colEncode L)

private theorem rowDecode_eq_some_iff {a : A × A} {i : (D L × D L) × (LA L × LA L)} :
    rowDecode L a = some i ↔ rowEncode L i = a :=
  partialInverse_eq_some_iff (replicaEncode_injective (leftCoord_injective L))

private theorem colDecode_eq_some_iff {c : C × C} {j : (D L × D L) × (LC L × LC L)} :
    colDecode L c = some j ↔ colEncode L j = c :=
  partialInverse_eq_some_iff (replicaEncode_injective (rightCoord_injective L))

@[simp] theorem rowDecode_rowEncode (i : (D L × D L) × (LA L × LA L)) :
    rowDecode L (rowEncode L i) = some i := (rowDecode_eq_some_iff L).mpr rfl

@[simp] theorem colDecode_colEncode (j : (D L × D L) × (LC L × LC L)) :
    colDecode L (colEncode L j) = some j := (colDecode_eq_some_iff L).mpr rfl

private lemma stitch_left (d : D L) (u : LA L) (v : LC L) :
    leftProj L (sectionMap L d + u.val + v.val) = leftCoord L (d, u) := by
  rw [map_add, leftProj_right, add_zero]
  rfl

private lemma stitch_right (d : D L) (u : LA L) (v : LC L) :
    rightProj L (sectionMap L d + u.val + v.val) = rightCoord L (d, v) := by
  rw [map_add, map_add, rightProj_left, add_zero]
  rfl

private lemma stitch_val (d : D L) (u : LA L) (v : LC L) :
    (sectionMap L d + u.val + v.val).val = (leftCoord L (d, u), rightCoord L (d, v)) :=
  Prod.ext (stitch_left L d u v) (stitch_right L d u v)

/-- Both raw replicas belong to the code exactly when both decoders succeed
and return the same pair of quotient labels. -/
private theorem support_iff (a : A × A) (c : C × C) :
    ((a.1, c.1) ∈ L ∧ (a.2, c.2) ∈ L) ↔
      ∃ i j, rowDecode L a = some i ∧ colDecode L c = some j ∧ i.1 = j.1 := by
  constructor
  · rintro ⟨hp, hq⟩
    obtain ⟨d₁, u₁, v₁, h₁⟩ := exists_decomposition L ⟨(a.1, c.1), hp⟩
    obtain ⟨d₂, u₂, v₂, h₂⟩ := exists_decomposition L ⟨(a.2, c.2), hq⟩
    refine ⟨((d₁, d₂), (u₁, u₂)), ((d₁, d₂), (v₁, v₂)), ?_, ?_, rfl⟩
    · apply (rowDecode_eq_some_iff L).mpr
      exact Prod.ext ((stitch_left L d₁ u₁ v₁).symm.trans
        (congrArg (leftProj L) h₁.symm)) ((stitch_left L d₂ u₂ v₂).symm.trans
        (congrArg (leftProj L) h₂.symm))
    · apply (colDecode_eq_some_iff L).mpr
      exact Prod.ext ((stitch_right L d₁ u₁ v₁).symm.trans
        (congrArg (rightProj L) h₁.symm)) ((stitch_right L d₂ u₂ v₂).symm.trans
        (congrArg (rightProj L) h₂.symm))
  · rintro ⟨⟨d, u⟩, ⟨e, v⟩, ha, hc, hde⟩
    change d = e at hde
    subst e
    rw [← (rowDecode_eq_some_iff L).mp ha, ← (colDecode_eq_some_iff L).mp hc]
    change (leftCoord L (d.1, u.1), rightCoord L (d.1, v.1)) ∈ L ∧
      (leftCoord L (d.2, u.2), rightCoord L (d.2, v.2)) ∈ L
    rw [← stitch_val, ← stitch_val]
    exact ⟨Subtype.property _, Subtype.property _⟩

private lemma add_self_bit (a : F₂) : a + a = 0 := by
  rw [← two_mul, show (2 : F₂) = 0 by decide, zero_mul]

section Signs

variable (Q : LinearMap.BilinForm F₂ L)

private def pairExponent (p : L × L) : F₂ := exponent L Q p.1 p.2

private def offDiagonal (x y : L × L) : F₂ := Q x.1 y.2 + Q x.2 y.1

private lemma diagonal_add (hQ : Q.IsSymm) (p q : L) :
    Q (p + q) (p + q) = Q p p + Q q q := by
  simp only [map_add, LinearMap.add_apply]
  rw [hQ.eq q p]
  calc
    _ = (Q p p + Q q q) + (Q p q + Q p q) := by abel
    _ = _ := by rw [add_self_bit, add_zero]

private lemma pairExponent_add (hQ : Q.IsSymm) (x y : L × L) :
    pairExponent L Q (x + y) =
      pairExponent L Q x + pairExponent L Q y + offDiagonal L Q x y := by
  simp only [pairExponent, exponent, offDiagonal, Prod.fst_add, Prod.snd_add,
    diagonal_add L Q hQ]
  simp only [map_add, LinearMap.add_apply]
  rw [hQ.eq y.1 x.2]
  abel

private lemma offDiagonal_add_left (z x y : L × L) :
    offDiagonal L Q (z + x) y = offDiagonal L Q z y + offDiagonal L Q x y := by
  simp only [offDiagonal, Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
  abel

private lemma pairExponent_gauge (hQ : Q.IsSymm) (z x y : L × L) :
    pairExponent L Q (z + x + y) =
      pairExponent L Q (z + x) + (pairExponent L Q (z + y) + pairExponent L Q z) +
        offDiagonal L Q x y := by
  rw [pairExponent_add L Q hQ (z + x) y, pairExponent_add L Q hQ z y,
    offDiagonal_add_left]
  symm
  calc
    _ = (pairExponent L Q (z + x) + pairExponent L Q y +
          (offDiagonal L Q z y + offDiagonal L Q x y)) +
        (pairExponent L Q z + pairExponent L Q z) := by abel
    _ = _ := by rw [add_self_bit, add_zero]

private noncomputable def pairedSection (d : D L × D L) : L × L :=
  (sectionMap L d.1, sectionMap L d.2)

private def pairedIncl {S : Submodule F₂ L} (uv : S × S) : L × L :=
  (uv.1.val, uv.2.val)

/-- Row sign exponent, including the pure quotient contribution. -/
noncomputable def rowGauge (a : A × A) : F₂ :=
  match rowDecode L a with
  | some i => pairExponent L Q (pairedSection L i.1 + pairedIncl L i.2)
  | none => 0

/-- Column sign exponent, with the pure quotient contribution canceled. -/
noncomputable def colGauge (c : C × C) : F₂ :=
  match colDecode L c with
  | some j => pairExponent L Q (pairedSection L j.1 + pairedIncl L j.2) +
      pairExponent L Q (pairedSection L j.1)
  | none => 0

private theorem rawMatrix_apply_codewords (p q : L) :
    rawMatrix L Q (leftProj L p, leftProj L q) (rightProj L p, rightProj L q) =
      sign (exponent L Q p q) := by
  have hp : (leftProj L p, rightProj L p) ∈ L := p.property
  have hq : (leftProj L q, rightProj L q) ∈ L := q.property
  rw [rawMatrix, dite_eq_left hp, dite_eq_left hq]
  rfl

private lemma rawMatrix_encoded (hQ : Q.IsSymm) (d : D L × D L)
    (u : LA L × LA L) (v : LC L × LC L) :
    rawMatrix L Q (rowEncode L (d, u)) (colEncode L (d, v)) =
      rawFourState (cross L Q) (rowDecode L) (colDecode L) (rowGauge L Q) (colGauge L Q)
        (rowEncode L (d, u)) (colEncode L (d, v)) := by
  simp only [rawFourState, padded, rowDecode_rowEncode, colDecode_colEncode,
    replicaBlocks, rowGauge, colGauge]
  change rawMatrix L Q (leftCoord L (d.1, u.1), leftCoord L (d.2, u.2))
    (rightCoord L (d.1, v.1), rightCoord L (d.2, v.2)) = _
  rw [← stitch_left L d.1 u.1 v.1, ← stitch_left L d.2 u.2 v.2,
    ← stitch_right L d.1 u.1 v.1, ← stitch_right L d.2 u.2 v.2,
    rawMatrix_apply_codewords]
  let z := pairedSection L d
  let x := pairedIncl L u
  let y := pairedIncl L v
  change sign (pairExponent L Q (z + x + y)) =
    sign (pairExponent L Q (z + x)) * sign (replicaPairing (cross L Q) u v) *
      sign (pairExponent L Q (z + y) + pairExponent L Q z)
  have hcross : offDiagonal L Q x y = replicaPairing (cross L Q) u v := by
    simp [x, y, offDiagonal, pairedIncl]
  rw [pairExponent_gauge L Q hQ, hcross, sign_add, sign_add]
  ac_rfl

/-- The original signed matrix has the four-state normal form derived from the code. -/
private theorem rawMatrix_eq_rawFourState (hQ : Q.IsSymm) :
    rawMatrix L Q =
      rawFourState (cross L Q) (rowDecode L) (colDecode L) (rowGauge L Q) (colGauge L Q) := by
  classical
  ext a c
  by_cases h : (a.1, c.1) ∈ L ∧ (a.2, c.2) ∈ L
  · obtain ⟨⟨d, u⟩, ⟨e, v⟩, ha, hc, hde⟩ := (support_iff L a c).mp h
    change d = e at hde
    subst e
    rw [← (rowDecode_eq_some_iff L).mp ha, ← (colDecode_eq_some_iff L).mp hc]
    exact rawMatrix_encoded L Q hQ d u v
  · have hz : rawMatrix L Q a c = 0 := by
      by_cases hp : (a.1, c.1) ∈ L
      · have hq : (a.2, c.2) ∉ L := fun hq => h ⟨hp, hq⟩
        simp [rawMatrix, hp, hq]
      · simp [rawMatrix, hp]
    rw [hz]
    cases ha : rowDecode L a with
    | none => simp [rawFourState, padded, ha]
    | some i =>
      cases hc : colDecode L c with
      | none => simp [rawFourState, padded, ha, hc]
      | some j =>
        have hne : i.1 ≠ j.1 := fun he => h ((support_iff L a c).mpr ⟨i, j, ha, hc, he⟩)
        simp [rawFourState, padded, ha, hc, replicaBlocks, hne]

/-- Signed cut rank as a power of four, with the cross rank measured by its range. -/
theorem rank_rawMatrix [Fintype A] [Fintype C] (hQ : Q.IsSymm) :
    (rawMatrix L Q).rank =
      4 ^ (Module.finrank F₂ L - Module.finrank F₂ (LA L) - Module.finrank F₂ (LC L) +
        Module.finrank F₂ (LinearMap.range (cross L Q))) := by
  classical
  let : Finite (D L) := Finite.of_surjective _ (LA L ⊔ LC L).mkQ_surjective
  let : Fintype (D L) := Fintype.ofFinite _
  let : Fintype (LA L) := Fintype.ofFinite _
  let : Fintype (LC L) := Fintype.ofFinite _
  rw [rawMatrix_eq_rawFourState L Q hQ,
    rank_rawFourState (cross L Q) (rowDecode L) (colDecode L) (rowGauge L Q) (colGauge L Q)
      (rowEncode L) (colEncode L) (rowDecode_rowEncode L) (colDecode_colEncode L),
    finrank_quotient L]

end Signs
end CodeCut
end D5.Combinatorics.SignedCutRank
