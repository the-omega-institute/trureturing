/- GID: D5/S3/FiniteGroups/SubsetProducts/ZhaoGolayRefutation
   generality: I
   mirror-B: D5/B/S3/FiniteGroups/SubsetProducts/ZhaoGolayRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/FiniteGroups/SubsetProducts/ZhaoGolayRefutation.claim; result=D5/S3/FiniteGroups/SubsetProducts/ZhaoGolayRefutation.result; claim=D5/S3/FiniteGroups/SubsetProducts/ZhaoGolayRefutation.claim
   digest: A shortened extended Golay code gives a nineteen-term rank-twelve refutation of Zhao Conjecture 6.2 at k = 6. -/


import D5.S3.Arith.Lattices.Golay.GolayEncoder
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.GroupTheory.Exponent

/-!
# Rank-twelve refutation of Zhao's Conjecture 6.2

The first implication of Conjecture 6.2 in arXiv:2506.21383v1 fails at
`G = C₂¹²` and `k = 6`. The remark after Theorem 1.11 gives a separate
rank-four exception, with `D = 5` and `s_{≤3} = 9`.

A sequence is a function on a finite set of positions. A subsequence selects
a nonempty set of positions, which can include positions carrying equal values.
-/

noncomputable section

namespace D5.S3.FiniteGroups.SubsetProducts.ZhaoGolayRefutation

open scoped BigOperators
open D5.S3.Arith.Lattices.Golay.GolayEncoder

/-- Every sequence of length `n` has a nonempty zero sum using at most `u` positions. -/
def Forces (G : Type) [AddCommGroup G] (n u : ℕ) : Prop :=
  ∀ a : Fin n → G, ∃ s : Finset (Fin n), s.Nonempty ∧ s.card ≤ u ∧ ∑ i ∈ s, a i = 0

/-- The Davenport constant is the least forcing length with no further size bound. -/
def IsDavenport (G : Type) [AddCommGroup G] (D : ℕ) : Prop :=
  IsLeast {n : ℕ | Forces G n n} D

/-- A cyclic decomposition in invariant-factor order, omitting trivial factors.
The length `r` is the rank of the group. -/
def InvariantFactors (G : Type) [AddCommGroup G] {r : ℕ} (factors : Fin r → ℕ) : Prop :=
  (∀ i, 2 ≤ factors i) ∧
    (∀ i j, i ≤ j → factors i ∣ factors j) ∧
    Nonempty (G ≃+ ((i : Fin r) → ZMod (factors i)))

/-- Zhao's first implication. The threshold is cross-multiplied over the naturals.
The conclusion says that a forcing length exists at or below `D + k`. -/
def claim : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Finite G] (r : ℕ) (factors : Fin r → ℕ) (D k : ℕ),
    InvariantFactors G factors →
    2 ≤ r →
    IsDavenport G D →
    D = 1 + ∑ i, (factors i - 1) →
    0 < k →
    AddMonoid.exponent G ≤ D - k →
    D - k ≤ D →
    D + 1 ≤ 2 * (D - k) →
    ∃ n ≤ D + k, Forces G n (D - k)

private theorem forces_mono {G : Type} [AddCommGroup G] {n m u v : ℕ}
    (hn : n ≤ m) (hu : u ≤ v) (h : Forces G n u) : Forces G m v := by
  intro a
  let e : Fin n ↪ Fin m := ⟨Fin.castLE hn, Fin.castLE_injective hn⟩
  obtain ⟨s, hs, hcard, hsum⟩ := h (a ∘ e)
  refine ⟨s.map e, hs.map, ?_, ?_⟩
  · simpa only [Finset.card_map] using hcard.trans hu
  · simpa only [Finset.sum_map, Function.comp_apply] using hsum

private def projection (indices : Fin 5 → Fin 24) : code →ₗ[F2] (Fin 5 → F2) :=
  (LinearMap.funLeft F2 F2 indices).comp code.subtype

private theorem projection_ker_finrank (indices : Fin 5 → Fin 24) :
    7 ≤ Module.finrank F2 (projection indices).ker := by
  have h := (projection indices).finrank_range_add_finrank_ker
  rw [code_finrank] at h
  have hle := (projection indices).range.finrank_le
  rw [Module.finrank_pi, Fintype.card_fin] at hle
  omega

private def encoderEquiv : Message ≃ₗ[F2] code :=
  LinearEquiv.ofInjective encode encode_injective

/-- Shorten at the first five positions. The kernel is represented by the
messages whose encoded words vanish at these positions. -/
private def shorteningProjection : Message →ₗ[F2] (Fin 5 → F2) :=
  (projection (Fin.castAdd 19)).comp encoderEquiv.toLinearMap

private abbrev ShorteningKernel := shorteningProjection.ker

private abbrev BinaryWord (n : ℕ) := Fin n → F2

private def keep : ShorteningKernel →ₗ[F2] BinaryWord 19 :=
  (LinearMap.funLeft F2 F2 (Fin.natAdd 5)).comp
    (encode.comp ShorteningKernel.subtype)

private theorem discarded_zero (v : ShorteningKernel) (i : Fin 5) :
    encode v.val (Fin.castAdd 19 i) = 0 :=
  congrFun (LinearMap.mem_ker.mp v.property) i

private theorem keep_injective : Function.Injective keep := by
  intro v w h
  apply Subtype.ext
  apply encode_injective
  funext i
  refine Fin.addCases (m := 5) (n := 19)
    (motive := fun i => encode v.val i = encode w.val i) (fun j => ?_) (fun j => ?_) i
  · rw [discarded_zero, discarded_zero]
  · exact congrFun h j

private theorem exists_shortening :
    ∃ S : Submodule F2 ShorteningKernel, Module.finrank F2 S = 7 := by
  let projected := (projection (Fin.castAdd 19)).ker
  have hmap : projected.map (encoderEquiv.symm : code →ₗ[F2] Message) =
      ShorteningKernel := by
    ext m
    rw [Submodule.mem_map_equiv]
    rfl
  have hdim : Module.finrank F2 projected = Module.finrank F2 ShorteningKernel := by
    rw [← hmap]
    exact (encoderEquiv.symm.submoduleMap projected).finrank_eq
  obtain ⟨b, hb⟩ := exists_linearIndependent_of_le_finrank
    (R := F2) (M := ShorteningKernel) (n := 7) (hdim ▸ projection_ker_finrank (Fin.castAdd 19))
  exact ⟨Submodule.span F2 (Set.range b), by simpa using finrank_span_eq_card hb⟩

private def shortening : Submodule F2 ShorteningKernel := Classical.choose exists_shortening

private def shortenedEncoder : shortening →ₗ[F2] BinaryWord 19 :=
  keep.comp shortening.subtype

/-- The seven-dimensional code in the nineteen surviving coordinates. -/
def shortenedCode : Submodule F2 (BinaryWord 19) := LinearMap.range shortenedEncoder

private theorem shortenedCode_finrank : Module.finrank F2 shortenedCode = 7 := by
  rw [shortenedCode, LinearMap.finrank_range_of_inj
    (keep_injective.comp Subtype.val_injective : Function.Injective shortenedEncoder)]
  exact Classical.choose_spec exists_shortening

private def binaryWeight {n : ℕ} (v : BinaryWord n) : ℕ :=
  ∑ i, if v i = 0 then 0 else 1

private theorem keep_weight (v : ShorteningKernel) :
    weight (encode v.val) = binaryWeight (keep v) := by
  rw [weight, Fin.sum_univ_add (a := 5) (b := 19)]
  rw [show (∑ i : Fin 5, if encode v.val (Fin.castAdd 19 i) = 0 then 0 else 1) = 0 by
    simp [discarded_zero], zero_add]
  rfl

private theorem shortenedCode_minimum_weight (v : BinaryWord 19)
    (hv : v ∈ shortenedCode) (hn : v ≠ 0) : 8 ≤ binaryWeight v := by
  obtain ⟨w, rfl⟩ := hv
  change 8 ≤ binaryWeight (keep (w : ShorteningKernel))
  rw [← keep_weight]
  apply minimum_weight _ ⟨w.val.val, rfl⟩
  intro h
  apply hn
  funext i
  exact congrFun h (Fin.natAdd 5 i)

/-- The additive group of the actual shortened Golay quotient. -/
abbrev G := BinaryWord 19 ⧸ shortenedCode

private theorem group_finrank : Module.finrank F2 G = 12 := by
  have h := Submodule.finrank_quotient_add_finrank shortenedCode
  rw [shortenedCode_finrank, Module.finrank_pi, Fintype.card_fin] at h
  change Module.finrank F2 G + 7 = 19 at h
  omega

private def coordinates : G ≃ₗ[F2] BinaryWord 12 :=
  LinearEquiv.ofFinrankEq _ _ (by simp [group_finrank])

private def coordinateVector {n : ℕ} (i : Fin n) : BinaryWord n := Pi.single i 1

private def indicator {n : ℕ} (s : Finset (Fin n)) : BinaryWord n :=
  fun i => if i ∈ s then 1 else 0

private theorem sum_coordinateVector {n : ℕ} (s : Finset (Fin n)) :
    (∑ i ∈ s, coordinateVector i) = indicator s := by
  funext j
  simp [coordinateVector, indicator, Finset.sum_apply, Pi.single_apply]

private theorem indicator_ne_zero {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty) :
    indicator s ≠ 0 := by
  obtain ⟨j, hj⟩ := hs
  intro h
  have hj' := congrFun h j
  simp [indicator, hj] at hj'

private theorem indicator_weight {n : ℕ} (s : Finset (Fin n)) :
    binaryWeight (indicator s) = s.card := by
  simp [binaryWeight, indicator, ite_eq_right_iff]

/-- The nineteen coordinate vectors, in their original order, projected to the quotient. -/
def golaySequence : Fin 19 → G := fun i => shortenedCode.mkQ (coordinateVector i)

private theorem sum_golaySequence_eq_zero_iff (s : Finset (Fin 19)) :
    (∑ i ∈ s, golaySequence i) = 0 ↔ indicator s ∈ shortenedCode := by
  change (∑ i ∈ s, shortenedCode.mkQ (coordinateVector i)) = 0 ↔ _
  rw [← map_sum, sum_coordinateVector, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

private theorem no_short_zero_sum (s : Finset (Fin 19)) (hs : s.Nonempty) (hcard : s.card ≤ 7) :
    (∑ i ∈ s, golaySequence i) ≠ 0 := by
  intro hsum
  have h := shortenedCode_minimum_weight _ ((sum_golaySequence_eq_zero_iff s).mp hsum)
    (indicator_ne_zero hs)
  rw [indicator_weight] at h
  omega

private theorem group_forces_thirteen : Forces G 13 13 := by
  classical
  intro a
  have hdep : ¬ LinearIndependent F2 a := by
    intro h
    have hle := h.fintype_card_le_finrank
    rw [Fintype.card_fin, group_finrank] at hle
    omega
  obtain ⟨c, hc, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let s := Finset.univ.filter (fun i => c i ≠ 0)
  refine ⟨s, ⟨j, by simp [s, hj]⟩, ?_, ?_⟩
  · simpa using Finset.card_le_univ s
  · rw [← hc, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    have hi : c i = 0 ∨ c i = 1 := by
      have hlt := ZMod.val_lt (c i)
      rcases (show (c i).val = 0 ∨ (c i).val = 1 by omega) with hz | ho
      · exact Or.inl ((ZMod.val_eq_zero _).mp hz)
      · exact Or.inr ((ZMod.val_eq_one (by decide) _).mp ho)
    rcases hi with hz | ho
    · simp [hz]
    · simp [ho]

private theorem group_davenport : IsDavenport G 13 := by
  refine ⟨group_forces_thirteen, ?_⟩
  intro n hn
  by_contra! h
  have hforce := forces_mono (show n ≤ 12 by omega) (show n ≤ 12 by omega) hn
  obtain ⟨s, hs, _, hsum⟩ := hforce (fun i => coordinates.symm (coordinateVector i))
  apply indicator_ne_zero hs
  rw [← sum_coordinateVector]
  apply (map_eq_zero_iff _ coordinates.symm.injective).mp
  rw [map_sum]
  exact hsum

private theorem group_exponent : AddMonoid.exponent G = 2 := by
  have htwo : ∀ g : G, 2 • g = 0 := by
    intro g
    rw [← Nat.cast_smul_eq_nsmul F2, ZMod.natCast_self, zero_smul]
  have hdiv := AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr htwo
  rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with h | h
  · have hz := (AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mp (dvd_of_eq h))
      (coordinates.symm (coordinateVector 0))
    have hz' : coordinateVector (0 : Fin 12) = 0 :=
      (map_eq_zero_iff _ coordinates.symm.injective).mp (by simpa using hz)
    have hcoord := congrFun hz' 0
    simp [coordinateVector] at hcoord
  · exact h

/-- The actual rank-twelve quotient refutes the first implication of the printed conjecture. -/
theorem result : Not claim := by
  intro h
  let : Finite G := Finite.of_equiv (BinaryWord 12) coordinates.toEquiv.symm
  have hf : InvariantFactors G (fun _ : Fin 12 => 2) :=
    ⟨fun _ => le_rfl, fun _ _ _ => dvd_rfl, ⟨coordinates.toAddEquiv⟩⟩
  have hdstar : 13 = 1 + ∑ _ : Fin 12, (2 - 1 : ℕ) := by simp
  obtain ⟨n, hn, hforce⟩ :=
    h G 12 (fun _ => 2) 13 6 hf (by decide) group_davenport hdstar
      (by decide) (by rw [group_exponent]; decide) (by decide) (by decide)
  obtain ⟨s, hs, hcard, hsum⟩ := forces_mono hn le_rfl hforce golaySequence
  exact no_short_zero_sum s hs hcard hsum

end D5.S3.FiniteGroups.SubsetProducts.ZhaoGolayRefutation
