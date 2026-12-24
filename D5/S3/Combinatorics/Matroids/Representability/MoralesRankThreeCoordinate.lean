/- GID: D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate
   mirror-E: none(waiver:algebraic-inference)
   anchors: [lake/module/D5.S3.Combinatorics.Matroids.Spikes.MoralesMatroidBridge, mathlib/module/Mathlib.LinearAlgebra.CrossProduct]
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.exists_rank_three_orientable_only_char_103; instance=D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.ringChar_eq_103_of_same_independence
   digest: Forced projective intersections give characteristic 103 for every representation. -/

import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.NormNum.Prime
import D5.S3.Combinatorics.Matroids.Spikes.MoralesMatroidBridge

/-! The coordinate obstruction for a nineteen-point rank-three matroid. -/

open Matrix
open scoped Matrix

namespace MoralesRankThreeCoordinate

/-- Integer representatives in the construction order. -/
def integerPoint : Fin 19 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1],
    ![0, 1, 1], ![1, 1, 0], ![1, 2, 1], ![2, 2, 1], ![2, 3, 2],
    ![1, 2, 2], ![0, 1, 2], ![1, 0, -1], ![1, 0, -3], ![1, 4, 2],
    ![13, 22, 16], ![5, 8, 5], ![10, 13, 5], ![52, 39, 15], ![52, 15, 15]]

/-- The same representatives interpreted in a ring. -/
def point (R : Type*) [Ring R] (i : Fin 19) (k : Fin 3) : R :=
  (integerPoint i k : R)

/-- Determinant with the given vectors in order. The same value is obtained with columns. -/
def det3 {R : Type*} [CommRing R] (a b c : Fin 3 → R) : R :=
  c ⬝ᵥ (a ⨯₃ b)

/-- To construct the next point, intersect the lines through `a,b` and `c,d`.
The iterated cross product equals `multiplier` times the prescribed representative. -/
structure IntersectionStep where
  a : Fin 19
  b : Fin 19
  c : Fin 19
  d : Fin 19
  multiplier : ℤ

def step : Fin 15 → IntersectionStep :=
  ![⟨1, 2, 0, 3, -1⟩, ⟨2, 3, 0, 1, 1⟩, ⟨1, 3, 4, 5, 1⟩,
    ⟨0, 6, 2, 5, -1⟩, ⟨1, 3, 4, 7, 1⟩, ⟨2, 6, 5, 8, 1⟩,
    ⟨1, 4, 5, 8, -1⟩, ⟨0, 2, 4, 6, 1⟩, ⟨6, 10, 0, 11, -1⟩,
    ⟨0, 6, 1, 9, 1⟩, ⟨3, 13, 9, 12, -1⟩, ⟨12, 14, 6, 8, 11⟩,
    ⟨1, 7, 5, 15, -1⟩, ⟨4, 14, 0, 16, 2⟩, ⟨1, 17, 3, 9, -1⟩]

def target (s : Fin 15) : Fin 19 := Fin.natAdd 4 s

private theorem step_earlier :
    ∀ s : Fin 15, (step s).a < target s ∧ (step s).b < target s ∧
      (step s).c < target s ∧ (step s).d < target s := by decide

private theorem step_cross_integer :
    ∀ (s : Fin 15) (k : Fin 3),
      let e := step s
      ((integerPoint e.a ⨯₃ integerPoint e.b) ⨯₃
        (integerPoint e.c ⨯₃ integerPoint e.d)) k =
        e.multiplier * integerPoint (target s) k := by decide

private theorem map_cross {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a b : Fin 3 → R) :
    (f ∘ a) ⨯₃ (f ∘ b) = f ∘ (a ⨯₃ b) := by
  ext k
  fin_cases k <;> simp [cross_apply]

private theorem map_det3 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a b c : Fin 3 → R) :
    det3 (f ∘ a) (f ∘ b) (f ∘ c) = f (det3 a b c) := by
  rw [det3, map_cross]
  simp [det3, vec3_dotProduct]

private theorem step_cross (K : Type*) [CommRing K] (s : Fin 15) :
    let e := step s
    (point K e.a ⨯₃ point K e.b) ⨯₃ (point K e.c ⨯₃ point K e.d) =
      (e.multiplier : K) • point K (target s) := by
  dsimp
  let f := Int.castRingHom K
  change ((f ∘ _) ⨯₃ (f ∘ _)) ⨯₃ ((f ∘ _) ⨯₃ (f ∘ _)) = _
  rw [map_cross f, map_cross f, map_cross f]
  ext k
  exact (congrArg (Int.castRingHom K) (step_cross_integer s k)).trans (map_mul ..)

private theorem det3_smul {K : Type*} [Field K] (a b c : Fin 3 → K) (r s t : K) :
    det3 (r • a) (s • b) (t • c) = (r * s * t) * det3 a b c := by
  simp [det3, LinearMap.smul_apply, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

private theorem det3_ne_zero_iff {K : Type*} [Field K] (a b c : Fin 3 → K) :
    det3 a b c ≠ 0 ↔ LinearIndependent K ![a, b, c] := by
  have h : det3 a b c = Matrix.det (Matrix.of ![a, b, c]) := by
    unfold det3
    exact (triple_product_permutation _ _ _).trans (triple_product_eq_det _ _ _)
  rw [h, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_row_iff_isUnit]
  rfl

/-- The two independent triples certify distinct lines in a space of dimension three.
A nonzero common point is proportional to their iterated cross product. -/
private theorem force_intersection {K : Type*} [Field K] {a b c d x : Fin 3 → K}
    (habc : det3 a b c ≠ 0) (hcda : det3 c d a ≠ 0)
    (habx : det3 a b x = 0) (hcdx : det3 c d x = 0) (hx : x ≠ 0) :
    ∃ r : K, r ≠ 0 ∧ x = r • ((a ⨯₃ b) ⨯₃ (c ⨯₃ d)) := by
  have hcd : c ⨯₃ d ≠ 0 := by
    intro h
    exact hcda (by simp [det3, h])
  have hw : (a ⨯₃ b) ⨯₃ (c ⨯₃ d) ≠ 0 := by
    intro h
    have hpair := crossProduct_ne_zero_iff_linearIndependent.mp hcd
    have hsum : ((a ⨯₃ b) ⬝ᵥ d) • c + (-(c ⬝ᵥ (a ⨯₃ b))) • d = 0 := by
      rw [neg_smul, ← sub_eq_add_neg]
      rw [cross_cross_eq_smul_sub_smul'] at h
      exact h
    exact habc (neg_eq_zero.mp ((LinearIndependent.pair_iff.mp hpair _ _) hsum).2)
  have hxw : ((a ⨯₃ b) ⨯₃ (c ⨯₃ d)) ⨯₃ x = 0 := by
    rw [cross_cross_eq_smul_sub_smul, dotProduct_comm _ x, dotProduct_comm (c ⨯₃ d) x]
    change det3 a b x • (c ⨯₃ d) - det3 c d x • (a ⨯₃ b) = 0
    simp [habx, hcdx]
  have hdep : ¬ LinearIndependent K ![(a ⨯₃ b) ⨯₃ (c ⨯₃ d), x] :=
    fun h => crossProduct_ne_zero_iff_linearIndependent.mpr h hxw
  rw [LinearIndependent.pair_iff' hw, not_forall_not] at hdep
  obtain ⟨r, hr⟩ := hdep
  exact ⟨r, fun h => hx (by simpa [h] using hr.symm), hr.symm⟩

/-- The incidences and rank-three witnesses used at the fifteen construction steps. -/
def HasIntersections {K : Type*} [Field K] (v : Fin 19 → Fin 3 → K) : Prop :=
  ∀ s : Fin 15, let e := step s
    det3 (v e.a) (v e.b) (v (target s)) = 0 ∧
    det3 (v e.c) (v e.d) (v (target s)) = 0 ∧
    det3 (v e.a) (v e.b) (v e.c) ≠ 0 ∧
    det3 (v e.c) (v e.d) (v e.a) ≠ 0

/-- The four frame columns agree with the prescribed frame up to nonzero scalars. -/
def HasNormalizedFrame {K : Type*} [Field K] (v : Fin 19 → Fin 3 → K) : Prop :=
  ∀ i : Fin 19, i.val < 4 → ∃ r : K, r ≠ 0 ∧ v i = r • point K i

/-- Every earlier column occurs in an independent triple at a construction step. -/
private theorem step_covers :
    ∀ i : Fin 19, i ≠ 18 → ∃ s : Fin 15,
      i = (step s).a ∨ i = (step s).b ∨ i = (step s).c ∨ i = (step s).d := by
  decide

private theorem columns_ne_zero {K : Type*} [Field K] {v : Fin 19 → Fin 3 → K}
    (hSteps : HasIntersections v) (hLast : v 18 ≠ 0) (i : Fin 19) : v i ≠ 0 := by
  by_cases hi : i = 18
  · simpa [hi] using hLast
  obtain ⟨s, hs⟩ := step_covers i hi
  obtain ⟨_, _, habc, hcda⟩ := hSteps s
  intro hz
  rcases hs with rfl | rfl | rfl | rfl
  · exact hcda (by simp [det3, hz])
  · exact habc (by simp [det3, hz])
  · exact habc (by simp [det3, hz])
  · exact hcda (by simp [det3, hz])

/-- Each column is forced up to scale, in every characteristic. -/
theorem forced_coordinates {K : Type*} [Field K] {v : Fin 19 → Fin 3 → K}
    (hFrame : HasNormalizedFrame v) (hSteps : HasIntersections v)
    (hLast : v 18 ≠ 0) (i : Fin 19) :
    ∃ r : K, r ≠ 0 ∧ v i = r • point K i := by
  have hNonzero := columns_ne_zero hSteps hLast
  induction i using Fin.strong_induction_on with
  | h i ih =>
    by_cases hi : i.val < 4
    · exact hFrame i hi
    let s : Fin 15 := ⟨i.val - 4, by omega⟩
    have ht : target s = i := by
      apply Fin.ext
      change 4 + (i.val - 4) = i.val
      omega
    rw [← ht] at ih ⊢
    let e := step s
    obtain ⟨ha, hb, hc, hd⟩ := step_earlier s
    obtain ⟨ra, hra, hva⟩ := ih e.a ha
    obtain ⟨rb, hrb, hvb⟩ := ih e.b hb
    obtain ⟨rc, hrc, hvc⟩ := ih e.c hc
    obtain ⟨rd, hrd, hvd⟩ := ih e.d hd
    obtain ⟨habx, hcdx, habc, hcda⟩ := hSteps s
    change det3 (v e.a) (v e.b) (v (target s)) = 0 at habx
    change det3 (v e.c) (v e.d) (v (target s)) = 0 at hcdx
    change det3 (v e.a) (v e.b) (v e.c) ≠ 0 at habc
    change det3 (v e.c) (v e.d) (v e.a) ≠ 0 at hcda
    rw [hva, hvb, ← one_smul K (v (target s)), det3_smul,
      mul_eq_zero, or_iff_right (mul_ne_zero (mul_ne_zero hra hrb) one_ne_zero)] at habx
    rw [hvc, hvd, ← one_smul K (v (target s)), det3_smul,
      mul_eq_zero, or_iff_right (mul_ne_zero (mul_ne_zero hrc hrd) one_ne_zero)] at hcdx
    rw [hva, hvb, hvc, det3_smul, mul_ne_zero_iff] at habc
    rw [hvc, hvd, hva, det3_smul, mul_ne_zero_iff] at hcda
    obtain ⟨r, _, hr⟩ := force_intersection habc.2 hcda.2 habx hcdx (hNonzero (target s))
    rw [step_cross, smul_smul] at hr
    refine ⟨_, ?_, hr⟩
    intro h
    exact hNonzero (target s) (by simpa [h] using hr)

theorem exceptional_integer_det :
    det3 (integerPoint 13) (integerPoint 15) (integerPoint 18) = 103 := by decide

/-- Dependence of the exceptional triple forces the integer determinant to vanish in the field. -/
theorem cast_103_eq_zero_of_normalized {K : Type*} [Field K] {v : Fin 19 → Fin 3 → K}
    (hFrame : HasNormalizedFrame v) (hSteps : HasIntersections v)
    (hLast : v 18 ≠ 0) (hExceptional : det3 (v 13) (v 15) (v 18) = 0) :
    (103 : K) = 0 := by
  obtain ⟨r, hr, h13⟩ := forced_coordinates hFrame hSteps hLast 13
  obtain ⟨s, hs, h15⟩ := forced_coordinates hFrame hSteps hLast 15
  obtain ⟨t, ht, h18⟩ := forced_coordinates hFrame hSteps hLast 18
  rw [h13, h15, h18, det3_smul, mul_eq_zero,
    or_iff_right (mul_ne_zero (mul_ne_zero hr hs) ht)] at hExceptional
  change det3 (Int.castRingHom K ∘ _) (Int.castRingHom K ∘ _) (Int.castRingHom K ∘ _) = 0
    at hExceptional
  rwa [map_det3, exceptional_integer_det, map_ofNat] at hExceptional

open Set Submodule Module MoralesMatroidBridge

private theorem prime_103 : Nat.Prime 103 := by norm_num

local instance : Fact (Nat.Prime 103) := ⟨prime_103⟩

/-- The column matroid of the nineteen vectors reduced modulo 103. -/
noncomputable def candidate : Matroid (Fin 19) :=
  columnMatroid (K := ZMod 103) (point (ZMod 103))

private def frameAxis : Fin 3 → Fin 19 := ![0, 1, 2]

private theorem frameAxis_injective : Function.Injective frameAxis := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private theorem small_frame_index :
    ∀ i : Fin 19, i.val < 4 → (∃ j : Fin 3, frameAxis j = i) ∨ i = 3 := by decide

private theorem point_axis (K : Type*) [Ring K] (i j : Fin 3) :
    point K (frameAxis i) j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [frameAxis, point, integerPoint]

private theorem point_frame_fourth (K : Type*) [Ring K] (j : Fin 3) :
    point K 3 j = 1 := by
  fin_cases j <;> simp [point, integerPoint]

private theorem linearIndependent_triple_iff {K : Type*} [Field K]
    (v : Fin 19 → Fin 3 → K) (a b c : Fin 19) :
    LinearIndependent K (v ∘ ![a, b, c]) ↔ det3 (v a) (v b) (v c) ≠ 0 := by
  have h : (v ∘ ![a, b, c]) = ![v a, v b, v c] := by
    ext i
    fin_cases i <;> rfl
  rw [h, det3_ne_zero_iff]

private theorem candidate_frame_basis : candidate.IsBasis (range frameAxis) univ := by
  let w := point (ZMod 103)
  have hw : Represents (K := ZMod 103) candidate w := columnMatroid_represents w
  have hGround (X : Set (Fin 19)) : X ⊆ candidate.E := subset_univ X
  have hLI : LinearIndependent (ZMod 103) (w ∘ frameAxis) :=
    (linearIndependent_triple_iff w 0 1 2).mpr (by decide)
  have hI := (linearIndepOn_range_iff frameAxis_injective w).mpr hLI
  have hSpan : span (ZMod 103) (w '' range frameAxis) = ⊤ := by
    rw [← range_comp]
    exact hLI.span_eq_top_of_card_eq_finrank' (Module.finrank_fintype_fun_eq_card _).symm
  refine (candidate.isBasis_iff (hGround _)).mpr ⟨(hw _ (hGround _)).mpr hI, subset_univ _, ?_⟩
  intro J hJ hIJ _
  refine hIJ.antisymm fun j hj => ?_
  exact (hI.mem_span_iff.mp (by rw [hSpan]; trivial))
    (((hw _ (hGround _)).mp hJ).mono (insert_subset hj hIJ))

/-- Just the four triples per construction step needed by the obstruction. -/
private theorem reference_steps : HasIntersections (point (ZMod 103)) := by
  unfold HasIntersections
  decide

private theorem reference_nonzero (i : Fin 19) : point (ZMod 103) i ≠ 0 := by
  have h : ∀ i : Fin 19, ∃ j : Fin 3, point (ZMod 103) i j ≠ 0 := by decide
  obtain ⟨j, hj⟩ := h i
  exact fun hzero => hj (congrFun hzero j)

private theorem reference_exceptional :
    det3 (point (ZMod 103) 13) (point (ZMod 103) 15) (point (ZMod 103) 18) = 0 := by
  change det3 (Int.castRingHom (ZMod 103) ∘ _) (Int.castRingHom (ZMod 103) ∘ _)
    (Int.castRingHom (ZMod 103) ∘ _) = 0
  rw [map_det3, exceptional_integer_det]
  decide

private theorem basis_comp_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {S : Submodule K V} (e : S ≃ₗ[K] (Fin 3 → K)) (w : Fin 19 → S) (f : Fin 3 → Fin 19) :
    LinearIndependent K ((e ∘ w) ∘ f) ↔
      LinearIndependent K ((fun j => (w j : V)) ∘ f) := by
  exact (e.toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.mpr e.injective)).trans
    (S.subtype.linearIndependent_iff (ker_subtype S)).symm

/-- Any representation of the candidate can be restricted to the span of its first three
columns and put in frame coordinates while preserving all triple independence data. -/
theorem exists_normalized_representation {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {v : Fin 19 → V} (hv : Represents (K := K) candidate v) :
    ∃ u : Fin 19 → Fin 3 → K, HasNormalizedFrame u ∧ (∀ i, u i ≠ 0) ∧
      ∀ a b c, det3 (point (ZMod 103) a) (point (ZMod 103) b) (point (ZMod 103) c) ≠ 0 ↔
        det3 (u a) (u b) (u c) ≠ 0 := by
  let ref := point (ZMod 103)
  have href : Represents (K := ZMod 103) candidate ref := columnMatroid_represents ref
  have hGround (X : Set (Fin 19)) : X ⊆ candidate.E := subset_univ X
  have hSame (X : Set (Fin 19)) : LinearIndepOn (ZMod 103) ref X ↔ LinearIndepOn K v X :=
    (href X (hGround X)).symm.trans (hv X (hGround X))
  have hSameTriple (f : Fin 3 → Fin 19) :
      LinearIndependent (ZMod 103) (ref ∘ f) ↔ LinearIndependent K (v ∘ f) := by
    by_cases hf : Function.Injective f
    · exact (linearIndepOn_range_iff hf ref).symm.trans
        ((hSame (range f)).trans (linearIndepOn_range_iff hf v))
    · exact iff_of_false (fun h => hf (Function.Injective.of_comp h.injective))
        (fun h => hf (Function.Injective.of_comp h.injective))
  have hNonzero (i : Fin 19) : v i ≠ 0 :=
    (linearIndepOn_singleton_iff K).mp ((hSame {i}).mp
      ((linearIndepOn_singleton_iff (ZMod 103)).mpr (reference_nonzero i)))
  let S := span K (range (v ∘ frameAxis))
  have hSpan : ∀ i, v i ∈ S := by
    intro i
    change v i ∈ span K (range (v ∘ frameAxis))
    rw [range_comp, hv.span_eq_of_isBasis candidate_frame_basis]
    exact subset_span ⟨i, mem_univ i, rfl⟩
  let w (i : Fin 19) : S := ⟨v i, hSpan i⟩
  have hLI : LinearIndependent K (v ∘ frameAxis) :=
    (linearIndepOn_range_iff frameAxis_injective v).mp
      ((hv _ (hGround _)).mp candidate_frame_basis.indep)
  let b := Basis.span hLI
  let u := b.equivFun ∘ w
  have huAxis (i : Fin 3) : u (frameAxis i) = point K (frameAxis i) := by
    have h : w (frameAxis i) = b i := by
      apply Subtype.ext
      simp [w, b]
    funext j
    change b.equivFun (w (frameAxis i)) j = _
    rw [h, Basis.equivFun_self, point_axis]
  have hu0 : u 0 = point K 0 := huAxis 0
  have hu1 : u 1 = point K 1 := huAxis 1
  have hu2 : u 2 = point K 2 := huAxis 2
  have preserves (e : S ≃ₗ[K] (Fin 3 → K)) (a b c : Fin 19) :
      det3 (ref a) (ref b) (ref c) ≠ 0 ↔
        det3 ((e ∘ w) a) ((e ∘ w) b) ((e ∘ w) c) ≠ 0 :=
    (linearIndependent_triple_iff ref a b c).symm.trans
      ((hSameTriple ![a, b, c]).trans
        ((basis_comp_iff e w ![a, b, c]).symm.trans (linearIndependent_triple_iff _ a b c)))
  have hFourth (j : Fin 3) : u 3 j ≠ 0 := by
    fin_cases j
    · have h : det3 (u 1) (u 2) (u 3) ≠ 0 := (preserves b.equivFun 1 2 3).mp (by decide)
      simpa [hu1, hu2, det3, cross_apply, vec3_dotProduct, vecHead, vecTail, point, integerPoint] using h
    · have h : det3 (u 2) (u 0) (u 3) ≠ 0 := (preserves b.equivFun 2 0 3).mp (by decide)
      simpa [hu2, hu0, det3, cross_apply, vec3_dotProduct, vecHead, vecTail, point, integerPoint] using h
    · have h : det3 (u 0) (u 1) (u 3) ≠ 0 := (preserves b.equivFun 0 1 3).mp (by decide)
      simpa [hu0, hu1, det3, cross_apply, vec3_dotProduct, vecHead, vecTail, point, integerPoint] using h
  let scale : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) :=
    LinearEquiv.piCongrRight fun j =>
      LinearEquiv.smulOfNeZero K K (u 3 j)⁻¹ (inv_ne_zero (hFourth j))
  let e := b.equivFun.trans scale
  have hScale (i : Fin 19) (j : Fin 3) : (e ∘ w) i j = (u 3 j)⁻¹ * u i j := rfl
  refine ⟨e ∘ w, ?_, ?_, preserves e⟩
  · intro i hi
    rcases small_frame_index i hi with ⟨j, rfl⟩ | rfl
    · refine ⟨(u 3 j)⁻¹, inv_ne_zero (hFourth j), ?_⟩
      funext k
      rw [hScale, huAxis, Pi.smul_apply, smul_eq_mul, point_axis]
      split_ifs with h
      · subst k
        rfl
      · simp
    · refine ⟨1, one_ne_zero, ?_⟩
      funext k
      rw [hScale, one_smul, point_frame_fourth, inv_mul_cancel₀ (hFourth k)]
  · intro i hi
    exact hNonzero i (congrArg Subtype.val (e.injective (hi.trans e.map_zero.symm)))

/-- Over every field, a representation of this exact column matroid forces `103 = 0`. -/
theorem cast_103_eq_zero_of_represents {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {v : Fin 19 → V} (hv : Represents (K := K) candidate v) : (103 : K) = 0 := by
  obtain ⟨u, hFrame, hNonzero, hSupport⟩ := exists_normalized_representation hv
  have hSteps : HasIntersections u := by
    intro s
    let e := step s
    obtain ⟨habi, hcdi, habc, hcda⟩ := reference_steps s
    exact ⟨not_ne_iff.mp ((hSupport e.a e.b (target s)).not.mp (not_ne_iff.mpr habi)),
      not_ne_iff.mp ((hSupport e.c e.d (target s)).not.mp (not_ne_iff.mpr hcdi)),
      (hSupport e.a e.b e.c).mp habc, (hSupport e.c e.d e.a).mp hcda⟩
  have hExceptional : det3 (u 13) (u 15) (u 18) = 0 :=
    not_ne_iff.mp ((hSupport 13 15 18).not.mp (not_ne_iff.mpr reference_exceptional))
  exact cast_103_eq_zero_of_normalized hFrame hSteps (hNonzero 18) hExceptional

/-- The 19-point matroid can be represented only in characteristic 103. -/
theorem ringChar_eq_103_of_represents {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {v : Fin 19 → V} (hv : Represents (K := K) candidate v) : ringChar K = 103 :=
  CharP.ringChar_of_prime_eq_zero prime_103 (cast_103_eq_zero_of_represents hv)

/-- Transport the obstruction using agreement on all independent subsets. -/
theorem ringChar_eq_103_of_same_independence
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {v : Fin 19 → V}
    (hSame : ∀ I : Set (Fin 19), LinearIndepOn (ZMod 103) (point (ZMod 103)) I ↔
      LinearIndepOn K v I) : ringChar K = 103 := by
  have href : Represents (K := ZMod 103) candidate (point (ZMod 103)) :=
    columnMatroid_represents (point (ZMod 103))
  exact ringChar_eq_103_of_represents (K := K) (v := v)
    (fun I hI => (href I hI).trans (hSame I))

end MoralesRankThreeCoordinate
