/- GID: D5/S3/Arith/Additive/HouZhaoTernaryPlaneRange
   generality: I
   mirror-B: D5/B/S3/Arith/Additive/HouZhaoTernaryPlaneRange
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The attainable dimension and minimum-weight pairs on the ternary plane are (4,4), (4,5), and (5,4). -/

module

public import D5.S3.Arith.SumFreeCodeDimensionRefutation
public import D5.S3.Arith.SumFreeCodeMinimumWeightRefutation
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free

/-! Hou and Zhao, arXiv:2609.31489v1, §4.2 after Theorem 4.6, ask for the
ranges of the dimension and minimum weight of their parity code. This module
determines the joint range at `(q, n, s) = (3, 2, 1)`. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 12000

@[expose] public section

namespace D5.S3.Arith.Additive.HouZhaoTernaryPlaneRange

open scoped BigOperators

open D5.S3.Arith.SumFreeCodeDimensionRefutation
  (V SumFree parityMatrix parityCheck codeDim Monomials f g witnesses_sumFree witness_dimensions)
open D5.S3.Arith.SumFreeCodeMinimumWeightRefutation (minimumWeight F F_sumFree F_weight_lower)

local notation "K" => ZMod 3
local notation "Point" => V 2

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev Word (n : ℕ) := Fin n → K
private abbrev Code (h : Point → Point) := (parityCheck 2 1 h).ker
private noncomputable abbrev distance (h : Point → Point) := minimumWeight K 2 1 h

private def nonzeroCount (m : ℕ) (b : Word m) : ℕ :=
  ((Finset.univ : Finset (Word m)).filter (fun a => ∑ j, a j * b j ≠ 0)).card

private theorem nonzeroCount_two : ∀ b : Word 2, nonzeroCount 2 b ≤ 6 := by decide
private theorem nonzeroCount_three : ∀ b : Word 3, nonzeroCount 3 b ≤ 18 := by decide

private theorem nonzeroCount_le (m : ℕ) (hm : m = 2 ∨ m = 3) (b : Word m) :
    nonzeroCount m b ≤ 2 * 3 ^ (m - 1) := by
  rcases hm with rfl | rfl
  · exact nonzeroCount_two b
  · exact nonzeroCount_three b

/-- Zeroing `r` coordinates loses at most `r` dimensions. Counting all words of an
`m`-dimensional subspace of the shortened code then bounds their total weight. -/
private theorem shortening_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : Submodule K (ι → K)) (m r δ : ℕ)
    (hm : m = 2 ∨ m = 3) (hr : r ≤ Fintype.card ι)
    (hdim : m + r ≤ Module.finrank K C)
    (hweight : ∀ w ∈ C, w ≠ 0 → δ ≤ hammingNorm w) :
    (3 ^ m - 1) * δ ≤ (Fintype.card ι - r) * 2 * 3 ^ (m - 1) := by
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset ι)) (by simpa using hr)
  let restrict : C →ₗ[K] (S → K) :=
    (LinearMap.funLeft K K (fun i : S => (i : ι))).comp C.subtype
  have hnull := restrict.finrank_range_add_finrank_ker
  have hrank := (LinearMap.range restrict).finrank_le
  rw [Module.finrank_pi, Fintype.card_coe, hS] at hrank
  let _ : Module.Free K restrict.ker := Module.Free.of_divisionRing K restrict.ker
  have hker : Module.finrank K (Word m) ≤ Module.finrank K restrict.ker := by
    rw [Module.finrank_pi, Fintype.card_fin]
    omega
  obtain ⟨encode, hinj⟩ :=
    (finrank_le_iff_exists_linearMap (R := K) (M := Word m) (M' := restrict.ker)).mp hker
  let E : Word m →ₗ[K] (ι → K) :=
    C.subtype.comp (restrict.ker.subtype.comp encode)
  have hE : Function.Injective E :=
    Subtype.coe_injective.comp (Subtype.coe_injective.comp hinj)
  have hzero (a : Word m) (i : ι) (hi : i ∈ S) : E a i = 0 := by
    exact congrFun (LinearMap.mem_ker.mp (encode a).property) ⟨i, hi⟩
  have hexpand (a : Word m) (i : ι) :
      E a i = ∑ j, a j * E (Pi.single j 1) i := by
    conv_lhs => rw [← LinearMap.sum_single_apply (fun _ => K) a]
    rw [map_sum]
    rw [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    have hs : Pi.single j (a j) = a j • (Pi.single j 1 : Word m) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hs, map_smul]
    rfl
  have hlower : (3 ^ m - 1) * δ ≤ ∑ a : Word m, hammingNorm (E a) := by
    calc
      (3 ^ m - 1) * δ = ∑ a : Word m, (if a ≠ 0 then δ else 0) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul]
        congr 1
        have hcount := Finset.card_sdiff_of_subset
          (Finset.singleton_subset_iff.mpr (Finset.mem_univ (0 : Word m)))
        simpa [Finset.sdiff_eq_filter, Fintype.card_fun, ZMod.card] using hcount.symm
      _ ≤ _ := Finset.sum_le_sum fun a _ => by
        by_cases ha : a = 0
        · simp [ha]
        · rw [ite_eq_left ha]
          exact hweight (E a) ((encode a : C)).property
            (fun hz => ha (hE (hz.trans E.map_zero.symm)))
  have hsum : ∑ a : Word m, hammingNorm (E a) =
      ∑ i : ι, ∑ a : Word m, (if E a i ≠ 0 then 1 else 0) := by
    calc
      _ = ∑ a : Word m, ∑ i : ι, (if E a i ≠ 0 then 1 else 0) := by
        simp only [hammingNorm, Finset.sum_boole, Nat.cast_id]
      _ = _ := Finset.sum_comm
  rw [hsum] at hlower
  refine hlower.trans ?_
  calc
    (∑ i : ι, ∑ a : Word m, (if E a i ≠ 0 then 1 else 0)) =
        ∑ i ∈ Finset.univ \ S, ∑ a : Word m, (if E a i ≠ 0 then 1 else 0) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hiS : i ∈ S := by simpa using hi
      simp [hzero _ _ hiS]
    _ ≤ ∑ _i ∈ Finset.univ \ S, 2 * 3 ^ (m - 1) := by
      apply Finset.sum_le_sum
      intro i _
      let b : Word m := fun j => E (Pi.single j 1) i
      calc
        _ = ∑ a : Word m, (if ∑ j, a j * b j ≠ 0 then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [hexpand]
        _ = nonzeroCount m b := by simp only [nonzeroCount, Finset.sum_boole, Nat.cast_id]
        _ ≤ _ := nonzeroCount_le m hm b
    _ = _ := by
      rw [Finset.sum_const, smul_eq_mul,
        Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hS, Nat.mul_assoc]

private theorem sum_free_bridge (h : Point → Point) :
    D5.S3.Arith.SumFreeCodeMinimumWeightRefutation.SumFree K 1 h ↔ SumFree 1 h :=
  Iff.rfl

private theorem parity_bridge (h : Point → Point) :
    D5.S3.Arith.SumFreeCodeMinimumWeightRefutation.parityCheck K 2 1 h =
      parityCheck 2 1 h := by
  ext w r
  cases r <;> rfl

private theorem le_distance_iff (h : Point → Point) (δ : ℕ) :
    (δ : ℕ∞) ≤ distance h ↔ ∀ w ∈ Code h, w ≠ 0 → δ ≤ hammingNorm w := by
  unfold distance minimumWeight
  rw [parity_bridge, le_sInf_iff]
  constructor
  · intro hh w hw hw0
    exact ENat.natCast_le_natCast.mp (hh _ ⟨w, hw0, hw, rfl⟩)
  · rintro hh _ ⟨w, hw0, hw, rfl⟩
    exact ENat.natCast_le_natCast.mpr (hh w hw hw0)

private theorem dim_lower (h : Point → Point) : 4 ≤ codeDim 2 1 h := by
  have hn := (parityCheck 2 1 h).finrank_range_add_finrank_ker
  have hr := (parityCheck 2 1 h).range.finrank_le
  have hrow : Fintype.card (Monomials 2 1 ⊕ Fin 2) = 5 := by decide
  have hpoint : Fintype.card Point = 9 := by decide
  rw [Module.finrank_pi, hrow] at hr
  rw [Module.finrank_pi, hpoint] at hn
  unfold codeDim
  omega

private def constantRow : Monomials 2 1 := ⟨![0, 0], by decide⟩
private def xRow : Fin 2 → Monomials 2 1 :=
  ![⟨![1, 0], by decide⟩, ⟨![0, 1], by decide⟩]

private theorem constantRow_eval :
    ∀ p : Point, parityMatrix 2 1 (fun _ => 0) (.inl constantRow) p = 1 := by decide
private theorem xRow_eval :
    ∀ (i : Fin 2) (p : Point), parityMatrix 2 1 (fun _ => 0) (.inl (xRow i)) p = p i := by
  decide

private theorem coord_check {h : Point → Point} {w : Point → K}
    (hw : w ∈ Code h) (r : Monomials 2 1 ⊕ Fin 2) :
    (∑ p : Point, parityMatrix 2 1 h r p * w p) = 0 := by
  exact congrFun (LinearMap.mem_ker.mp hw) r

private theorem sum_check {h : Point → Point} {w : Point → K} (hw : w ∈ Code h) :
    (∑ p : Point, w p) = 0 := by
  have hc := coord_check hw (.inl constantRow)
  exact (Finset.sum_congr rfl (fun p _ => by
    change w p = parityMatrix 2 1 (fun _ => 0) (.inl constantRow) p * w p
    rw [constantRow_eval, one_mul])).trans hc

private theorem vector_check {h : Point → Point} {w : Point → K} (hw : w ∈ Code h) :
    (∑ p : Point, w p • p) = 0 ∧ (∑ p : Point, w p • h p) = 0 := by
  constructor
  · funext i
    rw [Finset.sum_apply]
    have hc := coord_check hw (.inl (xRow i))
    refine (Finset.sum_congr rfl (fun p _ => ?_)).trans hc
    change w p * p i = parityMatrix 2 1 (fun _ => 0) (.inl (xRow i)) p * w p
    rw [xRow_eval, mul_comm]
  · funext i
    rw [Finset.sum_apply]
    have hc := coord_check hw (.inr i)
    exact (Finset.sum_congr rfl (fun p _ => mul_comm (w p) (h p i))).trans hc

private theorem sum_support {A : Type} [AddCommMonoid A] (w : Point → K)
    (term : Point → A) (hzero : ∀ p, w p = 0 → term p = 0) :
    (∑ p ∈ Finset.univ.filter (fun p => w p ≠ 0), term p) = ∑ p : Point, term p := by
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro p _ hp
  apply hzero
  simpa using hp

private theorem three_coefficients :
    ∀ a b c : K, a ≠ 0 → b ≠ 0 → c ≠ 0 → a + (b + c) = 0 → a = b ∧ a = c := by
  decide

private theorem third_point :
    ∀ x y z : Point, x + (y + z) = 0 → x + (2 : K) • (y - x) = z := by
  decide

private theorem ternary_univ : (Finset.univ : Finset K) = {0, 1, 2} := by decide

private theorem line_sum_ne_zero {h : Point → Point} (hh : SumFree 1 h)
    {x y z : Point} (hxy : x ≠ y) (hz : x + (y + z) = 0) :
    h x + (h y + h z) ≠ 0 := by
  let u : Fin 1 → Point := fun _ => y - x
  have hu : LinearIndependent K u :=
    linearIndependent_unique_iff.mpr (sub_ne_zero.mpr hxy.symm)
  have hn := hh x u hu
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) K)
    (fun c => h (x + ∑ i, c i • u i)) (fun t => h (x + t • (y - x)))
    (fun c => by simp [u, Equiv.funUnique, Equiv.piUnique])] at hn
  rw [ternary_univ] at hn
  have h01 : (0 : K) ∉ ({1, 2} : Finset K) := by decide
  have h12 : (1 : K) ≠ 2 := by decide
  simpa [Finset.sum_insert h01, Finset.sum_pair h12, add_sub_cancel, third_point x y z hz] using hn

private theorem weight_lower {h : Point → Point} (hh : SumFree 1 h) :
    ∀ w ∈ Code h, w ≠ 0 → 4 ≤ hammingNorm w := by
  intro w hw hw0
  let S := Finset.univ.filter (fun p : Point => w p ≠ 0)
  have hs : S.card = hammingNorm w := rfl
  have hmem {p : Point} (hp : p ∈ S) : w p ≠ 0 := (Finset.mem_filter.mp hp).2
  have hc : (∑ p ∈ S, w p) = 0 :=
    (sum_support w w (fun _ hp => hp)).trans (sum_check hw)
  have hp : (∑ p ∈ S, w p • p) = 0 :=
    (sum_support w (fun p => w p • p) (fun p hp => by rw [hp, zero_smul])).trans
      (vector_check hw).1
  have hf : (∑ p ∈ S, w p • h p) = 0 :=
    (sum_support w (fun p => w p • h p) (fun p hp => by rw [hp, zero_smul])).trans
      (vector_check hw).2
  have hpos := hammingNorm_pos_iff.mpr hw0
  by_contra! hlt
  have hsmall : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases hsmall with h1 | h2 | h3
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
    exact hmem (p := x) (by simp [hx]) (by simpa [hx] using hc)
  · obtain ⟨x, y, hxy, hS⟩ := Finset.card_eq_two.mp h2
    have hx : w x ≠ 0 := hmem (by simp [hS])
    have hc' : w x + w y = 0 := by simpa [hS, Finset.sum_pair hxy] using hc
    have hp' : w x • x + w y • y = 0 := by simpa [hS, Finset.sum_pair hxy] using hp
    rw [eq_neg_of_add_eq_zero_right hc', neg_smul, ← sub_eq_add_neg, ← smul_sub] at hp'
    exact hxy (sub_eq_zero.mp ((smul_eq_zero.mp hp').resolve_left hx))
  · obtain ⟨x, y, z, hxy, hxz, hyz, hS⟩ := Finset.card_eq_three.mp h3
    have hx : w x ≠ 0 := hmem (by simp [hS])
    have hy : w y ≠ 0 := hmem (by simp [hS])
    have hz : w z ≠ 0 := hmem (by simp [hS])
    have hx' : x ∉ ({y, z} : Finset Point) := by simp [hxy, hxz]
    simp only [hS, Finset.sum_insert hx', Finset.sum_pair hyz] at hc hp hf
    obtain ⟨hy', hz'⟩ := three_coefficients _ _ _ hx hy hz hc
    rw [← hy', ← hz', ← smul_add, ← smul_add] at hp hf
    exact line_sum_ne_zero hh hxy ((smul_eq_zero.mp hp).resolve_left hx)
      ((smul_eq_zero.mp hf).resolve_left hx)

private theorem plane_bound (h : Point → Point) (m r δ : ℕ)
    (hm : m = 2 ∨ m = 3) (hr : r ≤ 9)
    (hd : m + r ≤ codeDim 2 1 h) (hw : (δ : ℕ∞) ≤ distance h) :
    (3 ^ m - 1) * δ ≤ (9 - r) * 2 * 3 ^ (m - 1) := by
  have hcard : Fintype.card Point = 9 := by decide
  have hb := shortening_bound (Code h) m r δ hm (hcard ▸ hr) hd
    ((le_distance_iff h δ).mp hw)
  simpa only [hcard] using hb

private theorem dim_upper {h : Point → Point} (hh : SumFree 1 h) :
    codeDim 2 1 h ≤ 5 := by
  by_contra! hdim
  have hb := plane_bound h 2 4 4 (.inl rfl) (by decide) hdim
    ((le_distance_iff h 4).mpr (weight_lower hh))
  change 32 ≤ 30 at hb
  omega

private theorem not_six_le_distance (h : Point → Point) :
    ¬ (6 : ℕ∞) ≤ distance h := by
  intro hd
  have hb := plane_bound h 3 1 6 (.inr rfl) (by decide) (dim_lower h) hd
  change 156 ≤ 144 at hb
  omega

private theorem not_five_le_distance_of_dim_five (h : Point → Point)
    (hdim : 5 ≤ codeDim 2 1 h) : ¬ (5 : ℕ∞) ≤ distance h := by
  intro hd
  have hb := plane_bound h 3 2 5 (.inr rfl) (by decide) hdim hd
  change 130 ≤ 126 at hb
  omega

private theorem distance_eq_four_or_five {h : Point → Point} (hh : SumFree 1 h) :
    distance h = 4 ∨ distance h = 5 := by
  have hfinite : distance h ≠ ⊤ := by
    intro ht
    exact not_six_le_distance h (ht ▸ le_top)
  let d := (distance h).toNat
  have hd : (d : ℕ∞) = distance h := ENat.natCast_toNat hfinite
  have hlo := (le_distance_iff h 4).mpr (weight_lower hh)
  rw [← hd] at hlo
  have hlo' : 4 ≤ d := ENat.natCast_le_natCast.mp hlo
  have hhi : d < 6 := by
    by_contra! hn
    exact not_six_le_distance h (hd ▸ ENat.natCast_le_natCast.mpr hn)
  have hcases : d = 4 ∨ d = 5 := by omega
  rcases hcases with h4 | h5
  · exact .inl (by rw [← hd, h4]; rfl)
  · exact .inr (by rw [← hd, h5]; rfl)

private theorem distance_eq_four_of_dim_five {h : Point → Point} (hh : SumFree 1 h)
    (hdim : 5 ≤ codeDim 2 1 h) : distance h = 4 := by
  rcases distance_eq_four_or_five hh with h4 | h5
  · exact h4
  · exact (not_five_le_distance_of_dim_five h hdim h5.ge).elim

/-- Every first-order sum-free map on the ternary plane gives one of these three pairs. -/
private theorem range_subset (h : Point → Point) (hh : SumFree 1 h) :
    (codeDim 2 1 h, distance h) = (4, 4) ∨
    (codeDim 2 1 h, distance h) = (4, 5) ∨
    (codeDim 2 1 h, distance h) = (5, 4) := by
  have hlo := dim_lower h
  have hhi := dim_upper hh
  have hdim : codeDim 2 1 h = 4 ∨ codeDim 2 1 h = 5 := by omega
  rcases hdim with h4 | h5
  · rcases distance_eq_four_or_five hh with hd | hd
    · exact .inl (by rw [h4, hd])
    · exact .inr (.inl (by rw [h4, hd]))
  · exact .inr (.inr (by rw [h5, distance_eq_four_of_dim_five hh h5.ge]))

private def splitWord (p : Point) : K :=
  if p = ![0, 0] ∨ p = ![1, 1] then 1 else
  if p = ![0, 1] ∨ p = ![1, 0] then 2 else 0

private theorem distance_le_of_word {h : Point → Point} {w : Point → K}
    (hw : w ∈ Code h) (hw0 : w ≠ 0) : distance h ≤ hammingNorm w := by
  unfold distance minimumWeight
  rw [parity_bridge]
  exact sInf_le ⟨w, hw0, hw, rfl⟩

private theorem split_square_distance : distance g = 4 := by
  have hw : splitWord ≠ 0 ∧ parityCheck 2 1 g splitWord = 0 ∧
      hammingNorm splitWord = 4 := by decide
  apply le_antisymm
  · have hb := distance_le_of_word hw.2.1 hw.1
    rw [hw.2.2] at hb
    exact hb
  · exact (le_distance_iff g 4).mpr (weight_lower witnesses_sumFree.2)

/-- The attainable dimension and minimum-weight pairs for the original ternary-plane code. -/
theorem ternary_plane_range (k : ℕ) (d : ℕ∞) :
    (∃ h : Point → Point, D5.S3.Arith.SumFreeCodeMinimumWeightRefutation.SumFree K 1 h ∧
      codeDim 2 1 h = k ∧ minimumWeight K 2 1 h = d) ↔
      (k, d) = (4, 4) ∨ (k, d) = (4, 5) ∨ (k, d) = (5, 4) := by
  simp only [sum_free_bridge]
  constructor
  · rintro ⟨h, hh, rfl, rfl⟩
    exact range_subset h hh
  · rintro (h44 | h45 | h54)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h44
      exact ⟨g, witnesses_sumFree.2, witness_dimensions.2, split_square_distance⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h45
      have hmin := (le_distance_iff F 5).mpr F_weight_lower
      have hc := range_subset F F_sumFree
      rcases hc with h | h | h
      · rw [(Prod.mk.inj h).2] at hmin
        exact (by decide : ¬ (5 : ℕ∞) ≤ 4) hmin |>.elim
      · exact ⟨F, F_sumFree, (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
      · rw [(Prod.mk.inj h).2] at hmin
        exact (by decide : ¬ (5 : ℕ∞) ≤ 4) hmin |>.elim
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h54
      exact ⟨f, witnesses_sumFree.1, witness_dimensions.1,
        distance_eq_four_of_dim_five witnesses_sumFree.1 witness_dimensions.1.ge⟩

end D5.S3.Arith.Additive.HouZhaoTernaryPlaneRange
