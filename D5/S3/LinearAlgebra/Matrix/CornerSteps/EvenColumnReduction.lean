/- GID: D5/S3/LinearAlgebra/Matrix/CornerSteps/EvenColumnReduction
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/CornerSteps/EvenColumnReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Column reduction for congruence blocks of SL, and Euclid with even quotients. -/

import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Group
import Mathlib.Tactic.Abel

/-!
# Column reduction with even quotients

`shear v w` is the matrix `1 + v wᵀ` with `w · v = 0`. Two results on subgroups `H` of `SL(ι, R)`
are proved here.

* `block_inf_congruence_le`: if `H` contains the transvections `E_ij(r)` with `d ∣ r` of a block and
  can move the first column of every matrix of a smaller block that is `≡ 1` modulo `d` to a unit
  vector, then `H` contains all matrices of the block that are `≡ 1` modulo `d`.
* `exists_move_to_odd_indicator`: over `ℤ` the transvections `E_ij(2)` and the diagonal matrices
  with two entries `-1` move a primitive vector to the indicator of its odd coordinates.
-/

set_option autoImplicit false

namespace D5.S3.LinearAlgebra.Matrix.CornerSteps.EvenColumnReduction

open _root_.Matrix hiding transvection
open _root_.Matrix.SpecialLinearGroup (transvection)

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-! ### Shears, blocks and congruence subgroups -/

/-- The rank-one unimodular matrix `1 + v wᵀ` with `w · v = 0`. -/
def shear (v w : ι → R) (h : w ⬝ᵥ v = 0) : SpecialLinearGroup ι R :=
  ⟨1 + vecMulVec v w, by
    rw [vecMulVec_eq Unit, det_one_add_mul_comm, det_unique, Matrix.add_apply, one_apply_eq,
      replicateRow_mul_replicateCol_apply, h, add_zero]⟩

/-- The matrices of determinant one that differ from the identity only in the rows and columns
with index in `S`. -/
def blockSubgroup (S : Finset ι) : Subgroup (SpecialLinearGroup ι R) where
  carrier := {g | ∀ j ∉ S, (∀ i, g.1 i j = (1 : Matrix ι ι R) i j) ∧
    ∀ i, g.1 j i = (1 : Matrix ι ι R) j i}
  one_mem' := fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩
  mul_mem' := by
    intro g h hg hh j hj
    constructor
    · intro i
      rw [SpecialLinearGroup.coe_mul, Matrix.mul_apply]
      simp only [(hh j hj).1, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      simpa [Matrix.one_apply] using (hg j hj).1 i
    · intro i
      rw [SpecialLinearGroup.coe_mul, Matrix.mul_apply]
      simp only [(hg j hj).2, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      simpa [Matrix.one_apply] using (hh j hj).2 i
  inv_mem' := by
    intro g hg j hj
    have h1 : g.1 *ᵥ Pi.single j 1 = Pi.single j 1 := by
      ext i
      rw [mulVec_single_one, Matrix.col_apply, (hg j hj).1 i, Matrix.one_apply, Pi.single_apply]
    have h2 : Pi.single j 1 ᵥ* g.1 = Pi.single j 1 := by
      ext i
      rw [single_one_vecMul, Matrix.row_apply, (hg j hj).2 i, Matrix.one_apply, Pi.single_apply]
      simp only [eq_comm]
    have h3 : (g⁻¹).1 *ᵥ Pi.single j 1 = Pi.single j 1 := by
      conv_lhs => rw [← h1, mulVec_mulVec, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
        SpecialLinearGroup.coe_one, one_mulVec]
    have h4 : Pi.single j 1 ᵥ* (g⁻¹).1 = Pi.single j 1 := by
      conv_lhs => rw [← h2, vecMul_vecMul, ← SpecialLinearGroup.coe_mul, mul_inv_cancel,
        SpecialLinearGroup.coe_one, vecMul_one]
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := congrFun h3 i
      rwa [mulVec_single_one, Matrix.col_apply, Pi.single_apply, ← Matrix.one_apply] at this
    · have := congrFun h4 i
      rw [single_one_vecMul, Matrix.row_apply, Pi.single_apply] at this
      rw [this, Matrix.one_apply]
      simp only [eq_comm]

/-- The principal congruence subgroup `Γ(d)`: the matrices of determinant one with
`d ∣ g_ij - δ_ij` for all `i` and `j`. -/
def congruenceSubgroup (d : R) : Subgroup (SpecialLinearGroup ι R) :=
  (SpecialLinearGroup.map (Ideal.Quotient.mk (Ideal.span {d}))).ker.copy
    {g | ∀ i j, d ∣ g.1 i j - (1 : Matrix ι ι R) i j} (by
      ext g
      rw [SetLike.mem_coe, MonoidHom.mem_ker, SpecialLinearGroup.ext_iff]
      refine forall₂_congr fun i j => ?_
      have h1 : (SpecialLinearGroup.map (Ideal.Quotient.mk (Ideal.span {d})) g) i j =
          Ideal.Quotient.mk (Ideal.span {d}) (g.1 i j) := rfl
      have h2 : (1 : SpecialLinearGroup ι (R ⧸ Ideal.span {d})) i j =
          Ideal.Quotient.mk (Ideal.span {d}) ((1 : Matrix ι ι R) i j) := by
        rw [SpecialLinearGroup.coe_one, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
      rw [h1, h2, Ideal.Quotient.eq, Ideal.mem_span_singleton])

instance normal_congruenceSubgroup (d : R) : (congruenceSubgroup (ι := ι) d).Normal := by
  rw [congruenceSubgroup, Subgroup.copy_eq]
  exact MonoidHom.normal_ker _

/-- The diagonal matrix with entries `-1` at the two positions `i ≠ j` and `1` elsewhere. -/
def signPair {i j : ι} (hij : i ≠ j) : SpecialLinearGroup ι R :=
  ⟨diagonal fun k => if k = i ∨ k = j then -1 else 1, by
    have : ∀ k, (if k = i ∨ k = j then (-1 : R) else 1) =
        (if k = i then -1 else 1) * (if k = j then -1 else 1) := by
      intro k
      by_cases h : k = i
      · subst h; simp [hij]
      · simp [h]
    rw [det_diagonal, Finset.prod_congr rfl fun k _ => this k, Finset.prod_mul_distrib]
    simp⟩

/-- A shear adds to `x` the multiple `w · x` of `v`. -/
theorem shear_mulVec (v w : ι → R) (h : w ⬝ᵥ v = 0) (x : ι → R) :
    (shear v w h).1 *ᵥ x = x + (w ⬝ᵥ x) • v := by
  rw [show (shear v w h).1 = 1 + vecMulVec v w from rfl, add_mulVec, one_mulVec, vecMulVec_mulVec]
  ext i; simp [mul_comm]

/-- The rows `w` with `w · v = 0` for which `1 + v wᵀ` lies in the subgroup `H`. -/
def shearRows (H : Subgroup (SpecialLinearGroup ι R)) (v : ι → R) : AddSubgroup (ι → R) where
  carrier := {w | ∃ h : w ⬝ᵥ v = 0, shear v w h ∈ H}
  zero_mem' := ⟨zero_dotProduct v, by
    have : shear v 0 (zero_dotProduct v) = 1 := Subtype.ext (by simp [shear])
    rw [this]; exact H.one_mem⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by rw [add_dotProduct, ha, hb, add_zero], ?_⟩
    convert H.mul_mem ha' hb' using 1
    refine Subtype.ext (Matrix.mulVec_injective (funext fun x => ?_))
    rw [SpecialLinearGroup.coe_mul, ← mulVec_mulVec]
    simp only [shear_mulVec, dotProduct_add, dotProduct_smul, ha, smul_eq_mul, mul_zero, add_zero,
      add_dotProduct, add_smul]
    abel
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨by rw [neg_dotProduct, ha, neg_zero], ?_⟩
    convert H.inv_mem ha' using 1
    rw [eq_inv_iff_mul_eq_one]
    refine Subtype.ext (Matrix.mulVec_injective (funext fun x => ?_))
    rw [SpecialLinearGroup.coe_mul, ← mulVec_mulVec]
    simp [shear_mulVec, dotProduct_add, dotProduct_smul, ha]

/-- The columns `v` with `w · v = 0` for which `1 + v wᵀ` lies in the subgroup `H`. -/
def shearColumns (H : Subgroup (SpecialLinearGroup ι R)) (w : ι → R) : AddSubgroup (ι → R) where
  carrier := {v | ∃ h : w ⬝ᵥ v = 0, shear v w h ∈ H}
  zero_mem' := ⟨dotProduct_zero w, by
    have : shear 0 w (dotProduct_zero w) = 1 := Subtype.ext (by simp [shear])
    rw [this]; exact H.one_mem⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by rw [dotProduct_add, ha, hb, add_zero], ?_⟩
    convert H.mul_mem ha' hb' using 1
    refine Subtype.ext (Matrix.mulVec_injective (funext fun x => ?_))
    rw [SpecialLinearGroup.coe_mul, ← mulVec_mulVec]
    simp only [shear_mulVec, dotProduct_add, dotProduct_smul, hb, smul_eq_mul, mul_zero, add_zero,
      smul_add]
    abel
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨by rw [dotProduct_neg, ha, neg_zero], ?_⟩
    convert H.inv_mem ha' using 1
    rw [eq_inv_iff_mul_eq_one]
    refine Subtype.ext (Matrix.mulVec_injective (funext fun x => ?_))
    rw [SpecialLinearGroup.coe_mul, ← mulVec_mulVec]
    simp [shear_mulVec, dotProduct_add, dotProduct_smul, ha]

/-- Matrices of determinant one preserve unimodular vectors. -/
theorem exists_dual_mulVec (g : SpecialLinearGroup ι R) {y : ι → R}
    (h : ∃ w : ι → R, w ⬝ᵥ y = 1) : ∃ w : ι → R, w ⬝ᵥ (g.1 *ᵥ y) = 1 := by
  obtain ⟨w, hw⟩ := h
  refine ⟨w ᵥ* (g⁻¹).1, ?_⟩
  rw [← dotProduct_mulVec, mulVec_mulVec, ← SpecialLinearGroup.coe_mul, inv_mul_cancel]
  simpa using hw

/-- For `i ≠ j` in `S` the transvection `E_ij(r)` lies in the block `S` and in `Γ(d)` for every
divisor `d` of `r`, and the sign pair at `i` and `j` lies in the block `S` and in `Γ(2)`. -/
theorem generator_mem_block {S : Finset ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    (∀ d r : R, d ∣ r → transvection hij r ∈ blockSubgroup S ⊓ congruenceSubgroup d) ∧
    (signPair hij : SpecialLinearGroup ι R) ∈ blockSubgroup S ⊓ congruenceSubgroup 2 := by
  constructor
  · refine fun d r hd => ⟨fun k hk => ?_, fun k l => ?_⟩
    · have h1 : i ≠ k := by rintro rfl; exact hk hi
      have h2 : j ≠ k := by rintro rfl; exact hk hj
      simp [SpecialLinearGroup.transvection_coe, h1, h2]
    · rw [SpecialLinearGroup.transvection_coe, Matrix.add_apply, add_sub_cancel_left,
        Matrix.single_apply]
      split_ifs
      · exact hd
      · exact dvd_zero d
  · refine ⟨fun k hk => ?_, fun k l => ?_⟩
    · have h1 : k ≠ i := by rintro rfl; exact hk hi
      have h2 : k ≠ j := by rintro rfl; exact hk hj
      refine ⟨fun l => ?_, fun l => ?_⟩
      · by_cases h : l = k
        · subst h; simp [signPair, h1, h2]
        · simp [signPair, h]
      · by_cases h : k = l
        · subst h; simp [signPair, h1, h2]
        · simp [signPair, h]
    · by_cases h : k = l
      · subst h
        by_cases h : k = i ∨ k = j
        · exact ⟨-1, by simp [signPair, h]; ring⟩
        · simp [signPair, h]
      · simp [signPair, h]

/-! ### Column reduction -/

private theorem eq_one_of_mem_block {S : Finset ι} (hS : S.card ≤ 1)
    {g : SpecialLinearGroup ι R} (hg : g ∈ blockSubgroup S) : g = 1 := by
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_one]
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact Subsingleton.elim _ _
  obtain ⟨c, hc⟩ := Finset.card_le_one_iff_subset_singleton.1 hS
  have hoff : ∀ i j, ¬ (i = c ∧ j = c) → g.1 i j = (1 : Matrix ι ι R) i j := by
    intro i j hij
    by_cases hj : j = c
    · have hi : i ∉ S := fun h => hij ⟨Finset.mem_singleton.1 (hc h), hj⟩
      exact (hg i hi).2 j
    · have hj' : j ∉ S := fun h => hj (Finset.mem_singleton.1 (hc h))
      exact (hg j hj').1 i
  have hdiag : g.1 = diagonal (Function.update (fun _ => (1 : R)) c (g.1 c c)) := by
    ext i j
    by_cases hij : i = c ∧ j = c
    · obtain ⟨rfl, rfl⟩ := hij; simp
    · rw [hoff i j hij, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases h : i = j
      · subst h
        have : i ≠ c := fun h => hij ⟨h, h⟩
        simp [this]
      · simp [h]
  have hdet := g.2
  rw [hdiag, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ c)] at hdet
  have hcc : g.1 c c = 1 := by simpa using hdet
  ext i j
  by_cases hij : i = c ∧ j = c
  · obtain ⟨rfl, rfl⟩ := hij; simpa using hcc
  · exact hoff i j hij

private theorem shear_single_mem (H : Subgroup (SpecialLinearGroup ι R)) (d : R) (S : Finset ι)
    (hE : ∀ i ∈ S, ∀ j ∈ S, ∀ hij : i ≠ j, ∀ r, d ∣ r → transvection hij r ∈ H)
    (c : ι) (hc : c ∈ S) (w : ι → R) (hw : ∀ j ∉ S, w j = 0) (hI : ∀ i, d ∣ w i)
    (hwc : w c = 0) :
    shear (Pi.single c 1) w (by simp [hwc]) ∈ H := by
  suffices h : w ∈ shearRows H (Pi.single c 1) from h.2
  rw [← Finset.univ_sum_single w]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  by_cases hi : w i = 0
  · rw [hi, Pi.single_zero]; exact AddSubgroup.zero_mem _
  have hiS : i ∈ S := by by_contra h; exact hi (hw i h)
  have hic : c ≠ i := by rintro rfl; exact hi hwc
  refine ⟨by simp [hic], ?_⟩
  convert hE c hc i hiS hic (w i) (hI i) using 1
  refine Subtype.ext (Matrix.mulVec_injective (funext fun x => ?_))
  rw [shear_mulVec, SpecialLinearGroup.transvection_coe, add_mulVec, one_mulVec,
    single_mulVec_eq, single_dotProduct]

/-- **Column reduction.** Let `d ∈ R` and let `H` contain the transvections `E_ij(r)` with
`d ∣ r` and `i ≠ j` in `S`. Suppose that in every smaller block `S'` with at least two elements,
every unimodular column that is supported in `S'` and congruent to the unit vector `e_c` modulo `d`
is moved to `e_c` by an element of `H` that lies in the block `S'` and in `Γ(d)`. Then `H` contains
every matrix of the block `S` that lies in `Γ(d)`. -/
theorem block_inf_congruence_le (d : R) (H : Subgroup (SpecialLinearGroup ι R)) (S : Finset ι)
    (hE : ∀ i ∈ S, ∀ j ∈ S, ∀ hij : i ≠ j, ∀ r, d ∣ r → transvection hij r ∈ H)
    (hcol : ∀ S' ⊆ S, 2 ≤ S'.card → ∀ c ∈ S', ∀ y : ι → R, (∀ j ∉ S', y j = 0) →
      (∃ w : ι → R, w ⬝ᵥ y = 1) → (∀ i, d ∣ y i - (Pi.single c 1 : ι → R) i) →
      ∃ h ∈ H, h ∈ blockSubgroup S' ⊓ congruenceSubgroup d ∧
        h.1 *ᵥ y = Pi.single c 1) :
    blockSubgroup S ⊓ congruenceSubgroup d ≤ H := by
  have key : ∀ m : ℕ, ∀ S' ⊆ S, S'.card = m → ∀ g : SpecialLinearGroup ι R,
      g ∈ blockSubgroup S' → g ∈ congruenceSubgroup d → g ∈ H := by
    intro m
    induction m with
    | zero =>
      intro S' _ hcard g hg _
      rw [eq_one_of_mem_block (by omega) hg]; exact H.one_mem
    | succ m ih =>
      intro S' hS' hcard g hg hgI
      by_cases hm : m = 0
      · rw [eq_one_of_mem_block (by omega) hg]; exact H.one_mem
      obtain ⟨c, hc⟩ : S'.Nonempty := Finset.card_pos.1 (by omega)
      have hcolc : g.1 *ᵥ Pi.single c 1 = fun i => g.1 i c := by
        ext i; simp
      obtain ⟨h, hH, ⟨hsupp, hhI⟩, hy⟩ := hcol S' hS' (by omega) c hc (fun i => g.1 i c)
        (fun j hj => by
          rw [(hg j hj).2 c, Matrix.one_apply_ne]
          rintro rfl; exact hj hc)
        ⟨fun i => (g⁻¹).1 c i, by
          have h1 : (g⁻¹ * g).1 c c = 1 := by simp
          rw [SpecialLinearGroup.coe_mul, Matrix.mul_apply] at h1
          exact h1⟩
        (fun i => by
          have := hgI i c
          rwa [Matrix.one_apply, ← Pi.single_apply c (1 : R) i] at this)
      -- the new matrix `h * g`
      set g₁ := h * g with hg₁
      have hg₁S : g₁ ∈ blockSubgroup S' := mul_mem hsupp hg
      have hg₁I : ∀ i j, d ∣ g₁.1 i j - (1 : Matrix ι ι R) i j :=
        (congruenceSubgroup d).mul_mem hhI hgI
      have hg₁c : ∀ i, g₁.1 i c = (1 : Matrix ι ι R) i c := by
        intro i
        have : g₁.1 *ᵥ Pi.single c 1 = Pi.single c 1 := by
          rw [hg₁, SpecialLinearGroup.coe_mul, ← mulVec_mulVec, hcolc, hy]
        have := congrFun this i
        rw [mulVec_single_one] at this
        rw [Matrix.one_apply, ← Pi.single_apply c (1 : R) i]
        exact this
      -- clear the row
      let w : ι → R := fun j => if j = c then 0 else - g₁.1 c j
      have hwc : w c = 0 := by simp [w]
      have hwS : ∀ j ∉ S', w j = 0 := by
        intro j hj
        have hjc : j ≠ c := by rintro rfl; exact hj hc
        have := (hg₁S j hj).1 c
        simp [w, hjc, this, hjc.symm]
      have hwI : ∀ i, d ∣ w i := by
        intro i
        by_cases hi : i = c
        · simp [w, hi]
        · have := hg₁I c i
          rw [Matrix.one_apply_ne (Ne.symm hi), sub_zero] at this
          simpa [w, hi] using this
      have hs : shear (Pi.single c 1) w (by simp [hwc]) ∈ H :=
        shear_single_mem H d S' (fun i hi j hj hij r hr => hE i (hS' hi) j (hS' hj) hij r hr)
          c hc w hwS hwI hwc
      set s := shear (Pi.single c 1) w (by simp [hwc]) with hsdef
      have hentry : ∀ i j, (g₁ * s).1 i j = g₁.1 i j + (1 : Matrix ι ι R) i c * w j := by
        intro i j
        rw [SpecialLinearGroup.coe_mul, hsdef, show (shear (Pi.single c 1) w _).1 =
          1 + vecMulVec (Pi.single c 1) w from rfl, Matrix.mul_add, Matrix.mul_one,
          Matrix.add_apply, mul_vecMulVec, vecMulVec_apply, mulVec_single_one, ← hg₁c i]
        rfl
      have hmem : g₁ * s ∈ H := by
        apply ih (S'.erase c) ((Finset.erase_subset _ _).trans hS')
          (by rw [Finset.card_erase_of_mem hc]; omega)
        · intro j hj
          by_cases hjc : j = c
          · subst hjc
            refine ⟨fun i => by rw [hentry, hwc, mul_zero, add_zero, hg₁c], fun i => ?_⟩
            rw [hentry, Matrix.one_apply_eq, one_mul]
            by_cases hi : i = j
            · subst hi; rw [hwc, add_zero, hg₁c]
            · simp [w, hi, Ne.symm hi]
          · have hjS : j ∉ S' := fun h => hj (Finset.mem_erase.2 ⟨hjc, h⟩)
            refine ⟨fun i => ?_, fun i => ?_⟩
            · rw [hentry, hwS j hjS, mul_zero, add_zero, (hg₁S j hjS).1]
            · rw [hentry, Matrix.one_apply_ne hjc, zero_mul, add_zero, (hg₁S j hjS).2]
        · intro i j
          rw [hentry, add_sub_right_comm]
          exact dvd_add (hg₁I i j) ((hwI j).mul_left _)
      have h1 : g = h⁻¹ * (g₁ * s) * s⁻¹ := by rw [hg₁]; group
      rw [h1]
      exact H.mul_mem (H.mul_mem (H.inv_mem hH) hmem) (H.inv_mem hs)
  exact fun g hg => key S.card S subset_rfl rfl g hg.1 hg.2

/-! ### Euclid with even quotients -/

/-- **Euclid with even quotients.** Let `S` have at least two elements and let `y` be a primitive
integral vector supported in `S`. A subgroup `H` of `SL(ι, ℤ)` that contains the transvections
`E_ij(2)` and the sign pairs with `i ≠ j` in `S` has an element in the block `S` and in `Γ(2)` that
moves `y` to the indicator of its odd entries. -/
theorem exists_move_to_odd_indicator (S : Finset ι) (hS : 2 ≤ S.card)
    (H : Subgroup (SpecialLinearGroup ι ℤ))
    (hE : ∀ i ∈ S, ∀ j ∈ S, ∀ hij : i ≠ j, transvection hij (2 : ℤ) ∈ H)
    (hD : ∀ i ∈ S, ∀ j ∈ S, ∀ hij : i ≠ j, signPair hij ∈ H)
    (y : ι → ℤ) (hy : ∀ j ∉ S, y j = 0) (hprim : ∃ w : ι → ℤ, w ⬝ᵥ y = 1) :
    ∃ h ∈ H, h ∈ blockSubgroup S ⊓ congruenceSubgroup 2 ∧
      h.1 *ᵥ y = fun i => y i % 2 := by
  have key : ∀ m : ℕ, ∀ y : ι → ℤ, ∑ i, (2 * y i - 1).natAbs = m → (∀ j ∉ S, y j = 0) →
      (∃ w : ι → ℤ, w ⬝ᵥ y = 1) →
      ∃ h ∈ H, h ∈ blockSubgroup S ⊓ congruenceSubgroup 2 ∧
        h.1 *ᵥ y = fun i => y i % 2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro y hm hy hprim
    by_cases hstep : ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        (2 * (y i + 2 * s * y j) - 1).natAbs < (2 * y i - 1).natAbs
    · obtain ⟨i, hi, j, hj, hij, s, hs, hlt⟩ := hstep
      have hT : transvection hij (2 * s) ∈ H := by
        rcases hs with rfl | rfl
        · simpa using hE i hi j hj hij
        · have := H.inv_mem (hE i hi j hj hij)
          rw [SpecialLinearGroup.transvection_inv] at this
          simpa using this
      have hTS := (generator_mem_block (R := ℤ) hi hj hij).1 2 (2 * s) (Dvd.intro _ rfl)
      set y' := (transvection hij (2 * s)).1 *ᵥ y with hy'
      have hy'v : ∀ k, y' k = if k = i then y i + 2 * s * y j else y k := by
        intro k
        rw [hy', SpecialLinearGroup.transvection_coe, add_mulVec, one_mulVec, single_mulVec_eq,
          Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        split_ifs with h
        · rw [h]; ring
        · ring
      have hsum : ∑ k, (2 * y' k - 1).natAbs < m := by
        rw [← hm]
        apply Finset.sum_lt_sum
        · intro k _
          rw [hy'v]
          split_ifs with h
          · subst h; exact hlt.le
          · exact le_rfl
        · exact ⟨i, Finset.mem_univ i, by rw [hy'v]; simpa using hlt⟩
      obtain ⟨h, hH, hhS, hhy⟩ := ih _ hsum y' rfl
        (fun k hk => by
          have hki : k ≠ i := by rintro rfl; exact hk hi
          rw [hy'v, ite_eq_right hki, hy k hk])
        (exists_dual_mulVec _ hprim)
      refine ⟨h * transvection hij (2 * s), H.mul_mem hH hT, mul_mem hhS hTS, ?_⟩
      rw [SpecialLinearGroup.coe_mul, ← mulVec_mulVec, ← hy', hhy]
      ext k
      show y' k % 2 = y k % 2
      rw [hy'v]
      split_ifs with h
      · subst h; rw [mul_assoc]; omega
      · rfl
    · push Not at hstep
      -- all nonzero entries have the same absolute value
      have hle : ∀ i j, y j ≠ 0 → (y i).natAbs ≤ (y j).natAbs := by
        intro i j hj0
        by_cases hij : i = j
        · rw [hij]
        by_cases hi : i ∈ S
        · have hj : j ∈ S := by by_contra h; exact hj0 (hy j h)
          have h1 := hstep i hi j hj hij 1 (Or.inl rfl)
          have h2 := hstep i hi j hj hij (-1) (Or.inr rfl)
          omega
        · rw [hy i hi]; simp
      obtain ⟨w, hw⟩ := hprim
      obtain ⟨j, hj0⟩ : ∃ j, y j ≠ 0 := by
        by_contra h
        push Not at h
        have : y = 0 := funext h
        rw [this, dotProduct_zero] at hw
        exact zero_ne_one hw
      have hdvd : y j ∣ 1 := by
        rw [← hw]
        apply Finset.dvd_sum
        intro i _
        by_cases hi0 : y i = 0
        · simp [hi0]
        · have h1 := hle i j hj0
          have h2 := hle j i hi0
          exact (Int.natAbs_dvd_natAbs.1 (by rw [le_antisymm h1 h2])).mul_left _
      have hj1 : (y j).natAbs = 1 := Int.isUnit_iff_natAbs_eq.1 (isUnit_of_dvd_one hdvd)
      have hval : ∀ i, y i = 0 ∨ y i = 1 ∨ y i = -1 := by
        intro i
        have := hle i j hj0
        omega
      by_cases hneg : ∃ i, y i = -1
      · obtain ⟨i, hi⟩ := hneg
        have hiS : i ∈ S := by by_contra h; rw [hy i h] at hi; omega
        have hother : ∀ k, k ≠ i → y k = 0 := by
          intro k hki
          by_contra hk0
          have hkS : k ∈ S := by by_contra h; exact hk0 (hy k h)
          have h1 := hstep i hiS k hkS hki.symm 1 (Or.inl rfl)
          have h2 := hstep i hiS k hkS hki.symm (-1) (Or.inr rfl)
          rcases hval k with h | h | h <;> rw [h, hi] at h1 h2 <;> simp_all
        obtain ⟨k, hkS, hki⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) i
        refine ⟨signPair hki.symm, hD i hiS k hkS _,
          (generator_mem_block (R := ℤ) hiS hkS hki.symm).2, ?_⟩
        ext l
        simp only [signPair, mulVec_diagonal]
        by_cases hl : l = i
        · subst hl; simp [hi]
        · simp [hother l hl]
      · refine ⟨1, H.one_mem, one_mem _, ?_⟩
        rw [SpecialLinearGroup.coe_one, one_mulVec]
        ext i
        rcases hval i with h | h | h
        · simp [h]
        · simp [h]
        · exact absurd ⟨i, h⟩ hneg
  exact key _ y rfl hy hprim

end D5.S3.LinearAlgebra.Matrix.CornerSteps.EvenColumnReduction
