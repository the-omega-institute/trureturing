/- GID: D5/S3/StatisticalMechanics/Sandpiles/GaoLiCriticalGroupUpper
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/Sandpiles/GaoLiCriticalGroupUpper
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.GroupTheory.Index]
   utility: none
   digest: Mass annihilation and column relations yield upper bounds on the critical group order. -/
import D5.S3.StatisticalMechanics.Sandpiles.GaoLiColumnRelations
import Mathlib.GroupTheory.Index

open scoped BigOperators Matrix
open Finset Matrix

namespace GaoLiStrongPath

private theorem widthPairing_zeroSpike (n : ℕ) :
    pathKernelVector (n + 1) ⬝ᵥ (Pi.single (0 : Fin (n + 1)) (1 : ℤ)) = 1 := by
  simp [dotProduct_single, pathKernelEntry]

noncomputable def columnGenerator {n m : ℕ} (b : Fin (m + 1)) : CornerGroup n m :=
  columnClass b (Pi.single (0 : Fin (n + 1)) 1)

private theorem singular_decompose {n m : ℕ} (hn : 1 ≤ n) (hs : (n + 1) % 3 = 2)
    (b : Fin (m + 1)) (hb : 0 < b.val) (f : Fin (n + 1) → ℤ) :
    columnClass b f - (pathKernelVector (n + 1) ⬝ᵥ f) • columnGenerator (n := n) b ∈
      earlierColumns b.val := by
  let t := pathKernelVector (n + 1) ⬝ᵥ f
  let g : Fin (n + 1) → ℤ := f - t • Pi.single 0 1
  have hg : pathKernelVector (n + 1) ⬝ᵥ g = 0 := by
    dsimp only [g]
    rw [dotProduct_sub, dotProduct_smul, widthPairing_zeroSpike, smul_eq_mul, mul_one, sub_self]
  obtain ⟨v, hv⟩ := (pathBlock_mem_range_iff hn hs g).mpr hg
  change (pathBlock (n + 1) *ᵥ v) = g at hv
  have h := pathBlock_column_mem_earlier b hb v
  rw [hv, show columnClass b g = columnClass b f - t • columnGenerator b by
    rw [show g = f - t • Pi.single 0 1 from rfl, map_sub, map_smul, columnGenerator]] at h
  exact h

theorem pathWeight_positive {m : ℕ} (b : Fin (m + 1)) : 0 < pathWeight b := by
  rw [pathWeight_eq]
  split_ifs <;> omega

theorem pathWeight_le_three {m : ℕ} (b : Fin (m + 1)) : pathWeight b ≤ 3 := by
  rw [pathWeight_eq]
  split_ifs <;> omega

/-- The singular column generator has order dividing twice the width times its
column weight in the quotient by all earlier columns. -/
theorem singular_column_multiple_mem_earlier {n m : ℕ}
    (hn : 1 ≤ n) (hs : (n + 1) % 3 = 2) (b : Fin (m + 1)) (hb : 0 < b.val) :
    (2 * ((n + 1 : ℕ) : ℤ) * pathWeight b) • columnGenerator (n := n) b ∈
      earlierColumns b.val := by
  let f (x : Fin (n + 1)) := pathWeight b * (pathWeight x * pathKernelVector (n + 1) x)
  have hf : columnClass b f = 0 := weighted_column_relation hn hs b
  have hp : pathKernelVector (n + 1) ⬝ᵥ f = 2 * ((n + 1 : ℕ) : ℤ) * pathWeight b := by
    have he : f = pathWeight b • (fun x => pathWeight x * pathKernelVector (n + 1) x) := rfl
    rw [he, dotProduct_smul, pathKernel_weighted_pairing hs, smul_eq_mul, mul_comm]
  have h := singular_decompose hn hs b hb f
  rw [hf, hp, zero_sub] at h
  exact (earlierColumns b.val).neg_mem_iff.mp h

private theorem earlierColumns_succ {n m : ℕ} (b : Fin (m + 1)) :
    earlierColumns (n := n) (m := m) (b.val + 1) =
      earlierColumns b.val ⊔ LinearMap.range (columnClass b) := by
  apply le_antisymm
  · apply iSup_le
    intro c
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ c.property) with hc | hc
    · exact le_trans (le_iSup (fun c : {c : Fin (m + 1) // c.val < b.val} =>
        LinearMap.range (columnClass c.val)) ⟨c.val, hc⟩) le_sup_left
    · have he : c.val = b := Fin.ext hc
      rw [he]
      exact le_sup_right
  · apply sup_le
    · apply iSup_le
      intro c
      exact le_iSup (fun c : {c : Fin (m + 1) // c.val < b.val + 1} =>
        LinearMap.range (columnClass c.val)) ⟨c.val, by omega⟩
    · exact le_iSup (fun c : {c : Fin (m + 1) // c.val < b.val + 1} =>
        LinearMap.range (columnClass c.val)) ⟨b, by omega⟩

private theorem firstColumns_eq {n m : ℕ} :
    earlierColumns (n := n) (m := m) 1 = LinearMap.range (columnClass (0 : Fin (m + 1))) := by
  apply le_antisymm
  · apply iSup_le
    intro c
    have he : c.val = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ c.property))
    rw [he]
  · exact le_iSup (fun c : {c : Fin (m + 1) // c.val < 1} =>
      LinearMap.range (columnClass c.val)) ⟨0, by simp⟩

private theorem earlierColumns_full {n m : ℕ} :
    earlierColumns (n := n) (m := m) (m + 1) = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective
    (LinearMap.range (reducedLaplacian (corner n m)).mulVecLin) y
  have hsum : (∑ c : Fin (m + 1), (fun v : OffCorner n m =>
      putColumn c (fun x => if h : (x, c) ≠ corner n m then z ⟨(x, c), h⟩ else 0) v.val)) = z := by
    ext v
    rcases v with ⟨⟨x, c⟩, hv⟩
    rw [Finset.sum_apply]
    simp [putColumn, hv]
  rw [← hsum, map_sum]
  apply Submodule.sum_mem
  intro c _
  exact column_mem_earlier c c.isLt
    (fun x => if h : (x, c) ≠ corner n m then z ⟨(x, c), h⟩ else 0)

private theorem first_column_ignores_row_zero {n m : ℕ} (f : Fin (n + 1) → ℤ) :
    columnClass (0 : Fin (m + 1)) f =
      columnClass (0 : Fin (m + 1)) (Fin.cons 0 (fun x : Fin n => f x.succ)) := by
  let P := LinearMap.range (reducedLaplacian (corner n m)).mulVecLin
  change P.mkQ (fun v => putColumn 0 f v.val) = P.mkQ (fun v => putColumn 0 _ v.val)
  apply congrArg P.mkQ
  funext v
  rcases v with ⟨⟨x, b⟩, hv⟩
  by_cases hb : b = 0
  · subst b
    have hx : x ≠ 0 := by intro h; subst x; exact hv rfl
    change putColumn (0 : Fin (m + 1)) f (x, 0) =
      putColumn (0 : Fin (m + 1)) (Fin.cons 0 (fun a : Fin n => f a.succ)) (x, 0)
    refine Fin.cases (fun h => (h rfl).elim) (fun a _ => ?_) x hx
    simp [putColumn]
  · simp [putColumn, hb]

private theorem column_mass_smul {n m : ℕ} (hc : CMIP (n + 1) (m + 1))
    (b : Fin (m + 1)) (f : Fin (n + 1) → ℤ) :
    mass (n + 1) (m + 1) • columnClass b f = 0 := by
  let P := LinearMap.range (reducedLaplacian (corner n m)).mulVecLin
  change mass (n + 1) (m + 1) • P.mkQ (fun v : OffCorner n m => putColumn b f v.val) = 0
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero P).mpr (mass_annihilation_reduced hc (corner n m) _)

private theorem natAbs_cast_of_pos {t : ℤ} (ht : 0 < t) : (t.natAbs : ℤ) = t :=
  Int.natAbs_of_nonneg ht.le

private theorem firstColumns_bound {n m : ℕ} (hc : CMIP (n + 1) (m + 1))
    (hmass : 0 < mass (n + 1) (m + 1)) :
    Finite (earlierColumns (n := n) (m := m) 1) ∧
      Nat.card (earlierColumns (n := n) (m := m) 1) ≤ (mass (n + 1) (m + 1)).natAbs ^ n := by
  let M := mass (n + 1) (m + 1)
  let b : Fin (m + 1) := 0
  let digits (r : Fin n → Fin M.natAbs) : Fin (n + 1) → ℤ :=
    Fin.cons 0 (fun x => (r x).val)
  let repr (r : Fin n → Fin M.natAbs) : earlierColumns (n := n) (m := m) 1 :=
    ⟨columnClass b (digits r), column_mem_earlier b (by simp [b]) _⟩
  have hsurj : Function.Surjective repr := by
    intro y
    have hy : y.val ∈ LinearMap.range (columnClass (0 : Fin (m + 1))) :=
      (firstColumns_eq (n := n) (m := m)).le y.property
    obtain ⟨f, hf⟩ := hy
    let r (x : Fin n) : Fin M.natAbs :=
      ⟨(f x.succ % M).toNat, by
        have hp := Int.emod_nonneg (f x.succ) hmass.ne'
        have hl := Int.emod_lt_of_pos (f x.succ) hmass
        rw [← Int.ofNat_lt, Int.toNat_of_nonneg hp, natAbs_cast_of_pos hmass]
        exact hl⟩
    let q : Fin (n + 1) → ℤ := Fin.cons 0 (fun x : Fin n => f x.succ / M)
    have he : Fin.cons 0 (fun x : Fin n => f x.succ) = digits r + M • q := by
      funext x
      refine Fin.cases ?_ (fun a => ?_) x
      · simp [digits, q]
      · simp only [digits, q, Fin.cons_succ, Pi.add_apply, zsmul_eq_mul, r]
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hmass.ne')]
        exact (Int.emod_add_mul_ediv (f a.succ) M).symm
    refine ⟨r, Subtype.ext ?_⟩
    change columnClass b (digits r) = y.val
    rw [← hf, first_column_ignores_row_zero f, he, map_add, map_smul,
      column_mass_smul hc, add_zero]
  refine ⟨Finite.of_surjective repr hsurj, ?_⟩
  simpa [Nat.card_fun] using Nat.card_le_card_of_surjective repr hsurj

/-- Bound the relative index of a subgroup extension generated by one element
whose multiple lies in the smaller subgroup. -/
private theorem relative_index_le_of_cyclic {G : Type*} [AddCommGroup G]
    (H K : Submodule ℤ G) [Finite K]
    (g : G) (hg : g ∈ K) (t : ℤ) (ht : 0 < t) (hperiod : t • g ∈ H)
    (hgen : ∀ x ∈ K, ∃ z : ℤ, x - z • g ∈ H) :
    H.toAddSubgroup.relIndex K.toAddSubgroup ≤ t.natAbs := by
  let J := H.toAddSubgroup.addSubgroupOf K.toAddSubgroup
  let repr (r : Fin t.natAbs) : K.toAddSubgroup ⧸ J :=
    QuotientAddGroup.mk (r.val • (⟨g, hg⟩ : K.toAddSubgroup))
  have hs : Function.Surjective repr := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨a, ha⟩ := hgen x.val x.property
    have hnonneg := Int.emod_nonneg a ht.ne'
    let r : Fin t.natAbs := ⟨(a % t).toNat, by
      rw [← Int.ofNat_lt, Int.toNat_of_nonneg hnonneg, natAbs_cast_of_pos ht]
      exact Int.emod_lt_of_pos a ht⟩
    refine ⟨r, ?_⟩
    apply QuotientAddGroup.eq.mpr
    change _ ∈ H
    have hcast : (r.val : ℤ) = a % t := Int.toNat_of_nonneg hnonneg
    change - (r.val • g) + x.val ∈ H
    rw [← natCast_zsmul g r.val, hcast]
    have hsum : a % t + t * (a / t) = a := Int.emod_add_mul_ediv a t
    have he : -(a % t) • g + x.val = (x.val - a • g) + (a / t) • (t • g) := by
      have hcoef : -(a % t) = -a + (a / t) * t := by
        rw [mul_comm (a / t) t]
        omega
      rw [hcoef, add_zsmul, neg_zsmul, mul_smul]
      abel
    rw [← neg_zsmul, he]
    exact H.add_mem ha (H.smul_mem _ hperiod)
  simpa only [AddSubgroup.relIndex, AddSubgroup.index_eq_card, Nat.card_fin] using
    Nat.card_le_card_of_surjective repr hs

private theorem laterColumns_finite {n m : ℕ} (hc : CMIP (n + 1) (m + 1))
    (hmass : 0 < mass (n + 1) (m + 1)) : Finite (CornerGroup n m) := by
  let M := mass (n + 1) (m + 1)
  let P := LinearMap.range (reducedLaplacian (corner n m)).mulVecLin
  let repr (r : OffCorner n m → Fin M.natAbs) := P.mkQ (fun v => (r v).val)
  apply Finite.of_surjective repr
  intro y
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective P y
  let r (v : OffCorner n m) : Fin M.natAbs :=
    ⟨(f v % M).toNat, by
      rw [← Int.ofNat_lt, Int.toNat_of_nonneg (Int.emod_nonneg _ hmass.ne'),
        natAbs_cast_of_pos hmass]
      exact Int.emod_lt_of_pos _ hmass⟩
  refine ⟨r, ?_⟩
  have he : f = (fun v : OffCorner n m => ((r v).val : ℤ)) + M • (fun v => f v / M) := by
    funext v
    simp only [Pi.add_apply, zsmul_eq_mul, r]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hmass.ne')]
    exact (Int.emod_add_mul_ediv (f v) M).symm
  have hz : P.mkQ (M • (fun v => f v / M)) = 0 :=
    (Submodule.Quotient.mk_eq_zero P).mpr (mass_annihilation_reduced hc (corner n m) _)
  change P.mkQ _ = P.mkQ f
  conv_rhs => rw [he, map_add, hz, add_zero]

private theorem earlierColumns_step {n m : ℕ} [Finite (CornerGroup n m)]
    (hn : 1 ≤ n) (b : Fin (m + 1)) (hb : 0 < b.val) :
    Nat.card (earlierColumns (n := n) (m := m) (b.val + 1)) ≤
      Nat.card (earlierColumns (n := n) (m := m) b.val) *
        (if (n + 1) % 3 = 2 then 6 * (n + 1) else 1) := by
  let H := earlierColumns (n := n) (m := m) b.val
  let K := earlierColumns (n := n) (m := m) (b.val + 1)
  have hK : K = H ⊔ LinearMap.range (columnClass b) := earlierColumns_succ b
  have hle : H ≤ K := hK ▸ le_sup_left
  change Nat.card K ≤ Nat.card H * _
  split_ifs with hs
  · let t : ℤ := 2 * ((n + 1 : ℕ) : ℤ) * pathWeight b
    have ht : 0 < t := mul_pos (by positivity) (pathWeight_positive b)
    have hg : columnGenerator (n := n) b ∈ K := column_mem_earlier b (by omega) _
    have hi := relative_index_le_of_cyclic H K _ hg t ht
      (singular_column_multiple_mem_earlier hn hs b hb) (by
        intro x hx
        rw [hK, Submodule.mem_sup] at hx
        obtain ⟨a, ha, _, ⟨f, rfl⟩, rfl⟩ := hx
        refine ⟨pathKernelVector (n + 1) ⬝ᵥ f, ?_⟩
        rw [add_sub_assoc]
        exact H.add_mem ha (singular_decompose hn hs b hb f))
    have hcard := AddSubgroup.relIndex_mul_card
      (H := H.toAddSubgroup) (K := K.toAddSubgroup)
    have hinf : H.toAddSubgroup ≤ K.toAddSubgroup := hle
    rw [inf_eq_left.mpr hinf] at hcard
    change _ * Nat.card H = Nat.card K at hcard
    have hbound : t.natAbs ≤ 6 * (n + 1) := by
      rw [← Int.ofNat_le, natAbs_cast_of_pos ht]
      push_cast
      dsimp [t]
      calc
        _ ≤ (2 * ((n + 1 : ℕ) : ℤ)) * 3 :=
          mul_le_mul_of_nonneg_left (pathWeight_le_three b) (by positivity)
        _ = _ := by push_cast; ring
    rw [← hcard, mul_comm]
    exact Nat.mul_le_mul_left _ (hi.trans hbound)
  · have hEq : K = H := by
      rw [hK, sup_eq_left]
      rintro x ⟨f, rfl⟩
      obtain ⟨g, rfl⟩ := pathBlock_surjective hn hs f
      exact pathBlock_column_mem_earlier b hb g
    rw [hEq, mul_one]

/-- Gao–Li's column-filtration upper bound under complete maximal identity. -/
theorem criticalGroup_card_upper {n m : ℕ} (hn : 1 ≤ n)
    (hc : CMIP (n + 1) (m + 1)) (hmass : 0 < mass (n + 1) (m + 1)) :
    Nat.card (CornerGroup n m) ≤ (mass (n + 1) (m + 1)).natAbs ^ n *
      (if (n + 1) % 3 = 2 then (6 * (n + 1)) ^ m else 1) := by
  classical
  let := laterColumns_finite hc hmass
  let C := if (n + 1) % 3 = 2 then 6 * (n + 1) else 1
  have hbound (b : ℕ) (hb : b ≤ m) :
      Nat.card (earlierColumns (n := n) (m := m) (b + 1)) ≤
        (mass (n + 1) (m + 1)).natAbs ^ n * C ^ b := by
    induction b with
    | zero => simpa using (firstColumns_bound hc hmass).2
    | succ b ih =>
      let c : Fin (m + 1) := ⟨b + 1, by omega⟩
      have hs := earlierColumns_step (m := m) hn c (by simp [c])
      rw [pow_succ, ← mul_assoc]
      exact hs.trans (Nat.mul_le_mul_right _ (ih (by omega)))
  have h := hbound m le_rfl
  rw [earlierColumns_full] at h
  have hcard : Nat.card (⊤ : Submodule ℤ (CornerGroup n m)) = Nat.card (CornerGroup n m) :=
    Nat.card_congr (Submodule.topEquiv : (⊤ : Submodule ℤ (CornerGroup n m)) ≃ₗ[ℤ] _).toEquiv
  rw [hcard] at h
  simpa only [C, apply_ite (fun x : ℕ => x ^ m), one_pow] using h

end GaoLiStrongPath
