/- GID: D5/S3/Combinatorics/Compositions/PrellbergFourPart
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Compositions/PrellbergFourPart
   mirror-E: none(waiver:explicit-weight-partition)
   anchors: []
   utility: none
   digest: A four-part composition statistic realizes Prellberg's Gaussian quotient. -/

import D5.S3.Combinatorics.Compositions.PrellbergFourPartClassifier
import D5.S3.Combinatorics.CylindricPartition.LiUncuRectangle
import Mathlib.Algebra.Ring.GeomSum

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Compositions.PrellbergFourPart

open PrellbergFourPartClassifier (Cut Residual Step Good select select_good)
open Polynomial
open scoped BigOperators
open D5.S3.Combinatorics.CylindricPartition.LiUncuDefs (gauss)

/-- Ordered quadruples of positive natural numbers with sum n. -/
def Composition (n : ℕ) :=
  {p : ℕ × ℕ × ℕ × ℕ // 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2.1 ∧
    0 < p.2.2.2 ∧ p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = n}

noncomputable instance (n : ℕ) : Fintype (Composition n) :=
  Fintype.ofInjective
    (fun p : Composition n =>
      (⟨p.val.1, by have := p.property; omega⟩,
       ⟨p.val.2.1, by have := p.property; omega⟩,
       ⟨p.val.2.2.1, by have := p.property; omega⟩,
       ⟨p.val.2.2.2, by have := p.property; omega⟩) :
      Composition n → Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1))
    (by
      intro a b h
      exact Subtype.ext (congrArg
        (fun p : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) =>
          (p.1.val, p.2.1.val, p.2.2.1.val, p.2.2.2.val)) h))

private def Point (L : ℕ) := {p : Cut // PrellbergFourPartClassifier.Lattice L p}

private noncomputable instance (L : ℕ) : Fintype (Point L) :=
  Fintype.ofInjective
    (fun p : Point L =>
      (⟨p.val.x.toNat, by have h := p.property; unfold PrellbergFourPartClassifier.Lattice at h; omega⟩,
       ⟨p.val.y.toNat, by have h := p.property; unfold PrellbergFourPartClassifier.Lattice at h; omega⟩,
       ⟨p.val.z.toNat, by have h := p.property; unfold PrellbergFourPartClassifier.Lattice at h; omega⟩) :
      Point L → Fin (L + 1) × Fin (L + 1) × Fin (L + 1))
    (by
      intro a b h
      have ha := a.property
      have hb := b.property
      unfold PrellbergFourPartClassifier.Lattice at ha hb
      have hx := congrArg (fun p : Fin (L + 1) × Fin (L + 1) × Fin (L + 1) => p.1.val) h
      have hy := congrArg (fun p : Fin (L + 1) × Fin (L + 1) × Fin (L + 1) => p.2.1.val) h
      have hz := congrArg (fun p : Fin (L + 1) × Fin (L + 1) × Fin (L + 1) => p.2.2.val) h
      dsimp at hx hy hz
      apply Subtype.ext
      have h1 : a.val.x = b.val.x := by omega
      have h2 : a.val.y = b.val.y := by omega
      have h3 : a.val.z = b.val.z := by omega
      rcases a with ⟨⟨ax,ay,az⟩, ha'⟩
      rcases b with ⟨⟨bx,byy,bz⟩, hb'⟩
      rw [Cut.mk.injEq]
      exact ⟨h1,h2,h3⟩)

private def cuts {n : ℕ} (p : Composition n) : Cut :=
  ⟨(p.val.1 : ℤ) - 1, (p.val.1 : ℤ) + p.val.2.1 - 2,
    (p.val.1 : ℤ) + p.val.2.1 + p.val.2.2.1 - 3⟩

private def compositionEquiv {n : ℕ} (hn : 4 ≤ n) : Composition n ≃ Point (n - 4) where
  toFun p := ⟨cuts p, by
    have := p.property
    unfold cuts PrellbergFourPartClassifier.Lattice
    dsimp
    omega⟩
  invFun p := ⟨(p.val.x.toNat + 1, (p.val.y - p.val.x).toNat + 1,
    (p.val.z - p.val.y).toNat + 1, n - 3 - p.val.z.toNat), by
      have h := p.property
      unfold PrellbergFourPartClassifier.Lattice at h
      dsimp
      omega⟩
  left_inv p := by
    have h := p.property
    apply Subtype.ext
    apply Prod.ext
    · dsimp [cuts]; omega
    · apply Prod.ext
      · dsimp [cuts]; omega
      · apply Prod.ext <;> (dsimp [cuts]; omega)
  right_inv p := by
    have h := p.property
    unfold PrellbergFourPartClassifier.Lattice at h
    apply Subtype.ext
    cases p with
    | mk p hp =>
      cases p
      simp only [cuts] at *
      dsimp at *
      congr 1 <;> omega

private def rank (p : Cut) : ℕ := (p.x + p.y + p.z).toNat

private def correctionPosition (L : ℤ) (p : Cut) : Option (ℤ × ℤ) :=
  if p.y = p.z ∧ 2 * p.y ≤ L then some (p.y, p.x)
  else if p.x = p.y ∧ 2 * p.x ≤ L then some (p.x, p.z)
  else if p.z = L ∧ 2 * p.x ≤ L ∧ 1 ≤ p.y - p.x ∧ p.y - p.x ≤ 4 then
    some (p.x, L + p.y - p.x)
  else none

private def correctionPoint (L i j : ℤ) : Cut :=
  if j ≤ i then ⟨j, i, i⟩
  else if j ≤ L then ⟨i, i, j⟩
  else ⟨i, i + j - L, L⟩

private theorem correction_none {L : ℤ} {p : Cut} (hp : PrellbergFourPartClassifier.Lattice L p) :
    correctionPosition L p = none ↔ Residual L p := by
  by_cases hy : p.y = p.z ∧ 2 * p.y ≤ L
  · simp only [correctionPosition, Residual, ite_eq_left hy, Option.some_ne_none]
    tauto
  · by_cases hx : p.x = p.y ∧ 2 * p.x ≤ L
    · simp only [correctionPosition, Residual, ite_eq_right hy, ite_eq_left hx, Option.some_ne_none]
      tauto
    · by_cases ht : p.z = L ∧ 2 * p.x ≤ L ∧ 1 ≤ p.y - p.x ∧ p.y - p.x ≤ 4
      · simp only [correctionPosition, Residual, ite_eq_right hy, ite_eq_right hx,
          ite_eq_left ht, Option.some_ne_none]
        tauto
      · simp only [correctionPosition, Residual, ite_eq_right hy, ite_eq_right hx,
          ite_eq_right ht]
        tauto

private theorem correction_good {L i j : ℤ} (hmin : 8 ≤ L)
    (hi : 0 ≤ i) (hi' : 2 * i ≤ L) (hj : 0 ≤ j) (hj' : j < L + 5) :
    PrellbergFourPartClassifier.Lattice L (correctionPoint L i j) ∧
    correctionPosition L (correctionPoint L i j) = some (i, j) ∧
    rank (correctionPoint L i j) = (2 * i + j).toNat := by
  unfold correctionPoint
  split
  · simp only [PrellbergFourPartClassifier.Lattice, correctionPosition, rank]
    simp only [true_and, ite_eq_left hi']
    omega
  · split
    · simp only [PrellbergFourPartClassifier.Lattice, correctionPosition, rank]
      simp [hi']
      omega
    · simp only [PrellbergFourPartClassifier.Lattice, correctionPosition, rank]
      have hne : ¬(i + j - L = L ∧ 2 * (i + j - L) ≤ L) := by omega
      have ht : 1 ≤ i + j - L - i ∧ i + j - L - i ≤ 4 := by omega
      simp [hne, hi', ht]
      omega

private theorem correction_inverse {L i j : ℤ} {p : Cut} (hp : PrellbergFourPartClassifier.Lattice L p)
    (hc : correctionPosition L p = some (i, j)) :
    0 ≤ i ∧ 2 * i ≤ L ∧ 0 ≤ j ∧ j < L + 5 ∧ correctionPoint L i j = p := by
  unfold correctionPosition at hc
  unfold PrellbergFourPartClassifier.Lattice at hp
  split at hc
  · rename_i h
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    rw [correctionPoint, ite_eq_left (by omega : p.x ≤ p.y)]
    cases p
    dsimp at *
    congr 1 <;> omega
  · rename_i h
    split at hc
    · rename_i h'
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      rw [correctionPoint, ite_eq_right (by omega : ¬p.z ≤ p.x), ite_eq_left (by omega : p.z ≤ L)]
      cases p
      dsimp at *
      congr 1 <;> omega
    · split at hc
      · rename_i h'
        simp only [Option.some.injEq, Prod.mk.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        refine ⟨by omega, by omega, by omega, by omega, ?_⟩
        rw [correctionPoint, ite_eq_right (by omega : ¬L + p.y - p.x ≤ p.x),
          ite_eq_right (by omega : ¬L + p.y - p.x ≤ L)]
        cases p
        dsimp at *
        congr 1 <;> omega
      · contradiction

private theorem path_rank {L : ℤ} {f : Fin 4 → Cut}
    (hD : ∀ j, Residual L (f j))
    (hs : ∀ j : Fin 3, Step (f j.castSucc) (f j.succ)) (j : Fin 4) :
    rank (f j) = rank (f 0) + j.val := by
  have step (i : Fin 3) : rank (f i.succ) = rank (f i.castSucc) + 1 := by
    have h := hs i
    have h1 := (hD i.castSucc).1
    have h2 := (hD i.succ).1
    unfold Step at h
    unfold PrellbergFourPartClassifier.Lattice at h1 h2
    unfold rank
    omega
  have h0 := step 0
  have h1 := step 1
  have h2 := step 2
  change rank (f 1) = rank (f 0) + 1 at h0
  change rank (f 2) = rank (f 1) + 1 at h1
  change rank (f 3) = rank (f 2) + 1 at h2
  fin_cases j <;> simp_all

private def pointStatistic (L : ℕ) (p : Cut) : ℕ :=
  match correctionPosition L p with
  | some (i, j) => 2 * i.toNat + 4 * j.toNat
  | none =>
    let r := rank (select L p 0)
    r + (rank p - r) * (L + 5)

/-- The exponent on an ordered quadruple given by its three cut coordinates. -/
def statistic {n : ℕ} (p : Composition n) : ℕ := pointStatistic (n - 4) (cuts p)

private def Anchor (L : ℕ) :=
  {p : Point L // Residual L p.val ∧ select L p.val 0 = p.val}

private noncomputable instance (L : ℕ) : Fintype (Anchor L) := by
  classical
  unfold Anchor
  infer_instance

private theorem anchor_path {L : ℕ} (hmin : 8 ≤ L) (hm : L % 4 = 0)
    (a : Anchor L) :
    Good (Residual L) (select L) a.val.val := by
  exact select_good (by omega) (by omega) a.property.1

private def partitionMap {L : ℕ} (hmin : 8 ≤ L) (hm : L % 4 = 0) :
    (Fin (L / 2 + 1) × Fin (L + 5)) ⊕ (Anchor L × Fin 4) → Point L
  | .inl (i,j) => ⟨correctionPoint L i.val j.val,
      (correction_good (by omega) (by omega) (by have := i.isLt; omega)
        (by omega) (by have := j.isLt; omega)).1⟩
  | .inr (a,j) => ⟨select L a.val.val j, ((anchor_path hmin hm a).2.1 j).1⟩

private theorem partitionMap_injective {L : ℕ} (hmin : 8 ≤ L) (hm : L % 4 = 0) :
    Function.Injective (partitionMap hmin hm) := by
  have hc (i : Fin (L / 2 + 1)) (j : Fin (L + 5)) :
      correctionPosition L (partitionMap hmin hm (.inl (i,j))).val = some ((i.val : ℤ), (j.val : ℤ)) :=
    (correction_good (by omega) (by omega) (by have := i.isLt; omega)
      (by omega) (by have := j.isLt; omega)).2.1
  have hr (a : Anchor L) (j : Fin 4) :
      correctionPosition L (partitionMap hmin hm (.inr (a,j))).val = none :=
    (correction_none (partitionMap hmin hm (.inr (a,j))).property).mpr
      ((anchor_path hmin hm a).2.1 j)
  have ha (a : Anchor L) (j : Fin 4) :
      select L (partitionMap hmin hm (.inr (a,j))).val 0 = a.val.val := by
    change select L (select L a.val.val j) 0 = a.val.val
    rw [(anchor_path hmin hm a).2.2.2 j, a.property.2]
  have hj (a : Anchor L) (j : Fin 4) :
      rank (partitionMap hmin hm (.inr (a,j))).val = rank a.val.val + j.val := by
    change rank (select L a.val.val j) = _
    rw [path_rank (anchor_path hmin hm a).2.1 (anchor_path hmin hm a).2.2.1, a.property.2]
  rintro (⟨i,j⟩ | ⟨a,j⟩) (⟨i',j'⟩ | ⟨a',j'⟩) h
  · have e := congrArg (fun p : Point L => correctionPosition L p.val) h
    rw [hc, hc] at e
    simp only [Option.some.injEq, Prod.mk.injEq, Int.natCast_inj] at e
    exact congrArg Sum.inl (Prod.ext (Fin.ext e.1) (Fin.ext e.2))
  · have e := congrArg (fun p : Point L => correctionPosition L p.val) h
    rw [hc, hr] at e
    contradiction
  · have e := congrArg (fun p : Point L => correctionPosition L p.val) h
    rw [hr, hc] at e
    contradiction
  · have ea := congrArg (fun p : Point L => select L p.val 0) h
    rw [ha, ha] at ea
    have eaa : a = a' := Subtype.ext (Subtype.ext ea)
    subst a'
    have ej := congrArg (fun p : Point L => rank p.val) h
    rw [hj, hj] at ej
    have e : j.val = j'.val := by omega
    exact congrArg Sum.inr (Prod.ext rfl (Fin.ext e))

private theorem partitionMap_surjective {L : ℕ} (hmin : 8 ≤ L) (hm : L % 4 = 0) :
    Function.Surjective (partitionMap hmin hm) := by
  intro p
  cases h : correctionPosition L p.val with
  | some ij =>
    obtain ⟨i,j⟩ := ij
    obtain ⟨hi, hi', hj, hj', he⟩ := correction_inverse p.property h
    let ii : Fin (L / 2 + 1) := ⟨i.toNat, by omega⟩
    let jj : Fin (L + 5) := ⟨j.toNat, by omega⟩
    refine ⟨.inl (ii,jj), Subtype.ext ?_⟩
    change correctionPoint L (ii.val : ℤ) (jj.val : ℤ) = p.val
    simp [ii, jj, Int.toNat_of_nonneg hi, Int.toNat_of_nonneg hj, he]
  | none =>
    have hp := (correction_none p.property).mp h
    obtain ⟨⟨j,hj⟩, hv, hs, same⟩ := select_good (by omega : 8 ≤ (L : ℤ))
      (by omega : (L : ℤ) % 4 = 0) hp
    let a : Anchor L := ⟨⟨select L p.val 0, (hv 0).1⟩, hv 0, congrFun (same 0) 0⟩
    refine ⟨.inr (a,j), Subtype.ext ?_⟩
    change select L (select L p.val 0) j = p.val
    rw [same 0, hj]

private noncomputable def partitionEquiv {L : ℕ} (hmin : 8 ≤ L) (hm : L % 4 = 0) :
    (Fin (L / 2 + 1) × Fin (L + 5)) ⊕ (Anchor L × Fin 4) ≃ Point L :=
  Equiv.ofBijective (partitionMap hmin hm)
    ⟨partitionMap_injective hmin hm, partitionMap_surjective hmin hm⟩

private def rectangleEquiv (L : ℕ) :
    Point L ≃ {v : Fin 3 → Fin (L + 1) // Antitone v} where
  toFun p :=
    let z : Fin (L + 1) := ⟨p.val.z.toNat, by have h := p.property; unfold PrellbergFourPartClassifier.Lattice at h; omega⟩
    let y : Fin (L + 1) := ⟨p.val.y.toNat, by have h := p.property; unfold PrellbergFourPartClassifier.Lattice at h; omega⟩
    let x : Fin (L + 1) := ⟨p.val.x.toNat, by have h := p.property; unfold PrellbergFourPartClassifier.Lattice at h; omega⟩
    ⟨![z,y,x], by
      intro i j hij
      have h := p.property
      unfold PrellbergFourPartClassifier.Lattice at h
      have hxy : x ≤ y := by change p.val.x.toNat ≤ p.val.y.toNat; omega
      have hyz : y ≤ z := by change p.val.y.toNat ≤ p.val.z.toNat; omega
      have hxz : x ≤ z := le_trans hxy hyz
      fin_cases i <;> fin_cases j <;> simp_all⟩
  invFun v := ⟨⟨(v.val 2).val, (v.val 1).val, (v.val 0).val⟩, by
    have hxy := v.property (by decide : (1 : Fin 3) ≤ 2)
    have hyz := v.property (by decide : (0 : Fin 3) ≤ 1)
    have hL := (v.val 0).isLt
    unfold PrellbergFourPartClassifier.Lattice
    dsimp
    omega⟩
  left_inv p := by
    have h := p.property
    unfold PrellbergFourPartClassifier.Lattice at h
    apply Subtype.ext
    cases p with
    | mk p hp =>
      cases p
      dsimp at *
      congr 1 <;> omega
  right_inv v := by
    apply Subtype.ext
    funext i
    fin_cases i <;> simp

private theorem gauss_lattice (L : ℕ) :
    gauss (L + 3) 3 = ∑ p : Point L, X ^ rank p.val := by
  rw [CylindricPartition.LiUncu.gauss_rectangle]
  rw [← (rectangleEquiv L).sum_comp (fun v : {v : Fin 3 → Fin (L + 1) // Antitone v} =>
    (X : ℤ[X]) ^ (∑ j, (v.val j).val))]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  congr 1
  have h := p.property
  unfold PrellbergFourPartClassifier.Lattice at h
  change p.val.z.toNat + (p.val.y.toNat + p.val.x.toNat) = rank p.val
  unfold rank
  omega

private noncomputable def series (r d : ℕ) : ℤ[X] := ∑ i : Fin r, X ^ (i.val * d)

private theorem series_four (d : ℕ) :
    series 4 d = 1 + X ^ d + X ^ (2 * d) + X ^ (3 * d) := by
  simp [series, Fin.sum_univ_succ, add_assoc]

private theorem series_mul_step (r d : ℕ) :
    series r d * (X ^ d - 1) = X ^ (r * d) - 1 := by
  rw [series, Fin.sum_univ_eq_sum_range (fun i => (X : ℤ[X]) ^ (i * d)) r]
  have h := geom_sum_mul ((X : ℤ[X]) ^ d) r
  simp only [← pow_mul, Nat.mul_comm d] at h
  exact h

private theorem chainSeries (C : ℕ) :
    series 4 1 * series C 4 = series C 1 * series 4 C := by
  have hX : (X : ℤ[X]) ≠ 1 := by simpa only [C_1] using X_ne_C (1 : ℤ)
  apply mul_right_cancel₀ (sub_ne_zero.mpr hX)
  calc
    _ = series C 4 * (series 4 1 * (X ^ 1 - 1)) := by rw [pow_one]; ac_rfl
    _ = X ^ (C * 4) - 1 := by rw [series_mul_step, Nat.mul_one, series_mul_step]
    _ = series 4 C * (series C 1 * (X ^ 1 - 1)) := by
      rw [series_mul_step, Nat.mul_one, series_mul_step, Nat.mul_comm C]
    _ = _ := by rw [pow_one]; ac_rfl

private theorem sum_partition {L : ℕ} (hmin : 8 ≤ L) (hm : L % 4 = 0)
    (f : Cut → ℤ[X]) :
    ∑ p : Point L, f p.val =
      (∑ i : Fin (L / 2 + 1), ∑ j : Fin (L + 5), f (correctionPoint L i.val j.val)) +
        ∑ a : Anchor L, ∑ j : Fin 4, f (select L a.val.val j) := by
  rw [← (partitionEquiv hmin hm).sum_comp (fun p : Point L => f p.val)]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rfl

private theorem correction_weights {L : ℕ} (hmin : 8 ≤ L)
    (i : Fin (L / 2 + 1)) (j : Fin (L + 5)) :
    rank (correctionPoint L i.val j.val) = 2 * i.val + j.val ∧
      pointStatistic L (correctionPoint L i.val j.val) = 2 * i.val + 4 * j.val := by
  obtain ⟨_, hc, hr⟩ := correction_good (L := L) (i := i.val) (j := j.val)
    (by omega) (by omega) (by have := i.isLt; omega) (by omega) (by have := j.isLt; omega)
  constructor
  · rw [hr]
    omega
  · simp [pointStatistic, hc]

private theorem residual_weights {L : ℕ} (hmin : 8 ≤ L) (hm : L % 4 = 0)
    (a : Anchor L) (j : Fin 4) :
    rank (select L a.val.val j) = rank a.val.val + j.val ∧
      pointStatistic L (select L a.val.val j) = rank a.val.val + j.val * (L + 5) := by
  have h := anchor_path hmin hm a
  have hr := path_rank h.2.1 h.2.2.1 j
  rw [a.property.2] at hr
  refine ⟨hr, ?_⟩
  have hc := (correction_none (h.2.1 j).1).mpr (h.2.1 j)
  simp only [pointStatistic, hc, h.2.2.2 j, a.property.2, hr, Nat.add_sub_cancel_left]

private theorem partition_identity {L : ℕ} (hmin : 8 ≤ L) (hm : L % 4 = 0) :
    series 4 1 * (∑ p : Point L, X ^ pointStatistic L p.val) =
      (∑ p : Point L, X ^ rank p.val) * series 4 (L + 5) := by
  have stretch (r w d : ℕ) :
      (∑ j : Fin r, (X : ℤ[X]) ^ (w + j.val * d)) = X ^ w * series r d := by
    simp only [series, Finset.mul_sum, pow_add]
  have oldWeights :
      (∑ p : Point L, (X : ℤ[X]) ^ rank p.val) =
        (∑ i : Fin (L / 2 + 1), X ^ (2 * i.val) * series (L + 5) 1) +
          ∑ a : Anchor L, X ^ rank a.val.val * series 4 1 := by
    rw [sum_partition hmin hm (fun p => X ^ rank p)]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [← stretch]
      apply Finset.sum_congr rfl
      intro j _
      rw [(correction_weights hmin i j).1, Nat.mul_one]
    · apply Finset.sum_congr rfl
      intro a _
      rw [← stretch]
      apply Finset.sum_congr rfl
      intro j _
      rw [(residual_weights hmin hm a j).1, Nat.mul_one]
  have newWeights :
      (∑ p : Point L, (X : ℤ[X]) ^ pointStatistic L p.val) =
        (∑ i : Fin (L / 2 + 1), X ^ (2 * i.val) * series (L + 5) 4) +
          ∑ a : Anchor L, X ^ rank a.val.val * series 4 (L + 5) := by
    rw [sum_partition hmin hm (fun p => X ^ pointStatistic L p)]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [← stretch]
      apply Finset.sum_congr rfl
      intro j _
      rw [(correction_weights hmin i j).2, Nat.mul_comm 4 j.val]
    · apply Finset.sum_congr rfl
      intro a _
      rw [← stretch]
      apply Finset.sum_congr rfl
      intro j _
      rw [(residual_weights hmin hm a j).2]
  rw [oldWeights, newWeights, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    calc
      _ = X ^ (2 * i.val) * (series 4 1 * series (L + 5) 4) := by ac_rfl
      _ = X ^ (2 * i.val) * (series (L + 5) 1 * series 4 (L + 5)) := by rw [chainSeries]
      _ = _ := by rw [mul_assoc]
  · rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    ac_rfl

/-- Generating polynomial of the four-part statistic. -/
noncomputable def compositionPolynomial (n : ℕ) : ℤ[X] :=
  ∑ p : Composition n, X ^ statistic p

/-- Prellberg's identity on positive ordered quadruples, for totals at least
twelve divisible by four. -/
theorem composition_identity (n : ℕ) (hn : 12 ≤ n) (hdiv : 4 ∣ n) :
    (1 + X + X ^ 2 + X ^ 3) * compositionPolynomial n =
      gauss (n - 1) 3 * (1 + X ^ (n + 1) + X ^ (2 * (n + 1)) + X ^ (3 * (n + 1))) := by
  have hmin : 8 ≤ n - 4 := by omega
  have hmod : (n - 4) % 4 = 0 := by omega
  have hindex : n - 4 + 3 = n - 1 := by omega
  have hstep : n - 4 + 5 = n + 1 := by omega
  have h := partition_identity hmin hmod
  rw [← gauss_lattice, hindex, hstep, series_four, series_four] at h
  rw [← (compositionEquiv (by omega : 4 ≤ n)).sum_comp
    (fun p : Point (n - 4) => (X : ℤ[X]) ^ pointStatistic (n - 4) p.val)] at h
  change (1 + X ^ 1 + X ^ (2 * 1) + X ^ (3 * 1)) * compositionPolynomial n = _ at h
  simpa only [pow_one, mul_one] using h

end D5.S3.Combinatorics.Compositions.PrellbergFourPart
