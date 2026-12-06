/- GID: D5/S3/Combinatorics/Compositions/PrellbergThreePart
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Compositions/PrellbergThreePart
   mirror-E: none(waiver:explicit-weight-partition)
   anchors: []
   utility: none
   digest: A direct statistic realizes the noncoprime three-part Gaussian quotient. -/

import D5.S3.Combinatorics.CylindricPartition.LiUncuRectangle

/-! A three-part composition statistic for the noncoprime case of Prellberg’s Problem 2. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Compositions.PrellbergThreePart

open Polynomial
open scoped BigOperators
open D5.S3.Combinatorics.CylindricPartition.LiUncuDefs (gauss)

/-- Ordered triples of positive integers with sum `n`. -/
def Composition (n : ℕ) :=
  {p : ℕ × ℕ × ℕ // 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1 + p.2.1 + p.2.2 = n}

noncomputable instance (n : ℕ) : Fintype (Composition n) :=
  Fintype.ofInjective
    (fun p : Composition n => (⟨p.val.1, by have := p.property; omega⟩,
      ⟨p.val.2.1, by have := p.property; omega⟩,
      ⟨p.val.2.2, by have := p.property; omega⟩) :
      Composition n → Fin (n + 1) × Fin (n + 1) × Fin (n + 1))
    (by
      intro a b h
      exact Subtype.ext (congrArg
        (fun p : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) =>
          (p.1.val, p.2.1.val, p.2.2.val)) h))

private def Point (L : ℕ) := {p : ℕ × ℕ // p.1 ≤ p.2 ∧ p.2 ≤ L}

private noncomputable instance (L : ℕ) : Fintype (Point L) :=
  Fintype.ofInjective
    (fun p : Point L =>
      (⟨p.val.1, by have := p.property; omega⟩, ⟨p.val.2, by have := p.property; omega⟩) :
      Point L → Fin (L + 1) × Fin (L + 1))
    (by
      intro a b h
      exact Subtype.ext (congrArg (fun p : Fin (L + 1) × Fin (L + 1) =>
        (p.1.val, p.2.val)) h))

private def compositionEquiv {n : ℕ} (hn : 3 ≤ n) : Composition n ≃ Point (n - 3) where
  toFun p := ⟨(p.val.1 - 1, p.val.1 + p.val.2.1 - 2), by have := p.property; dsimp; omega⟩
  invFun p := ⟨(p.val.1 + 1, p.val.2 - p.val.1 + 1, n - 2 - p.val.2), by
    have := p.property
    dsimp
    omega⟩
  left_inv p := by
    have := p.property
    apply Subtype.ext
    apply Prod.ext
    · dsimp; omega
    · apply Prod.ext <;> (dsimp; omega)
  right_inv p := by
    have := p.property
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change p.val.1 + 1 + (p.val.2 - p.val.1 + 1) - 2 = p.val.2
      omega

private def inChain (L x y : ℕ) : Prop := x = 0 ∨ (y = L ∧ x ≤ 3)

private instance (L x y : ℕ) : Decidable (inChain L x y) := by
  unfold inChain
  infer_instance

private def blockStart (x : ℕ) : ℕ := 3 * ((x - 1) / 3) + 1

private def locate (L x y : ℕ) : ℕ ⊕ ((ℕ × ℕ) × ℕ) :=
  if inChain L x y then .inl (x + y)
  else
    let u := blockStart x
    if u + 2 ≤ y then .inr ((u, y), x - u)
    else .inr ((u, u), x + y - 2 * u)

private def pointStatistic (L x y : ℕ) : ℕ :=
  match locate L x y with
  | .inl s => 3 * s
  | .inr ((u, v), j) => u + v + j * (L + 4)

/-- Direct exponent on a positive ordered triple, using the positions of its two cuts. -/
def statistic {n : ℕ} (p : Composition n) : ℕ :=
  pointStatistic (n - 3) (p.val.1 - 1) (p.val.1 + p.val.2.1 - 2)

-- An anchor indexes the lower diagonal triple or a horizontal triple.
private def IsAnchor (L : ℕ) (p : ℕ × ℕ) : Prop :=
  p.1 % 3 = 1 ∧ (p.1 = p.2 ∨ p.1 + 2 ≤ p.2) ∧ p.2 ≤ L ∧ ¬ (p.1 = 1 ∧ p.2 = L)

private def Anchor (L : ℕ) := {p : ℕ × ℕ // IsAnchor L p}

private noncomputable instance (L : ℕ) : Fintype (Anchor L) :=
  Fintype.ofInjective
    (fun p : Anchor L => (⟨p.val.1, by have := p.property; unfold IsAnchor at this; omega⟩,
      ⟨p.val.2, by have := p.property; unfold IsAnchor at this; omega⟩) :
      Anchor L → Fin (L + 1) × Fin (L + 1))
    (by
      intro a b h
      exact Subtype.ext (congrArg (fun p : Fin (L + 1) × Fin (L + 1) =>
        (p.1.val, p.2.val)) h))

private def chainPoint (L s : ℕ) : ℕ × ℕ :=
  if s ≤ L then (0, s) else (s - L, L)

private def blockPoint (u v j : ℕ) : ℕ × ℕ :=
  if u = v then (u + j / 2, v + (j + 1) / 2) else (u + j, v)

private theorem chainPoint_locate {L s : ℕ} (hs : s < L + 4) :
    locate L (chainPoint L s).1 (chainPoint L s).2 = .inl s := by
  by_cases h : s ≤ L
  · simp [chainPoint, h, locate, inChain]
  · have hchain : inChain L (s - L) L := Or.inr ⟨rfl, by omega⟩
    simp [chainPoint, h, locate, hchain, show s - L + L = s by omega]

private theorem blockPoint_locate {L u v j : ℕ}
    (hL : L % 3 = 0) (ha : IsAnchor L (u, v)) (hj : j < 3) :
    locate L (blockPoint u v j).1 (blockPoint u v j).2 = .inr ((u, v), j) := by
  obtain ⟨hmod, huv, hv, htop⟩ := ha
  dsimp at hmod huv hv htop
  by_cases h : u = v
  · subst v
    have hchain : ¬inChain L (u + j / 2) (u + (j + 1) / 2) := by
      unfold inChain
      omega
    have hstart : blockStart (u + j / 2) = u := by unfold blockStart; omega
    have hshort : ¬u + 2 ≤ u + (j + 1) / 2 := by omega
    have hrank : u + j / 2 + (u + (j + 1) / 2) - 2 * u = j := by omega
    simp [blockPoint, locate, hchain, hstart, hshort, hrank]
  · have hchain : ¬inChain L (u + j) v := by unfold inChain; omega
    have hstart : blockStart (u + j) = u := by unfold blockStart; omega
    have hlong : u + 2 ≤ v := by omega
    simp [blockPoint, h, locate, hchain, hstart, hlong]

private def partitionMap {L : ℕ} (hmin : 3 ≤ L) (hL : L % 3 = 0) :
    Fin (L + 4) ⊕ (Anchor L × Fin 3) → Point L
  | .inl s => ⟨chainPoint L s, by
      unfold chainPoint
      split <;> dsimp
      · omega
      · have := s.isLt; omega⟩
  | .inr (a, j) => ⟨blockPoint a.val.1 a.val.2 j, by
      obtain ⟨hmod, huv, hv, _⟩ := a.property
      have hj := j.isLt
      unfold blockPoint
      split <;> dsimp <;> omega⟩

private theorem partitionMap_injective {L : ℕ} (hmin : 3 ≤ L) (hL : L % 3 = 0) :
    Function.Injective (partitionMap hmin hL) := by
  have located (i : Fin (L + 4) ⊕ (Anchor L × Fin 3)) :
      locate L (partitionMap hmin hL i).val.1 (partitionMap hmin hL i).val.2 =
        Sum.map Fin.val (fun p : Anchor L × Fin 3 => (p.1.val, p.2.val)) i := by
    rcases i with s | ⟨a, j⟩
    · exact chainPoint_locate s.isLt
    · exact blockPoint_locate hL a.property j.isLt
  intro a b h
  have he := congrArg (fun p : Point L => locate L p.val.1 p.val.2) h
  rw [located, located] at he
  apply Fin.val_injective.sumMap ?_ he
  intro i j hij
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hij)) (Fin.ext (congrArg Prod.snd hij))

private theorem partitionMap_surjective {L : ℕ} (hmin : 3 ≤ L) (hL : L % 3 = 0) :
    Function.Surjective (partitionMap hmin hL) := by
  rintro ⟨⟨x, y⟩, hxy, hy⟩
  dsimp at hxy hy
  by_cases hc : inChain L x y
  · have hs : x + y < L + 4 := by unfold inChain at hc; omega
    refine ⟨.inl ⟨x + y, hs⟩, Subtype.ext ?_⟩
    change chainPoint L (x + y) = (x, y)
    unfold chainPoint
    unfold inChain at hc
    split <;> apply Prod.ext <;> (dsimp; omega)
  · let u := blockStart x
    have hu : u ≤ x ∧ x ≤ u + 2 ∧ u % 3 = 1 := by
      unfold inChain at hc
      dsimp [u, blockStart]
      omega
    by_cases h : u + 2 ≤ y
    · have ha : IsAnchor L (u, y) := by
        unfold IsAnchor inChain at *
        dsimp
        omega
      refine ⟨.inr (⟨(u, y), ha⟩, ⟨x - u, by omega⟩), Subtype.ext ?_⟩
      change blockPoint u y (x - u) = (x, y)
      simp [blockPoint, show u ≠ y by omega, show u + (x - u) = x by omega]
    · have ha : IsAnchor L (u, u) := by
        unfold IsAnchor
        dsimp
        omega
      refine ⟨.inr (⟨(u, u), ha⟩, ⟨x + y - 2 * u, by omega⟩), Subtype.ext ?_⟩
      change blockPoint u u (x + y - 2 * u) = (x, y)
      simp only [blockPoint]
      apply Prod.ext <;> (dsimp; omega)

private noncomputable def partitionEquiv {L : ℕ} (hmin : 3 ≤ L) (hL : L % 3 = 0) :
    Fin (L + 4) ⊕ (Anchor L × Fin 3) ≃ Point L :=
  Equiv.ofBijective (partitionMap hmin hL)
    ⟨partitionMap_injective hmin hL, partitionMap_surjective hmin hL⟩

private def rectangleEquiv (L : ℕ) :
    Point L ≃ {v : Fin 2 → Fin (L + 1) // Antitone v} where
  toFun p :=
    let y : Fin (L + 1) := ⟨p.val.2, by have := p.property; omega⟩
    let x : Fin (L + 1) := ⟨p.val.1, by have := p.property; omega⟩
    ⟨![y, x], by
      intro i j hij
      have hxy : x ≤ y := p.property.1
      fin_cases i <;> fin_cases j <;> simp_all⟩
  invFun v := ⟨((v.val 1).val, (v.val 0).val), by
    have hxy : (v.val 1).val ≤ (v.val 0).val := v.property (by decide : (0 : Fin 2) ≤ 1)
    exact ⟨hxy, Nat.le_of_lt_succ (v.val 0).isLt⟩⟩
  left_inv p := by
    apply Subtype.ext
    rfl
  right_inv v := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl

private theorem gauss_triangle (L : ℕ) :
    gauss (L + 2) 2 = ∑ p : Point L, X ^ (p.val.1 + p.val.2) := by
  rw [CylindricPartition.LiUncu.gauss_rectangle]
  rw [← (rectangleEquiv L).sum_comp (fun v : {v : Fin 2 → Fin (L + 1) // Antitone v} =>
    (X : ℤ[X]) ^ (∑ j, (v.val j).val))]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Fin.sum_univ_two]
  change X ^ (p.val.2 + p.val.1) = _
  rw [add_comm]

private noncomputable def series (r d : ℕ) : ℤ[X] := ∑ i : Fin r, X ^ (i.val * d)

private theorem series_three (d : ℕ) : series 3 d = 1 + X ^ d + X ^ (2 * d) := by
  simp [series, Fin.sum_univ_succ, add_assoc]

private theorem series_mul_step (r d : ℕ) :
    series r d * (X ^ d - 1) = X ^ (r * d) - 1 := by
  induction r with
  | zero => simp [series]
  | succ r ih =>
      rw [series, Fin.sum_univ_castSucc]
      change (series r d + X ^ (r * d)) * (X ^ d - 1) = _
      rw [add_mul, ih, Nat.succ_mul, pow_add]
      ring

private theorem chainSeries (C : ℕ) :
    series 3 1 * series C 3 = series C 1 * series 3 C := by
  have hX : (X : ℤ[X]) ≠ 1 := by simpa only [C_1] using X_ne_C (1 : ℤ)
  apply mul_right_cancel₀ (sub_ne_zero.mpr hX)
  calc
    _ = series C 3 * (series 3 1 * (X ^ 1 - 1)) := by rw [pow_one]; ac_rfl
    _ = X ^ (C * 3) - 1 := by rw [series_mul_step, Nat.mul_one, series_mul_step]
    _ = series 3 C * (series C 1 * (X ^ 1 - 1)) := by
      rw [series_mul_step, Nat.mul_one, series_mul_step, Nat.mul_comm C]
    _ = _ := by rw [pow_one]; ac_rfl

private theorem chainPoint_weight (L s : ℕ) :
    (chainPoint L s).1 + (chainPoint L s).2 = s := by
  unfold chainPoint
  split <;> dsimp <;> omega

private theorem blockPoint_weight {u v j : ℕ} (_hj : j < 3) :
    (blockPoint u v j).1 + (blockPoint u v j).2 = u + v + j := by
  unfold blockPoint
  split <;> dsimp <;> omega

private theorem sum_partition {L : ℕ} (hmin : 3 ≤ L) (hL : L % 3 = 0)
    (f : ℕ × ℕ → ℤ[X]) :
    ∑ p : Point L, f p.val =
      (∑ s : Fin (L + 4), f (chainPoint L s)) +
        ∑ a : Anchor L, ∑ j : Fin 3, f (blockPoint a.val.1 a.val.2 j) := by
  rw [← (partitionEquiv hmin hL).sum_comp (fun p : Point L => f p.val)]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

private theorem partition_identity {L : ℕ} (hmin : 3 ≤ L) (hL : L % 3 = 0) :
    series 3 1 * (∑ p : Point L, X ^ pointStatistic L p.val.1 p.val.2) =
      (∑ p : Point L, X ^ (p.val.1 + p.val.2)) * series 3 (L + 4) := by
  have stretch (d : ℕ) (a : Anchor L) :
      (∑ j : Fin 3, (X : ℤ[X]) ^ (a.val.1 + a.val.2 + j.val * d)) =
        X ^ (a.val.1 + a.val.2) * series 3 d := by
    simp only [series, Finset.mul_sum, pow_add]
  have oldWeights :
      (∑ p : Point L, (X : ℤ[X]) ^ (p.val.1 + p.val.2)) =
        series (L + 4) 1 + ∑ a : Anchor L, X ^ (a.val.1 + a.val.2) * series 3 1 := by
    rw [sum_partition hmin hL (fun p => X ^ (p.1 + p.2))]
    simp only [chainPoint_weight, blockPoint_weight (Fin.isLt _)]
    simp only [series, Nat.mul_one, pow_add, Finset.mul_sum]
  have newWeights :
      (∑ p : Point L, (X : ℤ[X]) ^ pointStatistic L p.val.1 p.val.2) =
        series (L + 4) 3 + ∑ a : Anchor L, X ^ (a.val.1 + a.val.2) * series 3 (L + 4) := by
    rw [sum_partition hmin hL (fun p => X ^ pointStatistic L p.1 p.2)]
    congr 1
    · simp only [pointStatistic, chainPoint_locate (Fin.isLt _), series, Nat.mul_comm 3]
    · apply Finset.sum_congr rfl
      intro a _
      rw [← stretch]
      apply Finset.sum_congr rfl
      intro j _
      have ha : IsAnchor L (a.val.1, a.val.2) := a.property
      simp only [pointStatistic, blockPoint_locate hL ha j.isLt]
  rw [oldWeights, newWeights, mul_add, add_mul, chainSeries, Finset.mul_sum, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  ac_rfl

/-- The generating polynomial of the direct statistic over all positive ordered triples. -/
noncomputable def compositionPolynomial (n : ℕ) : ℤ[X] :=
  ∑ p : Composition n, X ^ statistic p

/-- Prellberg's cross-multiplied identity on positive ordered triples,
for every total at least six divisible by three. -/
theorem composition_identity (n : ℕ) (hn : 6 ≤ n) (hdiv : 3 ∣ n) :
    (1 + X + X ^ 2) * compositionPolynomial n =
      gauss (n - 1) 2 * (1 + X ^ (n + 1) + X ^ (2 * (n + 1))) := by
  have hmin : 3 ≤ n - 3 := by omega
  have hmod : (n - 3) % 3 = 0 := by omega
  have hindex : n - 3 + 2 = n - 1 := by omega
  have hstep : n - 3 + 4 = n + 1 := by omega
  have h := partition_identity hmin hmod
  rw [← gauss_triangle, hindex, hstep, series_three, series_three] at h
  rw [← (compositionEquiv (by omega : 3 ≤ n)).sum_comp
    (fun p : Point (n - 3) => (X : ℤ[X]) ^ pointStatistic (n - 3) p.val.1 p.val.2)] at h
  change (1 + X ^ 1 + X ^ (2 * 1)) * compositionPolynomial n = _ at h
  simpa only [pow_one, mul_one] using h

end D5.S3.Combinatorics.Compositions.PrellbergThreePart
