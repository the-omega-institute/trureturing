/- GID: D5/S3/Combinatorics/Polycubes/ClassCountFillRate
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/ClassCountFillRate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An exact class-count compression of the feasible direction hull and optimal rectangular fill rate. -/
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.End
import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import D5.S3.Combinatorics.Polycubes.MultiGapFill
import Mathlib.Analysis.Convex.Hull

/-! Finite permutation averaging compresses the feasible-direction hull by gap class. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.ClassCountFillRate

open Finset

private theorem group_averages_in_hull
    {n : ℕ} {m : Fin n → ℕ} (h : ∀ j, 0 < m j)
    (A : Set ((j : Fin n) → Fin (m j) → ℝ))
    (permutes : ∀ x ∈ A, ∀ (σ : (j : Fin n) → Equiv.Perm (Fin (m j))),
      (fun j i => x j (σ j i)) ∈ A)
    (x : (j : Fin n) → Fin (m j) → ℝ) (hx : x ∈ A) :
    (fun j _ => (∑ i, x j i) / (m j : ℝ)) ∈ convexHull ℝ A := by
  classical
  let G := (j : Fin n) → Equiv.Perm (Fin (m j))
  let : Fintype G := inferInstanceAs (Fintype ((j : Fin n) → Equiv.Perm (Fin (m j))))
  let f : G → (j : Fin n) → Fin (m j) → ℝ := fun σ j i => x j (σ j i)
  have hn : (univ : Finset G).Nonempty := ⟨fun _ => Equiv.refl _, mem_univ _⟩
  have havg : ((univ : Finset G).card : ℝ)⁻¹ • ∑ σ : G, f σ ∈ convexHull ℝ A := by
    simpa only [Finset.centerMass, Finset.sum_const, nsmul_eq_mul, mul_one, one_smul] using
      (convex_convexHull ℝ A).centerMass_mem
        (t := univ) (w := fun _ : G => (1 : ℝ)) (z := f)
        (fun _ _ => zero_le_one)
        (by simpa using (show (0 : ℝ) < (univ : Finset G).card by exact_mod_cast hn.card_pos))
        (fun σ _ => subset_convexHull ℝ A (permutes x hx σ))
  have hsum (j : Fin n) (i l : Fin (m j)) :
      (∑ σ : G, f σ j i) = ∑ σ : G, f σ j l := by
    let τ : G := fun j' =>
      if hj : j' = j then hj ▸ Equiv.swap i l else Equiv.refl _
    let e : G ≃ G := Equiv.mulRight τ
    exact Fintype.sum_equiv e _ _ (by
      intro σ
      have hs : (e σ) j l = σ j i := by
        change σ j (τ j l) = σ j i
        simp [τ]
      simp [f, hs])
  convert havg using 1
  funext j i
  have card_ne : ((univ : Finset G).card : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn.card_pos
  have m_ne : (m j : ℝ) ≠ 0 := by exact_mod_cast (h j).ne'
  have rearrange : (m j : ℝ) * (∑ σ : G, f σ j i) =
      ((univ : Finset G).card : ℝ) * ∑ l, x j l := by
    calc
      _ = ∑ l : Fin (m j), ∑ σ : G, f σ j i := by simp
      _ = ∑ l : Fin (m j), ∑ σ : G, f σ j l :=
        sum_congr rfl fun l _ => hsum j i l
      _ = ∑ σ : G, ∑ l : Fin (m j), f σ j l := sum_comm
      _ = ∑ _σ : G, ∑ l : Fin (m j), x j l := by
        apply sum_congr rfl
        intro σ _
        exact Fintype.sum_equiv (σ j) _ _ (fun _ => rfl)
      _ = _ := by simp
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [inv_mul_eq_div]
  exact ((div_eq_div_iff m_ne card_ne).2 (by simpa [mul_comm] using rearrange.symm))

private def blockTotal {n : ℕ} {m : Fin n → ℕ} :
    ((j : Fin n) → Fin (m j) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x j := ∑ i, x j i
  map_add' x y := by funext j; exact sum_add_distrib
  map_smul' c x := by
    funext j
    simp [smul_eq_mul, mul_sum]

private noncomputable def uniformBlock {n : ℕ} {m : Fin n → ℕ} (t : Fin n → ℝ) :
    (j : Fin n) → Fin (m j) → ℝ :=
  fun j _ => t j / (m j : ℝ)

private noncomputable def uniformTotals {n : ℕ} {m : Fin n → ℕ} :
    ((j : Fin n) → Fin (m j) → ℝ) →ₗ[ℝ] ((j : Fin n) → Fin (m j) → ℝ) where
  toFun x := uniformBlock (blockTotal x)
  map_add' x y := by
    funext j i
    simp [uniformBlock, blockTotal, sum_add_distrib, add_div]
  map_smul' c x := by
    funext j i
    simp [uniformBlock, blockTotal, smul_eq_mul, mul_div_assoc]

private theorem lift_class_total {n : ℕ} {m : Fin n → ℕ} (h : ∀ j, 0 < m j)
    (A : Set ((j : Fin n) → Fin (m j) → ℝ))
    (permutes : ∀ x ∈ A, ∀ (σ : (j : Fin n) → Equiv.Perm (Fin (m j))),
      (fun j i => x j (σ j i)) ∈ A)
    (t : Fin n → ℝ) (ht : t ∈ convexHull ℝ (blockTotal '' A)) :
    uniformBlock (m := m) t ∈ convexHull ℝ A ∧
      (∑ j, ∑ i : Fin (m j), |uniformBlock t j i|) = ∑ j, |t j| := by
  constructor
  · rw [← LinearMap.image_convexHull] at ht
    obtain ⟨x, hx, rfl⟩ := ht
    have closed_under_average :
        convexHull ℝ A ⊆ uniformTotals ⁻¹' convexHull ℝ A :=
      convexHull_min
        (fun x hx => group_averages_in_hull h A permutes x hx)
        ((convex_convexHull ℝ A).linear_preimage uniformTotals)
    exact closed_under_average hx
  · apply sum_congr rfl
    intro j _
    have hpos : (0 : ℝ) < m j := by exact_mod_cast h j
    simp [uniformBlock, abs_div, abs_of_pos hpos, mul_div_cancel₀ _ hpos.ne']

private theorem block_total_le {n : ℕ} {m : Fin n → ℕ}
    (x : (j : Fin n) → Fin (m j) → ℝ) :
    (∑ j, |blockTotal x j|) ≤ ∑ j, ∑ i, |x j i| := by
  apply sum_le_sum
  intro j _
  change |∑ i : Fin (m j), x j i| ≤ ∑ i, |x j i|
  exact abs_sum_le_sum_abs (fun i : Fin (m j) => x j i) univ

private def shiftedCount {n : ℕ} (m : Fin n → ℕ) :
    (Fin n → ℝ) →ᵃ[ℝ] (Fin n → ℝ) :=
  ((2 : ℝ) • LinearMap.id).toAffineMap - AffineMap.const ℝ _ (fun j => (m j : ℝ))

private theorem signed_count_hull {n : ℕ} (m : Fin n → ℕ) (F : Set (Fin n → ℝ)) :
    convexHull ℝ (shiftedCount m '' F) =
      shiftedCount m '' convexHull ℝ F :=
  (AffineMap.image_convexHull (shiftedCount m) F).symm

private noncomputable def positiveCount {n : ℕ} {m : Fin n → ℕ}
    (x : (j : Fin n) → Fin (m j) → ℝ) (j : Fin n) : ℕ := by
  classical
  exact (univ.filter fun i : Fin (m j) => x j i = 1).card

private theorem block_total_from_count {n : ℕ} {m : Fin n → ℕ}
    (x : (j : Fin n) → Fin (m j) → ℝ)
    (hx : ∀ j i, x j i = 1 ∨ x j i = -1) :
    blockTotal x = shiftedCount m (fun j => (positiveCount x j : ℝ)) := by
  classical
  funext j
  change (∑ i : Fin (m j), x j i) = 2 * (positiveCount x j : ℝ) - m j
  have hsum : (∑ i : Fin (m j), x j i) =
      ∑ i : Fin (m j), (2 * (if x j i = 1 then (1 : ℝ) else 0) - 1) := by
    apply sum_congr rfl
    intro i _
    rcases hx j i with he | he <;> norm_num [he]
  rw [hsum, sum_sub_distrib, ← mul_sum, ← sum_filter]
  simp [positiveCount]

private abbrev signBox {n : ℕ} (m : Fin n → ℕ) :=
  (j : Fin n) → Fin (m j) → ℝ

private def groupedSigns {n : ℕ} (m : Fin n → ℕ) (g : Fin n → ℕ) (H : ℤ) :
    Set (signBox m) :=
  {x | (∀ j i, x j i = 1 ∨ x j i = -1) ∧
    (H : ℝ) ≤ ∑ j, (g j : ℝ) * blockTotal x j}

private theorem groupedSigns_permute {n : ℕ} {m g : Fin n → ℕ} {H : ℤ}
    (x : signBox m) (hx : x ∈ groupedSigns m g H)
    (σ : (j : Fin n) → Equiv.Perm (Fin (m j))) :
    (fun j i => x j (σ j i)) ∈ groupedSigns m g H := by
  refine ⟨fun j i => hx.1 j (σ j i), ?_⟩
  change (H : ℝ) ≤ ∑ j, (g j : ℝ) * ∑ i, x j (σ j i)
  have he (j : Fin n) : (∑ i, x j (σ j i)) = ∑ i, x j i :=
    Fintype.sum_equiv (σ j) _ _ (fun _ => rfl)
  simp_rw [he]
  exact hx.2

private def boundedCounts {n : ℕ} (m g : Fin n → ℕ) (H : ℤ) : Set (Fin n → ℝ) :=
  {q | ∃ p : Fin n → ℕ, (∀ j, p j ≤ m j) ∧
    (H : ℝ) ≤ ∑ j, (g j : ℝ) * (2 * (p j : ℝ) - (m j : ℝ)) ∧
    q = fun j => (p j : ℝ)}

private def signsForCount {n : ℕ} (m p : Fin n → ℕ) : signBox m :=
  fun j i => if i.val < p j then 1 else -1

private theorem signsForCount_isSign {n : ℕ} (m p : Fin n → ℕ) (j : Fin n) (i : Fin (m j)) :
    signsForCount m p j i = 1 ∨ signsForCount m p j i = -1 := by
  unfold signsForCount
  split <;> simp

private theorem positiveCount_signsForCount {n : ℕ} (m p : Fin n → ℕ)
    (hp : ∀ j, p j ≤ m j) (j : Fin n) :
    positiveCount (signsForCount m p) j = p j := by
  classical
  unfold positiveCount signsForCount
  simp only [ite_eq_left_iff, neg_eq_self, one_ne_zero, imp_false, not_not]
  by_cases h : p j < m j
  · let c : Fin (m j) := ⟨p j, h⟩
    have he : (univ.filter fun i : Fin (m j) => i.val < p j) = Iio c := by
      ext i
      simp
      rfl
    rw [he, Fin.card_Iio]
  · have hm : p j = m j := (hp j).antisymm (Nat.le_of_not_gt h)
    simp [hm]

private theorem image_groupedCounts {n : ℕ} (m g : Fin n → ℕ) (H : ℤ) :
    blockTotal '' groupedSigns m g H = shiftedCount m '' boundedCounts m g H := by
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    have htotal := block_total_from_count x hx.1
    refine ⟨fun j => (positiveCount x j : ℝ), ⟨positiveCount x, ?_, ?_, rfl⟩, htotal.symm⟩
    · intro j
      classical
      exact (card_filter_le _ _).trans_eq (card_univ.trans (Fintype.card_fin _))
    · have hcap := hx.2
      rw [htotal] at hcap
      exact hcap
  · rintro ⟨q, ⟨p, hp, hcap, rfl⟩, rfl⟩
    let x := signsForCount m p
    have htotal : blockTotal x = shiftedCount m (fun j => (p j : ℝ)) := by
      rw [block_total_from_count x (signsForCount_isSign m p)]
      simp only [x, positiveCount_signsForCount m p hp]
    refine ⟨x, ⟨signsForCount_isSign m p, ?_⟩, htotal⟩
    rw [htotal]
    exact hcap

open D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open D5.S3.Combinatorics.Polycubes.ConvexFillRate
open D5.S3.Combinatorics.Polycubes.MultiGapFill
open D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity
open D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity

variable {d k n : ℕ} {L R : Fin d → ℕ} {m : Fin n → ℕ}

private def orient (i : Axis L R) : ℝ := if L i.val ≤ R i.val then 1 else -1

private def reorderSigns (e : Fin k ≃ Axis L R) (b : (Σ j : Fin n, Fin (m j)) ≃ Fin k) :
    (Axis L R → ℝ) →ₗ[ℝ] ((j : Fin n) → Fin (m j) → ℝ) where
  toFun x j i := orient (e (b ⟨j, i⟩)) * x (e (b ⟨j, i⟩))
  map_add' _ _ := by
    ext
    simp [mul_add]
  map_smul' _ _ := by
    ext
    simp [smul_eq_mul]
    ring

private theorem reorderSigns_norm (e : Fin k ≃ Axis L R) (b : (Σ j : Fin n, Fin (m j)) ≃ Fin k)
    (x : Axis L R → ℝ) :
    (∑ j, ∑ i, |reorderSigns e b x j i|) = l1Norm x := by
  simp only [reorderSigns, LinearMap.coe_mk, AddHom.coe_mk, abs_mul]
  have ho (i : Axis L R) : |orient i| = 1 := by unfold orient; split <;> norm_num
  simp_rw [ho, one_mul]
  let c := b.trans e
  exact (Fintype.sum_sigma (fun i => |x (c i)|)).symm.trans (c.sum_comp fun i => |x i|)

private theorem reorderSign_eq_cast (e : Fin k ≃ Axis L R)
    (b : (Σ j : Fin n, Fin (m j)) ≃ Fin k) (σ : Fin d → Bool)
    (j : Fin n) (i : Fin (m j)) :
    reorderSigns e b (signVector L R σ) j i =
      (alignedSigns e (reversedSign L R σ) (b ⟨j, i⟩) : ℝ) := by
  let v := e (b ⟨j, i⟩)
  change (if L v.val ≤ R v.val then (1 : ℝ) else -1) * (if σ v.val then 1 else -1) =
    (((if L v.val ≤ R v.val then (-1 : ℤ) else 1) * (if σ v.val then -1 else 1) : ℤ) : ℝ)
  by_cases h : L v.val ≤ R v.val <;> cases hs : σ v.val <;> norm_num [h, hs]

private def castAlignedSigns (e : Fin k ≃ Axis L R) (b : (Σ j : Fin n, Fin (m j)) ≃ Fin k)
    (D : ℕ) : Set ((j : Fin n) → Fin (m j) → ℝ) :=
  { y | ∃ s ∈ thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R),
     ∀ j i, y j i = (s (b ⟨j, i⟩) : ℝ) }

private theorem map_feasibleVectors_subset (e : Fin k ≃ Axis L R) (b : (Σ j : Fin n, Fin (m j)) ≃ Fin k)
    (D : ℕ) : reorderSigns e b '' feasibleVectors L R D ⊆ castAlignedSigns e b D := by
  rintro _ ⟨x, ⟨σ, hσ, rfl⟩, rfl⟩
  have hr : reversedSign L R σ ∈ signFamily L R D :=
    mem_signFamily.mpr ⟨σ, hσ, rfl⟩
  exact ⟨_, alignedSigns_mem e hr, reorderSign_eq_cast e b σ⟩

private theorem map_feasibleVectors (e : Fin k ≃ Axis L R) (b : (Σ j : Fin n, Fin (m j)) ≃ Fin k)
    (D : ℕ) : reorderSigns e b '' feasibleVectors L R D = castAlignedSigns e b D := by
  refine Set.Subset.antisymm (map_feasibleVectors_subset e b D) ?_
  intro y hy
  obtain ⟨s, hs, hy⟩ := hy
  obtain ⟨q, hq, he⟩ := exists_originalSign e hs
  obtain ⟨σ, hσ, rfl⟩ := mem_signFamily.mp hq
  refine ⟨signVector L R σ, ⟨σ, hσ, rfl⟩, ?_⟩
  funext j i
  rw [hy, ← he]
  exact reorderSign_eq_cast e b σ j i

private theorem castAlignedSigns_eq (e : Fin k ≃ Axis L R) (b : (Σ j : Fin n, Fin (m j)) ≃ Fin k)
    (D : ℕ) (g : Fin n → ℕ) (hg : ∀ j i, marginGap L R (e (b ⟨j, i⟩)) = g j) :
    castAlignedSigns e b D = groupedSigns m g (2 * (D : ℤ) - baseCapacity L R) := by
  let H : ℤ := 2 * (D : ℤ) - baseCapacity L R
  have weight (σ : Fin k → ℤ) :
      ((weighted (marginGap L R ∘ e) σ : ℤ) : ℝ) =
        ∑ j, (g j : ℝ) * ∑ i : Fin (m j), (σ (b ⟨j, i⟩) : ℝ) := by
    have hZ : weighted (marginGap L R ∘ e) σ =
        ∑ j, (g j : ℤ) * ∑ i : Fin (m j), σ (b ⟨j, i⟩) := by
      unfold weighted
      rw [← b.sum_comp (fun i => (marginGap L R ∘ e) i * σ i), Fintype.sum_sigma]
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by simp [hg j i]
    rw [hZ]
    push_cast
    rfl
  ext x
  constructor
  · rintro ⟨s, hs, hx⟩
    have h := (mem_thresholdSigns _ _ _).mp hs
    refine ⟨fun j i => ?_, ?_⟩
    · rw [hx]
      rcases h.1 (b ⟨j, i⟩) with hv | hv <;> simp [hv]
    · change (H : ℝ) ≤ ∑ j, (g j : ℝ) * ∑ i, x j i
      simp_rw [hx]
      rw [← weight]
      exact_mod_cast h.2
  · rintro ⟨hx, hw⟩
    let code : (Σ j : Fin n, Fin (m j)) → ℤ := fun p =>
      if x p.1 p.2 = 1 then 1 else -1
    let s : Fin k → ℤ := code ∘ b.symm
    have hse (j : Fin n) (i : Fin (m j)) : x j i = (s (b ⟨j, i⟩) : ℝ) := by
      change x j i = (code (b.symm (b ⟨j, i⟩)) : ℝ)
      rw [b.symm_apply_apply]
      rcases hx j i with he | he <;> norm_num [code, he]
    refine ⟨s, (mem_thresholdSigns _ _ _).mpr ⟨fun l => ?_, ?_⟩, hse⟩
    · change code (b.symm l) = 1 ∨ code (b.symm l) = -1
      unfold code
      split <;> simp
    · change (H : ℝ) ≤ ∑ j, (g j : ℝ) * ∑ i, x j i at hw
      simp_rw [hse] at hw
      rw [← weight] at hw
      exact_mod_cast hw

private theorem boundedCounts_threshold_eq {n : ℕ} (m g : Fin n → ℕ) (H : ℤ) :
    boundedCounts m g H =
      {q | ∃ p : Fin n → ℕ, (∀ j, p j ≤ m j) ∧
        requiredCapacity m g H ≤ ∑ j, g j * p j ∧ q = fun j => (p j : ℝ)} := by
  ext q
  have h (p : Fin n → ℕ) :
      ((H : ℝ) ≤ ∑ j, (g j : ℝ) * (2 * (p j : ℝ) - (m j : ℝ))) ↔
        requiredCapacity m g H ≤ ∑ j, g j * p j := by
    rw [count_threshold]
    unfold classWeights
    exact_mod_cast Iff.rfl
  simp only [boundedCounts, Set.mem_ofPred_eq, h]

/-- Convex combinations of feasible bounded integer counts, viewed in real class coordinates. -/
def classCountHull {n : ℕ} (m g : Fin n → ℕ) (H : ℤ) : Set (Fin n → ℝ) :=
  convexHull ℝ {q | ∃ p : Fin n → ℕ, (∀ j, p j ≤ m j) ∧
    requiredCapacity m g H ≤ ∑ j, g j * p j ∧ q = fun j => (p j : ℝ)}

private theorem groupedHull_total (m g : Fin n → ℕ) (H : ℤ) :
    blockTotal '' convexHull ℝ (groupedSigns m g H) =
      shiftedCount m '' classCountHull m g H := by
  rw [LinearMap.image_convexHull, image_groupedCounts, signed_count_hull,
    boundedCounts_threshold_eq]
  rfl

/-- Each point of the direction hull projects to its mean class counts with a weakly smaller
signed absolute sum. Conversely, every mean count vector has a lift constant within each
aligned class, and its L1 norm attains that signed absolute sum. -/
theorem rectangle_count_hull
    (e : Fin k ≃ Axis L R) (b : (Σ j : Fin n, Fin (m j)) ≃ Fin k)
    (D : ℕ) (g : Fin n → ℕ) (hm : ∀ j, 0 < m j)
    (hg : ∀ j i, marginGap L R (e (b ⟨j, i⟩)) = g j) :
    let Q := convexHull ℝ (feasibleVectors L R D)
    let C := classCountHull m g (2 * (D : ℤ) - baseCapacity L R)
    let aligned (x : Axis L R → ℝ) (j : Fin n) (i : Fin (m j)) :=
      (if L (e (b ⟨j, i⟩)).val ≤ R (e (b ⟨j, i⟩)).val then (1 : ℝ) else -1) *
        x (e (b ⟨j, i⟩))
    (∀ x ∈ Q, ∃ q ∈ C,
      (∀ j, ∑ i, aligned x j i = 2 * q j - m j) ∧
      (∑ j, |2 * q j - (m j : ℝ)|) ≤ l1Norm x) ∧
    ∀ q ∈ C, ∃ x ∈ Q,
      (∀ j i, aligned x j i = (2 * q j - m j) / m j) ∧
      l1Norm x = ∑ j, |2 * q j - (m j : ℝ)| := by
  intro Q C aligned
  let H := 2 * (D : ℤ) - baseCapacity L R
  let A := groupedSigns m g H
  have hmap : reorderSigns e b '' Q = convexHull ℝ A := by
    change reorderSigns e b '' convexHull ℝ _ = _
    rw [LinearMap.image_convexHull, map_feasibleVectors, castAlignedSigns_eq e b D g hg]
  have htotal : blockTotal '' convexHull ℝ A = shiftedCount m '' C :=
    groupedHull_total m g H
  constructor
  · intro x hx
    have hy : reorderSigns e b x ∈ convexHull ℝ A := by
      rw [← hmap]
      exact ⟨x, hx, rfl⟩
    have hs : blockTotal (reorderSigns e b x) ∈ shiftedCount m '' C := by
      rw [← htotal]
      exact ⟨_, hy, rfl⟩
    obtain ⟨q, hq, hqtotal⟩ := hs
    refine ⟨q, hq, fun j => (congrFun hqtotal j).symm, ?_⟩
    have hnorm := block_total_le (reorderSigns e b x)
    rw [← hqtotal, reorderSigns_norm] at hnorm
    exact hnorm
  · intro q hq
    have ht : shiftedCount m q ∈ convexHull ℝ (blockTotal '' A) := by
      rw [← LinearMap.image_convexHull, htotal]
      exact ⟨q, hq, rfl⟩
    obtain ⟨hy, hnorm⟩ := lift_class_total hm A groupedSigns_permute _ ht
    rw [← hmap] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    rw [← hxy, reorderSigns_norm] at hnorm
    exact ⟨x, hx, fun j i => congrFun (congrFun hxy j) i, hnorm⟩

/-- Minimizing the signed absolute sum in class-count space gives the original fill rate. -/
theorem compressed_fill_rate (D : ℕ) (e : Fin k ≃ Axis L R)
    (hk : (bilateralAxes L R).card ≤ D)
    (ha : (feasibleVectors L R D).Nonempty) :
    ∃ (n : ℕ) (m g : Fin n → ℕ) (b : (Σ j : Fin n, Fin (m j)) ≃ Fin k),
      StrictMono g ∧ (∀ j, 0 < m j) ∧
      (∀ j i, marginGap L R (e (b ⟨j, i⟩)) = g j) ∧
      let C := classCountHull m g (2 * (D : ℤ) - baseCapacity L R)
      let cost (q : Fin n → ℝ) := ∑ j, |2 * q j - (m j : ℝ)|
      ∃ q ∈ C, (∀ p ∈ C, cost q ≤ cost p) ∧
        ∃ N : ℕ → ℕ,
          (∀ w, 0 < w → AttainableBy L R w D (N w) ∧
            ∀ t, AttainableBy L R w D t → N w ≤ t) ∧
          Filter.Tendsto (fun w : ℕ => (N w : ℝ) / (w : ℝ)) Filter.atTop
            (nhds ((D : ℝ) - (bilateralAxes L R).card / 2 + cost q / 2)) := by
  let sorted := Tuple.sort (marginGap L R ∘ e)
  have hsorted : Monotone (marginGap L R ∘ (sorted.trans e)) :=
    Tuple.monotone_sort (marginGap L R ∘ e)
  obtain ⟨n, m, g, b, hg, hm, _, hgaps, _, _⟩ :=
    multi_gap_fill (sorted.trans e) hsorted D (signFamily_nonempty L R D ha) hk
  refine ⟨n, m, g, b.trans sorted, hg, hm, hgaps, ?_⟩
  intro C cost
  obtain ⟨project, lift⟩ := rectangle_count_hull (sorted.trans e) b D g hm hgaps
  obtain ⟨v, hv, hmin, _, N, hN, hlimit⟩ := optimal_fill_rate L R D hk ha
  obtain ⟨q, hq, _, hcost⟩ := project v hv
  have hfloor (p : Fin n → ℝ) (hp : p ∈ C) : l1Norm v ≤ cost p := by
    obtain ⟨x, hx, _, hxp⟩ := lift p hp
    exact (hmin x hx).trans_eq hxp
  have hvalue : cost q = l1Norm v := hcost.antisymm (hfloor q hq)
  refine ⟨q, hq, fun p hp => hcost.trans (hfloor p hp), N,
    fun w hw => ⟨(hN w hw).1, (hN w hw).2.1⟩, ?_⟩
  rw [hvalue]
  exact hlimit

end D5.S3.Combinatorics.Polycubes.ClassCountFillRate
