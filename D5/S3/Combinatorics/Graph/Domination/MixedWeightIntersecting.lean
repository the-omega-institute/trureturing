/- GID: D5/S3/Combinatorics/Graph/Domination/MixedWeightIntersecting
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Domination/MixedWeightIntersecting
   mirror-E: none(waiver:unbounded-constructive-proof)
   anchors: []
   utility: none
   digest: An explicit minimum and attaining families for mixed multiplicative weights on maximal intersecting families. -/

import D5.S3.Combinatorics.Graph.DUFStructure
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic

/-! # Mixed multiplicative weights on maximal intersecting families

Elham Mehdi-Nezhad, arXiv:2611.08022v1, Problem 7.2, uses the finite
minimum from Section 4 for positive real weights. The paper's Lemma 4.2
gives the complementary-pair characterization. Theorem 4.4 and
Proposition 6.5 treat the two unmixed regimes.

On the full Boolean cube, the FKG inequality compares the normalized
weight of an increasing family with its weight after setting the
coordinates at or above one to one. A threshold on the strictly
subunit coordinates attains the resulting complementary-pair bound.
-/

set_option autoImplicit false

open Finset

namespace D5.S3.Combinatorics.Graph.Domination.MixedWeightIntersecting

open scoped Classical

noncomputable section

/-- The ground set [k], with the order-preserving relabelling j ↦ j - 1. -/
def ground (k : ℕ) : Finset (Fin k) := univ

/-- The nonempty proper subsets P_k. -/
def properTypes (k : ℕ) : Finset (Finset (Fin k)) :=
  (ground k).powerset.filter fun A => A.Nonempty ∧ A ≠ ground k

/-- Maximal among intersecting subfamilies of P_k, by inclusion. -/
def MaximalIntersecting {k : ℕ} (F : Finset (Finset (Fin k))) : Prop :=
  F ⊆ properTypes k ∧ DUFStructure.Intersecting F ∧
    ∀ E : Finset (Finset (Fin k)),
      E ⊆ properTypes k → DUFStructure.Intersecting E → F ⊆ E → E = F

/-- The finite collection over which the source takes its minimum. -/
noncomputable def maximalFamilies (k : ℕ) : Finset (Finset (Finset (Fin k))) :=
  (properTypes k).powerset.filter MaximalIntersecting

/-- t_A = product of t_j over j in A, with empty product 1. -/
def productOn {k : ℕ} (t : Fin k → ℝ) (A : Finset (Fin k)) : ℝ :=
  ∏ j ∈ A, t j

/-- The positive multiplicative weight w(A) = c product_{j ∈ A} t_j. -/
def weight {k : ℕ} (c : ℝ) (t : Fin k → ℝ) (A : Finset (Fin k)) : ℝ :=
  c * productOn t A

/-- w(F) is the sum of the weights of its members. -/
def familyWeight {k : ℕ} (c : ℝ) (t : Fin k → ℝ)
    (F : Finset (Finset (Fin k))) : ℝ :=
  ∑ A ∈ F, weight c t A

/-- i(T_k[w]) for positive real weights: an actual finite minimum.
The claim supplies the nonemptiness witness; it is not an input hypothesis. -/
noncomputable def independentDomination {k : ℕ} (c : ℝ) (t : Fin k → ℝ)
    (h : (maximalFamilies k).Nonempty) : ℝ :=
  (maximalFamilies k).inf' h (familyWeight c t)

/-- Coordinates strictly below 1; neutral coordinates belong to H. -/
noncomputable def low {k : ℕ} (t : Fin k → ℝ) : Finset (Fin k) :=
  (ground k).filter fun j => t j < 1

noncomputable def high {k : ℕ} (t : Fin k → ℝ) : Finset (Fin k) :=
  ground k \ low t

/-- The closed value for the mixed regime of Problem 7.2. -/
noncomputable def mixedValue {k : ℕ} (c : ℝ) (t : Fin k → ℝ) : ℝ :=
  (c / 2) * (∏ j ∈ high t, (1 + t j)) *
    (∑ B ∈ (low t).powerset, min (productOn t B) (productOn t (low t \ B))) -
    c * productOn t (ground k)

/-- The explicit minimizing family; ell is a low coordinate and breaks ties. -/
noncomputable def minimizingFamily {k : ℕ} (t : Fin k → ℝ) (ell : Fin k) :
    Finset (Finset (Fin k)) :=
  (properTypes k).filter fun A =>
    productOn t (A ∩ low t) < productOn t (low t \ (A ∩ low t)) ∨
      (productOn t (A ∩ low t) = productOn t (low t \ (A ∩ low t)) ∧ ell ∈ A)

/-- The mixed-weight formula and its minimizing families for Problem 7.2.
Both strict sides of 1 occur; any number of neutral coordinates is allowed.
The existential witness asserts that the source's minimum is defined. -/
def claim : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (c : ℝ) (t : Fin k → ℝ),
    0 < c → (∀ j : Fin k, 0 < t j) →
    (∃ j : Fin k, t j < 1) → (∃ j : Fin k, 1 < t j) →
    ∃ h : (maximalFamilies k).Nonempty,
      independentDomination c t h = mixedValue c t ∧
      ∀ ell : Fin k, ell ∈ low t →
        MaximalIntersecting (minimizingFamily t ell) ∧
        familyWeight c t (minimizingFamily t ell) = mixedValue c t

private def partitionFunction {k : ℕ} (t : Fin k → ℝ) : ℝ :=
  ∏ j, (1 + t j)

private def neutralize {k : ℕ} (t : Fin k → ℝ) (H : Finset (Fin k)) (j : Fin k) : ℝ :=
  if j ∈ H then 1 else t j

private def cubeWeight {k : ℕ} (t : Fin k → ℝ) (F : Finset (Finset (Fin k))) : ℝ :=
  ∑ A ∈ F, productOn t A

private theorem sum_productOn {k : ℕ} (t : Fin k → ℝ) :
    (∑ A : Finset (Fin k), productOn t A) = partitionFunction t := by
  have h : (univ : Finset (Fin k)).powerset = univ := by ext A; simp
  simpa only [partitionFunction, productOn, h] using
    (Finset.prod_one_add (f := t) (univ : Finset (Fin k))).symm

/-- Setting all the weights on H to one lowers the normalized weight of an increasing family. -/
private theorem normalized_neutralization {k : ℕ} (t : Fin k → ℝ) (H : Finset (Fin k))
    (F : Finset (Finset (Fin k))) (ht : ∀ j, 0 < t j)
    (hH : ∀ j ∈ H, 1 ≤ t j)
    (hF : ∀ ⦃A B⦄, A ∈ F → A ⊆ B → B ∈ F) :
    cubeWeight (neutralize t H) F / partitionFunction (neutralize t H) ≤
      cubeWeight t F / partitionFunction t := by
  let f (A : Finset (Fin k)) : ℝ := if A ∈ F then 1 else 0
  let g (A : Finset (Fin k)) : ℝ := productOn (fun j => if j ∈ H then t j else 1) A
  have hbase (j : Fin k) : 0 < neutralize t H j := by
    unfold neutralize
    split
    · exact zero_lt_one
    · exact ht j
  have hf₀ : 0 ≤ f := fun A => by
    dsimp [f]
    split <;> positivity
  have htilt (j : Fin k) : 1 ≤ (if j ∈ H then t j else 1) := by
    split
    · exact hH j ‹j ∈ H›
    · exact le_rfl
  have hg₀ : 0 ≤ g := fun A => prod_nonneg fun j _ => zero_le_one.trans (htilt j)
  have hf : Monotone f := by
    intro A B hab
    by_cases ha : A ∈ F
    · simp [f, ha, hF ha hab]
    · simpa [f, ha] using hf₀ B
  have hg : Monotone g := by
    intro A B hab
    exact prod_le_prod_of_subset_of_one_le₀ hab
      (fun j _ => zero_le_one.trans (htilt j)) (fun j _ _ => htilt j)
  have hfull (A : Finset (Fin k)) : productOn (neutralize t H) A * g A = productOn t A := by
    dsimp [g, productOn]
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    by_cases hj : j ∈ H <;> simp [neutralize, hj]
  have hfilter (w : Fin k → ℝ) :
      (∑ A : Finset (Fin k), productOn w A * f A) = cubeWeight w F := by
    have h : univ.filter (· ∈ F) = F := by ext A; simp
    simp only [f, mul_ite, mul_one, mul_zero, ← sum_filter, h, cubeWeight]
  have hb : 0 < partitionFunction (neutralize t H) :=
    prod_pos fun j _ => add_pos zero_lt_one (hbase j)
  have ht' : 0 < partitionFunction t := prod_pos fun j _ => add_pos zero_lt_one (ht j)
  apply (div_le_div_iff₀ hb ht').2
  have h := fkg (μ := productOn (neutralize t H)) (f := f) (g := g)
    (fun A => prod_nonneg fun j _ => (hbase j).le) hf₀ hg₀ hf hg (fun A B => by
      change productOn (neutralize t H) A * productOn (neutralize t H) B ≤
        productOn (neutralize t H) (A ∩ B) * productOn (neutralize t H) (A ∪ B)
      rw [mul_comm (productOn _ (A ∩ B))]
      exact (Finset.prod_union_inter (s₁ := A) (s₂ := B) (f := neutralize t H)).ge)
  have hterm (A : Finset (Fin k)) :
      productOn (neutralize t H) A * (f A * g A) = productOn t A * f A := by
    rw [mul_comm (f A) (g A), ← mul_assoc, hfull]
  rw [mul_comm (cubeWeight t F)]
  simpa only [hfull, hterm, hfilter, sum_productOn] using h

/-- Summing the cheaper member of each complementary pair gives a lower bound.
If every chosen member is a minimizer, the bound is attained. -/
private theorem complement_pair_bound {k : ℕ} (S : Finset (Fin k)) (w : Finset (Fin k) → ℝ)
    (F : Finset (Finset (Fin k)))
    (hsub : F ⊆ S.powerset)
    (hF : ∀ A ⊆ S, A ∈ F ↔ (S \ A) ∉ F) :
    (∑ A ∈ S.powerset, min (w A) (w (S \ A))) / 2 ≤ ∑ A ∈ F, w A ∧
    ((∀ A ∈ F, w A ≤ w (S \ A)) →
      (∑ A ∈ S.powerset, min (w A) (w (S \ A))) / 2 = ∑ A ∈ F, w A) := by
  let comp (A : Finset (Fin k)) := S \ A
  let chosen (A : Finset (Fin k)) : ℝ := if A ∈ F then w A else 0
  have hsubcomp (A : Finset (Fin k)) : comp A ⊆ S := sdiff_subset
  have hcomp {A : Finset (Fin k)} (hA : A ⊆ S) : comp (comp A) = A :=
    Finset.sdiff_sdiff_eq_self hA
  change ∀ A ⊆ S, A ∈ F ↔ comp A ∉ F at hF
  have hsum : (∑ A ∈ S.powerset, (chosen A + chosen (comp A))) = 2 * ∑ A ∈ F, w A := by
    have hswap : (∑ A ∈ S.powerset, chosen (comp A)) = ∑ A ∈ S.powerset, chosen A :=
      sum_nbij' comp comp (fun A _ => mem_powerset.mpr (hsubcomp A))
        (fun A _ => mem_powerset.mpr (hsubcomp A))
        (fun _ hA => hcomp (mem_powerset.mp hA))
        (fun _ hA => hcomp (mem_powerset.mp hA)) (fun _ _ => rfl)
    have hfilter : S.powerset.filter (· ∈ F) = F := by
      ext A
      exact mem_filter.trans ⟨And.right, fun hA => ⟨hsub hA, hA⟩⟩
    rw [sum_add_distrib, hswap, two_mul]
    simp only [chosen, ← sum_filter, hfilter]
  have hpoint (A : Finset (Fin k)) (hA : A ⊆ S) :
      min (w A) (w (comp A)) ≤ chosen A + chosen (comp A) := by
    by_cases ha : A ∈ F
    · simpa only [chosen, ite_eq_left ha, ite_eq_right ((hF A hA).1 ha), add_zero] using
        min_le_left (w A) (w (comp A))
    · have hc : comp A ∈ F := (hF (comp A) (hsubcomp A)).2 (by simpa only [hcomp hA] using ha)
      simpa only [chosen, ite_eq_right ha, ite_eq_left hc, zero_add] using min_le_right (w A) (w (comp A))
  constructor
  · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    rw [mul_comm, ← hsum]
    exact sum_le_sum fun A hA => hpoint A (mem_powerset.mp hA)
  · intro hmin
    change ∀ A ∈ F, w A ≤ w (comp A) at hmin
    apply (div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)).2
    rw [mul_comm, ← hsum]
    apply sum_congr rfl
    intro A hmem
    have hA := mem_powerset.mp hmem
    change min (w A) (w (comp A)) = chosen A + chosen (comp A)
    by_cases ha : A ∈ F
    · simp only [chosen, ite_eq_left ha, ite_eq_right ((hF A hA).1 ha), add_zero, min_eq_left (hmin A ha)]
    · have hc : comp A ∈ F := (hF (comp A) (hsubcomp A)).2 (by simpa only [hcomp hA] using ha)
      have hle : w (comp A) ≤ w A := by simpa only [hcomp hA] using hmin (comp A) hc
      simp only [chosen, ite_eq_right ha, ite_eq_left hc, zero_add, min_eq_right hle]

private theorem sum_over_split {k : ℕ} (L : Finset (Fin k))
    (f : Finset (Fin k) → Finset (Fin k) → ℝ) :
    (∑ A : Finset (Fin k), f (A ∩ L) (A \ L)) =
      ∑ p ∈ L.powerset ×ˢ (univ \ L).powerset, f p.1 p.2 := by
  refine sum_nbij' (fun A => (A ∩ L, A \ L)) (fun p => p.1 ∪ p.2)
    ?_ (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro A _
    simp only [mem_product, mem_powerset]
    exact ⟨inter_subset_right, fun j hj => mem_sdiff.2 ⟨mem_univ j, (mem_sdiff.1 hj).2⟩⟩
  · intro A _
    rw [union_comm, sdiff_union_inter]
  · rintro ⟨B, C⟩ hp
    simp only [mem_product, mem_powerset] at hp
    apply Prod.ext
    · ext j
      have hb := @hp.1 j
      have hc := @hp.2 j
      simp only [mem_inter, mem_union, mem_sdiff, mem_univ, true_and] at *
      aesop
    · ext j
      have hb := @hp.1 j
      have hc := @hp.2 j
      simp only [mem_union, mem_sdiff, mem_univ, true_and] at *
      aesop

private theorem sum_over_low_projection {k : ℕ} (L : Finset (Fin k))
    (f : Finset (Fin k) → ℝ) :
    (∑ A : Finset (Fin k), f (A ∩ L)) =
      ((univ \ L).powerset.card : ℝ) * ∑ B ∈ L.powerset, f B := by
  rw [sum_over_split L (fun B _ => f B)]
  simp [sum_product, nsmul_eq_mul, mul_sum]

private theorem productOn_neutralize {k : ℕ} (t : Fin k → ℝ)
    (L A : Finset (Fin k)) :
    productOn (neutralize t (univ \ L)) A = productOn t (A ∩ L) := by
  conv_lhs =>
    rw [← sdiff_union_inter A L]
    rw [productOn, prod_union (disjoint_sdiff_inter A L)]
  have h : (∏ j ∈ A \ L, neutralize t (univ \ L) j) = 1 :=
    prod_eq_one fun j hj => by simp [neutralize, (mem_sdiff.1 hj).2]
  rw [h, one_mul]
  apply prod_congr rfl
  intro j hj
  simp [neutralize, (mem_inter.1 hj).2]

private theorem project_complement {k : ℕ} (L A : Finset (Fin k)) :
    (univ \ A) ∩ L = L \ (A ∩ L) := by
  ext j
  simp
  tauto

/-- The lower bound on the full cube, including the weight of the ground set. -/
private theorem cube_lower_bound {k : ℕ} (t : Fin k → ℝ) (L : Finset (Fin k))
    (F : Finset (Finset (Fin k))) (ht : ∀ j, 0 < t j)
    (hH : ∀ j ∈ (univ \ L), 1 ≤ t j)
    (hup : ∀ ⦃A B⦄, A ∈ F → A ⊆ B → B ∈ F)
    (hdual : ∀ A, A ∈ F ↔ (univ \ A) ∉ F) :
    (∏ j ∈ univ \ L, (1 + t j)) *
        (∑ B ∈ L.powerset, min (productOn t B) (productOn t (L \ B))) / 2 ≤
      cubeWeight t F := by
  let H : Finset (Fin k) := univ \ L
  let base := neutralize t H
  let lowMin (B : Finset (Fin k)) := min (productOn t B) (productOn t (L \ B))
  let ZL := ∏ j ∈ L, (1 + t j)
  let ZH := ∏ j ∈ H, (1 + t j)
  let n : ℝ := H.powerset.card
  have hfull : partitionFunction t = ZL * ZH := by
    unfold partitionFunction ZL ZH
    rw [← prod_union (disjoint_sdiff_self_right : Disjoint L H)]
    congr 1
    ext j
    simp
  have hbase : partitionFunction base = n * ZL := by
    rw [← sum_productOn]
    calc
      (∑ A : Finset (Fin k), productOn base A) =
          ∑ A : Finset (Fin k), productOn t (A ∩ L) :=
        sum_congr rfl fun A _ => productOn_neutralize t L A
      _ = _ := by
        rw [sum_over_low_projection]
        exact congrArg (n * ·) (Finset.prod_one_add (f := t) L).symm
  have hpair :
      n * (∑ B ∈ L.powerset, lowMin B) / 2 ≤ cubeWeight base F := by
    have hm (A : Finset (Fin k)) :
        min (productOn base A) (productOn base (univ \ A)) = lowMin (A ∩ L) := by
      rw [productOn_neutralize t L A, productOn_neutralize t L (univ \ A)]
      rw [project_complement]
    have hpowerset : (univ : Finset (Fin k)).powerset = univ := by ext A; simp
    have hsub : F ⊆ (univ : Finset (Fin k)).powerset := by rw [hpowerset]; exact subset_univ _
    have h := (complement_pair_bound univ (productOn base) F hsub (fun A _ => hdual A)).1
    rw [hpowerset] at h
    simp_rw [hm] at h
    rwa [sum_over_low_projection] at h
  have hpos : 0 < partitionFunction base := by
    apply prod_pos
    intro j _
    apply add_pos zero_lt_one
    unfold base neutralize
    split
    · exact zero_lt_one
    · exact ht j
  have htpos : 0 < partitionFunction t :=
    prod_pos fun j _ => add_pos zero_lt_one (ht j)
  have hnorm := (div_le_div_iff₀ hpos htpos).1 (normalized_neutralization t H F ht hH hup)
  apply le_of_mul_le_mul_right _ hpos
  change (ZH * (∑ B ∈ L.powerset, lowMin B) / 2) * partitionFunction base ≤ _
  calc
    _ = (n * (∑ B ∈ L.powerset, lowMin B) / 2) * partitionFunction t := by
      rw [hbase, hfull]
      ring
    _ ≤ cubeWeight base F * partitionFunction t := mul_le_mul_of_nonneg_right hpair htpos.le
    _ ≤ _ := hnorm

private theorem extend_to_cube {k : ℕ} (hk : 0 < k)
    (F : Finset (Finset (Fin k))) (hF : MaximalIntersecting F) :
    (∀ ⦃A B⦄, A ∈ insert univ F → A ⊆ B → B ∈ insert univ F) ∧
    (∀ A, A ∈ insert univ F ↔ (univ \ A) ∉ insert univ F) := by
  let V := insert (univ : Finset (Fin k)) F
  have hproper {A : Finset (Fin k)} : A ∈ properTypes k ↔ A.Nonempty ∧ A ≠ univ := by
    simp [properTypes, ground]
  have hu : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, mem_univ _⟩
  have hv : DUFStructure.Intersecting V := by
    intro A ha B hb
    have ha' : A = univ ∨ A ∈ F := mem_insert.mp ha
    have hb' : B = univ ∨ B ∈ F := mem_insert.mp hb
    rcases ha' with rfl | ha'
    · rcases hb' with rfl | hb'
      · exact not_disjoint_iff_nonempty_inter.mpr (by simpa only [inter_self] using hu)
      · simpa [not_disjoint_iff_nonempty_inter] using (hproper.mp (hF.1 hb')).1
    · rcases hb' with rfl | hb'
      · simpa [not_disjoint_iff_nonempty_inter] using (hproper.mp (hF.1 ha')).1
      · exact hF.2.1 A ha' B hb'
  have hblocked {A : Finset (Fin k)} (ha : A ∈ properTypes k) (hna : A ∉ F) :
      ∃ B ∈ F, Disjoint A B := by
    by_contra! h
    have he : DUFStructure.Intersecting (insert A F) := by
      intro B hb C hc
      rcases mem_insert.mp hb with hBA | hB
      · subst B
        rcases mem_insert.mp hc with hCA | hC
        · subst C
          exact not_disjoint_iff_nonempty_inter.mpr
            (by simpa only [inter_self] using (hproper.mp ha).1)
        · exact h C hC
      · rcases mem_insert.mp hc with hCA | hC
        · subst C
          exact fun hd => h B hB hd.symm
        · exact hF.2.1 B hB C hC
    have heq := hF.2.2 (insert A F) (insert_subset ha hF.1) he (subset_insert _ _)
    exact hna (heq ▸ mem_insert_self _ _)
  have hchoose (A : Finset (Fin k)) : A ∈ V ∨ (univ \ A) ∈ V := by
    by_cases hae : A = ∅
    · right
      simp [V, hae]
    by_cases hau : A = univ
    · left
      simp [V, hau]
    by_contra! h
    have ha : A ∈ properTypes k := hproper.mpr ⟨nonempty_iff_ne_empty.mpr hae, hau⟩
    have hc : univ \ A ∈ properTypes k := by
      apply hproper.mpr
      refine ⟨nonempty_iff_ne_empty.mpr ?_, ?_⟩
      · intro he
        exact hau (by simpa [he] using
          (sdiff_sdiff_self_left (univ : Finset (Fin k)) A).symm)
      · intro he
        exact hae (by simpa [he] using
          (sdiff_sdiff_self_left (univ : Finset (Fin k)) A).symm)
    obtain ⟨B, hb, hB⟩ := hblocked ha fun hb => h.1 (mem_insert_of_mem hb)
    obtain ⟨C, hc', hC⟩ := hblocked hc fun hc' => h.2 (mem_insert_of_mem hc')
    apply hF.2.1 B hb C hc'
    rw [disjoint_left] at hB hC ⊢
    intro j hjB hjC
    exact hC (mem_sdiff.mpr ⟨mem_univ j, fun hjA => hB hjA hjB⟩) hjC
  have hdual (A : Finset (Fin k)) : A ∈ V ↔ (univ \ A) ∉ V := by
    refine ⟨fun ha hc => hv A ha _ hc disjoint_sdiff, fun hc => ?_⟩
    exact (hchoose A).resolve_right hc
  refine ⟨?_, hdual⟩
  intro A B ha hAB
  by_contra hb
  have hc := (hchoose B).resolve_left hb
  exact hv A ha _ hc (disjoint_sdiff.mono_left hAB)

/-- The lower bound on the weight of a maximal intersecting family of proper types. -/
private theorem maximal_family_lower_bound {k : ℕ} (hk : 2 ≤ k) (c : ℝ) (t : Fin k → ℝ)
    (hc : 0 < c) (ht : ∀ j, 0 < t j) (F : Finset (Finset (Fin k)))
    (hF : MaximalIntersecting F) : mixedValue c t ≤ familyWeight c t F := by
  unfold mixedValue high familyWeight weight
  let L := low t
  have hH : ∀ j ∈ univ \ L, 1 ≤ t j := by
    intro j hj
    simpa [L, low, ground] using (mem_sdiff.mp hj).2
  have hU : univ ∉ F := fun h => (mem_filter.mp (hF.1 h)).2.2 rfl
  obtain ⟨hup, hdual⟩ := extend_to_cube (by omega) F hF
  have h := cube_lower_bound t L (insert univ F) ht hH hup hdual
  rw [cubeWeight, sum_insert hU] at h
  rw [← mul_sum]
  have hscaled := mul_le_mul_of_nonneg_left h hc.le
  rw [mul_add] at hscaled
  apply sub_le_iff_le_add.mpr
  convert hscaled using 1 <;> dsimp only [L, ground] <;> ring

private def threshold {k : ℕ} (t : Fin k → ℝ) (ell : Fin k) (B : Finset (Fin k)) : Prop :=
  productOn t B < productOn t (low t \ B) ∨
    (productOn t B = productOn t (low t \ B) ∧ ell ∈ B)

private theorem threshold_mono {k : ℕ} {t : Fin k → ℝ} {ell : Fin k}
    (ht : ∀ j, 0 < t j) {B C : Finset (Fin k)}
    (hBC : B ⊆ C) (hC : C ⊆ low t) (hB : threshold t ell B) :
    threshold t ell C := by
  by_cases hCB : C ⊆ B
  · rwa [Subset.antisymm hCB hBC]
  have strictProduct {X Y : Finset (Fin k)} (hXY : X ⊆ Y)
      (hY : Y ⊆ low t) (hYX : ¬ Y ⊆ X) : productOn t Y < productOn t X := by
    have hsmall : productOn t (Y \ X) < 1 := by
      unfold productOn
      simpa only [prod_const_one] using
        (prod_lt_prod_of_nonempty₀ (f := t) (g := fun _ => (1 : ℝ))
          (fun j _ => ht j)
          (fun j hj => (mem_filter.mp (hY (mem_sdiff.mp hj).1)).2)
          (sdiff_nonempty.mpr hYX))
    have hsplit : productOn t Y = productOn t X * productOn t (Y \ X) := by
      unfold productOn
      rw [← prod_union disjoint_sdiff_self_right, union_sdiff_of_subset hXY]
    rw [hsplit]
    exact mul_lt_of_lt_one_right (prod_pos fun j _ => ht j) hsmall
  have hcompSub : low t \ C ⊆ low t \ B := Finset.sdiff_subset_sdiff_right (low t) hBC
  have hcompStrict : ¬ (low t \ B) ⊆ (low t \ C) := by
    obtain ⟨j, hj⟩ := sdiff_nonempty.mpr hCB
    obtain ⟨hjC, hjB⟩ := mem_sdiff.mp hj
    intro h
    have hj' := h (mem_sdiff.mpr ⟨hC hjC, hjB⟩)
    exact (mem_sdiff.mp hj').2 hjC
  have hle : productOn t B ≤ productOn t (low t \ B) :=
    hB.elim le_of_lt fun h => h.1.le
  have hforward : productOn t C < productOn t B := strictProduct hBC hC hCB
  have hbackward : productOn t (low t \ B) < productOn t (low t \ C) :=
    strictProduct hcompSub sdiff_subset hcompStrict
  exact Or.inl (hforward.trans (hle.trans_lt hbackward))

private theorem threshold_dual {k : ℕ} {t : Fin k → ℝ} {ell : Fin k}
    (hell : ell ∈ low t) {B : Finset (Fin k)} (hB : B ⊆ low t) :
    threshold t ell B ↔ ¬ threshold t ell (low t \ B) := by
  unfold threshold
  rw [Finset.sdiff_sdiff_eq_self hB]
  obtain h | h | h := lt_trichotomy (productOn t B) (productOn t (low t \ B))
  · simp [h, h.not_gt, h.ne.symm]
  · simp [h, hell]
  · simp [h, h.not_gt, h.ne.symm]

private theorem restrict_cube {k : ℕ} (V : Finset (Finset (Fin k)))
    (hup : ∀ ⦃A B⦄, A ∈ V → A ⊆ B → B ∈ V)
    (hdual : ∀ A, A ∈ V ↔ (univ \ A) ∉ V) :
    MaximalIntersecting (V.filter (· ∈ properTypes k)) := by
  have hiver : DUFStructure.Intersecting V := by
    intro A ha B hb hd
    exact (hdual A).mp ha (hup hb (subset_sdiff.mpr ⟨subset_univ _, hd.symm⟩))
  refine ⟨fun A hA => (mem_filter.mp hA).2, ?_, ?_⟩
  · intro A hA B hB
    exact hiver A (mem_filter.mp hA).1 B (mem_filter.mp hB).1
  · intro E hE hi hVE
    apply Subset.antisymm _ hVE
    intro A hA
    have hp := hE hA
    apply mem_filter.mpr
    refine ⟨?_, hp⟩
    by_contra h
    have hc : univ \ A ∈ V :=
      (hdual (univ \ A)).mpr (by simpa using h)
    have hproper : (univ \ A) ∈ properTypes k := by
      have hAproper : A.Nonempty ∧ A ≠ univ := by
        simpa [properTypes, ground] using hp
      have hdbl : (univ : Finset (Fin k)) \ (univ \ A) = A := by simp
      have hne : univ \ A ≠ ∅ := by
        intro he
        exact hAproper.2 (by simpa [he] using hdbl.symm)
      have hnu : univ \ A ≠ univ := by
        intro he
        exact hAproper.1.ne_empty (by simpa [he] using hdbl.symm)
      simp [properTypes, ground, nonempty_iff_ne_empty, hne, hnu]
    exact hi A hA _ (hVE (mem_filter.mpr ⟨hc, hproper⟩)) disjoint_sdiff

private theorem minimizing_family_attains {k : ℕ} (c : ℝ) (t : Fin k → ℝ)
    (ht : ∀ j, 0 < t j) (ell : Fin k) (hell : ell ∈ low t) :
    MaximalIntersecting (minimizingFamily t ell) ∧
      familyWeight c t (minimizingFamily t ell) = mixedValue c t := by
  let L := low t
  let E := L.powerset.filter (threshold t ell)
  let V : Finset (Finset (Fin k)) := univ.filter fun A => threshold t ell (A ∩ L)
  let F := minimizingFamily t ell
  have hV (A : Finset (Fin k)) : A ∈ V ↔ threshold t ell (A ∩ L) := by simp [V]
  have hup {A B : Finset (Fin k)} (hA : A ∈ V) (hAB : A ⊆ B) : B ∈ V :=
    (hV B).mpr (threshold_mono ht (inter_subset_inter hAB Subset.rfl)
      inter_subset_right ((hV A).mp hA))
  have hdual (A : Finset (Fin k)) : A ∈ V ↔ (univ \ A) ∉ V := by
    rw [hV, hV, project_complement]
    exact threshold_dual hell inter_subset_right
  have hF : V.filter (· ∈ properTypes k) = F := by
    ext A
    simp only [mem_filter, hV, F, minimizingFamily, threshold, L, mem_inter, hell, and_true]
    exact and_comm
  have hU : univ ∈ V := by
    by_contra hn
    have hEmpty : ∅ ∈ V := (hdual ∅).mpr (by simpa using hn)
    exact hn (hup hEmpty (empty_subset _))
  have hEmpty : ∅ ∉ V := by simpa using (hdual univ).mp hU
  have hVeq : insert univ F = V := by
    rw [← hF]
    ext A
    by_cases hu : A = univ
    · subst A
      simp [hU]
    by_cases he : A = ∅
    · subst A
      simp [properTypes, ground, hEmpty, hu]
    simp [hu, properTypes, ground, nonempty_iff_ne_empty, he]
  have hUnot : univ ∉ F := by
    simp [F, minimizingFamily, properTypes, ground]
  have hEsub : E ⊆ L.powerset := filter_subset _ _
  have hEdual (B : Finset (Fin k)) (hB : B ⊆ L) : B ∈ E ↔ (L \ B) ∉ E := by
    simpa [E, hB, (sdiff_subset : L \ B ⊆ L)] using threshold_dual hell hB
  have hEmin (B : Finset (Fin k)) (hB : B ∈ E) :
      productOn t B ≤ productOn t (L \ B) :=
    ((mem_filter.mp hB).2).elim le_of_lt fun h => h.1.le
  have hlow := (complement_pair_bound L (productOn t) E hEsub hEdual).2 hEmin
  have hmass : cubeWeight t V = (∑ B ∈ E, productOn t B) * ∏ j ∈ high t, (1 + t j) := by
    unfold cubeWeight
    rw [show V = univ.filter (fun A => threshold t ell (A ∩ L)) from rfl, sum_filter]
    calc
      _ = ∑ A : Finset (Fin k),
          (if threshold t ell (A ∩ L) then productOn t (A ∩ L) else 0) *
            productOn t (A \ L) := by
        apply sum_congr rfl
        intro A _
        have hprod : productOn t A = productOn t (A ∩ L) * productOn t (A \ L) := by
          unfold productOn
          rw [← prod_union (disjoint_sdiff_inter A L).symm, union_comm, sdiff_union_inter]
        by_cases h : threshold t ell (A ∩ L) <;> simp [h, hprod]
      _ = _ := by
        rw [sum_over_split L (fun B C =>
          (if threshold t ell B then productOn t B else 0) * productOn t C), sum_product]
        simp_rw [← mul_sum]
        rw [← sum_mul, ← sum_filter]
        change (∑ B ∈ E, productOn t B) * (∑ C ∈ (high t).powerset, productOn t C) = _
        exact congrArg ((∑ B ∈ E, productOn t B) * ·)
          (prod_one_add (f := t) (high t)).symm
  constructor
  · change MaximalIntersecting F
    rw [← hF]
    exact restrict_cube V (fun ⦃_ _⦄ hA hAB => hup hA hAB) hdual
  change familyWeight c t F = mixedValue c t
  have hproperMass : cubeWeight t F = cubeWeight t V - productOn t univ := by
    apply eq_sub_of_add_eq
    rw [add_comm, ← hVeq]
    unfold cubeWeight
    rw [sum_insert hUnot]
  unfold familyWeight weight
  rw [← mul_sum]
  change c * cubeWeight t F = mixedValue c t
  unfold mixedValue
  change c * cubeWeight t F =
    (c / 2) * (∏ j ∈ high t, (1 + t j)) *
        (∑ B ∈ L.powerset, min (productOn t B) (productOn t (L \ B))) -
      c * productOn t univ
  rw [hproperMass, hmass, ← hlow]
  ring

theorem result : claim := by
  intro k hk c t hc ht hlow _
  obtain ⟨ell, hell⟩ := hlow
  have hell' : ell ∈ low t := by simp [low, ground, hell]
  have hattain := minimizing_family_attains c t ht ell hell'
  have hmem : minimizingFamily t ell ∈ maximalFamilies k :=
    mem_filter.mpr ⟨mem_powerset.mpr hattain.1.1, hattain.1⟩
  refine ⟨⟨_, hmem⟩, ?_, minimizing_family_attains c t ht⟩
  unfold independentDomination
  apply le_antisymm
  · exact (Finset.inf'_le (familyWeight c t) hmem).trans_eq hattain.2
  · apply Finset.le_inf'
    intro F hF
    exact maximal_family_lower_bound hk c t hc ht F (mem_filter.mp hF).2

end

end D5.S3.Combinatorics.Graph.Domination.MixedWeightIntersecting
