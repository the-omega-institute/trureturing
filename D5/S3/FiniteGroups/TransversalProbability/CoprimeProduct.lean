/- GID: D5/S3/FiniteGroups/TransversalProbability/CoprimeProduct
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/TransversalProbability/CoprimeProduct
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Minimum common transversal probability of a coprime-order direct product. -/

/-
Formalization of Ma–Zhang, research note, Section 4, Corollary 7
(preregistration #28636, existing proof; SHA-256
9018aa41822dc655bc91fea965ddbdbd66532ebc217166d7fb5642a9c0361c11).
The proof attribution is Haobo Ma and Wenlin Zhang.
Direct frozen dependencies: TransversalProbabilityMonotone and SubgroupConjugacyRatio.
The original probability P and orbitWeight are used throughout.
-/
import D5.S3.FiniteGroups.TransversalProbabilityMonotone
import D5.S3.FiniteGroups.SubgroupConjugacyRatio
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.SetLike.Fintype

/-! The coprime-order clause of ALM Problem 5.3. -/

namespace D5.S3.FiniteGroups.TransversalProbability.CoprimeProduct

open Function
open TransversalProbabilityMonotone
open scoped BigOperators

/-- Row permutations followed by column permutations inject into all grid permutations. -/
private theorem factorial_grid (s t : ℕ) :
    t.factorial ^ s * s.factorial ^ t ≤ (s * t).factorial := by
  classical
  let row (r : Fin s → Equiv.Perm (Fin t)) : Equiv.Perm (Fin s × Fin t) :=
    (Equiv.sigmaEquivProd _ _).symm.trans
      ((Equiv.sigmaCongrRight r).trans (Equiv.sigmaEquivProd _ _))
  let col (c : Fin t → Equiv.Perm (Fin s)) : Equiv.Perm (Fin s × Fin t) :=
    (Equiv.prodComm _ _).trans
      ((Equiv.sigmaEquivProd _ _).symm.trans
        ((Equiv.sigmaCongrRight c).trans
          ((Equiv.sigmaEquivProd _ _).trans (Equiv.prodComm _ _))))
  let f (p : (Fin s → Equiv.Perm (Fin t)) × (Fin t → Equiv.Perm (Fin s))) :=
    (row p.1).trans (col p.2)
  have hf : Injective f := by
    intro p q h
    have hxy (i : Fin s) (j : Fin t) :
        (p.2 (p.1 i j) i, p.1 i j) = (q.2 (q.1 i j) i, q.1 i j) :=
      DFunLike.congr_fun h (i, j)
    have hr : p.1 = q.1 := by
      funext i
      apply Equiv.ext
      intro j
      exact congrArg Prod.snd (hxy i j)
    apply Prod.ext hr
    funext j
    apply Equiv.ext
    intro i
    have hc := congrArg Prod.fst (hxy i ((p.1 i).symm j))
    simpa [← hr] using hc
  simpa [Fintype.card_perm] using Fintype.card_le_of_injective f hf

private theorem weight_grid (s t : ℕ) (hs : 0 < s) (ht : 0 < t) :
    orbitWeight s ^ t * orbitWeight t ^ s ≤ orbitWeight (s * t) := by
  have h : ((s.factorial : ℚ) ^ t * (t.factorial : ℚ) ^ s) ≤
      ((s * t).factorial : ℚ) := by
    exact_mod_cast (mul_comm (s.factorial ^ t) (t.factorial ^ s) ▸ factorial_grid s t)
  simp only [orbitWeight, div_pow, div_mul_div_comm, ← pow_mul, Nat.cast_mul, mul_pow]
  rw [Nat.mul_comm t s]
  exact div_le_div_of_nonneg_right h (by positivity)

variable {G K : Type} [Group G] [Group K]

private theorem dc_mk_prod_eq (A : Subgroup G) (B : Subgroup K) (x y : G × K) :
    DoubleCoset.mk (A.prod B) (A.prod B) x = DoubleCoset.mk (A.prod B) (A.prod B) y ↔
      DoubleCoset.mk A A x.1 = DoubleCoset.mk A A y.1 ∧
      DoubleCoset.mk B B x.2 = DoubleCoset.mk B B y.2 := by
  simp only [DoubleCoset.eq]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨⟨a.1, ha.1, b.1, hb.1, congrArg Prod.fst h⟩,
      ⟨a.2, ha.2, b.2, hb.2, congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨a, ha, b, hb, h⟩, ⟨c, hc, d, hd, h'⟩⟩
    exact ⟨(a,c), ⟨ha,hc⟩, (b,d), ⟨hb,hd⟩, Prod.ext h h'⟩

private noncomputable def dcProdEquiv (A : Subgroup G) (B : Subgroup K) :
    DoubleCoset.Quotient (A.prod B : Set (G × K)) (A.prod B : Set (G × K)) ≃
      DoubleCoset.Quotient (A : Set G) (A : Set G) ×
      DoubleCoset.Quotient (B : Set K) (B : Set K) := by
  let f : DoubleCoset.Quotient (A.prod B : Set (G × K)) (A.prod B : Set (G × K)) →
      DoubleCoset.Quotient (A : Set G) (A : Set G) ×
      DoubleCoset.Quotient (B : Set K) (B : Set K) :=
    Quotient.lift (fun x : G × K => (DoubleCoset.mk A A x.1, DoubleCoset.mk B B x.2))
      (fun x y h => Prod.ext ((dc_mk_prod_eq A B x y).mp (Quotient.sound h)).1
        ((dc_mk_prod_eq A B x y).mp (Quotient.sound h)).2)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y
    induction x using Quotient.inductionOn with | h x =>
    induction y using Quotient.inductionOn with | h y =>
    intro h
    exact (dc_mk_prod_eq A B x y).mpr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · intro x
    exact ⟨DoubleCoset.mk (A.prod B) (A.prod B) (x.1.out, x.2.out),
      Prod.ext (DoubleCoset.out_eq' x.1) (DoubleCoset.out_eq' x.2)⟩

/-- The left-coset fibre over a rectangular double coset is a product of fibres. -/
private theorem component_prod [Fintype G] [Fintype K] (A : Subgroup G) (B : Subgroup K)
    (d : DoubleCoset.Quotient (A.prod B : Set (G × K)) (A.prod B : Set (G × K))) :
    componentSize (A.prod B) d =
      componentSize A (dcProdEquiv A B d).1 * componentSize B (dcProdEquiv A B d).2 := by
  unfold componentSize
  rw [← Nat.card_prod]
  apply Nat.card_congr
  refine ((QuotientGroup.prodEquiv A B).subtypeEquiv ?_).trans Equiv.subtypeProdEquivProd
  intro x
  induction x using Quotient.inductionOn with | h x =>
    induction d using Quotient.inductionOn with | h d =>
    exact dc_mk_prod_eq A B x d

variable [Fintype G] [Fintype K]

private theorem probability_prod (A : Subgroup G) (B : Subgroup K) :
    P (A.prod B) = ∏ d : DoubleCoset.Quotient (A : Set G) (A : Set G),
      ∏ e : DoubleCoset.Quotient (B : Set K) (B : Set K),
        orbitWeight (componentSize A d * componentSize B e) := by
  classical
  rw [probability_eq_orbit_product]
  rw [← Fintype.prod_prod_type']
  exact Fintype.prod_equiv (dcProdEquiv A B) _ _ (fun d => congrArg orbitWeight (component_prod A B d))

private theorem rectangular_lower (A : Subgroup G) (B : Subgroup K) :
    P A ^ B.index * P B ^ A.index ≤ P (A.prod B) := by
  classical
  rw [probability_prod, probability_eq_orbit_product A, probability_eq_orbit_product B,
    ← sum_component_size A, ← sum_component_size B]
  calc
    _ = (∏ d, ∏ e, orbitWeight (componentSize A d) ^ componentSize B e) *
        (∏ e, ∏ d, orbitWeight (componentSize B e) ^ componentSize A d) := by
      simp only [← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
      congr 1 <;> rw [Finset.prod_comm]
    _ = ∏ d, ∏ e, orbitWeight (componentSize A d) ^ componentSize B e *
          orbitWeight (componentSize B e) ^ componentSize A d := by
      rw [Finset.prod_comm (f := fun e d => orbitWeight (componentSize B e) ^ componentSize A d)]
      simp only [Finset.prod_mul_distrib]
    _ ≤ _ := by
      apply Finset.prod_le_prod₀
      · intro d _
        exact Finset.prod_nonneg (fun e _ => mul_nonneg
          (pow_nonneg (orbit_weight_nonneg _) _) (pow_nonneg (orbit_weight_nonneg _) _))
      · intro d _
        apply Finset.prod_le_prod₀
        · intro e _
          exact mul_nonneg (pow_nonneg (orbit_weight_nonneg _) _) (pow_nonneg (orbit_weight_nonneg _) _)
        · intro e _
          exact weight_grid _ _ (component_size_pos A d) (component_size_pos B e)

private theorem bot_component (d : DoubleCoset.Quotient ((⊥ : Subgroup G) : Set G) ((⊥ : Subgroup G) : Set G)) :
    componentSize (⊥ : Subgroup G) d = 1 := by
  unfold componentSize
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨?_, ?_⟩
  · constructor
    intro x y
    apply Subtype.ext
    have h := x.2.trans y.2.symm
    rcases x with ⟨x, hx⟩
    rcases y with ⟨y, hy⟩
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    obtain ⟨a, ha, b, hb, h⟩ := DoubleCoset.eq.mp h
    simp only [Subgroup.mem_bot] at ha hb
    subst a
    subst b
    simpa using congrArg (QuotientGroup.mk : G → G ⧸ (⊥ : Subgroup G)) h.symm
  · exact (Nat.card_pos_iff.mp (component_size_pos _ d)).1

private theorem bot_component_count :
    Fintype.card (DoubleCoset.Quotient ((⊥ : Subgroup G) : Set G) ((⊥ : Subgroup G) : Set G)) = Nat.card G := by
  have h := sum_component_size (⊥ : Subgroup G)
  simpa [bot_component, Subgroup.index_bot] using h

private theorem axis_right (A : Subgroup G) :
    P (A.prod (⊥ : Subgroup K)) = P A ^ Nat.card K := by
  classical
  rw [probability_prod, probability_eq_orbit_product A]
  simp only [bot_component, mul_one, Finset.prod_const, Finset.card_univ, bot_component_count]
  rw [Finset.prod_pow]

private theorem axis_left (B : Subgroup K) :
    P ((⊥ : Subgroup G).prod B) = P B ^ Nat.card G := by
  classical
  rw [probability_prod, probability_eq_orbit_product B]
  simp only [bot_component, one_mul, Finset.prod_const, Finset.card_univ, bot_component_count]

/-- Minimum of the literal rational common-transversal probabilities over all subgroups. -/
noncomputable def tp (G : Type) [Group G] [Finite G] : ℚ := by
  classical
  letI := Fintype.ofFinite (Subgroup G)
  exact (Finset.univ : Finset (Subgroup G)).inf' Finset.univ_nonempty (P : Subgroup G → ℚ)

private theorem tp_le (A : Subgroup G) : tp G ≤ P A := by
  classical
  unfold tp
  let := Fintype.ofFinite (Subgroup G)
  exact Finset.inf'_le (P : Subgroup G → ℚ) (Finset.mem_univ A)

private theorem tp_attains (G : Type) [Group G] [Finite G] :
    ∃ A : Subgroup G, tp G = P A := by
  classical
  unfold tp
  let := Fintype.ofFinite (Subgroup G)
  obtain ⟨A, _, h⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (P : Subgroup G → ℚ)
  exact ⟨A, h⟩

private theorem probability_bounds (A : Subgroup G) : 0 ≤ P A ∧ P A ≤ 1 := by
  classical
  rw [probability_eq_orbit_product]
  exact ⟨Finset.prod_nonneg (fun d _ => orbit_weight_nonneg _),
    Finset.prod_le_one₀ (fun d _ => orbit_weight_nonneg _) (fun d _ => orbit_weight_le_one _)⟩

/-- Use integer squares to compare the rectangular bound with the minimum of the axes. -/
private theorem rectangular_min_lower (A : Subgroup G) (B : Subgroup K) :
    min (tp G ^ Nat.card K) (tp K ^ Nat.card G) ≤ P (A.prod B) := by
  obtain ⟨U, hU⟩ := tp_attains G
  obtain ⟨V, hV⟩ := tp_attains K
  have hG : 0 ≤ tp G := hU ▸ (probability_bounds U).1
  have hK : 0 ≤ tp K := hV ▸ (probability_bounds V).1
  have h₁ := pow_le_pow_left₀ hG (tp_le A) (Nat.card K)
  have h₂ := pow_le_pow_left₀ hK (tp_le B) (Nat.card G)
  by_cases ha : A = ⊥
  · subst A
    rw [axis_left]
    exact (min_le_right _ _).trans h₂
  by_cases hb : B = ⊥
  · subst B
    rw [axis_right]
    exact (min_le_left _ _).trans h₁
  have hA : 2 ≤ Nat.card A := by
    have hne : Nat.card A ≠ 1 := fun h => ha (Subgroup.card_eq_one.mp h)
    have hp : 0 < Nat.card A := Nat.card_pos
    omega
  have hB : 2 ≤ Nat.card B := by
    have hne : Nat.card B ≠ 1 := fun h => hb (Subgroup.card_eq_one.mp h)
    have hp : 0 < Nat.card B := Nat.card_pos
    omega
  have hiA : 2 * A.index ≤ Nat.card G := by
    rw [← A.card_mul_index]
    exact Nat.mul_le_mul_right _ hA
  have hiB : 2 * B.index ≤ Nat.card K := by
    rw [← B.card_mul_index]
    exact Nat.mul_le_mul_right _ hB
  let M := min (tp G ^ Nat.card K) (tp K ^ Nat.card G)
  have hM : 0 ≤ M := le_min (pow_nonneg hG _) (pow_nonneg hK _)
  have hpa : M ≤ (P A ^ B.index) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm B.index 2]
    exact (min_le_left _ _).trans (h₁.trans
      (pow_le_pow_of_le_one (probability_bounds A).1 (probability_bounds A).2 hiB))
  have hpb : M ≤ (P B ^ A.index) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm A.index 2]
    exact (min_le_right _ _).trans (h₂.trans
      (pow_le_pow_of_le_one (probability_bounds B).1 (probability_bounds B).2 hiA))
  apply (pow_le_pow_iff_left₀ hM (probability_bounds (A.prod B)).1 (by decide : (2 : ℕ) ≠ 0)).mp
  calc
    M ^ 2 = M * M := by rw [pow_two]
    _ ≤ (P A ^ B.index) ^ 2 * (P B ^ A.index) ^ 2 :=
      mul_le_mul hpa hpb hM (sq_nonneg _)
    _ = (P A ^ B.index * P B ^ A.index) ^ 2 := (mul_pow _ _ _).symm
    _ ≤ P (A.prod B) ^ 2 := pow_le_pow_left₀
      (mul_nonneg (pow_nonneg (probability_bounds A).1 _) (pow_nonneg (probability_bounds B).1 _))
      (rectangular_lower A B) _

/-- Problem 5.3, coprime-order clause, including groups of order one. -/
def claim : Prop :=
  ∀ (G K : Type) (_ : Group G) (_ : Group K) (_ : Finite G) (_ : Finite K),
    (Nat.card G).Coprime (Nat.card K) →
      tp (G × K) = min (tp G ^ Nat.card K) (tp K ^ Nat.card G)

theorem result : claim := by
  intro G K _ _ _ _ hc
  let := Fintype.ofFinite G
  let := Fintype.ofFinite K
  obtain ⟨A, hA⟩ := tp_attains G
  obtain ⟨B, hB⟩ := tp_attains K
  apply le_antisymm
  · apply le_min
    · rw [hA, ← axis_right A]
      exact tp_le _
    · rw [hB, ← axis_left B]
      exact tp_le _
  · obtain ⟨S, hS⟩ := tp_attains (G × K)
    let e := SubgroupConjugacyRatio.subgroupProductEquiv (G := G) (K := K) hc
    rw [hS, ← e.symm_apply_apply S]
    exact rectangular_min_lower (e S).1 (e S).2

end D5.S3.FiniteGroups.TransversalProbability.CoprimeProduct
