/- GID: D5/S3/Combinatorics/Graph/Coloring/SikoraAlonTarsiExtremal
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/SikoraAlonTarsiExtremal
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The balanced complete bipartite graph attains the maximum Alon–Tarsi join threshold. -/

import D5.S3.Combinatorics.Graph.Coloring.SikoraCollapseCap
import D5.S3.Combinatorics.Graph.Coloring.SikoraCollapseSingleton
import D5.S3.Combinatorics.Graph.Coloring.SikoraGraphPolynomial
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sikora's extremal Alon–Tarsi join threshold
-/

namespace D5.S3.Combinatorics.Graph.Coloring.SikoraAlonTarsiExtremal

namespace ExtremalArithmetic

open scoped BigOperators

private lemma two_mul_div_two_le (x : ℕ) : 2 * (x / 2) ≤ x := by
  omega

private lemma sum_erase_mul_le (I : Type*) [Fintype I] [DecidableEq I]
    (a : I → ℕ) (i : I) :
    2 * (∑ j ∈ Finset.univ.erase i, a i * a j / 2) ≤
      a i * (∑ j : I, a j - a i) := by
  have hsum : (∑ j ∈ Finset.univ.erase i, a j) + a i = ∑ j : I, a j :=
    Finset.sum_erase_add _ _ (Finset.mem_univ i)
  have hremaining : (∑ j ∈ Finset.univ.erase i, a j) = (∑ j : I, a j) - a i := by
    omega
  rw [← hremaining, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => two_mul_div_two_le (a i * a j)

private lemma four_mul_mul_sub_le (x A : ℕ) (hx : x ≤ A) :
    4 * (x * (A - x)) ≤ A ^ 2 := by
  let y := A - x
  have hA : A = x + y := by
    dsimp [y]
    omega
  change 4 * (x * y) ≤ A ^ 2
  rw [hA]
  have hInt : 4 * ((x : ℤ) * (y : ℤ)) ≤ ((x : ℤ) + (y : ℤ)) ^ 2 := by
    nlinarith [sq_nonneg ((x : ℤ) - (y : ℤ))]
  exact_mod_cast hInt

private theorem erase_floor_sum_le (I : Type*) [Fintype I] [DecidableEq I]
    (a : I → ℕ) (i : I) :
    (∑ j ∈ Finset.univ.erase i, a i * a j / 2) ≤
      (∑ j : I, a j) ^ 2 / 8 := by
  let A := ∑ j : I, a j
  have hsum : (∑ j ∈ Finset.univ.erase i, a j) + a i = A :=
    Finset.sum_erase_add _ _ (Finset.mem_univ i)
  have hle : a i ≤ A := by omega
  have hstep :
      2 * (∑ j ∈ Finset.univ.erase i, a i * a j / 2) ≤ a i * (A - a i) :=
    sum_erase_mul_le I a i
  have hprod : 4 * (a i * (A - a i)) ≤ A ^ 2 :=
    four_mul_mul_sub_le (a i) A hle
  change (∑ j ∈ Finset.univ.erase i, a i * a j / 2) ≤ A ^ 2 / 8
  omega

private theorem erase_floor_sum_le_of_parts
    (I : Type*) [Fintype I] [DecidableEq I] (a m : I → ℕ) (n r : ℕ) (i : I)
    (hm : ∀ j, 0 < m j) (ha : ∀ j, a j = m j - 1)
    (hcard : Fintype.card I = r) (hsum : ∑ j : I, m j = n) :
    (∑ j ∈ Finset.univ.erase i, a i * a j / 2) ≤ (n - r) ^ 2 / 8 := by
  have hparts : (∑ j : I, ((m j - 1) + 1)) = ∑ j : I, m j := by
    apply Finset.sum_congr rfl
    intro j _
    have := hm j
    omega
  rw [Finset.sum_add_distrib] at hparts
  have hones : (∑ _j : I, (1 : ℕ)) = r := by simpa using hcard
  rw [hones, hsum] at hparts
  have hsub : (∑ j : I, (m j - 1)) = n - r := by omega
  have hA : (∑ j : I, a j) = n - r := by simpa only [ha] using hsub
  rw [← hA]
  exact erase_floor_sum_le I a i

private theorem balanced_bipartite_floor (n : ℕ) (hn : 2 ≤ n) :
    ((n / 2 - 1) * ((n + 1) / 2 - 1)) / 2 = (n - 2) ^ 2 / 8 := by
  rcases Nat.even_or_odd (n - 2) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn' : n = 2 + 2 * k := by omega
    have hleft : n / 2 - 1 = k := by omega
    have hright : (n + 1) / 2 - 1 = k := by omega
    have hdiff : n - 2 = 2 * k := by omega
    rw [hleft, hright, hdiff, show (2 * k) ^ 2 = 4 * (k * k) by ring]
    omega
  · have hn' : n = 2 + 2 * k + 1 := by omega
    have hleft : n / 2 - 1 = k := by omega
    have hright : (n + 1) / 2 - 1 = k + 1 := by omega
    have hdiff : n - 2 = 2 * k + 1 := by omega
    rw [hleft, hright, hdiff,
      show (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 by ring]
    omega

end ExtremalArithmetic

section SikoraExtremal

open scoped BigOperators
open SikoraGraphPolynomial SikoraCollapseSingleton

noncomputable section

/-- Equip a finite vertex type with an order for orienting its graph polynomial. -/
@[instance_reducible] private def finiteOrder (V : Type*) [Fintype V] : LinearOrder V :=
  LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective

/-- The actual Alon–Tarsi equality for the join, with a chosen finite vertex order. -/
def Success {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  (@alonTarsiNumber (V ⊕ Fin k) _ (finiteOrder _) (join G k) : ℕ∞) =
    G.chromaticNumber + k

private theorem success_iff {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (k r : ℕ) (hχ : G.chromaticNumber = r) :
    Success G k ↔ @joinSuccess V _ G k r (finiteOrder _) := by
  let : LinearOrder (V ⊕ Fin k) := finiteOrder _
  change (↑(alonTarsiNumber (join G k)) = G.chromaticNumber + k) ↔ joinSuccess G k r
  rw [hχ, ← Nat.cast_add, Nat.cast_inj]
  exact (joinSuccess_iff_alonTarsiNumber_eq_of_nonempty hχ).symm

/-- The success predicate is independent of the vertex order used to orient
the polynomial, and agrees with the actual Alon–Tarsi equality for any order. -/
theorem success_iff_alonTarsiNumber_eq {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (k : ℕ) [order : LinearOrder (V ⊕ Fin k)] :
    Success G k ↔ (alonTarsiNumber (join G k) : ℕ∞) = G.chromaticNumber + k := by
  have hne : G.chromaticNumber ≠ ⊤ :=
    SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨_, G.colorable_of_fintype⟩
  let r := G.chromaticNumber.toNat
  have hχ : G.chromaticNumber = (r : ℕ) := (ENat.natCast_toNat hne).symm
  rw [success_iff G k r hχ, hχ, ← Nat.cast_add, Nat.cast_inj,
    ← joinSuccess_iff_alonTarsiNumber_eq_of_nonempty hχ]
  exact @hasBoundedCoefficient_iso_iff _ _ (finiteOrder _) _ _ order
    (join G k) (join G k) ℤ _ SimpleGraph.Iso.refl (r + k - 1)

private theorem sum_classSizes {V I : Type*} [Fintype V] [Fintype I] [LinearOrder I]
    {G : SimpleGraph V} (c : G.Coloring I) :
    (∑ i, colorClassSizes c i) = Fintype.card V := by
  classical
  unfold colorClassSizes
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv fun v => c v)

private theorem classSizes_pos {V I : Type*} [Fintype V] [LinearOrder I]
    {G : SimpleGraph V} (c : G.Coloring I) (hc : Function.Surjective c) (i : I) :
    0 < colorClassSizes c i := by
  obtain ⟨v, hv⟩ := hc i
  exact Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩

/-- Extend a surjective optimal colouring using singleton colours, and apply the
collapsed coefficient bound at the new chromatic cap. -/
private theorem success_of_classSizes {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {r k : ℕ} (hχ : G.chromaticNumber = r) (hr : 0 < r)
    (c : G.Coloring (Fin r)) (hc : Function.Surjective c)
    (hbound : ∀ i : Fin r,
      (∑ j ∈ Finset.univ.erase i,
        ((colorClassSizes c i - 1) * (colorClassSizes c j - 1)) / 2) ≤ k) :
    Success G k := by
  classical
  let : LinearOrder (V ⊕ Fin k) := finiteOrder _
  let : LinearOrder (Fin r ⊕ Fin k) := finiteOrder _
  let m := colorClassSizes c
  let D := r + k - 1
  obtain ⟨a, ha, hcoeff⟩ := SikoraCollapseCap.exists_collapsed_coeff_at_cap m
    (fun _ => D) (by
      intro i
      rw [Fintype.card_fin]
      have hi := hbound i
      dsimp [D, m]
      omega)
  obtain ⟨hext, hextBound⟩ :=
    coeff_extendSizes_at_cap m a (k := k) (D := D) (by simp [D]) ha hcoeff
  let e : (Fin r ⊕ Fin k) ≃ Parts (Fin r) k := partEquiv k
  let cJoin := extendColoring (k := k) c
  let cNew : (join G k).Coloring (Parts (Fin r) k) :=
    SimpleGraph.Coloring.mk (fun v => e (cJoin v))
      (fun h eq => cJoin.valid h (e.injective eq))
  have hcNew : Function.Surjective cNew :=
    e.surjective.comp (extendColoring_surjective (k := k) c hc)
  let : DecidableEq (Fin r ⊕ Fin k) := LinearOrder.toDecidableEq
  have hsize (i : Fin r ⊕ Fin k) :
      colorClassSizes cNew (e i) = colorClassSizes cJoin i := by
    unfold colorClassSizes
    exact Fintype.card_congr
      (show {v : V ⊕ Fin k // cNew v = e i} ≃ {v : V ⊕ Fin k // cJoin v = i} from
      { toFun := fun v => ⟨v.val, e.injective v.property⟩
        invFun := fun v => ⟨v.val, congrArg e v.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
  have hSizes : colorClassSizes cNew = extendSizes m k := by
    funext p
    obtain ⟨i | j, rfl⟩ := e.surjective p
    · rw [hsize, colorClassSizes_extendColoring_inl, extendSizes_original]
    · rw [hsize, colorClassSizes_extendColoring_inr, extendSizes_singleton]
  have hCollapsed : HasBoundedCoefficient (SikoraCollapseTransfer.collapsed (colorClassSizes cNew))
      (Fintype.card (Parts (Fin r) k) - 1) := by
    rw [hSizes, card_parts, Fintype.card_fin]
    exact ⟨extendExponents a k, hextBound, hext⟩
  apply (success_iff G k r hχ).mpr
  simpa only [joinSuccess, card_parts, Fintype.card_fin] using
    hasBoundedCoefficient_of_collapsed_coloring cNew hcNew hCollapsed

/-- Every finite nonempty graph has a successful join within the claimed bound. -/
private theorem upper_exists {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hn : 1 ≤ Fintype.card V) :
    ∃ k : ℕ, k ≤ (Fintype.card V - 2) ^ 2 / 8 ∧ Success G k := by
  classical
  let : Nonempty V := Fintype.card_pos_iff.mp hn
  have hne : G.chromaticNumber ≠ ⊤ :=
    SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨_, G.colorable_of_fintype⟩
  let r := G.chromaticNumber.toNat
  have hχ : G.chromaticNumber = (r : ℕ) := (ENat.natCast_toNat hne).symm
  have hr : 0 < r := by
    have hp := G.colorable_of_fintype.chromaticNumber_pos
    rw [hχ, Nat.cast_pos] at hp
    exact hp
  have hColorable : G.Colorable r := SimpleGraph.chromaticNumber_le_iff_colorable.mp hχ.le
  obtain ⟨c⟩ := hColorable
  have hc := (SimpleGraph.chromaticNumber_eq_iff_forall_surjective ⟨c⟩).mp hχ c
  by_cases hr1 : r = 1
  · refine ⟨0, Nat.zero_le _, success_of_classSizes hχ hr c hc ?_⟩
    intro i
    have hEmpty : Finset.univ.erase i = ∅ := by
      ext j
      have hij : j = i := Fin.ext (by have := j.isLt; have := i.isLt; omega)
      simp [hij]
    simp [hEmpty]
  · let n := Fintype.card V
    let k := (n - 2) ^ 2 / 8
    have hr2 : 2 ≤ r := by omega
    refine ⟨k, le_rfl, success_of_classSizes hχ hr c hc ?_⟩
    intro i
    have hi := ExtremalArithmetic.erase_floor_sum_le_of_parts
      (Fin r) (fun j => colorClassSizes c j - 1) (colorClassSizes c) n r i
      (classSizes_pos c hc) (fun _ => rfl) (Fintype.card_fin r) (sum_classSizes c)
    exact hi.trans (Nat.div_le_div_right
      (Nat.pow_le_pow_left (Nat.sub_le_sub_left hr2 n) 2))

private theorem upper_least {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hn : 1 ≤ Fintype.card V) :
    ∃ k : ℕ, IsLeast {j : ℕ | Success G j} k ∧
      k ≤ (Fintype.card V - 2) ^ 2 / 8 := by
  classical
  obtain ⟨j, hj, hs⟩ := upper_exists G hn
  have hex : ∃ k, Success G k := ⟨j, hs⟩
  exact ⟨Nat.find hex, ⟨Nat.find_spec hex, fun _ ht => Nat.find_min' hex ht⟩,
    (Nat.find_min' hex hs).trans hj⟩

/-- Adding a clique to a complete multipartite graph adds singleton parts. -/
private def joinMultipartiteIso {I : Type*} (m : I → ℕ) (k : ℕ) :
    join (SimpleGraph.completeMultipartiteGraph (fun i => Fin (m i))) k ≃g
      SimpleGraph.completeMultipartiteGraph (fun p => Fin (extendSizes m k p)) := by
  let t : I ⊕ Fin k → Type := Sum.elim (fun i => Fin (m i)) (fun _ => Fin 1)
  let e₀ : ((i : I) × Fin (m i)) ⊕ Fin k ≃ (p : I ⊕ Fin k) × t p :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaUnique (Fin k) (fun _ => Fin 1)).symm).trans
      (Equiv.sumSigmaDistrib t).symm
  let e₁ : ((p : I ⊕ Fin k) × t p) ≃ (p : Parts I k) × Fin (extendSizes m k p) :=
    Equiv.sigmaCongr (partEquiv k) (fun p => by
      cases p with
      | inl i => exact finCongr (extendSizes_original m k i).symm
      | inr j => exact finCongr (extendSizes_singleton m k j).symm)
  let e := e₀.trans e₁
  have hleft (v : (i : I) × Fin (m i)) :
      (e (Sum.inl v)).1 = partEquiv k (Sum.inl v.1) := rfl
  have hright (j : Fin k) :
      (e (Sum.inr j)).1 = partEquiv k (Sum.inr j) := rfl
  refine { toEquiv := e, map_rel_iff' := ?_ }
  intro v w
  change (e v).1 ≠ (e w).1 ↔ (join
    (SimpleGraph.completeMultipartiteGraph (fun i => Fin (m i))) k).Adj v w
  cases v with
  | inl v =>
    cases w with
    | inl w =>
      rw [hleft, hleft]
      change partEquiv k (Sum.inl v.1) ≠ partEquiv k (Sum.inl w.1) ↔ v.1 ≠ w.1
      simp
    | inr j =>
      rw [hleft, hright]
      change partEquiv k (Sum.inl v.1) ≠ partEquiv k (Sum.inr j) ↔ True
      simp
  | inr i =>
    cases w with
    | inl w =>
      rw [hright, hleft]
      change partEquiv k (Sum.inr i) ≠ partEquiv k (Sum.inl w.1) ↔ True
      simp
    | inr j =>
      rw [hright, hright]
      change partEquiv k (Sum.inr i) ≠ partEquiv k (Sum.inr j) ↔ i ≠ j
      simp

/-- The two balanced part sizes sum to n. -/
def balancedSizes (n : ℕ) (i : Fin 2) : ℕ :=
  if i = 0 then n / 2 else (n + 1) / 2

abbrev balancedGraph (n : ℕ) :
    SimpleGraph ((i : Fin 2) × Fin (balancedSizes n i)) :=
  SimpleGraph.completeMultipartiteGraph (fun i => Fin (balancedSizes n i))

private theorem balanced_card (n : ℕ) :
    Fintype.card ((i : Fin 2) × Fin (balancedSizes n i)) = n := by
  rw [Fintype.card_sigma, Fin.sum_univ_two]
  simp [balancedSizes]
  omega

private theorem balanced_pos (n : ℕ) (hn : 2 ≤ n) (i : Fin 2) :
    0 < balancedSizes n i := by
  fin_cases i <;> simp [balancedSizes] <;> omega

private theorem balanced_chromaticNumber (n : ℕ) (hn : 2 ≤ n) :
    (balancedGraph n).chromaticNumber = 2 := by
  simpa [balancedGraph] using
    SimpleGraph.completeMultipartiteGraph.chromaticNumber
      (fun i : Fin 2 => Fin (balancedSizes n i))
      (fun i => ⟨0, balanced_pos n hn i⟩)

/-- No successful clique size lies below the proposed extremal threshold. -/
private theorem balanced_no_success_below (n : ℕ) (hn : 2 ≤ n) (k : ℕ)
    (hk : k < (n - 2) ^ 2 / 8) : ¬ Success (balancedGraph n) k := by
  classical
  let m := balancedSizes n
  let : Nonempty ((i : Fin 2) × Fin (m i)) := ⟨⟨0, ⟨0, balanced_pos n hn 0⟩⟩⟩
  let : LinearOrder (((i : Fin 2) × Fin (m i)) ⊕ Fin k) := finiteOrder _
  let : LinearOrder (SikoraCollapseTransfer.Vertex (extendSizes m k)) := partLexOrder _
  intro hs
  have hχ : (balancedGraph n).chromaticNumber = (2 : ℕ) := by
    simpa using balanced_chromaticNumber n hn
  have hJoin := (success_iff (balancedGraph n) k 2 hχ).mp hs
  change HasBoundedCoefficient (graphPolynomial ℤ (join (balancedGraph n) k)) (2 + k - 1)
    at hJoin
  have hRat := (hasBoundedCoefficient_rat_iff_int (join (balancedGraph n) k) _).mpr hJoin
  have hMultipartite := (hasBoundedCoefficient_iso_iff ℚ (joinMultipartiteIso m k) _).mp hRat
  have hCard : Fintype.card (Parts (Fin 2) k) = 2 + k := by simp
  have hColl :=
    (hasBoundedCoefficient_completeMultipartite_iff_collapsed (extendSizes m k)
      (extendSizes_pos m (balanced_pos n hn) k)).mp (by rw [hCard]; exact hMultipartite)
  rw [hCard] at hColl
  let i : Parts (Fin 2) k := partEquiv k (Sum.inl 0)
  let j : Parts (Fin 2) k := partEquiv k (Sum.inl 1)
  have hij : i ≠ j := by
    intro h
    have h01 := Sum.inl.inj ((partEquiv (I := Fin 2) k).injective h)
    exact (by decide : (0 : Fin 2) ≠ 1) h01
  have hprod : 2 * (2 + k - 1) < (extendSizes m k i - 1) * (extendSizes m k j - 1) + 1 := by
    dsimp [i, j]
    rw [extendSizes_original, extendSizes_original]
    change 2 * (2 + k - 1) < (balancedSizes n 0 - 1) * (balancedSizes n 1 - 1) + 1
    simp [balancedSizes]
    rw [← ExtremalArithmetic.balanced_bipartite_floor n hn] at hk
    omega
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact SikoraCollapseCap.no_coeff_le (extendSizes m k) hlt _ hprod hColl
  · have hprod' : 2 * (2 + k - 1) <
        (extendSizes m k j - 1) * (extendSizes m k i - 1) + 1 := by
      simpa only [mul_comm (extendSizes m k i - 1) (extendSizes m k j - 1)] using hprod
    exact SikoraCollapseCap.no_coeff_le (extendSizes m k) hgt _ hprod' hColl

private theorem balanced_least (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {k : ℕ | Success (balancedGraph n) k} ((n - 2) ^ 2 / 8) := by
  have hcard := balanced_card n
  obtain ⟨k, hleast, hk⟩ := upper_least (balancedGraph n) (by rw [hcard]; omega)
  rw [hcard] at hk
  have hge : (n - 2) ^ 2 / 8 ≤ k := by
    by_cases hnTwo : 2 ≤ n
    · by_contra! hlt
      exact balanced_no_success_below n hnTwo k hlt hleast.1
    · have hnOne : n = 1 := by omega
      subst n
      exact Nat.zero_le k
  rwa [Nat.le_antisymm hk hge] at hleast

/-- The exact extremal answer to Sikora's Question 9.3, including attainment
by the balanced complete bipartite graph. -/
theorem sikora_question_9_3 (n : ℕ) (hn : 1 ≤ n) :
    (∀ (V : Type*) [Fintype V] (G : SimpleGraph V), Fintype.card V = n →
      ∃ k : ℕ, IsLeast {j : ℕ | Success G j} k ∧ k ≤ (n - 2) ^ 2 / 8) ∧
    (Fintype.card ((i : Fin 2) × Fin (balancedSizes n i)) = n ∧
      IsLeast {k : ℕ | Success (balancedGraph n) k} ((n - 2) ^ 2 / 8)) := by
  refine ⟨?_, balanced_card n, balanced_least n hn⟩
  intro V inst G hcard
  obtain ⟨k, hk, hbound⟩ := upper_least G (by rw [hcard]; omega)
  exact ⟨k, hk, hcard ▸ hbound⟩


end

end SikoraExtremal

end D5.S3.Combinatorics.Graph.Coloring.SikoraAlonTarsiExtremal
