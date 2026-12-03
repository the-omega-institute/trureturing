/- GID: D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph
   mirror-E: none(waiver:unbounded-support-class-sizes)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Clique, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Star]
   utility: none
   digest: The six support classes give four maximal independent sets, their polynomial and an induced claw. -/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Six-class support graphs

The three pair classes are indexed by their missing coordinates. The three singleton
classes are indexed by their unique coordinates. Disjoint supports determine adjacency.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassSupportGraph

variable {ι : Type*} {P S : ι → Type*}
private abbrev V (P S : ι → Type*) := (Sigma P) ⊕ (Sigma S)

private def adj : V P S → V P S → Prop
  | .inl _, .inl _ => False
  | .inl p, .inr s => p.1 = s.1
  | .inr s, .inl p => p.1 = s.1
  | .inr s, .inr t => s.1 ≠ t.1

private def graph (P S : ι → Type*) : SimpleGraph (V P S) where
  Adj := adj
  symm := ⟨by rintro (p | s) (q | t) h <;> first | exact h | exact Ne.symm h⟩
  loopless := ⟨by rintro (p | s) h; exact h; exact h rfl⟩

private def pairs (P S : ι → Type*) : Set (V P S) := Set.range Sum.inl

private def star (P S : ι → Type*) (i : ι) : Set (V P S) := fun v =>
  match v with
  | .inl p => p.1 ≠ i
  | .inr s => s.1 = i

private theorem indep_pairs : (graph P S).IsIndepSet (pairs P S) := by
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ _ h
  exact h

private theorem indep_star (i : ι) : (graph P S).IsIndepSet (star P S i) := by
  rintro (p | s) hp (q | t) hq _ h
  · exact h
  · exact hp (h.trans hq)
  · exact hq (h.trans hp)
  · exact h (hp.trans hq.symm)

private theorem maximal_pairs [∀ i, Nonempty (P i)] :
    Maximal (graph P S).IsIndepSet (pairs P S) := by
  classical
  refine SimpleGraph.isMaximalIndepSet_iff.mpr ⟨indep_pairs, ?_⟩
  rintro T hT hs (p | s) hv
  · exact ⟨p, rfl⟩
  · let p : Sigma P := ⟨s.1, Classical.choice (inferInstance : Nonempty (P s.1))⟩
    exact (hT (hs ⟨p, rfl⟩) hv (by simp) (show p.1 = s.1 from rfl)).elim

private theorem maximal_star [∀ i, Nonempty (S i)] (i : ι) :
    Maximal (graph P S).IsIndepSet (star P S i) := by
  classical
  refine SimpleGraph.isMaximalIndepSet_iff.mpr ⟨indep_star i, ?_⟩
  intro T hT hs v hv
  let s : Sigma S := ⟨i, Classical.choice (inferInstance : Nonempty (S i))⟩
  have hsT : Sum.inr s ∈ T := hs (show s.1 = i from rfl)
  change v ∈ star P S i
  cases v with
  | inl p =>
    intro h
    exact hT hv hsT (by simp) (show p.1 = i from h)
  | inr t =>
    by_contra hn
    have hne : t.1 ≠ s.1 := hn
    exact hT hv hsT (fun h => hne (congrArg Sigma.fst (Sum.inr.inj h))) hne

private theorem maximal_iff [∀ i, Nonempty (P i)] [∀ i, Nonempty (S i)]
    (T : Set (V P S)) :
    Maximal (graph P S).IsIndepSet T ↔ T = pairs P S ∨ ∃ i, T = star P S i := by
  classical
  constructor
  · intro h
    obtain ⟨hind, hmax⟩ := SimpleGraph.isMaximalIndepSet_iff.mp h
    by_cases hp : T ⊆ pairs P S
    · exact Or.inl (Set.Subset.antisymm hp (hmax _ indep_pairs hp))
    · obtain ⟨v, hv, hnot⟩ := Set.not_subset.mp hp
      cases v with
      | inl p => exact (hnot ⟨p, rfl⟩).elim
      | inr s =>
        have hsub : T ⊆ star P S s.1 := by
          rintro (p | t) ht
          · intro hps
            exact hind ht hv (by simp) (show p.1 = s.1 from hps)
          · by_contra hts
            have hne : t.1 ≠ s.1 := hts
            exact hind ht hv (fun e => hne (congrArg Sigma.fst (Sum.inr.inj e))) hne
        exact Or.inr ⟨s.1, Set.Subset.antisymm hsub (hmax _ (indep_star _) hsub)⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact maximal_pairs
    · exact maximal_star i

private theorem pairs_ne_star [∀ i, Nonempty (S i)] (i : ι) : pairs P S ≠ star P S i := by
  intro h
  let v : V P S := .inr ⟨i, Classical.choice (inferInstance : Nonempty (S i))⟩
  have hv : v ∈ star P S i := rfl
  obtain ⟨p, hp⟩ := h.symm ▸ hv
  change Sum.inl p = Sum.inr _ at hp
  exact Sum.inl_ne_inr hp

private theorem star_injective [∀ i, Nonempty (S i)] : Function.Injective (star P S) := by
  intro i j h
  let v : V P S := .inr ⟨i, Classical.choice (inferInstance : Nonempty (S i))⟩
  have hv : v ∈ star P S i := rfl
  exact show v ∈ star P S j from h ▸ hv

private noncomputable def maxEquiv [∀ i, Nonempty (P i)] [∀ i, Nonempty (S i)] :
    Option ι ≃ {T : Set (V P S) // Maximal (graph P S).IsIndepSet T} :=
  Equiv.ofBijective
    (fun
     | none => ⟨pairs P S, maximal_pairs⟩
     | some i => ⟨star P S i, maximal_star i⟩)
    ⟨by
      rintro (_ | i) (_ | j) h
      · rfl
      · exact ((pairs_ne_star j) (congrArg Subtype.val h)).elim
      · exact ((pairs_ne_star i) (congrArg Subtype.val h).symm).elim
      · exact congrArg some (star_injective (congrArg Subtype.val h)),
     by
      rintro ⟨T, hT⟩
      rcases (maximal_iff T).mp hT with rfl | ⟨i, rfl⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some i, rfl⟩⟩

private def pairSize (a b c : ℕ) : Fin 3 → ℕ := ![b * c, a * c, a * b]
private def singleSize (a b c : ℕ) : Fin 3 → ℕ := ![a, b, c]
private abbrev PV (a b c : ℕ) (i : Fin 3) := Fin (pairSize a b c i)
private abbrev SV (a b c : ℕ) (i : Fin 3) := Fin (singleSize a b c i)
/-- Vertices are tagged by their support class and their position in that class. -/
abbrev Vertex (a b c : ℕ) := V (PV a b c) (SV a b c)

/-- The graph with singleton sizes a, b, c and pair sizes ab, ac, bc. -/
def H (a b c : ℕ) : SimpleGraph (Vertex a b c) := graph (PV a b c) (SV a b c)

/-- All vertices whose supports have size two. -/
def pairVertices (a b c : ℕ) : Set (Vertex a b c) := pairs (PV a b c) (SV a b c)

/-- All vertices whose supports contain the specified coordinate. -/
def starVertices (a b c : ℕ) (i : Fin 3) : Set (Vertex a b c) :=
  star (PV a b c) (SV a b c) i

private theorem pair_pos {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∀ i, Nonempty (PV a b c i) := by
  intro i
  fin_cases i
  · exact ⟨⟨0, Nat.mul_pos hb hc⟩⟩
  · exact ⟨⟨0, Nat.mul_pos ha hc⟩⟩
  · exact ⟨⟨0, Nat.mul_pos ha hb⟩⟩

private theorem single_pos {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∀ i, Nonempty (SV a b c i) := by
  intro i
  fin_cases i
  · exact ⟨⟨0, ha⟩⟩
  · exact ⟨⟨0, hb⟩⟩
  · exact ⟨⟨0, hc⟩⟩

/-- The all-pair set and the three coordinate stars are exactly the maximal independent sets. -/
theorem maximal_independent_iff {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (T : Set (Vertex a b c)) :
    Maximal (H a b c).IsIndepSet T ↔
      T = pairVertices a b c ∨ ∃ i, T = starVertices a b c i := by
  let := pair_pos ha hb hc
  let := single_pos ha hb hc
  exact maximal_iff T

/-- The four maximal independent sets are indexed by none and the three coordinates. -/
noncomputable def maximalIndependentSets {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Option (Fin 3) ≃ {T : Set (Vertex a b c) // Maximal (H a b c).IsIndepSet T} := by
  let := pair_pos ha hb hc
  let := single_pos ha hb hc
  exact maxEquiv

/-- The nonempty proper support attached to a vertex. -/
def support {a b c : ℕ} : Vertex a b c → Finset (Fin 3)
  | .inl p => Finset.univ.erase p.1
  | .inr s => {s.1}

/-- Edges join exactly the vertices whose supports are disjoint. -/
theorem adj_iff_disjoint {a b c : ℕ} (u v : Vertex a b c) :
    (H a b c).Adj u v ↔ Disjoint (support u) (support v) := by
  have hpp : ∀ i j : Fin 3, ¬Disjoint (Finset.univ.erase i) (Finset.univ.erase j) := by
    decide
  have hps : ∀ i j : Fin 3, i = j ↔ Disjoint (Finset.univ.erase i) {j} := by
    decide
  have hss : ∀ i j : Fin 3, i ≠ j ↔ Disjoint ({i} : Finset (Fin 3)) {j} := by
    decide
  rcases u with p | s <;> rcases v with q | t
  · exact ⟨False.elim, hpp p.1 q.1⟩
  · exact hps p.1 t.1
  · exact (hps q.1 s.1).trans disjoint_comm
  · exact hss s.1 t.1

private def clawEmbedding {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hac : 1 < a * c) :
    SimpleGraph.starGraph (0 : Fin 4) ↪g H a b c := by
  let vertices : Fin 4 → Vertex a b c :=
    ![Sum.inr ⟨1, ⟨0, hb⟩⟩, Sum.inr ⟨0, ⟨0, ha⟩⟩,
      Sum.inl ⟨1, ⟨0, Nat.zero_lt_of_lt hac⟩⟩, Sum.inl ⟨1, ⟨1, hac⟩⟩]
  refine ⟨⟨vertices, ?_⟩, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [vertices] at hij ⊢
    · exact (Nat.zero_ne_one (congrArg Fin.val hij)).elim
    · exact (Nat.one_ne_zero (congrArg Fin.val hij)).elim
  · intro i j
    rw [adj_iff_disjoint]
    change Disjoint (support (vertices i)) (support (vertices j)) ↔
      (SimpleGraph.starGraph (0 : Fin 4)).Adj i j
    fin_cases i <;> fin_cases j <;>
      simp [vertices, support, SimpleGraph.starGraph_adj] <;> decide

/-- The four supports of an embedded claw, starting with its center. -/
def clawSupports {a b c : ℕ} (e : SimpleGraph.starGraph (0 : Fin 4) ↪g H a b c) :
    Fin 4 → Finset (Fin 3) := fun i => support (e i)

/-- The center uses coordinate 2. The leaves use supports 1, 13 and 13 in source numbering. -/
theorem induced_claw (a b c : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hne : (a, b, c) ≠ (1, 1, 1)) :
    ∃ e : SimpleGraph.starGraph (0 : Fin 4) ↪g H a b c,
      clawSupports e = ![{1}, {0}, {0, 2}, {0, 2}] := by
  have hc : 1 < c := by
    by_contra! h
    apply hne
    have ha' : a = 1 := by omega
    have hb' : b = 1 := by omega
    have hc' : c = 1 := by omega
    simp [ha', hb', hc']
  have hac : 1 < a * c := hc.trans_le (Nat.le_mul_of_pos_left c ha)
  refine ⟨clawEmbedding ha (ha.trans hab) hac, ?_⟩
  funext i
  fin_cases i <;> rfl


private theorem H_equal_sizes {a b c : ℕ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    let A := a * b + a * c + b * c
    (A = a + a * b + a * c ∧ A = b + a * b + b * c ∧ A = c + a * c + b * c) ↔
      a = 1 ∧ b = 1 ∧ c = 1 := by
  dsimp
  constructor
  · rintro ⟨h, _, _⟩
    have hmul : b * c = a := by omega
    have hb : 1 ≤ b := by omega
    have hc : 1 ≤ c := by omega
    have hc_le : c ≤ b * c := by
      simpa using Nat.mul_le_mul_right c hb
    have hc_a : c = a := by omega
    have hb_one : b = 1 := by
      apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < c)
      simpa only [one_mul] using hmul.trans hc_a.symm
    omega
  · rintro ⟨rfl, rfl, rfl⟩
    decide

private def starEquiv (i : ι) :
    star P S i ≃ (Σ j : {j : ι // j ≠ i}, P j) ⊕ S i :=
  Equiv.subtypeSum.trans
    (Equiv.sumCongr (Equiv.subtypeSigmaEquiv P (· ≠ i)) (Equiv.sigmaSubtype i))

private theorem pairs_card (a b c : ℕ) :
    (pairs (PV a b c) (SV a b c)).ncard = a * b + a * c + b * c := by
  rw [← Nat.card_coe_set_eq]
  change Nat.card (Set.range (Sum.inl : Sigma (PV a b c) → V (PV a b c) (SV a b c))) = _
  rw [← Nat.card_congr (Equiv.ofInjective _ Sum.inl_injective)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_fin, Fin.sum_univ_three]
  change b * c + a * c + a * b = _
  omega

private theorem star_card (a b c : ℕ) (i : Fin 3) :
    (star (PV a b c) (SV a b c) i).ncard =
      (![a + a * b + a * c, b + a * b + b * c, c + a * c + b * c] : Fin 3 → ℕ) i := by
  classical
  rw [← Nat.card_coe_set_eq, Nat.card_congr (starEquiv i), Nat.card_eq_fintype_card,
    Fintype.card_sum, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hs :
      (∑ j : {j : Fin 3 // j ≠ i}, pairSize a b c j) =
        ∑ j : Fin 3, if j ≠ i then pairSize a b c j else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
    simp [Finset.subtype_univ]
  rw [hs]
  fin_cases i <;> simp +decide [Fin.sum_univ_three, pairSize, singleSize] <;> omega

private theorem maximal_iff_indep_dominating {W : Type*} (G : SimpleGraph W) (T : Set W) :
    Maximal G.IsIndepSet T ↔
      G.IsIndepSet T ∧ ∀ v ∉ T, ∃ u ∈ T, G.Adj v u := by
  classical
  rw [SimpleGraph.isMaximalIndepSet_iff]
  constructor
  · rintro ⟨hT, hmax⟩
    refine ⟨hT, fun v hv => ?_⟩
    by_contra hn
    push Not at hn
    have hI : G.IsIndepSet (insert v T) := by
      rw [G.isIndepSet_iff, Set.pairwise_insert]
      exact ⟨hT, fun b hb _ => ⟨hn b hb, fun e => hn b hb e.symm⟩⟩
    exact hv (hmax _ hI (fun _ hu => Set.mem_insert_of_mem _ hu) (Set.mem_insert _ _))
  · rintro ⟨hT, hdom⟩
    refine ⟨hT, fun U hU hsub v hv => ?_⟩
    by_contra h
    obtain ⟨u, hu, hadj⟩ := hdom v h
    exact hU hv (hsub hu) hadj.ne hadj

/-- The size-generating polynomial of independent dominating vertex sets. -/
noncomputable def independentDominationPolynomial {W : Type*} [Finite W]
    (G : SimpleGraph W) : Polynomial ℕ := by
  classical
  letI : Fintype {T : Set W // G.IsIndepSet T ∧
      ∀ v ∉ T, ∃ u ∈ T, G.Adj v u} := Fintype.ofFinite _
  exact ∑ T : {T : Set W // G.IsIndepSet T ∧ ∀ v ∉ T, ∃ u ∈ T, G.Adj v u},
    Polynomial.X ^ T.1.ncard

/-- The four maximal sets contribute one monomial each, including repeated exponents. -/
theorem independent_domination_polynomial {b c a : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    independentDominationPolynomial (H a b c) =
      Polynomial.X^(a * b + a * c + b * c) + Polynomial.X^(a + a * b + a * c) +
      Polynomial.X^(b + a * b + b * c) + Polynomial.X^(c + a * c + b * c) := by
  classical
  let : Fintype {T : Set (Vertex a b c) // (H a b c).IsIndepSet T ∧
      ∀ v ∉ T, ∃ u ∈ T, (H a b c).Adj v u} := Fintype.ofFinite _
  unfold independentDominationPolynomial
  let facets := (maximalIndependentSets ha hb hc).trans
    (Equiv.subtypeEquivRight (maximal_iff_indep_dominating (H a b c)))
  have hsum := Equiv.sum_comp facets
    (fun T => (Polynomial.X : Polynomial ℕ) ^ T.1.ncard)
  refine hsum.symm.trans ?_
  rw [Fintype.sum_option, Fin.sum_univ_three]
  change Polynomial.X ^ (pairs (PV a b c) (SV a b c)).ncard +
    (Polynomial.X ^ (star (PV a b c) (SV a b c) 0).ncard +
      Polynomial.X ^ (star (PV a b c) (SV a b c) 1).ncard +
      Polynomial.X ^ (star (PV a b c) (SV a b c) 2).ncard) = _
  rw [pairs_card, star_card, star_card, star_card]
  simp [add_assoc]

/-- Equal sizes of all maximal independent sets occur exactly at the all-ones triple. -/
theorem well_covered_iff {a b c : ℕ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    (∀ T U : Set (Vertex a b c), Maximal (H a b c).IsIndepSet T →
      Maximal (H a b c).IsIndepSet U → T.ncard = U.ncard) ↔ a = 1 ∧ b = 1 ∧ c = 1 := by
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  let := pair_pos ha hb hc
  let := single_pos ha hb hc
  constructor
  · intro hw
    have h (i : Fin 3) := hw _ _ maximal_pairs (maximal_star i)
    apply (H_equal_sizes ha hab hbc).mp
    exact ⟨by simpa [pairs_card, star_card] using h 0,
      by simpa [pairs_card, star_card] using h 1,
      by simpa [pairs_card, star_card] using h 2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    have hcard (T : Set (V (PV 1 1 1) (SV 1 1 1)))
        (hT : Maximal (H 1 1 1).IsIndepSet T) : T.ncard = 3 := by
      rcases (maximal_iff T).mp hT with rfl | ⟨i, rfl⟩
      · simp [pairs_card]
      · fin_cases i <;> simp [star_card]
    intro T U hT hU
    exact (hcard T hT).trans (hcard U hU).symm

open Polynomial

private noncomputable def fourTerm (w x y z : ℕ) : Polynomial ℕ :=
  X ^ w + X ^ x + X ^ y + X ^ z

private theorem fourTerm_coeff_ne_zero (w x y z n : ℕ) :
    (fourTerm w x y z).coeff n ≠ 0 ↔ n = w ∨ n = x ∨ n = y ∨ n = z := by
  simp only [fourTerm, coeff_add, coeff_X_pow]
  split_ifs <;> simp_all

/-- Coefficients are weakly increasing and then weakly decreasing through the degree. -/
def coeffUnimodal (P : Polynomial ℕ) : Prop :=
  ∃ m ≤ P.natDegree,
    (∀ i j, i ≤ j → j ≤ m → P.coeff i ≤ P.coeff j) ∧
    (∀ i j, m ≤ i → i ≤ j → j ≤ P.natDegree → P.coeff j ≤ P.coeff i)

/-- Adjacent coefficient inequalities through the degree, including internal zeros. -/
def coeffWeakLogConcave (P : Polynomial ℕ) : Prop :=
  ∀ n, n + 2 ≤ P.natDegree → P.coeff n * P.coeff (n + 2) ≤ P.coeff (n + 1) ^ 2

private theorem not_unimodal_of_internal_zero (P : Polynomial ℕ) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) (hi : P.coeff i ≠ 0)
    (hj : P.coeff j = 0) (hk : P.coeff k ≠ 0) :
    ¬ coeffUnimodal P := by
  rintro ⟨m, _, hInc, hDec⟩
  by_cases h : j ≤ m
  · exact hi (Nat.eq_zero_of_le_zero (hj ▸ hInc i j hij h))
  · exact hk (Nat.eq_zero_of_le_zero (hj ▸ hDec j k (by omega) hjk
      (le_natDegree_of_ne_zero hk)))

private theorem weakLogConcave_iff_no_distance_two (P : Polynomial ℕ)
    (hSep : ∀ n, P.coeff n ≠ 0 → P.coeff (n + 1) = 0) :
    coeffWeakLogConcave P ↔ ∀ n, P.coeff n ≠ 0 → P.coeff (n + 2) = 0 := by
  constructor
  · intro h n hn
    by_contra hnext
    have hle := h n (le_natDegree_of_ne_zero hnext)
    have hm : 0 < P.coeff n * P.coeff (n + 2) :=
      Nat.mul_pos (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hnext)
    rw [hSep n hn, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hle
    omega
  · intro h n _
    by_cases hn : P.coeff n = 0
    · simp [hn]
    · simp [h n hn]

private theorem fourTerm_shape {w x y z : ℕ}
    (hwx : w + 3 ≤ x) (hxy : x + 3 ≤ y) (hxz : x + 2 ≤ z)
    (hyz : y + 1 ≠ z) (hzy : z + 1 ≠ y) :
    ¬ coeffUnimodal (fourTerm w x y z) ∧
      (coeffWeakLogConcave (fourTerm w x y z) ↔
        x + 2 ≠ z ∧ y + 2 ≠ z ∧ z + 2 ≠ y) := by
  have hNonzero := fourTerm_coeff_ne_zero w x y z
  have hSep (n : ℕ) (hn : (fourTerm w x y z).coeff n ≠ 0) :
      (fourTerm w x y z).coeff (n + 1) = 0 := by
    by_contra hnext
    rcases (hNonzero n).mp hn with h | h | h | h <;>
      rcases (hNonzero (n + 1)).mp hnext with h' | h' | h' | h' <;> omega
  constructor
  · have hw : (fourTerm w x y z).coeff w ≠ 0 := (hNonzero w).mpr (Or.inl rfl)
    have hx : (fourTerm w x y z).coeff x ≠ 0 := (hNonzero x).mpr (Or.inr (Or.inl rfl))
    exact not_unimodal_of_internal_zero _ (Nat.le_succ w) (by omega) hw (hSep w hw) hx
  · rw [weakLogConcave_iff_no_distance_two _ hSep]
    constructor
    · intro h
      have hx : (fourTerm w x y z).coeff x ≠ 0 := (hNonzero x).mpr (Or.inr (Or.inl rfl))
      have hy : (fourTerm w x y z).coeff y ≠ 0 :=
        (hNonzero y).mpr (Or.inr (Or.inr (Or.inl rfl)))
      have hz : (fourTerm w x y z).coeff z ≠ 0 :=
        (hNonzero z).mpr (Or.inr (Or.inr (Or.inr rfl)))
      refine ⟨?_, ?_, ?_⟩
      · intro h'
        exact hz (h' ▸ h x hx)
      · intro h'
        exact hz (h' ▸ h y hy)
      · intro h'
        exact hy (h' ▸ h z hz)
    · rintro ⟨hxz', hyz', hzy'⟩ n hn
      by_contra hnext
      rcases (hNonzero n).mp hn with h | h | h | h <;>
        rcases (hNonzero (n + 2)).mp hnext with h' | h' | h' | h' <;> omega

private noncomputable def triplePolynomial (a b c : ℕ) : Polynomial ℕ :=
  (X ^ (a * b + a * c + b * c) + X ^ (a + a * b + a * c) +
    X ^ (b + a * b + b * c) + X ^ (c + a * c + b * c))

private theorem triplePolynomial_eq_fourTerm (a b c : ℕ) :
    triplePolynomial a b c =
      fourTerm (a + a * b + a * c) (b + a * b + b * c) (c + a * c + b * c) (a * b + a * c + b * c) := by
  simp only [triplePolynomial, fourTerm, add_assoc, add_comm, add_left_comm]

private theorem triplePolynomial_shape {a b c : ℕ} (ha : 0 < a) (hab : a < b)
    (hbc : b + 2 ≤ c) (hb : Even b) (hc : Even c) :
    ¬ coeffUnimodal (triplePolynomial a b c) ∧
      (coeffWeakLogConcave (triplePolynomial a b c) ↔ Int.natAbs ((c : ℤ) - a * b) ≠ 2) := by
  rw [triplePolynomial_eq_fourTerm]
  have hc4 : 4 ≤ c := by omega
  have hmul1 : a * c + c ≤ b * c := by
    simpa [Nat.add_mul] using Nat.mul_le_mul_right c (show a + 1 ≤ b by omega)
  have hmul2 : a * b + 2 * a ≤ a * c := by
    simpa [Nat.mul_add, Nat.mul_comm 2 a] using Nat.mul_le_mul_left a hbc
  have hmul3 : c ≤ a * c := by
    simpa using Nat.mul_le_mul_right c (show 1 ≤ a by omega)
  have hwx : a + a * b + a * c + 3 ≤ b + a * b + b * c := by omega
  have hxy : b + a * b + b * c + 3 ≤ c + a * c + b * c := by omega
  have hxz : b + a * b + b * c + 2 ≤ a * b + a * c + b * c := by omega
  have habEven : Even (a * b) := hb.mul_left _
  rcases hc with ⟨k, hk⟩
  rcases habEven with ⟨j, hj⟩
  have hyz : c + a * c + b * c + 1 ≠ a * b + a * c + b * c := by omega
  have hzy : a * b + a * c + b * c + 1 ≠ c + a * c + b * c := by omega
  obtain ⟨hNot, hL⟩ := fourTerm_shape hwx hxy hxz hyz hzy
  refine ⟨hNot, hL.trans ?_⟩
  have hExtra : b + a * b + b * c + 2 = a * b + a * c + b * c → a * b + a * c + b * c + 2 = c + a * c + b * c := by
    intro he
    have hce : c = b + 2 := by omega
    have hac : a * c = c := by omega
    have ha1 : a = 1 := by
      have hle : a * c < 2 * c := by omega
      exact Nat.le_antisymm (by nlinarith) (by omega)
    have habOne : a * b = b := by simp [ha1]
    omega
  constructor
  · rintro ⟨_, h₁, h₂⟩
    omega
  · intro h
    have h₁ : c + a * c + b * c + 2 ≠ a * b + a * c + b * c := by omega
    have h₂ : a * b + a * c + b * c + 2 ≠ c + a * c + b * c := by omega
    exact ⟨fun he => h₂ (hExtra he), h₁, h₂⟩

/-- Shape of the independent domination polynomial at the prime - triple weights. -/
theorem prime_triple_independent_domination_shape {q r p : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p < q) (hqr : q < r) :
    let D := independentDominationPolynomial (H (p - 1) (q - 1) (r - 1))
    ¬ coeffUnimodal D ∧
      (coeffWeakLogConcave D ↔
        (r - 1) + 2 ≠ (p - 1) * (q - 1) ∧
          (p - 1) * (q - 1) + 2 ≠ r - 1) := by
  dsimp
  have hp2 := hp.two_le
  rw [independent_domination_polynomial (by omega) (by omega) (by omega)]
  change ¬ coeffUnimodal (triplePolynomial (p - 1) (q - 1) (r - 1)) ∧
    (coeffWeakLogConcave (triplePolynomial (p - 1) (q - 1) (r - 1)) ↔ _)
  have ⟨u, hu⟩ := hq.odd_of_ne_two (by omega)
  have ⟨v, hv⟩ := hr.odd_of_ne_two (by omega)
  obtain ⟨hUnimodal, hLogConcave⟩ :=
    triplePolynomial_shape (a := p - 1) (b := q - 1) (c := r - 1)
      (by omega) (by omega) (by omega) ⟨u, by omega⟩ ⟨v, by omega⟩
  refine ⟨hUnimodal, hLogConcave.trans ?_⟩
  omega


end D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassSupportGraph
