/- GID: D5/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24/PlacementUpper
   generality: I
   mirror-B: none(waiver:covered-by-lewis-won-conjecture-2-4-blueprint)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Bound completions after weighting omitted choices by the residual factorial. -/

import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Complex.Exponential
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.Definitions
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.MatchingUpper
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.MixedChoices

open scoped BigOperators Nat

open private rookCount_eq_sum_mixedChoices from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.MixedChoices

open private matching_sum_le_degree_product from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.MatchingUpper

namespace D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
open D5.S3.Combinatorics.CrosswordRookCounts

variable {n : ℕ} {W : Finset (Cell n)}

private theorem intervals_join {p : Fin n → Prop} {i j k : Fin n}
    (hij : ∀ s, min i j ≤ s → s ≤ max i j → p s)
    (hjk : ∀ s, min j k ≤ s → s ≤ max j k → p s)
    (s : Fin n) (hs₁ : min i k ≤ s) (hs₂ : s ≤ max i k) : p s := by
  by_cases h : min i j ≤ s ∧ s ≤ max i j
  · exact hij s h.1 h.2
  · have h₁ : (min i k).val ≤ s.val := hs₁
    have h₂ : s.val ≤ (max i k).val := hs₂
    have h₃ : ¬ ((min i j).val ≤ s.val ∧ s.val ≤ (max i j).val) := h
    apply hjk s
    · change (min j k).val ≤ s.val
      simp only [Fin.val_min, Fin.val_max] at *
      omega
    · change s.val ≤ (max j k).val
      simp only [Fin.val_min, Fin.val_max] at *
      omega

/-- Cells in special horizontal words, including cells in ordinary columns. -/
abbrev AcrossCells (W : Finset (Cell n)) :=
  {c : Cell n // c ∈ W ∧ ¬ OrdinaryRow W c.1}

/-- Cells in special vertical words, including cells in ordinary rows. -/
abbrev DownCells (W : Finset (Cell n)) :=
  {c : Cell n // c ∈ W ∧ ¬ OrdinaryCol W c.2}

def acrossWordSetoid (W : Finset (Cell n)) : Setoid (AcrossCells W) where
  r c d := SameAcross W c.val d.val
  iseqv := by
    constructor
    · intro c
      refine ⟨rfl, fun s hl hr => ?_⟩
      simp only [min_self, max_self] at hl hr
      cases le_antisymm hr hl
      exact c.property.1
    · intro c d h
      exact ⟨h.1.symm, by rw [← h.1, min_comm, max_comm]; exact h.2⟩
    · intro c d e h₁ h₂
      refine ⟨h₁.1.trans h₂.1, intervals_join h₁.2 ?_⟩
      simpa only [h₁.1] using h₂.2

def downWordSetoid (W : Finset (Cell n)) : Setoid (DownCells W) where
  r c d := SameDown W c.val d.val
  iseqv := by
    constructor
    · intro c
      refine ⟨rfl, fun s hl hr => ?_⟩
      simp only [min_self, max_self] at hl hr
      cases le_antisymm hr hl
      exact c.property.1
    · intro c d h
      exact ⟨h.1.symm, by rw [← h.1, min_comm, max_comm]; exact h.2⟩
    · intro c d e h₁ h₂
      refine ⟨h₁.1.trans h₂.1, intervals_join h₁.2 ?_⟩
      simpa only [h₁.1] using h₂.2

abbrev AcrossWords (W : Finset (Cell n)) := Quotient (acrossWordSetoid W)
abbrev DownWords (W : Finset (Cell n)) := Quotient (downWordSetoid W)

noncomputable instance (W : Finset (Cell n)) : Fintype (AcrossWords W) := Fintype.ofFinite _
noncomputable instance (W : Finset (Cell n)) : Fintype (DownWords W) := Fintype.ofFinite _
noncomputable instance (W : Finset (Cell n)) : DecidableEq (AcrossWords W) := Classical.decEq _
noncomputable instance (W : Finset (Cell n)) : DecidableEq (DownWords W) := Classical.decEq _

abbrev IntersectionCells (W : Finset (Cell n)) :=
  {c : Cell n // c ∈ W ∧ ¬ OrdinaryRow W c.1 ∧ ¬ OrdinaryCol W c.2}

noncomputable instance (W : Finset (Cell n)) : Fintype (IntersectionCells W) := Fintype.ofFinite _

def acrossEndpoint (c : IntersectionCells W) : AcrossWords W :=
  Quotient.mk _ ⟨c.val, c.property.1, c.property.2.1⟩

def downEndpoint (c : IntersectionCells W) : DownWords W :=
  Quotient.mk _ ⟨c.val, c.property.1, c.property.2.2⟩

noncomputable def intersectionEdges (E : SpecialMatchings W) : Finset (IntersectionCells W) := by
  classical
  exact E.val.subtype _

private theorem map_intersectionEdges (E : SpecialMatchings W) :
    (intersectionEdges E).map (Function.Embedding.subtype _) = E.val := by
  classical
  exact Finset.subtype_map_of_mem fun c hc => ⟨E.property.white hc, E.property.special c hc⟩

private theorem card_intersectionEdges (E : SpecialMatchings W) :
    (intersectionEdges E).card = E.val.card := by
  rw [← Finset.card_map (Function.Embedding.subtype _) (s := intersectionEdges E), map_intersectionEdges]

private theorem intersectionEdges_inj :
    Function.Injective (intersectionEdges : SpecialMatchings W → _) := by
  intro E F h
  apply Subtype.ext
  rw [← map_intersectionEdges E, ← map_intersectionEdges F, h]

private theorem mem_intersectionEdges {E : SpecialMatchings W} {c : IntersectionCells W}
    (hc : c ∈ intersectionEdges E) : c.val ∈ E.val := by
  rw [← map_intersectionEdges E]
  exact Finset.mem_map.mpr ⟨c, hc, rfl⟩

private theorem acrossEndpoint_inj (E : SpecialMatchings W) :
    Set.InjOn acrossEndpoint (↑(intersectionEdges E) : Set (IntersectionCells W)) := by
  intro c hc d hd heq
  by_contra hne
  exact (E.property.nonattacking c.val (mem_intersectionEdges hc) d.val (mem_intersectionEdges hd)
    (fun he => hne (Subtype.ext he))).1 (Quotient.exact heq)

private theorem downEndpoint_inj (E : SpecialMatchings W) :
    Set.InjOn downEndpoint (↑(intersectionEdges E) : Set (IntersectionCells W)) := by
  intro c hc d hd heq
  by_contra hne
  exact (E.property.nonattacking c.val (mem_intersectionEdges hc) d.val (mem_intersectionEdges hd)
    (fun he => hne (Subtype.ext he))).2 (Quotient.exact heq)

/-- An unmatched special horizontal word has its own rook among the across choices. -/
private theorem unmatched_across_rook {E : SpecialMatchings W} (X : AcrossChoices E)
    (c : AcrossCells W)
    (hunmatched : Quotient.mk (acrossWordSetoid W) c ∉ (intersectionEdges E).image acrossEndpoint) :
    ∃ d ∈ X.val, SameAcross W c.val d := by
  classical
  obtain ⟨d, hd, hsame⟩ := X.property.covers c.val c.property.1 c.property.2
  rcases Finset.mem_union.mp hd with he | hx
  · exfalso
    let edge : IntersectionCells W := ⟨d, E.property.white he, E.property.special d he⟩
    apply hunmatched
    refine Finset.mem_image.mpr ⟨edge, ?_, ?_⟩
    · exact Finset.mem_subtype.mpr he
    · exact (Quotient.sound hsame).symm
  · exact ⟨d, hx, hsame⟩

private theorem card_cover_words {σ : Type*} [Fintype σ] (S : Finset (Cell n))
    {p : Cell n → Prop} (hS : ∀ c ∈ S, p c) (f : Subtype p → σ)
    (hinj : ∀ (c d : ↥S), f ⟨c.val, hS c.val c.property⟩ = f ⟨d.val, hS d.val d.property⟩ → c = d)
    (hsurj : ∀ w, ∃ c : ↥S, f ⟨c.val, hS c.val c.property⟩ = w) :
    S.card = Fintype.card σ := by
  let g (c : ↥S) := f ⟨c.val, hS c.val c.property⟩
  have hB : Function.Bijective g := ⟨hinj, hsurj⟩
  simpa using Fintype.card_congr (Equiv.ofBijective g hB)

private theorem card_acrossChoices_add_intersections {E : SpecialMatchings W} (X : AcrossChoices E) :
    X.val.card + E.val.card = Fintype.card (AcrossWords W) := by
  classical
  have hdis : Disjoint E.val X.val := Finset.disjoint_left.mpr fun c he hx =>
    (E.property.special c he).2 (X.property.lines c hx).2
  rw [Nat.add_comm, ← Finset.card_union_of_disjoint hdis]
  have hp : ∀ c ∈ E.val ∪ X.val, c ∈ W ∧ ¬ OrdinaryRow W c.1 := by
    intro c hc
    rcases Finset.mem_union.mp hc with he | hx
    · exact ⟨E.property.white he, (E.property.special c he).1⟩
    · exact ⟨X.property.white hx, (X.property.lines c hx).1⟩
  refine card_cover_words _ hp (Quotient.mk (acrossWordSetoid W)) ?_ ?_
  · intro c d heq
    by_contra hne
    exact X.property.nonattacking c.val c.property d.val d.property
      (fun he => hne (Subtype.ext he)) (Quotient.exact heq)
  · intro w
    refine Quotient.inductionOn w ?_
    intro c
    obtain ⟨d, hd, hcd⟩ := X.property.covers c.val c.property.1 c.property.2
    exact ⟨⟨d, hd⟩, (Quotient.sound hcd).symm⟩

private theorem card_downChoices_add_intersections {E : SpecialMatchings W} (Y : DownChoices E) :
    Y.val.card + E.val.card = Fintype.card (DownWords W) := by
  classical
  have hdis : Disjoint E.val Y.val := Finset.disjoint_left.mpr fun c he hy =>
    (E.property.special c he).1 (Y.property.lines c hy).1
  rw [Nat.add_comm, ← Finset.card_union_of_disjoint hdis]
  have hp : ∀ c ∈ E.val ∪ Y.val, c ∈ W ∧ ¬ OrdinaryCol W c.2 := by
    intro c hc
    rcases Finset.mem_union.mp hc with he | hy
    · exact ⟨E.property.white he, (E.property.special c he).2⟩
    · exact ⟨Y.property.white hy, (Y.property.lines c hy).2⟩
  refine card_cover_words _ hp (Quotient.mk (downWordSetoid W)) ?_ ?_
  · intro c d heq
    by_contra hne
    exact Y.property.nonattacking c.val c.property d.val d.property
      (fun he => hne (Subtype.ext he)) (Quotient.exact heq)
  · intro w
    refine Quotient.inductionOn w ?_
    intro c
    obtain ⟨d, hd, hcd⟩ := Y.property.covers c.val c.property.1 c.property.2
    exact ⟨⟨d, hd⟩, (Quotient.sound hcd).symm⟩

/-- The residual factorial is (m + |E|)! when both base ordinary-line
differences equal m. In the audit these differences are n - r - c - d. -/
private theorem rookCount_eq_sum_matching_factorials (W : Finset (Cell n)) (m : ℕ)
    (hrow : (ordinaryRows W).card = m + Fintype.card (DownWords W))
    (hcol : (ordinaryCols W).card = m + Fintype.card (AcrossWords W)) :
    rookCount W = ∑ E : SpecialMatchings W,
      (m + E.val.card)! * Fintype.card (AcrossChoices E) * Fintype.card (DownChoices E) := by
  classical
  rw [rookCount_eq_sum_mixedChoices]
  apply Finset.sum_congr rfl
  intro E _
  have hr (Y : DownChoices E) : (ordinaryRows W).card - Y.val.card = m + E.val.card := by
    rw [hrow, ← card_downChoices_add_intersections Y]
    omega
  have hc (X : AcrossChoices E) : (ordinaryCols W).card - X.val.card = m + E.val.card := by
    rw [hcol, ← card_acrossChoices_add_intersections X]
    omega
  simp only [hr, hc, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
  ac_rfl

private theorem factorial_add_le {m t n : ℕ} (h : m + t ≤ n) :
    (m + t)! ≤ m ! * n ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ, ← mul_assoc]
    exact (Nat.mul_le_mul (show m + t + 1 ≤ n by omega) (ih (by omega))).trans_eq (by ring)

/-- A floor of n/16 bounds the cost of restoring at most t choices per word. -/
private theorem unmatched_add_le {ε α : Type*} [Fintype α] [DecidableEq α] [DecidableEq ε]
    (endpoint : ε → α) (x : α → ℝ) (E : Finset ε) (n t k : ℕ)
    (hn : 0 < n) (hx : ∀ w, (n : ℝ) / 16 ≤ x w)
    (hwords : Fintype.card α ≤ 2 * k) :
    unmatchedProduct endpoint (fun w => x w + t) E ≤
      Real.exp (32 * k / n) ^ t * unmatchedProduct endpoint x E := by
  let s := Finset.univ \ E.image endpoint
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hb : ∀ w, 0 ≤ x w := fun w => (by positivity : 0 ≤ (n : ℝ) / 16).trans (hx w)
  calc
    _ ≤ ∏ w ∈ s, (Real.exp (16 * t / n) * x w) := by
      apply Finset.prod_le_prod₀
      · intro w _
        exact add_nonneg (hb w) (Nat.cast_nonneg _)
      · intro w _
        have htx : (t : ℝ) ≤ (16 * t / n) * x w := by
          have heq : (t : ℝ) = (16 * t / n) * ((n : ℝ) / 16) := by field_simp
          exact heq.le.trans (mul_le_mul_of_nonneg_left (hx w) (by positivity))
        have hexp : 1 + 16 * t / n ≤ Real.exp (16 * t / n) := by
          simpa only [add_comm] using Real.add_one_le_exp (16 * t / n)
        exact (by linarith : x w + t ≤ (1 + 16 * t / n) * x w).trans
          (mul_le_mul_of_nonneg_right hexp (hb w))
    _ = Real.exp ((s.card : ℝ) * (16 * t / n)) * unmatchedProduct endpoint x E := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_nat_mul]
      rfl
    _ ≤ _ := by
      rw [← Real.exp_nat_mul]
      apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun w _ => hb w)
      apply Real.exp_le_exp.mpr
      have hs : s.card ≤ Fintype.card α := by
        simpa using Finset.card_le_card (Finset.subset_univ s)
      have hs' : (s.card : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hs.trans hwords
      calc
        _ ≤ (2 * k : ℝ) * (16 * t / n) :=
          mul_le_mul_of_nonneg_right hs' (by positivity)
        _ = _ := by ring

/-- Finite upper bound for actual rook placements given bounds on the
ordinary-line choices on each side of each special-intersection matching. -/
private theorem rookCount_le_matching_degree_product (W : Finset (Cell n)) (m : ℕ)
    (x : AcrossWords W → ℝ) (y : DownWords W → ℝ) (qA qD : ℝ)
    (hqA : 0 ≤ qA) (hqD : 0 ≤ qD)
    (hrow : (ordinaryRows W).card = m + Fintype.card (DownWords W))
    (hcol : (ordinaryCols W).card = m + Fintype.card (AcrossWords W))
    (hX : ∀ E : SpecialMatchings W, (Fintype.card (AcrossChoices E) : ℝ) ≤
      qA ^ E.val.card * unmatchedProduct acrossEndpoint x (intersectionEdges E))
    (hY : ∀ E : SpecialMatchings W, (Fintype.card (DownChoices E) : ℝ) ≤
      qD ^ E.val.card * unmatchedProduct downEndpoint y (intersectionEdges E)) :
    (rookCount W : ℝ) ≤
      (m ! : ℝ) *
        (∏ w, Real.sqrt (x w ^ 2 + ((n : ℝ) * qA * qD) *
          intersectionDegree Finset.univ acrossEndpoint w)) *
        (∏ w, Real.sqrt (y w ^ 2 + ((n : ℝ) * qA * qD) *
          intersectionDegree Finset.univ downEndpoint w)) := by
  classical
  rw [rookCount_eq_sum_matching_factorials W m hrow hcol, Nat.cast_sum]
  simp only [Nat.cast_mul]
  rw [mul_assoc]
  let q := (n : ℝ) * qA * qD
  calc
    _ ≤ ∑ E : SpecialMatchings W, (m ! : ℝ) *
        (q ^ (intersectionEdges E).card * unmatchedProduct acrossEndpoint x (intersectionEdges E) *
          unmatchedProduct downEndpoint y (intersectionEdges E)) := by
      apply Finset.sum_le_sum
      intro E _
      let t := E.val.card
      have ht : m + t ≤ n := by
        have hm : (ordinaryRows W).card ≤ n := by
          simpa using Finset.card_le_card (Finset.subset_univ (ordinaryRows W))
        have ht' : t ≤ Fintype.card (DownWords W) := by
          change E.val.card ≤ _
          rw [← card_intersectionEdges E]
          simpa [Finset.card_image_of_injOn (downEndpoint_inj E)] using
            Finset.card_le_card (Finset.subset_univ ((intersectionEdges E).image downEndpoint))
        omega
      have hf : ((m + t)! : ℝ) ≤ (m ! : ℝ) * (n : ℝ) ^ t := by
        exact_mod_cast factorial_add_le ht
      have hX₀ : 0 ≤ qA ^ t * unmatchedProduct acrossEndpoint x (intersectionEdges E) :=
        (Nat.cast_nonneg _).trans (hX E)
      rw [card_intersectionEdges]
      calc
        _ ≤ ((m ! : ℝ) * (n : ℝ) ^ t *
            (qA ^ t * unmatchedProduct acrossEndpoint x (intersectionEdges E))) *
            (qD ^ t * unmatchedProduct downEndpoint y (intersectionEdges E)) := by
          refine mul_le_mul (mul_le_mul hf (hX E) (Nat.cast_nonneg _) (by positivity))
            (hY E) (Nat.cast_nonneg _) ?_
          exact mul_nonneg (by positivity) hX₀
        _ = _ := by dsimp [q, t]; simp only [mul_pow]; ring
    _ = (m ! : ℝ) * ∑ E : SpecialMatchings W,
        q ^ (intersectionEdges E).card * unmatchedProduct acrossEndpoint x (intersectionEdges E) *
          unmatchedProduct downEndpoint y (intersectionEdges E) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (matching_sum_le_degree_product _ intersectionEdges_inj Finset.univ
        acrossEndpoint downEndpoint x y q (by dsimp [q]; positivity)
        (fun _ => Finset.subset_univ _) acrossEndpoint_inj downEndpoint_inj)
      (Nat.cast_nonneg _)

/-- The base residual size of the audit follows from the two word totals. -/
private theorem residual_base_of_word_totals (W : Finset (Cell n)) (d : ℕ)
    (hA : (ordinaryRows W).card + Fintype.card (AcrossWords W) = n + d)
    (hD : (ordinaryCols W).card + Fintype.card (DownWords W) = n + d)
    (hsparse : ((ordinaryRows W)ᶜ).card + ((ordinaryCols W)ᶜ).card + d ≤ n) :
    let m := n - ((ordinaryRows W)ᶜ).card - ((ordinaryCols W)ᶜ).card - d
    (ordinaryRows W).card = m + Fintype.card (DownWords W) ∧
      (ordinaryCols W).card = m + Fintype.card (AcrossWords W) := by
  have hr : (ordinaryRows W).card + ((ordinaryRows W)ᶜ).card = n := by simp
  have hc : (ordinaryCols W).card + ((ordinaryCols W)ᶜ).card = n := by simp
  dsimp only
  omega

/-- The audit's finite product bound for a concrete grid, with the factorial and
rank-restoration costs combined into Q = n exp(64 k/n). -/
private theorem rookCount_le_floored_degree_product (W : Finset (Cell n)) (m k : ℕ)
    (x : AcrossWords W → ℝ) (y : DownWords W → ℝ)
    (hn : 0 < n)
    (hrow : (ordinaryRows W).card = m + Fintype.card (DownWords W))
    (hcol : (ordinaryCols W).card = m + Fintype.card (AcrossWords W))
    (hA : Fintype.card (AcrossWords W) ≤ 2 * k)
    (hD : Fintype.card (DownWords W) ≤ 2 * k)
    (hx : ∀ w, (n : ℝ) / 16 ≤ x w) (hy : ∀ w, (n : ℝ) / 16 ≤ y w)
    (hX : ∀ E : SpecialMatchings W, (Fintype.card (AcrossChoices E) : ℝ) ≤
      unmatchedProduct acrossEndpoint (fun w => x w + E.val.card) (intersectionEdges E))
    (hY : ∀ E : SpecialMatchings W, (Fintype.card (DownChoices E) : ℝ) ≤
      unmatchedProduct downEndpoint (fun w => y w + E.val.card) (intersectionEdges E)) :
    let Q := (n : ℝ) * Real.exp (64 * k / n)
    (rookCount W : ℝ) ≤
      (m ! : ℝ) *
        (∏ w, Real.sqrt (x w ^ 2 + Q * intersectionDegree Finset.univ acrossEndpoint w)) *
        (∏ w, Real.sqrt (y w ^ 2 + Q * intersectionDegree Finset.univ downEndpoint w)) := by
  let q := Real.exp (32 * (k : ℝ) / n)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have h := rookCount_le_matching_degree_product W m x y q q hq hq hrow hcol
    (fun E => (hX E).trans (unmatched_add_le acrossEndpoint x (intersectionEdges E)
      n E.val.card k hn hx hA))
    (fun E => (hY E).trans (unmatched_add_le downEndpoint y (intersectionEdges E)
      n E.val.card k hn hy hD))
  have hQ : (n : ℝ) * q * q = (n : ℝ) * Real.exp (64 * k / n) := by
    rw [mul_assoc]
    dsimp [q]
    rw [← Real.exp_add]
    congr 2
    ring
  rwa [hQ] at h

end D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
