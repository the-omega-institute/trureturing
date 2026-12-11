/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9MixedPotential
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9MixedPotential
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Fin]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9MixedPotential.claim; result=D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9MixedPotential.heptagon_two_triangle_obstruction; claim=D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9MixedPotential.claim
   digest: Actual mixed signed facets give a weighted potential bound and a heptagon obstruction. -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang.Q9IntegerBallOrbit

/-! Mixed rows have one axis on either side of an ordered cut. The transpose
below is proved against the actual mask lower boundary, by toggling one axis
at a time. Finite certificates concern only mask incidences, exterior signs,
and one explicitly specified potential; no space of potentials is searched.

The model bound assumes an explicit two-sided weighted bound on each actual
rank-three signed column with no occupied P facet. The heptagon instance
checks that hypothesis and uses the mixed residual of the specified contacts.
The contact chart is excluded; no assertion about all heptagon charts follows.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang
namespace Q9MixedPotential

open Q9IntegerBallObstruction Q9IntegerBallOrbit
open scoped BigOperators

/-- A genuine pair facet crossing the ordered cut. -/
def MixedRow (k : Fin 10) (m : Mask) : Prop :=
  rank m = 2 ∧ ∃ i j : Fin 9,
    i.val < k.val ∧ k.val ≤ j.val ∧
      m.val.testBit i.val = true ∧ m.val.testBit j.val = true

instance (k : Fin 10) (m : Mask) : Decidable (MixedRow k m) :=
  inferInstanceAs (Decidable (rank m = 2 ∧ ∃ i j : Fin 9,
    i.val < k.val ∧ k.val ≤ j.val ∧
      m.val.testBit i.val = true ∧ m.val.testBit j.val = true))

/-- Extension by zero from actual mixed pair masks. -/
def mixedWeight (k : Fin 10) (φ : Mask → ℤ) (m : Mask) : ℤ :=
  if MixedRow k m then φ m else 0

private def toggle (a : Fin 9) (m : Mask) : Mask :=
  if m.val.testBit a.val then eraseAxis m a else addAxis m a

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- Nine finite structural certificates, each over the 512 actual masks.
private theorem toggle_geometry (a : Fin 9) : ∀ m : Mask,
    toggle a (toggle a m) = m ∧
    (toggle a m).val.testBit a.val = !(m.val.testBit a.val) ∧
    prefixSign (toggle a m).val a.val = prefixSign m.val a.val ∧
    (m.val.testBit a.val = false → eraseAxis (toggle a m) a = m) := by
  fin_cases a <;> decide

private def toggleEquiv (a : Fin 9) : Mask ≃ Mask where
  toFun := toggle a
  invFun := toggle a
  left_inv m := (toggle_geometry a m).1
  right_inv m := (toggle_geometry a m).1

/-- Exact adjunction for the actual signed mask boundary, with no rank or
support assumptions on either function. -/
theorem lower_boundary_pairing (w f : Mask → ℤ) :
    (∑ m : Mask, w m * lowerBoundary f m) =
      ∑ q : Mask, f q * upperBoundary w q := by
  calc
    _ = ∑ a : Fin 9, ∑ m : Mask, w m *
        (if m.val.testBit a.val then 0 else
          prefixSign m.val a.val * f (addAxis m a)) := by
      simp only [lowerBoundary, Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ a : Fin 9, ∑ q : Mask, f q *
        (if q.val.testBit a.val then
          prefixSign q.val a.val * w (eraseAxis q a) else 0) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Fintype.sum_equiv (toggleEquiv a)
      intro m
      change w m * (if m.val.testBit a.val then 0 else
          prefixSign m.val a.val * f (addAxis m a)) =
        f (toggle a m) * (if (toggle a m).val.testBit a.val then
          prefixSign (toggle a m).val a.val * w (eraseAxis (toggle a m) a) else 0)
      have h := toggle_geometry a m
      cases hm : m.val.testBit a.val with
      | true =>
        have ht : (toggle a m).val.testBit a.val = false := by
          rw [h.2.1, hm]
          rfl
        simp only [hm, ht, ite_true, Bool.false_eq_true, ite_false, mul_zero]
      | false =>
        have ht : (toggle a m).val.testBit a.val = true := by
          rw [h.2.1, hm]
          rfl
        simp only [hm, ht, Bool.false_eq_true, ite_false, ite_true,
          h.2.2.1, h.2.2.2 hm]
        rw [show toggle a m = addAxis m a by simp only [toggle, hm,
          Bool.false_eq_true, ite_false]]
        ac_rfl
    _ = ∑ q : Mask, f q * upperBoundary w q := by
      rw [Finset.sum_comm]
      simp only [upperBoundary, Finset.mul_sum]

/-- A pair in the actual mask basis (used only with distinct sorted axes). -/
def pairMask (i j : Fin 9) : Mask :=
  ⟨(2 ^ i.val + 2 ^ j.val) % 512, Nat.mod_lt _ (by decide)⟩

/-- A triple in the actual mask basis. -/
def tripleMask (i j l : Fin 9) : Mask :=
  ⟨(2 ^ i.val + 2 ^ j.val + 2 ^ l.val) % 512, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem triple_geometry (i : Fin 9) : ∀ j l : Fin 9,
    i < j → j < l →
    eraseAxis (tripleMask i j l) i = pairMask j l ∧
    eraseAxis (tripleMask i j l) j = pairMask i l ∧
    eraseAxis (tripleMask i j l) l = pairMask i j ∧
    prefixSign (tripleMask i j l).val i.val = 1 ∧
    prefixSign (tripleMask i j l).val j.val = -1 ∧
    prefixSign (tripleMask i j l).val l.val = 1 ∧
    ∀ a : Fin 9, (tripleMask i j l).val.testBit a.val = true ↔
      a = i ∨ a = j ∨ a = l := by
  fin_cases i <;> decide

/-- The three genuine facets, with increasing exterior signs `+,-,+`. -/
theorem sorted_column (w : Mask → ℤ) (i j l : Fin 9)
    (hij : i < j) (hjl : j < l) :
    upperBoundary w (tripleMask i j l) =
      w (pairMask j l) - w (pairMask i l) + w (pairMask i j) := by
  obtain ⟨hei, hej, hel, hsi, hsj, hsl, haxes⟩ := triple_geometry i j l hij hjl
  have hil : i < l := lt_trans hij hjl
  have he : upperBoundary w (tripleMask i j l) =
      ∑ a : Fin 9, ((if a = i then w (pairMask j l) else 0) +
        (if a = j then -w (pairMask i l) else 0) +
        (if a = l then w (pairMask i j) else 0)) := by
    unfold upperBoundary
    apply Finset.sum_congr rfl
    intro a _
    by_cases hai : a = i
    · subst a
      have hb := (haxes i).2 (Or.inl rfl)
      simp [hb, hei, hsi, hij.ne, hil.ne]
    · by_cases haj : a = j
      · subst a
        have hb := (haxes j).2 (Or.inr (Or.inl rfl))
        simp [hb, hej, hsj, hai, hjl.ne]
      · by_cases hal : a = l
        · subst a
          have hb := (haxes l).2 (Or.inr (Or.inr rfl))
          simp [hb, hel, hsl, hai, haj]
        · have hb : (tripleMask i j l).val.testBit a.val = false := by
            cases ht : (tripleMask i j l).val.testBit a.val with
            | false => rfl
            | true =>
              rcases (haxes a).1 ht with h | h | h
              · exact False.elim (hai h)
              · exact False.elim (haj h)
              · exact False.elim (hal h)
          simp [hb, hai, haj, hal]
  rw [he]
  simp [Finset.sum_add_distrib, sub_eq_add_neg]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- The cut is tested on the actual two-axis facet, rather than on a
separate abstract graph vertex. -/
theorem mixed_pair (k : Fin 10) : ∀ i j : Fin 9, i < j →
    (MixedRow k (pairMask i j) ↔ i.val < k.val ∧ k.val ≤ j.val) := by
  fin_cases k <;> decide

/-- Two core axes and one outside axis: precisely the two displayed actual
mixed facets survive, with opposite signs. -/
theorem mixed_column_two_core (k : Fin 10) (φ : Mask → ℤ)
    (i j l : Fin 9) (hij : i < j) (hjl : j < l)
    (hjk : j.val < k.val) (hkl : k.val ≤ l.val) :
    upperBoundary (mixedWeight k φ) (tripleMask i j l) =
      φ (pairMask j l) - φ (pairMask i l) := by
  have hi : i.val < k.val := Nat.lt_trans hij hjk
  have h1 := (mixed_pair k j l hjl).2 ⟨hjk, hkl⟩
  have h2 := (mixed_pair k i l (lt_trans hij hjl)).2 ⟨hi, hkl⟩
  have h3 : ¬MixedRow k (pairMask i j) := by
    rw [mixed_pair k i j hij]
    omega
  rw [sorted_column _ i j l hij hjl]
  simp only [mixedWeight, if_pos h1, if_pos h2, if_neg h3, add_zero]

/-- One core axis and two outside axes, again using actual facet masks. -/
theorem mixed_column_one_core (k : Fin 10) (φ : Mask → ℤ)
    (i j l : Fin 9) (hij : i < j) (hjl : j < l)
    (hik : i.val < k.val) (hkj : k.val ≤ j.val) :
    upperBoundary (mixedWeight k φ) (tripleMask i j l) =
      φ (pairMask i j) - φ (pairMask i l) := by
  have hl : k.val ≤ l.val := le_trans hkj (Nat.le_of_lt hjl)
  have h1 : ¬MixedRow k (pairMask j l) := by
    rw [mixed_pair k j l hjl]
    omega
  have h2 := (mixed_pair k i l (lt_trans hij hjl)).2 ⟨hik, hl⟩
  have h3 := (mixed_pair k i j hij).2 ⟨hik, hkj⟩
  rw [sorted_column _ i j l hij hjl]
  simp only [mixedWeight, if_neg h1, if_pos h2, if_pos h3]
  omega

/-- Pure triples have zero mixed column. -/
theorem mixed_column_pure (k : Fin 10) (φ : Mask → ℤ)
    (i j l : Fin 9) (hij : i < j) (hjl : j < l)
    (hpure : l.val < k.val ∨ k.val ≤ i.val) :
    upperBoundary (mixedWeight k φ) (tripleMask i j l) = 0 := by
  have h1 : ¬MixedRow k (pairMask j l) := by
    rw [mixed_pair k j l hjl]
    rcases hpure with h | h <;> omega
  have h2 : ¬MixedRow k (pairMask i l) := by
    rw [mixed_pair k i l (lt_trans hij hjl)]
    rcases hpure with h | h <;> omega
  have h3 : ¬MixedRow k (pairMask i j) := by
    rw [mixed_pair k i j hij]
    rcases hpure with h | h <;> omega
  rw [sorted_column _ i j l hij hjl]
  simp [mixedWeight, h1, h2, h3]

/-- A selected triangle has no occupied P pair facet. -/
def NoPFacet (P : Mask → ℤ) (q : Mask) : Prop :=
  ∀ a : Fin 9, q.val.testBit a.val = true → P (eraseAxis q a) = 0

instance (P : Mask → ℤ) (q : Mask) : Decidable (NoPFacet P q) :=
  inferInstanceAs (Decidable (∀ a : Fin 9,
    q.val.testBit a.val = true → P (eraseAxis q a) = 0))

/-- The sum of costs of the selected masks, with no charge at zero coefficients. -/
def fillingCost (W f : Mask → ℤ) : ℤ :=
  ∑ q : Mask, if f q = 0 then 0 else W q

/-- A signed weighted potential bound on actual rank-three columns. Both
column signs are required because filling coefficients may be either sign.
The conclusion pairs the potential with the genuine `lowerBoundary`. -/
theorem weighted_mixed_potential_bound (k : Fin 10) (φ P W f : Mask → ℤ)
    (hf : Ternary f)
    (hrank : ∀ q, f q ≠ 0 → rank q = 3)
    (hfacet : ∀ q, f q ≠ 0 → NoPFacet P q)
    (hcolumn : ∀ q, rank q = 3 → NoPFacet P q →
      -W q ≤ upperBoundary (mixedWeight k φ) q ∧
        upperBoundary (mixedWeight k φ) q ≤ W q) :
    (∑ m : Mask, mixedWeight k φ m * lowerBoundary f m) ≤ fillingCost W f := by
  rw [lower_boundary_pairing]
  unfold fillingCost
  apply Finset.sum_le_sum
  intro q _
  by_cases hz : f q = 0
  · simp only [hz, zero_mul, ite_true, le_refl]
  · have hc := hcolumn q (hrank q hz) (hfacet q hz)
    simp only [if_neg hz]
    rcases hf q with h | h | h
    · rw [h, neg_one_mul]
      omega
    · exact False.elim (hz h)
    · rw [h, one_mul]
      exact hc.2

/-- The occupied pair cycle on core axes 0 through 6. -/
def heptagonPairs (m : Mask) : ℤ :=
  if m.val = 3 ∨ m.val = 6 ∨ m.val = 12 ∨ m.val = 24 ∨
      m.val = 48 ∨ m.val = 96 ∨ m.val = 65 then 1 else 0

/-- Distance to the negative units `(1,7)` and `(2,8)` on actual mixed rows.
The extension outside those rows is immaterial. -/
def heptagonPotential (m : Mask) : ℤ :=
  if m.val = 129 ∨ m.val = 264 then 2 else
    if m.val = 130 ∨ m.val = 260 then 0 else 1

/-- The specified fifteen signed contact triangles. -/
def heptagonContacts (m : Mask) : ℤ :=
  if m.val = 7 ∨ m.val = 13 ∨ m.val = 14 ∨ m.val = 26 ∨
      m.val = 28 ∨ m.val = 49 ∨ m.val = 50 ∨ m.val = 56 ∨
      m.val = 67 ∨ m.val = 73 ∨ m.val = 97 ∨ m.val = 98 ∨
      m.val = 104 ∨ m.val = 131 ∨ m.val = 262 then 1 else 0

/-- The residual chart, including its two pure pair entries. -/
def heptagonResidual (m : Mask) : ℤ :=
  if m.val = 129 ∨ m.val = 258 ∨ m.val = 20 then 1 else
    if m.val = 17 ∨ m.val = 130 ∨ m.val = 260 then -1 else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private theorem rank_three_sorted (q : Mask) (hq : rank q = 3) :
    ∃ i j l : Fin 9, i < j ∧ j < l ∧ q = tripleMask i j l := by
  revert hq
  fin_cases q <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem heptagon_two_core_difference_bound (i : Fin 9) : ∀ j l : Fin 9,
    i < j → j < l → j.val < 7 → 7 ≤ l.val →
    NoPFacet heptagonPairs (tripleMask i j l) →
    -1 ≤ heptagonPotential (pairMask j l) - heptagonPotential (pairMask i l) ∧
      heptagonPotential (pairMask j l) - heptagonPotential (pairMask i l) ≤ 1 := by
  fin_cases i <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem heptagon_one_core_difference_bound (i : Fin 9) : ∀ j l : Fin 9,
    i < j → j < l → i.val < 7 → 7 ≤ j.val →
    NoPFacet heptagonPairs (tripleMask i j l) →
    -1 ≤ heptagonPotential (pairMask i j) - heptagonPotential (pairMask i l) ∧
      heptagonPotential (pairMask i j) - heptagonPotential (pairMask i l) ≤ 1 := by
  fin_cases i <;> decide

private theorem heptagon_column_bound : ∀ q : Mask, rank q = 3 →
    NoPFacet heptagonPairs q →
    -1 ≤ upperBoundary (mixedWeight 7 heptagonPotential) q ∧
      upperBoundary (mixedWeight 7 heptagonPotential) q ≤ 1 := by
  intro q hq hn
  obtain ⟨i, j, l, hij, hjl, rfl⟩ := rank_three_sorted q hq
  by_cases hl : l.val < 7
  · rw [mixed_column_pure 7 heptagonPotential i j l hij hjl (Or.inl hl)]
    decide
  by_cases hi : 7 ≤ i.val
  · rw [mixed_column_pure 7 heptagonPotential i j l hij hjl (Or.inr hi)]
    decide
  by_cases hj : j.val < 7
  · rw [mixed_column_two_core 7 heptagonPotential i j l hij hjl hj (by omega)]
    exact heptagon_two_core_difference_bound i j l hij hjl hj (by omega) hn
  · rw [mixed_column_one_core 7 heptagonPotential i j l hij hjl (by omega) (by omega)]
    exact heptagon_one_core_difference_bound i j l hij hjl (by omega) (by omega) hn

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- The mixed residual is the negative actual boundary of the contacts. -/
private theorem heptagon_contact_residual : ∀ m : Mask, MixedRow 7 m →
    heptagonResidual m = -lowerBoundary heptagonContacts m := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- Two positive units have potential 2 and 1; both negative units have 0. -/
private theorem heptagon_pairing :
    (∑ m : Mask, mixedWeight 7 heptagonPotential m * heptagonResidual m) = 3 := by
  decide

/-- Any ternary rank-three filling without a P facet realizing this actual
mixed boundary needs at least three selected triangles. Pure boundary
equations may impose further restrictions and are not assumed here. -/
private theorem heptagon_filling_lower_bound (f : Mask → ℤ) (hf : Ternary f)
    (hrank : ∀ q, f q ≠ 0 → rank q = 3)
    (hfacet : ∀ q, f q ≠ 0 → NoPFacet heptagonPairs q)
    (hboundary : ∀ m, MixedRow 7 m → lowerBoundary f m = heptagonResidual m) :
    3 ≤ fillingCost (fun _ => 1) f := by
  have hb := weighted_mixed_potential_bound 7 heptagonPotential heptagonPairs
    (fun _ => 1) f hf hrank hfacet heptagon_column_bound
  have he : (∑ m : Mask, mixedWeight 7 heptagonPotential m * lowerBoundary f m) =
      ∑ m : Mask, mixedWeight 7 heptagonPotential m * heptagonResidual m := by
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : MixedRow 7 m
    · rw [hboundary m hm]
    · simp only [mixedWeight, if_neg hm, zero_mul]
  rw [he, heptagon_pairing] at hb
  exact hb

/-- A ternary rank-three filling with no occupied heptagon pair facet cancels
the specified contacts on every mixed row at a cost of at most two. -/
def claim : Prop :=
  ∃ f : Mask → ℤ, Ternary f ∧
    (∀ q, f q ≠ 0 → rank q = 3) ∧
    (∀ q, f q ≠ 0 → NoPFacet heptagonPairs q) ∧
    (∀ m, MixedRow 7 m →
      lowerBoundary f m + lowerBoundary heptagonContacts m = 0) ∧
    fillingCost (fun _ => 1) f ≤ 2

/-- The specified contact chart admits no ternary rank-three filling with no
occupied heptagon pair facet, mixed residual canceled, and cost at most two. -/
theorem heptagon_two_triangle_obstruction : ¬ claim := by
  rintro ⟨f, hf, hrank, hfacet, hboundary, hcost⟩
  have hb : ∀ m, MixedRow 7 m → lowerBoundary f m = heptagonResidual m := by
    intro m hm
    have h := hboundary m hm
    rw [heptagon_contact_residual m hm]
    omega
  have h := heptagon_filling_lower_bound f hf hrank hfacet hb
  omega

end Q9MixedPotential
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang
