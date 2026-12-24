/- GID: D5/S3/Combinatorics/NonBacktracking/Tricyclic/SmallOrders
   generality: E
   mirror-B: D5/B/S3/Combinatorics/NonBacktracking/Tricyclic/SmallOrders
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphBounds.dartKemeny_small_optimum; instance=D5/S3/Combinatorics/NonBacktracking/Tricyclic/SmallOrders.small_optimum
   digest: Exact small-order maxima with their normalized length tuples. -/

import D5.S3.Combinatorics.NonBacktracking.Tricyclic.Nonhub

/-! The translated bound leaves only zero or one unit of excess to compare at the small orders. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.NonBacktracking.Tricyclic

open scoped BigOperators

/-- Here `k = 0` is order four and `k = 5` is order nine. -/
def smallCore (k : Fin 6) : Core := (![14, 9, 7, 8, 8, 6] : Fin 6 → Core) k

def smallLengths (k : Fin 6) : List ℕ :=
  (![ [1, 1, 1, 1, 1, 1], [1, 2, 1, 2, 1], [3, 1, 1, 1, 2],
      [3, 1, 1, 2, 2], [4, 1, 1, 2, 2], [3, 1, 1, 3, 3] ] : Fin 6 → List ℕ) k

def smallNumerator (k : Fin 6) : ℚ :=
  (![139, 2846 / 15, 793 / 3, 1857 / 5, 2352 / 5, 622] : Fin 6 → ℚ) k

def smallMaximum (k : Fin 6) : ℚ :=
  smallNumerator k / (2 * (k.val + 6 : ℕ)) - 1 / 2

def smallWitness (k : Fin 6) (e : Edge (smallCore k)) : ℕ :=
  (smallLengths k)[e.val]?.getD 0

theorem smallWitness_spec (k : Fin 6) :
    (∀ e, base (smallCore k) e ≤ smallWitness k e) ∧
      total (smallCore k) (smallWitness k) = k.val + 6 ∧
      lengthValue (smallCore k) (smallWitness k) = smallNumerator k ∧
      List.ofFn (smallWitness k) = smallLengths k := by
  fin_cases k <;> decide +kernel

private def unitIncrement (c : Core) (i : Edge c) (e : Edge c) : ℕ :=
  base c e + if e = i then 1 else 0

private def smallCase (k : Fin 6) (c : Core) : Prop :=
  let m := k.val + 6
  let s := baseTotal c
  let target := smallNumerator k
  s > m ∨
  (c ≠ hub ∧ translatedUpper c m < target) ∨
  (s = m ∧ lengthValue c (base c) ≤ target ∧
    (lengthValue c (base c) = target → c = smallCore k ∧ List.ofFn (base c) = smallLengths k)) ∨
  (s + 1 = m ∧ ∀ i : Edge c, lengthValue c (unitIncrement c i) ≤ target ∧
    (lengthValue c (unitIncrement c i) = target →
      c = smallCore k ∧ List.ofFn (unitIncrement c i) = smallLengths k))

set_option maxRecDepth 10000 in
private theorem smallCase_checked (k : Fin 6) (c : Core) : smallCase k c := by
  unfold smallCase
  fin_cases k <;> fin_cases c <;> decide +kernel

private theorem one_excess (c : Core) (x : Edge c → ℕ) (hx : ∀ e, base c e ≤ x e)
    (h : total c x = baseTotal c + 1) : ∃ e, x = unitIncrement c e := by
  let y : Edge c → ℕ := fun e => x e - base c e
  have hxy (e : Edge c) : x e = base c e + y e := by
    dsimp [y]
    rw [Nat.add_comm, Nat.sub_add_cancel (hx e)]
  have hsum : (∑ e, y e) = 1 := by
    have hsplit : total c x = baseTotal c + ∑ e, y e := by
      change (∑ e : Edge c, x e) = (∑ e, base c e) + ∑ e, y e
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => hxy e
    omega
  have hpos : ∃ e, 0 < y e := by
    by_contra! hall
    have hz : (∑ e, y e) = 0 :=
      Finset.sum_eq_zero fun e _ => Nat.eq_zero_of_le_zero (hall e)
    omega
  obtain ⟨i, hi⟩ := hpos
  have hsingle (e : Edge c) : y e ≤ ∑ j, y j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
  refine ⟨i, funext fun e => ?_⟩
  rw [hxy e, unitIncrement]
  by_cases hei : e = i
  · subst e
    simp only [ite_true]
    have := hsingle i
    omega
  · simp only [ite_eq_right (fun h => (hei h).elim)]
    have hpair : y e + y i ≤ ∑ j, y j := by
      have hs : ({e, i} : Finset (Edge c)) ⊆ Finset.univ := Finset.subset_univ _
      simpa [Finset.sum_insert, hei] using
        (Finset.sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => Nat.zero_le (y j)))
    omega

theorem small_optimum (k : Fin 6) (c : Core) (x : Edge c → ℕ)
    (hx : ∀ e, base c e ≤ x e) (hm : total c x = k.val + 6) :
    lengthValue c x ≤ smallNumerator k ∧
      (lengthValue c x = smallNumerator k ↔ c = smallCore k ∧ List.ofFn x = smallLengths k) := by
  have hsum : baseTotal c ≤ total c x := by
    change (∑ e : Edge c, base c e) ≤ ∑ e, x e
    exact Finset.sum_le_sum fun e _ => hx e
  have forward : lengthValue c x ≤ smallNumerator k ∧
      (lengthValue c x = smallNumerator k → c = smallCore k ∧ List.ofFn x = smallLengths k) := by
    have hcase := smallCase_checked k c
    unfold smallCase at hcase
    rcases hcase with ht | ⟨hc, ht⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩
    · omega
    · have hupper := nonhub_translated_upper c hc x hx
      rw [hm] at hupper
      have hlt := lt_of_le_of_lt hupper ht
      exact ⟨hlt.le, fun he => (hlt.ne he).elim⟩
    · have htotal : (∑ i : Edge c, base c i) = ∑ i, x i := hs.trans hm.symm
      have heq : base c = x := funext fun e =>
        (Finset.sum_eq_sum_iff_of_le (fun i _ => hx i)).mp htotal e (Finset.mem_univ e)
      rwa [← heq]
    · obtain ⟨i, rfl⟩ := one_excess c x hx (hm.trans hs.symm)
      exact ht i
  refine ⟨forward.1, forward.2, ?_⟩
  rintro ⟨rfl, hl⟩
  have hcert := smallWitness_spec k
  have he : x = smallWitness k := List.ofFn_injective (hl.trans hcert.2.2.2.symm)
  rw [he]
  exact hcert.2.2.1

theorem smallMaximum_table (k : Fin 6) :
    smallMaximum k =
      (![133 / 12, 2741 / 210, 769 / 48, 302 / 15, 1151 / 50, 611 / 22] : Fin 6 → ℚ) k := by
  fin_cases k <;> decide +kernel

end D5.S3.Combinatorics.NonBacktracking.Tricyclic
