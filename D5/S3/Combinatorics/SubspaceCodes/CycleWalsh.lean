/- GID: D5/S3/Combinatorics/SubspaceCodes/CycleWalsh
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SubspaceCodes/CycleWalsh
   mirror-E: none(waiver:symbolic-finite-cycle-walsh-readout)
   anchors: []
   utility: none
   digest: Cubic Eulerian endpoint matching complements and finite Fisher port matching from exact cycle-space readout. -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

open scoped BigOperators Classical
namespace D5.S3.Combinatorics.SubspaceCodes.CycleWalsh

/-- At an integral lattice endpoint with spacing at least two, a single
    shifted absolute readout differs from the first moment exactly at the endpoint. -/
theorem endpointAbs (x low : ℤ) (h : x = low ∨ low + 2 ≤ x) :
    |x - low - 1| = x - low - 1 + 2 * (if x = low then 1 else 0) := by
  rcases h with rfl | h
  · norm_num
  · have hp : 0 ≤ x - low - 1 := by omega
    have hne : x ≠ low := by omega
    simp [abs_of_nonneg hp, hne]

theorem endpointAbsSum {α : Type*} (codes : Finset α) (x : α → ℤ) (low : ℤ)
    (h : ∀ a ∈ codes, x a = low ∨ low + 2 ≤ x a) :
    (∑ a ∈ codes, |x a - low - 1|) =
    (∑ a ∈ codes, (x a - low - 1)) + 2 * ∑ a ∈ codes, (if x a = low then 1 else 0) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun a ha => endpointAbs _ _ (h a ha))

section
variable {E V : Type*} [DecidableEq E] [DecidableEq V] [Fintype V]

def degree (s : Finset E) (f : E → V) (v : V) : ℕ :=
  (s.filter (fun e => f e = v)).card

omit [DecidableEq E] in
theorem degreeSum (s : Finset E) (f : E → V) :
    ∑ v : V, degree s f v = s.card := by
  classical
  simp only [degree, Finset.card_eq_sum_ones]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

theorem evenDegree_at_most_two {d : ℕ} (hd : d ≤ 3) (he : Even d) : d ≤ 2 := by
  rcases he with ⟨k,hk⟩
  omega

omit [DecidableEq E] [Fintype V] in
theorem degOfSsubset {s g : Finset E} (hs : s ⊆ g) (f : E → V) (v : V) :
    degree s f v ≤ degree g f v :=
  Finset.card_le_card (Finset.filter_subset_filter _ hs)

omit [Fintype V] in
theorem degreeComplement {s g : Finset E} (hs : s ⊆ g) (f : E → V) (v : V) :
    degree (g \ s) f v + degree s f v = degree g f v := by
  unfold degree
  have hf : (g \ s).filter (fun e => f e = v) =
      g.filter (fun e => f e = v) \ s.filter (fun e => f e = v) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [hf]
  exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter _ hs)

omit [DecidableEq E] in
theorem allTwo_iff_card {s g : Finset E} (hs : s ⊆ g) (f : E → V)
    (hg : ∀ v, degree g f v = 3) (he : ∀ v, Even (degree s f v)) :
    (∀ v, degree s f v = 2) ↔ s.card = 2 * Fintype.card V := by
  have hle : ∀ v, degree s f v ≤ 2 := by
    intro v
    have h := degOfSsubset hs f v
    rw [hg v] at h
    exact evenDegree_at_most_two h (he v)
  rw [← degreeSum s f]
  have c : (∑ _v : V, (2 : ℕ)) = 2 * Fintype.card V := by simp [mul_comm]
  rw [← c]
  constructor
  · intro h
    exact Finset.sum_congr rfl (fun v _ => h v)
  · intro h
    exact fun v => ((Finset.sum_eq_sum_iff_of_le (fun w _ => hle w)).mp h) v (Finset.mem_univ v)

def oneFactor (s : Finset E) (left right : E → V) : Prop :=
  (∀ v, degree s left v = 1) ∧ (∀ v, degree s right v = 1)

/-- A maximum Eulerian subgraph of a cubic bipartite graph is the
    complement of a perfect matching, without making an existence assumption. -/
theorem cubicEndpoint_iff_oneFactor {s g : Finset E} (hs : s ⊆ g) (left right : E → V)
    (hl : ∀ v, degree g left v = 3) (hr : ∀ v, degree g right v = 3)
    (el : ∀ v, Even (degree s left v)) (er : ∀ v, Even (degree s right v)) :
    s.card = 2 * Fintype.card V ↔ oneFactor (g \ s) left right := by
  rw [← allTwo_iff_card hs right hr er, oneFactor]
  constructor
  · intro h
    have hcard := (allTwo_iff_card hs right hr er).mp h
    have hleft := (allTwo_iff_card hs left hl el).mpr hcard
    refine ⟨fun v => ?_, fun v => ?_⟩
    · have t := degreeComplement hs left v
      rw [hleft, hl] at t
      omega
    · have t := degreeComplement hs right v
      rw [h, hr] at t
      omega
  · intro h v
    have t := degreeComplement hs right v
    rw [h.2 v, hr] at t
    omega

/-- A single raw integer first moment counts cubic matching complements in a supplied
    enumeration of Eulerian edge sets placed in the corresponding sign row. -/
theorem cubicOneReadout (g : Finset E) (codes : Finset (Finset E))
    (left right : E → V)
    (hl : ∀ v, degree g left v = 3) (hr : ∀ v, degree g right v = 3)
    (hC : ∀ s ∈ codes, s ⊆ g ∧ (∀ v, Even (degree s left v)) ∧
      (∀ v, Even (degree s right v))) :
    let n : ℤ := Fintype.card V
    let score := fun s : Finset E => n * 3 - 2 * (s.card : ℤ)
    (∑ s ∈ codes, |score s + n - 1|) =
      (∑ s ∈ codes, (score s + n - 1)) +
      2 * ∑ s ∈ codes, (if oneFactor (g \ s) left right then (1 : ℤ) else 0) := by
  classical
  dsimp
  let n : ℤ := Fintype.card V
  let score := fun s : Finset E => n * 3 - 2 * (s.card : ℤ)
  change (∑ s ∈ codes, |score s + n - 1|) = _
  have hcard (s : Finset E) (hs : s ∈ codes) : s.card ≤ 2 * Fintype.card V := by
    have hh := hC s hs
    rw [← degreeSum s left]
    calc
      (∑ v : V, degree s left v) ≤ ∑ _v : V, (2 : ℕ) := Finset.sum_le_sum
        (fun v _ => by
          have h := degOfSsubset hh.1 left v
          rw [hl v] at h
          exact evenDegree_at_most_two h (hh.2.1 v))
      _ = _ := by simp [mul_comm]
  have hspec : ∀ s ∈ codes, score s = -n ∨ -n + 2 ≤ score s := by
    intro s hs
    have hh := hcard s hs
    dsimp [score,n]
    omega
  have hiff : ∀ s ∈ codes, score s = -n ↔ oneFactor (g \ s) left right := by
    intro s hs
    have hh := hC s hs
    rw [← cubicEndpoint_iff_oneFactor hh.1 left right hl hr hh.2.1 hh.2.2]
    dsimp [score,n]
    omega
  simpa only [sub_neg_eq_add] using
    (calc
      (∑ s ∈ codes, |score s - (-n) - 1|) =
          (∑ s ∈ codes, (score s - (-n) - 1)) +
          2 * ∑ s ∈ codes, (if score s = -n then 1 else 0) :=
        endpointAbsSum _ _ _ hspec
      _ = _ := by
        have hsum : (∑ s ∈ codes, (if score s = -n then (1 : ℤ) else 0)) =
            ∑ s ∈ codes, (if oneFactor (g \ s) left right then 1 else 0) :=
          Finset.sum_congr rfl (fun s hs => by
            by_cases t : score s = -n
            · simp [t, (hiff s hs).mp t]
            · have u : ¬ oneFactor (g \ s) left right := fun hh => t ((hiff s hs).mpr hh)
              simp [t, u])
        rw [hsum]
        simp only [sub_neg_eq_add, score, n])

/-- A port of a cubic Fisher gadget is uncovered by external edges iff
    it belongs to its uniquely selected internal pair. Fin 3 names the missing
    port of the pair; none names the empty matching. -/
def portPair : Option (Fin 3) → Fin 3 → Bool
  | none, _ => false
  | some missing, i => decide (missing ≠ i)

theorem portPair_unique (a b c : Bool)
    (h : (a.toNat + b.toNat + c.toNat) % 2 = 0) :
    ∃! p, portPair p 0 = a ∧ portPair p 1 = b ∧ portPair p 2 = c := by
  unfold ExistsUnique
  cases a <;> cases b <;> cases c <;> simp at h <;> decide


end
end D5.S3.Combinatorics.SubspaceCodes.CycleWalsh
