/- GID: D5/S3/Combinatorics/Graph/Distances/BiroTriangleChainRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/BiroTriangleChainRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/Distances/BiroTriangleChainRefutation.claim; result=D5/S3/Combinatorics/Graph/Distances/BiroTriangleChainRefutation.result; claim=D5/S3/Combinatorics/Graph/Distances/BiroTriangleChainRefutation.claim
   digest: A one-way triangle chain refutes the mixed-orientation criterion for finite strong metric dimension. -/

import D5.S3.Combinatorics.Graph.WellCoveredPowerCliqueProduct
import Mathlib.Combinatorics.SimpleGraph.Metric

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.BiroTriangleChainRefutation

open SimpleGraph

/-- A ray whose every finite segment has length equal to graph distance. -/
private def IsGeodesicRay {V : Type} (G : SimpleGraph V) (r : ℕ → V) : Prop :=
  ∀ i j : ℕ, i ≤ j → G.dist (r i) (r j) = j - i

/-- A geodesic W-ray traverses the given edge in the indicated order. -/
private def Traverses {V : Type} (G : SimpleGraph V) (W : Finset V) (u v : V) : Prop :=
  ∃ r : ℕ → V, r 0 ∈ W ∧ IsGeodesicRay G r ∧ ∃ i, r i = u ∧ r (i + 1) = v

/-- Definition 5.1: an edge is passable unless rays force its reverse orientation. -/
private def Passable {V : Type} (G : SimpleGraph V) (W : Finset V) (u v : V) : Prop :=
  G.Adj u v ∧ ¬ (Traverses G W v u ∧ ¬ Traverses G W u v)

/-- A finite simple path respecting the mixed orientation. -/
private def OrientedPath {V : Type} (G : SimpleGraph V) (W : Finset V) (u v : V) : Prop :=
  ∃ (n : ℕ) (f : Fin (n + 1) → V),
    Function.Injective f ∧ f 0 = u ∧ f (Fin.last n) = v ∧
      ∀ i : Fin n, Passable G W (f i.castSucc) (f i.succ)

/-- Definition 5.2: every pair is comparable by a path in the mixed orientation. -/
private def NoBadPair {V : Type} (G : SimpleGraph V) (W : Finset V) : Prop :=
  ∀ u v : V, u ≠ v → OrientedPath G W u v ∨ OrientedPath G W v u

/-- Section 1.1: a shortest path to the landmark contains the other vertex. -/
private def StronglyResolves {V : Type} (G : SimpleGraph V) (s u v : V) : Prop :=
  (∃ p : G.Walk u s, p.IsPath ∧ p.length = G.dist u s ∧ v ∈ p.support) ∨
  (∃ p : G.Walk v s, p.IsPath ∧ p.length = G.dist v s ∧ u ∈ p.support)

private def HasFiniteStrongDimension {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ S : Finset V, ∀ u v : V, u ≠ v → ∃ s ∈ S, StronglyResolves G s u v

/-- Question 5.4, with the standing connectedness and local finiteness assumptions. -/
def claim : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), G.Connected →
    (∀ v, (G.neighborSet v).Finite) →
    (∀ W : Finset V, NoBadPair G W) → HasFiniteStrongDimension G

/-- Label x_i by 2i and y_i by 2i+1. -/
private def triangleChain : SimpleGraph ℕ where
  Adj a b := a + 1 = b ∨ b + 1 = a ∨
    (a % 2 = 0 ∧ a + 2 = b) ∨ (b % 2 = 0 ∧ b + 2 = a)
  symm := by
    constructor
    intro a b h
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  loopless := by
    constructor
    intro a h
    change a + 1 = a ∨ a + 1 = a ∨
      (a % 2 = 0 ∧ a + 2 = a) ∨ (a % 2 = 0 ∧ a + 2 = a) at h
    omega

private theorem successive_adj (a : ℕ) : triangleChain.Adj a (a + 1) :=
  Or.inl rfl

private theorem chain_locallyFinite (a : ℕ) : (triangleChain.neighborSet a).Finite := by
  apply (Set.finite_Iic (a + 2)).subset
  intro b hb
  change b ≤ a + 2
  change a + 1 = b ∨ b + 1 = a ∨
    (a % 2 = 0 ∧ a + 2 = b) ∨ (b % 2 = 0 ∧ b + 2 = a) at hb
  omega

private def distanceValue (a b : ℕ) : ℕ :=
  if a = b then 0 else (max a b + 1) / 2 - min a b / 2

private theorem value_self (a : ℕ) : distanceValue a a = 0 := by
  simp [distanceValue]

private theorem value_comm (a b : ℕ) : distanceValue a b = distanceValue b a := by
  by_cases h : a = b
  · subst b
    rfl
  · simp [distanceValue, h, Ne.symm h, max_comm, min_comm]

private theorem value_of_lt {a b : ℕ} (h : a < b) :
    distanceValue a b = (b + 1) / 2 - a / 2 := by
  simp [distanceValue, h.ne, max_eq_right h.le, min_eq_left h.le]

private theorem value_triangle (a b c : ℕ) :
    distanceValue a c ≤ distanceValue a b + distanceValue b c := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · rcases lt_trichotomy b c with hbc | rfl | hbc
    · rw [value_of_lt hab, value_of_lt hbc, value_of_lt (hab.trans hbc)]
      omega
    · rw [value_self]
      omega
    · rcases lt_trichotomy a c with hac | rfl | hac
      · rw [value_of_lt hac, value_of_lt hab, value_comm b c, value_of_lt hbc]
        omega
      · rw [value_self]
        omega
      · rw [value_comm a c, value_of_lt hac, value_of_lt hab, value_comm b c, value_of_lt hbc]
        omega
  · rw [value_self]
    omega
  · rcases lt_trichotomy b c with hbc | rfl | hbc
    · rcases lt_trichotomy a c with hac | rfl | hac
      · rw [value_of_lt hac, value_comm a b, value_of_lt hab, value_of_lt hbc]
        omega
      · rw [value_self]
        omega
      · rw [value_comm a c, value_of_lt hac, value_comm a b, value_of_lt hab, value_of_lt hbc]
        omega
    · rw [value_self]
      omega
    · rw [value_comm a c, value_of_lt (hbc.trans hab),
        value_comm a b, value_of_lt hab, value_comm b c, value_of_lt hbc]
      omega

private theorem value_adj {a b : ℕ} (h : triangleChain.Adj a b) : distanceValue a b = 1 := by
  change a + 1 = b ∨ b + 1 = a ∨
    (a % 2 = 0 ∧ a + 2 = b) ∨ (b % 2 = 0 ∧ b + 2 = a) at h
  rcases h with h | h | h | h
  · rw [value_of_lt (show a < b by omega)]
    omega
  · rw [value_comm a b, value_of_lt (show b < a by omega)]
    omega
  · rw [value_of_lt (show a < b by omega)]
    omega
  · rw [value_comm a b, value_of_lt (show b < a by omega)]
    omega

/-- The frozen distance certificate supplies connectedness and the exact chain metric. -/
private theorem certifiedDistance :
    triangleChain.Connected ∧ ∀ a b, triangleChain.dist a b = distanceValue a b := by
  apply WellCoveredPowerCliqueProduct.distance_certificate
  · intro a b
    constructor
    · intro hz
      rcases lt_trichotomy a b with hab | he | hba
      · rw [value_of_lt hab] at hz
        omega
      · exact he
      · rw [value_comm, value_of_lt hba] at hz
        omega
    · rintro rfl
      exact value_self a
  · intro a b c hab
    have ht := value_triangle a b c
    have he := value_adj hab
    omega
  · intro a b h
    have hn : a ≠ b := by rintro rfl; exact h (value_self a)
    rcases lt_or_gt_of_ne hn with hab | hba
    · rw [value_of_lt hab]
      by_cases step : a % 2 = 0 ∧ a + 2 ≤ b
      · refine ⟨a + 2, Or.inr (Or.inr (Or.inl ⟨step.1, rfl⟩)), ?_⟩
        rcases lt_or_eq_of_le step.2 with hl | he
        · rw [value_of_lt hl]
          omega
        · rw [he, value_self]
          omega
      · refine ⟨a + 1, successive_adj a, ?_⟩
        rcases lt_or_eq_of_le (show a + 1 ≤ b by omega) with hl | he
        · rw [value_of_lt hl]
          omega
        · rw [he, value_self]
          omega
    · rw [value_comm a b, value_of_lt hba]
      by_cases step : a % 2 = 0 ∧ b + 2 ≤ a
      · refine ⟨a - 2, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)), ?_⟩
        rcases lt_or_eq_of_le (show b ≤ a - 2 by omega) with hl | he
        · rw [value_comm (a - 2) b, value_of_lt hl]
          omega
        · rw [← he, value_self]
          omega
      · refine ⟨a - 1, Or.inr (Or.inl (by omega)), ?_⟩
        rcases lt_or_eq_of_le (show b ≤ a - 1 by omega) with hl | he
        · rw [value_comm (a - 1) b, value_of_lt hl]
          omega
        · rw [← he, value_self]
          omega

private theorem value_le_max (a b : ℕ) : distanceValue a b ≤ max a b := by
  unfold distanceValue
  split <;> omega

/-- Every geodesic ray reaches labels above each prescribed bound arbitrarily late.
The distance from its initial vertex grows with the index. -/
private theorem ray_large {r : ℕ → ℕ} (hr : IsGeodesicRay triangleChain r) (B k : ℕ) :
    ∃ j, k < j ∧ B < r j := by
  let j := k + B + r 0 + 1
  refine ⟨j, by dsimp [j]; omega, ?_⟩
  have h := hr 0 j (Nat.zero_le j)
  rw [certifiedDistance.2] at h
  have hbound := value_le_max (r 0) (r j)
  simp only [Nat.sub_zero] at h
  by_contra! hle
  have hm : max (r 0) (r j) ≤ r 0 + B := max_le (by omega) (by omega)
  have hj : j = k + B + r 0 + 1 := rfl
  omega

/-- No geodesic ray traverses a triangle-chain edge from a larger to a smaller label. -/
private theorem ray_no_decrease {r : ℕ → ℕ} (hr : IsGeodesicRay triangleChain r) (i : ℕ) :
    ¬ r (i + 1) < r i := by
  intro hrev
  obtain ⟨j, hij, hlarge⟩ := ray_large hr (r i) (i + 1)
  have hlarge' : r (i + 1) < r j := hrev.trans hlarge
  have h1 := hr i j (by omega)
  have h2 := hr (i + 1) j (by omega)
  rw [certifiedDistance.2, value_of_lt hlarge] at h1
  rw [certifiedDistance.2, value_of_lt hlarge'] at h2
  omega

private theorem consecutive_passable (W : Finset ℕ) (a : ℕ) :
    Passable triangleChain W a (a + 1) := by
  refine ⟨successive_adj a, ?_⟩
  rintro ⟨⟨r, _, hr, i, hi, hi'⟩, _⟩
  apply ray_no_decrease hr i
  omega

private theorem increasing_path (W : Finset ℕ) {a b : ℕ} (hab : a ≤ b) :
    OrientedPath triangleChain W a b := by
  refine ⟨b - a, fun i => a + i.val, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    dsimp at hij
    omega
  · simp
  · simp
    omega
  · intro i
    exact consecutive_passable W (a + i.val)

private theorem no_bad_pair (W : Finset ℕ) : NoBadPair triangleChain W := by
  intro a b _
  rcases le_total a b with hab | hba
  · exact Or.inl (increasing_path W hab)
  · exact Or.inr (increasing_path W hba)

private theorem strong_resolves_distinct {s u v : ℕ} (huv : u ≠ v)
    (hs : StronglyResolves triangleChain s u v) :
    triangleChain.dist u s ≠ triangleChain.dist v s := by
  have hd := certifiedDistance.1.pos_dist_of_ne huv
  intro heq
  rcases hs with ⟨p, _, hp, hmem⟩ | ⟨p, _, hp, hmem⟩
  · have hsplit := congrArg Walk.length (p.take_spec hmem)
    rw [Walk.length_append, hp] at hsplit
    have h1 := dist_le (p.takeUntil v hmem)
    have h2 := dist_le (p.dropUntil v hmem)
    omega
  · have hsplit := congrArg Walk.length (p.take_spec hmem)
    rw [Walk.length_append, hp] at hsplit
    have h1 := dist_le (p.takeUntil u hmem)
    have h2 := dist_le (p.dropUntil u hmem)
    rw [SimpleGraph.dist_comm (G := triangleChain) (u := v) (v := u)] at h1
    omega

private theorem no_finite_strong_dimension : ¬ HasFiniteStrongDimension triangleChain := by
  classical
  rintro ⟨S, hS⟩
  let n := S.sup id
  let u := 2 * n + 1
  let v := 2 * n + 2
  have huv : u ≠ v := by dsimp [u, v]; omega
  obtain ⟨s, hs, hsr⟩ := hS u v huv
  have hsle : s ≤ n := Finset.le_sup (f := id) hs
  have hsu : s < u := by dsimp [u]; omega
  have hsv : s < v := by dsimp [v]; omega
  apply strong_resolves_distinct huv hsr
  rw [SimpleGraph.dist_comm (G := triangleChain) (u := u) (v := s),
    SimpleGraph.dist_comm (G := triangleChain) (u := v) (v := s), certifiedDistance.2, certifiedDistance.2,
    value_of_lt hsu, value_of_lt hsv]
  dsimp [u, v]
  omega

/-- Question 5.4 has a negative answer, already for a connected locally finite
infinite graph with vertex set ℕ. -/
theorem result : ¬ claim := by
  intro h
  exact no_finite_strong_dimension
    (h ℕ triangleChain certifiedDistance.1 chain_locallyFinite no_bad_pair)

end D5.S3.Combinatorics.Graph.Distances.BiroTriangleChainRefutation
