/- GID: D5/S3/Combinatorics/Games/MakiLeastSubtractionRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Games/MakiLeastSubtractionRefutation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Games/MakiLeastSubtractionRefutation.claim; result=D5/S3/Combinatorics/Games/MakiLeastSubtractionRefutation.result; claim=D5/S3/Combinatorics/Games/MakiLeastSubtractionRefutation.claim
   digest: A period-five single-heap game refutes the proposed necessary condition for least subtraction sets. -/
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Fin.Basic

namespace D5.S3.Combinatorics.Games.MakiLeastSubtractionRefutation

/-- Maki's Theorem 2.1 describes the non-P positions as the legal sums of a P-position
and a move, on the entire board. A subtraction set excludes the zero vector. -/
private def realizes {d : ℕ} (W S : Set (Fin d → ℕ)) : Prop :=
  0 ∉ S ∧ ∀ x, x ∉ W ↔ ∃ w ∈ W, ∃ s ∈ S, x = w + s

/-- Legal differences of P-positions are forbidden as moves. The equality avoids
componentwise truncated subtraction when a move would leave the board. -/
private def allowed {d : ℕ} (W : Set (Fin d → ℕ)) : Set (Fin d → ℕ) :=
  {m | ¬ ∃ a ∈ W, ∃ b ∈ W, a = b + m}

/-- Conjecture 4.2 of arXiv:2612.03786v1, with P-positions characterized by Theorem 2.1. -/
def claim : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (W S : Set (Fin d → ℕ)),
    realizes W S →
    (∀ U, realizes W U → S ⊆ U) →
    {w | w ∈ W ∧ ∃ s ∈ S, ∃ m ∈ allowed W, s = w + m} = {0}

private def heap (n : ℕ) : Fin 1 → ℕ := fun _ => n

private def positions : Set (Fin 1 → ℕ) := {x | x 0 % 5 ≤ 1}

private def moves : Set (Fin 1 → ℕ) := {s | s 0 = 2 ∨ s 0 = 3}

private theorem heap_ext {x y : Fin 1 → ℕ} (h : x 0 = y 0) : x = y := by
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  simpa only [hi] using h

private theorem moves_realize : realizes positions moves := by
  refine ⟨by simp [moves], ?_⟩
  intro x
  constructor
  · intro hx
    change ¬ x 0 % 5 ≤ 1 at hx
    have cover (s : ℕ) (hs : heap s ∈ moves) (hp : (x 0 - s) % 5 ≤ 1)
        (hle : s ≤ x 0) : ∃ w ∈ positions, ∃ m ∈ moves, x = w + m := by
      refine ⟨heap (x 0 - s), hp, heap s, hs, heap_ext ?_⟩
      change x 0 = x 0 - s + s
      omega
    by_cases h4 : x 0 % 5 = 4
    · exact cover 3 (Or.inr rfl) (by omega) (by omega)
    · exact cover 2 (Or.inl rfl) (by omega) (by omega)
  · rintro ⟨w, hw, s, hs, h⟩ hx
    change w 0 % 5 ≤ 1 at hw
    change s 0 = 2 ∨ s 0 = 3 at hs
    change x 0 % 5 ≤ 1 at hx
    have hsum : x 0 = w 0 + s 0 := congrFun h 0
    omega

private theorem move_forbidden {U : Set (Fin 1 → ℕ)} (hU : realizes positions U)
    {s : Fin 1 → ℕ} (hs : s ∈ U) {a b : ℕ}
    (ha : heap a ∈ positions) (hb : heap b ∈ positions) (h : a = b + s 0) : False := by
  exact (hU.2 (heap a)).2 ⟨heap b, hb, s, hs, heap_ext h⟩ ha

private theorem moves_least (U : Set (Fin 1 → ℕ)) (hU : realizes positions U) :
    moves ⊆ U := by
  intro m hm
  change m 0 = 2 ∨ m 0 = 3 at hm
  have force (x : ℕ) (hx : heap x ∉ positions) :
      ∃ w ∈ positions, ∃ s ∈ U, x = w 0 + s 0 := by
    obtain ⟨w, hw, s, hs, eq⟩ := (hU.2 (heap x)).1 hx
    exact ⟨w, hw, s, hs, congrFun eq 0⟩
  have remaining {w s : Fin 1 → ℕ} (hw : w ∈ positions) (hs : s ∈ U)
      {x : ℕ} (hx : x ≤ 4) (eq : x = w 0 + s 0) : w 0 ≤ 1 ∧ s 0 ≠ 0 := by
    change w 0 % 5 ≤ 1 at hw
    refine ⟨by omega, ?_⟩
    intro hz
    have hs0 : s = 0 := heap_ext hz
    exact hU.1 (hs0 ▸ hs)
  rcases hm with hm | hm
  · obtain ⟨w, hw, s, hs, eq⟩ := force 2 (by simp [positions, heap])
    have h := remaining hw hs (by decide) eq
    have h1 : s 0 ≠ 1 := fun h1 => move_forbidden hU hs
      (a := 1) (b := 0) (by simp [positions, heap]) (by simp [positions, heap]) (by omega)
    exact heap_ext (x := s) (y := m) (by omega) ▸ hs
  · obtain ⟨w, hw, s, hs, eq⟩ := force 4 (by simp [positions, heap])
    have h := remaining hw hs (by decide) eq
    have h4 : s 0 ≠ 4 := fun h4 => move_forbidden hU hs
      (a := 5) (b := 1) (by simp [positions, heap]) (by simp [positions, heap]) (by omega)
    exact heap_ext (x := s) (y := m) (by omega) ▸ hs

private theorem two_allowed : heap 2 ∈ allowed positions := by
  rintro ⟨a, ha, b, hb, h⟩
  change a 0 % 5 ≤ 1 at ha
  change b 0 % 5 ≤ 1 at hb
  have hsum : a 0 = b 0 + 2 := congrFun h 0
  omega

/-- The two moves are forced at heaps two and four, while the move three is
also the sum of the P-position one and the allowed move two. -/
theorem result : ¬ claim := by
  intro conjecture
  have conclusion := conjecture 1 (by decide) positions moves moves_realize moves_least
  have h : heap 1 ∈ {w | w ∈ positions ∧ ∃ s ∈ moves, ∃ m ∈ allowed positions, s = w + m} :=
    ⟨by simp [positions, heap], heap 3, Or.inr rfl, heap 2, two_allowed, rfl⟩
  rw [conclusion] at h
  have eq : heap 1 = 0 := h
  exact Nat.one_ne_zero (congrFun eq 0)

end D5.S3.Combinatorics.Games.MakiLeastSubtractionRefutation
