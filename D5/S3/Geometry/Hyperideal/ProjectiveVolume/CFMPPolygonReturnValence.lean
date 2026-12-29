/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPPolygonReturnValence
   mirror-E: none(waiver:polygon-flip-lifetime-crossing)
   anchors: []
   utility: none
   digest: A closed convex polygon flip layer has a temporary crossing owner of degree at most five. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPPolygonReturnValence

open scoped BigOperators

/-- Strict crossing in cyclic label order, excluding endpoints. -/
def crosses (u v i j : ℕ) : Bool :=
  decide ((u < i ∧ i < v ∧ v < j) ∨ (i < u ∧ u < j ∧ j < v))

def hit (u v i j : ℕ) : ℕ := if crosses u v i j then 1 else 0

/-- Four distinct vertices of an actual convex quadrilateral in cyclic order. -/
structure Quad where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  hab : a < b
  hbc : b < c
  hcd : c < d

/-- The two selected diagonal slots and the four transverse side slots. -/
def diagonal (q : Quad) (s : Fin 2) : ℕ × ℕ :=
  if s = 0 then (q.a,q.c) else (q.b,q.d)

def side (q : Quad) (s : Fin 4) : ℕ × ℕ :=
  if s = 0 then (q.a,q.b) else if s = 1 then (q.b,q.c)
  else if s = 2 then (q.c,q.d) else (q.a,q.d)

def diagonalHits (q : Quad) (i j : ℕ) : ℕ :=
  hit q.a q.c i j + hit q.b q.d i j

def sideHits (q : Quad) (i j : ℕ) : ℕ :=
  hit q.a q.b i j + hit q.b q.c i j + hit q.c q.d i j + hit q.a q.d i j

/-- Mark the event where the fixed reference diagonal is removed or born. -/
def returnHit (q : Quad) (i j : ℕ) : ℕ :=
  if (i = q.a ∧ j = q.c) ∨ (i = q.b ∧ j = q.d) then 1 else 0

set_option maxHeartbeats 1000000 in
/-- Cyclic quadrilateral crossing bound including the strict return event. -/
theorem local_crossing_budget (q : Quad) {i j : ℕ} (h : i < j) :
    sideHits q i j + 2 * returnHit q i j ≤ 2 * diagonalHits q i j := by
  have hab := q.hab
  have hbc := q.hbc
  have hcd := q.hcd
  simp only [sideHits, diagonalHits, returnHit, hit, crosses, decide_eq_true_eq]
  repeat' first | omega | split

private theorem diag_sum (q : Quad) (i j : ℕ) :
    (∑ s : Fin 2, hit (diagonal q s).1 (diagonal q s).2 i j) = diagonalHits q i j := by
  simp [Fin.sum_univ_succ, diagonal, diagonalHits]

private theorem side_sum (q : Quad) (i j : ℕ) :
    (∑ s : Fin 4, hit (side q s).1 (side q s).2 i j) = sideHits q i j := by
  simp [Fin.sum_univ_succ, side, sideHits, Nat.add_assoc]

/-- A finite flip ledger keeps individual lifetime owners, not merely their endpoint pair. -/
structure Ledger (m n : ℕ) where
  quad : Fin m → Quad
  endpoints : Fin n → ℕ × ℕ
  diagOwner : Fin m → Fin 2 → Fin n
  sideOwner : Fin m → Fin 4 → Fin n
  diag_transport : ∀ t s, endpoints (diagOwner t s) = diagonal (quad t) s
  side_transport : ∀ t s, endpoints (sideOwner t s) = side (quad t) s

def selectedDegree {m n : ℕ} (L : Ledger m n) (e : Fin n) : ℕ :=
  ∑ t : Fin m, ∑ s : Fin 2, if L.diagOwner t s = e then 1 else 0

def transverseDegree {m n : ℕ} (L : Ledger m n) (e : Fin n) : ℕ :=
  ∑ t : Fin m, ∑ s : Fin 4, if L.sideOwner t s = e then 1 else 0

def degree {m n : ℕ} (L : Ledger m n) (e : Fin n) : ℕ :=
  selectedDegree L e + transverseDegree L e

def crossingWeight {m n : ℕ} (L : Ledger m n) (i j : ℕ) (e : Fin n) : ℕ :=
  hit (L.endpoints e).1 (L.endpoints e).2 i j

def crossingCount {m n : ℕ} (L : Ledger m n) (i j : ℕ) : ℕ :=
  ∑ e : Fin n, crossingWeight L i j e

private theorem weighted_count {m n k : ℕ} (f : Fin m → Fin k → Fin n) (w : Fin n → ℕ) :
    (∑ e : Fin n, w e * (∑ t : Fin m, ∑ s : Fin k,
      if f t s = e then 1 else 0)) = ∑ t : Fin m, ∑ s : Fin k, w (f t s) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp [mul_ite]

/-- Selected crossing slots counted once by actual owner transport. -/
theorem selected_crossing_sum {m n : ℕ} (L : Ledger m n) (i j : ℕ) :
    (∑ e : Fin n, crossingWeight L i j e * selectedDegree L e) =
      ∑ t : Fin m, diagonalHits (L.quad t) i j := by
  unfold selectedDegree
  rw [weighted_count]
  apply Finset.sum_congr rfl
  intro t _
  simp_rw [crossingWeight, L.diag_transport]
  exact diag_sum (L.quad t) i j

/-- Transverse crossing slots counted once by actual owner transport. -/
theorem side_crossing_sum {m n : ℕ} (L : Ledger m n) (i j : ℕ) :
    (∑ e : Fin n, crossingWeight L i j e * transverseDegree L e) =
      ∑ t : Fin m, sideHits (L.quad t) i j := by
  unfold transverseDegree
  rw [weighted_count]
  apply Finset.sum_congr rfl
  intro t _
  simp_rw [crossingWeight, L.side_transport]
  exact side_sum (L.quad t) i j

private theorem crossingWeight_le_one {m n : ℕ} (L : Ledger m n) (i j : ℕ) (e : Fin n) :
    crossingWeight L i j e ≤ 1 := by
  unfold crossingWeight hit
  cases crosses (L.endpoints e).1 (L.endpoints e).2 i j <;> decide

/-- A closed flip ledger gives two selected slots for each strictly crossing temporary
owner and at least two reference-diagonal return events. Their literal degree sum has
a deficit of at least four from six times their count. -/
theorem crossing_degree_deficit {m n : ℕ} (L : Ledger m n) {i j : ℕ} (hij : i < j)
    (hBirthDeath : ∀ e : Fin n, crossingWeight L i j e = 1 → selectedDegree L e = 2)
    (hReturn : 2 ≤ ∑ t : Fin m, returnHit (L.quad t) i j) :
    (∑ e : Fin n, crossingWeight L i j e * degree L e) + 4 ≤
      6 * crossingCount L i j := by
  have hd : (∑ e : Fin n, crossingWeight L i j e * selectedDegree L e) =
      2 * crossingCount L i j := by
    unfold crossingCount
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    have h := crossingWeight_le_one L i j e
    by_cases he : crossingWeight L i j e = 1
    · simp [he, hBirthDeath e he]
    · have hz : crossingWeight L i j e = 0 := by omega
      simp [hz]
  have hb := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m)))
    (fun t _ => local_crossing_budget (L.quad t) hij)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hb
  rw [← selected_crossing_sum L i j, hd, ← side_crossing_sum L i j] at hb
  simp only [degree, mul_add, Finset.sum_add_distrib]
  rw [hd]
  omega

/-- At least one strict crossing temporary owner has degree at most five.
The owner transport and return conditions are those of the actual closed layer ledger. -/
theorem exists_crossing_degree_le_five {m n : ℕ} (L : Ledger m n) {i j : ℕ} (hij : i < j)
    (hBirthDeath : ∀ e : Fin n, crossingWeight L i j e = 1 → selectedDegree L e = 2)
    (hReturn : 2 ≤ ∑ t : Fin m, returnHit (L.quad t) i j) :
    ∃ e : Fin n, crossingWeight L i j e = 1 ∧ degree L e ≤ 5 := by
  by_contra h
  push Not at h
  have hs : 6 * crossingCount L i j ≤
      ∑ e : Fin n, crossingWeight L i j e * degree L e := by
    unfold crossingCount
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    have hw := crossingWeight_le_one L i j e
    by_cases he : crossingWeight L i j e = 1
    · have hd := h e he
      simp [he]
      omega
    · have hz : crossingWeight L i j e = 0 := by omega
      simp [hz]
  have hh := crossing_degree_deficit L hij hBirthDeath hReturn
  omega

/-- The exact octagon return ledger: eight perimeter pieces, five initial sectors,
eleven internal lifetimes, and five final sectors, with all sixteen actual flips. -/
def octagonLedger : Ledger 16 29 where
  quad := ![⟨0,1,2,7, by decide, by decide, by decide⟩,
    ⟨0,2,3,7, by decide, by decide, by decide⟩,
    ⟨3,4,6,7, by decide, by decide, by decide⟩,
    ⟨0,3,6,7, by decide, by decide, by decide⟩,
    ⟨3,4,5,6, by decide, by decide, by decide⟩,
    ⟨0,3,5,6, by decide, by decide, by decide⟩,
    ⟨0,2,3,5, by decide, by decide, by decide⟩,
    ⟨0,1,2,5, by decide, by decide, by decide⟩,
    ⟨0,1,5,6, by decide, by decide, by decide⟩,
    ⟨0,1,6,7, by decide, by decide, by decide⟩,
    ⟨2,3,4,5, by decide, by decide, by decide⟩,
    ⟨1,2,4,5, by decide, by decide, by decide⟩,
    ⟨1,4,5,6, by decide, by decide, by decide⟩,
    ⟨1,4,6,7, by decide, by decide, by decide⟩,
    ⟨1,2,4,7, by decide, by decide, by decide⟩,
    ⟨2,3,4,7, by decide, by decide, by decide⟩]
  endpoints := ![(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(0,7),(1,7),(2,7),(3,7),(4,6),(4,7),(0,2),(0,3),(3,6),(0,6),(3,5),(0,5),(2,5),(1,5),(1,6),(2,4),(1,4),(1,7),(4,6),(4,7),(2,7),(3,7)]
  diagOwner := ![![13,8],
    ![14,9],
    ![15,12],
    ![16,10],
    ![17,11],
    ![18,15],
    ![14,19],
    ![13,20],
    ![18,21],
    ![16,24],
    ![22,17],
    ![23,19],
    ![20,25],
    ![21,26],
    ![23,27],
    ![22,28]]
  sideOwner := ![![0,1,9,7],
    ![13,2,10,7],
    ![3,11,6,10],
    ![14,15,6,7],
    ![3,4,5,15],
    ![14,17,5,16],
    ![13,2,17,18],
    ![0,1,19,18],
    ![0,20,5,16],
    ![0,21,6,7],
    ![2,3,4,19],
    ![1,22,4,20],
    ![23,4,5,21],
    ![23,25,6,24],
    ![1,22,26,24],
    ![2,3,26,27]]
  diag_transport := by decide +kernel
  side_transport := by decide +kernel

/-- Every actual octagon temporary owner (indices 13 through 23) has two selected
and two transverse occurrences. -/
theorem octagon_temporary_degree_four :
    ∀ e : Fin 29, 13 ≤ e.val ∧ e.val < 24 →
      selectedDegree octagonLedger e = 2 ∧ transverseDegree octagonLedger e = 2 ∧
      degree octagonLedger e = 4 := by decide +kernel

/-- Exact strict crossing mass of the initial diagonal (1,7). -/
theorem octagon_reference_crossing_count :
    crossingCount octagonLedger 1 7 = 4 ∧
    (∑ e : Fin 29, crossingWeight octagonLedger 1 7 e * degree octagonLedger e) = 16 ∧
    (∑ t : Fin 16, returnHit (octagonLedger.quad t) 1 7) = 2 := by decide +kernel

/-- The general crossing-degree obstruction consumed on the exact octagon ledger. -/
theorem octagon_crossing_obstruction :
    ∃ e : Fin 29, crossingWeight octagonLedger 1 7 e = 1 ∧
      degree octagonLedger e ≤ 5 := by
  apply exists_crossing_degree_le_five octagonLedger (by decide : 1 < 7)
  · decide +kernel
  · rw [octagon_reference_crossing_count.2.2]

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPPolygonReturnValence
