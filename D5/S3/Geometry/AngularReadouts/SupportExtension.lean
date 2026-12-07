/- GID: D5/S3/Geometry/AngularReadouts/SupportExtension
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SupportExtension
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fourteen pinned angular constraints admit a common extension, fifteen can block it, and finite native relations realize Boolean wires and clauses. -/
import D5.S3.Geometry.AngularReadouts.TwoSquareTransfer

/-!
# Support of angular edge weights

A supported assignment has nonzero weight on every edge. The mass certificate
bounds each forbidden level for an arbitrary rational parameter. The designated
addresses encode pins and Boolean literals in the bounded-degree planar reduction.
-/

namespace D5.S3.Geometry.AngularReadouts.SupportExtension
open D5.S3.Geometry.AngularReadouts.TwoSquareTransfer
open D5.S3.Geometry.UnitQuaternions OctantEdgeSumFrame

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

/-- Counting weight used to bound how many pinned constraints are needed. -/
def mass (i : Address) : ℕ :=
  let p := OctantLaunchLabelCollision.pivots[i.val]'(by change i.val < 64; exact i.isLt)
  if p.x = p.y ∧ p.y = p.z then 4
  else if p.x = p.y ∨ p.x = p.z ∨ p.y = p.z then 2 else 1

private def overlap (i j : Address) : ℚ := coupling 2 i j - 1
private theorem edge_formula (t : ℚ) (i j : Address) :
    coupling t i j = 1+(t-1)*overlap i j := by
  unfold overlap coupling
  norm_num

private theorem mass_total : ∑ i : Address, mass i = 88 := by decide +kernel

private def code (k : ℚ) : Nat := (k.num.natAbs % 65521) + 65521*(k.den % 65521)

private def addMass (key delta : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(key,delta)]
  | (q,v)::xs => if key = q then (q,v+delta)::xs else (q,v)::addMass key delta xs

private def lookup (k : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (q,v)::xs => if q = k then v else lookup k xs

private theorem lookup_add (k q v : Nat) (xs : List (Nat × Nat)) :
    lookup k (addMass q v xs) = (if q = k then v else 0) + lookup k xs := by
  induction xs with
  | nil => simp [addMass,lookup]
  | cons p xs ih =>
    rcases p with ⟨r,s⟩
    by_cases h : q = r
    · subst r
      by_cases e : q = k <;> simp [addMass,lookup,e,Nat.add_comm]
    · by_cases e : r = k
      · subst r
        simp [addMass,lookup,h]
      · simp [addMass,lookup,h,e,ih]

private def hist : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (k,v)::rest => addMass k v (hist rest)

private theorem read_hist (xs : List (Nat × Nat)) (k : Nat) :
    lookup k (hist xs) = (xs.map (fun p => if p.1 = k then p.2 else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨q,v⟩
    simp [hist,lookup_add,ih]

private theorem lookup_le (k : Nat) (xs : List (Nat × Nat)) (h : ∀ p ∈ xs, p.2 ≤ 6) :
    lookup k xs ≤ 6 := by
  induction xs with
  | nil => simp [lookup]
  | cons p xs ih =>
    rcases p with ⟨q,v⟩
    by_cases e : q = k
    · simpa [lookup,e] using h (q,v) (by simp)
    · simpa [lookup,e] using ih (fun p hp => h p (by simp [hp]))

private theorem equal_level_bound (i x : Address) :
    (∑ j : Address, if overlap i j = overlap i x then mass j else 0) ≤ 6 := by
  let table (a : Address) := hist (List.ofFn fun j : Address => (code (overlap a j),mass j))
  let ok (a : Address) := (table a).all (fun p => decide (p.2 ≤ 6))
  have checked : (List.finRange 64).all ok = true := by decide +kernel
  have h := List.all_eq_true.mp checked i (by simp)
  have hx := lookup_le (code (overlap i x)) (table i) (by simpa [ok,List.all_eq_true] using h)
  simp only [table,read_hist,List.map_ofFn,Function.comp_def,List.sum_ofFn] at hx
  refine le_trans (Finset.sum_le_sum ?_) hx
  intro j _
  by_cases h : overlap i j = overlap i x
  · simp [h]
  · simp [h]

theorem forbidden_mass (t : ℚ) (i : Address) :
    (∑ j : Address, if coupling t i j = 0 then mass j else 0) ≤ 6 := by
  by_cases h : ∃ x, coupling t i x = 0
  · obtain ⟨x,hx⟩ := h
    rw [edge_formula] at hx
    have ht : t-1 ≠ 0 := by intro hz; simp [hz] at hx
    refine le_trans (Finset.sum_le_sum (g := fun j => if overlap i j = overlap i x then mass j else 0) ?_) (equal_level_bound i x)
    intro j _
    by_cases hz : coupling t i j = 0
    · have he : overlap i j = overlap i x := by
        rw [edge_formula] at hz
        apply mul_left_cancel₀ ht
        linarith
      simp [hz,he]
    · simp [hz]
  · push Not at h
    simp [h]

/-- Every list of at most fourteen incident rational constraints admits a common extension. -/
theorem extend {n : ℕ} (hn : n ≤ 14) (p : Fin n → Address) (t : Fin n → ℚ) :
    ∃ j : Address, ∀ k, coupling (t k) (p k) j ≠ 0 := by
  by_contra! h
  have bound (j : Address) : mass j ≤ ∑ k : Fin n, if coupling (t k) (p k) j = 0 then mass j else 0 := by
    obtain ⟨k,hk⟩ := h j
    exact (by simpa only [hk,ite_true] using
      (Finset.single_le_sum (f := fun k : Fin n => if coupling (t k) (p k) j = 0 then mass j else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)))
  have total := Finset.sum_le_sum (s := Finset.univ) (fun j _ => bound j)
  rw [mass_total, Finset.sum_comm] at total
  have cap := Finset.sum_le_sum (s := Finset.univ) (fun k _ => forbidden_mass (t k) (p k))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at cap
  omega

def center : Address := 63
def bit : Address := 60
def alpha : ℚ := 50/51
def beta : ℚ := 1089/1156
def forbid (level : ℚ) := 1-1/level
def survives (levels : List ℚ) (i : Address) : Bool :=
  levels.all fun k => coupling (forbid k) center i != 0
def pinLevels : List ℚ :=
  [1,50/51,25/27,49/57,27/29,25/33,32/45,9/11,49/81,9/17,13/21,27/35,169/225,289/345,75/107]
/-- Fifteen edges pinned to the same native address leave no extension. -/
theorem sharp : ∃ ts : Fin 15 → ℚ, ∀ j : Address, ∃ k, coupling (ts k) 63 j = 0 := by
  refine ⟨fun k => forbid (pinLevels[k.val]'(by change k.val < 15; exact k.isLt)), ?_⟩
  decide +kernel

def wirePins := pinLevels.filter fun k => k != 1 && k != alpha
def wire (i : Address) := survives wirePins i
def binary (i : Address) := wire i && coupling (forbid beta) bit i != 0

theorem wire_domain : wirePins.length = 13 ∧ wire center = true ∧ wire bit = true ∧
    ∀ i : Address, binary i = true ↔ i = center ∨ i = bit := by decide +kernel

theorem consistency : ∀ i j : Address, wire i = true → wire j = true →
    (coupling (forbid alpha) i j ≠ 0 ↔ (i = center ↔ j = center)) := by
  have ids (i : Address) : wire i = true → i = 63 ∨ i = 60 ∨ i = 61 ∨ i = 62 := by
    exact (by decide +kernel : ∀ x : Address, wire x = true → x = 63 ∨ x = 60 ∨ x = 61 ∨ x = 62) i
  intro i j hi hj
  rcases ids i hi with rfl | rfl | rfl | rfl <;>
    rcases ids j hj with rfl | rfl | rfl | rfl <;> decide +kernel

theorem negation : ∀ i j : Address, binary i = true → binary j = true →
    (coupling 0 i j ≠ 0 ↔ i ≠ j) := by
  intro i j hi hj
  rcases (wire_domain.2.2.2 i).1 hi with rfl | rfl <;>
    rcases (wire_domain.2.2.2 j).1 hj with rfl | rfl <;> decide +kernel

def clauseLevels : List ℚ := [9/17,49/81,13/21]
def satisfying (word : List Bool) : Bool :=
  let ports := clauseLevels.take word.length
  let fixedPins := pinLevels.filter fun k => !ports.contains k
  (List.finRange 64).any fun i : Address => survives fixedPins i &&
    (word.zip ports).all fun pair =>
      coupling (forbid pair.2) (if pair.1 then bit else center) i != 0

theorem clause : ∀ a b c : Bool,
    satisfying [a] = a ∧ satisfying [a,b] = (a || b) ∧
    satisfying [a,b,c] = (a || b || c) := by decide +kernel

/-- A noncentral reference in the three-address orbit enforces negation with
two adjacent beta edges and an inequality edge, using only center-pinned leaves. -/
theorem reference_negation : ∀ i j : Address, wire i = true → wire j = true →
    ((∃ r : Address, wire r = true ∧ r ≠ center ∧
      coupling (forbid beta) r i ≠ 0 ∧ coupling (forbid beta) r j ≠ 0 ∧
      coupling 0 i j ≠ 0) ↔ (i = center ↔ j ≠ center)) := by
  have ids : ∀ a : Address, wire a = true → a = 60 ∨ a = 61 ∨ a = 62 ∨ a = 63 := by
    decide +kernel
  intro i j hi hj
  rcases ids i hi with rfl | rfl | rfl | rfl <;>
    rcases ids j hj with rfl | rfl | rfl | rfl <;> decide +kernel

/-- Each noncentral representative leaves every designated clause fiber available. -/
theorem live_clause_port : ∀ p : Address, wire p = true → p ≠ center →
    ∀ q : Address, (clauseLevels.all fun k => coupling (forbid k) p q != 0) = true := by
  have ids : ∀ p : Address, wire p = true → p ≠ center → p = 60 ∨ p = 61 ∨ p = 62 := by
    decide +kernel
  intro p hp hc
  rcases ids p hp hc with rfl | rfl | rfl <;> decide +kernel

#print axioms reference_negation
#print axioms live_clause_port

end D5.S3.Geometry.AngularReadouts.SupportExtension
