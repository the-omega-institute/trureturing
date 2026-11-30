/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/TwoEmpty/Q9EmptyBankRows
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite incidence bound for the transverse eight-pure fibre exclusion. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.TwoEmpty.Q9EmptyBankFlow
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay

/-! The eight families of inequalities needed for the two-empty flow bound. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9EmptyBankRows

open Finset
open scoped BigOperators
open Q9MonochromaticProfiles (Mask maskFlip)
open Q9EmptyBankFlow
open Q9IntegerProfileReplay (Row lhs)

private def chosenIndex (p : Mask) : Fin 96 := ⟨p.val, by omega⟩

private def oppositeIndex (p : Mask) : Fin 96 := ⟨16 + p.val, by omega⟩

private def edgeIndex (p : Mask) (i : Fin 4) : Fin 96 := ⟨32 + 4 * p.val + i.val, by omega⟩

def value (F : Flow) (v : Fin 96) : ℤ :=
  if v.val < 16 then F.chosen (Fin.ofNat 16 v.val)
  else if v.val < 32 then F.opposite (Fin.ofNat 16 (v.val - 16))
  else F.edge (Fin.ofNat 16 ((v.val - 32) / 4)) (Fin.ofNat 4 ((v.val - 32) % 4))

@[simp] private theorem value_chosen (F : Flow) (p : Mask) : value F (chosenIndex p) = F.chosen p := by
  have hp : p.val % 16 = p.val := Nat.mod_eq_of_lt p.isLt
  simp [value, chosenIndex, p.isLt, Fin.ofNat, hp]

@[simp] private theorem value_opposite (F : Flow) (p : Mask) :
    value F (oppositeIndex p) = F.opposite p := by
  have hp : ¬ 16 + p.val < 16 := by omega
  have hq : 16 + p.val < 32 := by omega
  have hm : p.val % 16 = p.val := Nat.mod_eq_of_lt p.isLt
  have hs : 16 + p.val - 16 = p.val := by omega
  simp [value, oppositeIndex, hp, hq, hs, Fin.ofNat, hm]

@[simp] private theorem value_edge (F : Flow) (p : Mask) (i : Fin 4) :
    value F (edgeIndex p i) = F.edge p i := by
  have hp : ¬ 32 + 4 * p.val + i.val < 16 := by omega
  have hq : ¬ 32 + 4 * p.val + i.val < 32 := by omega
  have hd : (32 + 4 * p.val + i.val - 32) / 4 % 16 = p.val := by omega
  have hm : (32 + 4 * p.val + i.val - 32) % 4 % 4 = i.val := by omega
  simp [value, edgeIndex, hp, hq, Fin.ofNat, hd, hm]

private abbrev Terms := List (Fin 96 × ℤ)

private def eval (F : Flow) (ts : Terms) : ℤ :=
  (ts.map fun t => t.2 * value F t.1).sum

@[simp] private theorem eval_append (F : Flow) (a b : Terms) :
    eval F (a ++ b) = eval F a + eval F b := by simp [eval]

private theorem eval_flat (F : Flow) {m : ℕ} (f : Fin m → Terms) :
    eval F ((List.finRange m).flatMap f) = ∑ j, eval F (f j) := by
  have h (l : List (Fin m)) : eval F (l.flatMap f) = (l.map (eval F ∘ f)).sum := by
    induction l with
    | nil => rfl
    | cons j l ih => simp [eval_append, ih]
  rw [h, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
  rfl

private def chosen (E : Finset Mask) (p : Mask) (a : ℤ) : Terms :=
  if p ∈ E then [] else [(chosenIndex p, a)]

private def opposite (p : Mask) (a : ℤ) : Terms := [(oppositeIndex p, a)]

private def edge (E : Finset Mask) (p : Mask) (i : Fin 4) (a : ℤ) : Terms :=
  if p ∈ E then [] else [(edgeIndex p i, a)]

@[simp] private theorem eval_chosen {F : Flow} {P E : Finset Mask} (h : Feasible F P E)
    (p : Mask) (a : ℤ) : eval F (chosen E p a) = a * F.chosen p := by
  by_cases hp : p ∈ E <;> simp [chosen, hp, eval, h.empty_chosen p]

@[simp] private theorem eval_opposite (F : Flow) (p : Mask) (a : ℤ) :
    eval F (opposite p a) = a * F.opposite p := by simp [opposite, eval]

@[simp] private theorem eval_edge {F : Flow} {P E : Finset Mask} (h : Feasible F P E)
    (p : Mask) (i : Fin 4) (a : ℤ) : eval F (edge E p i a) = a * F.edge p i := by
  by_cases hp : p ∈ E <;> simp [edge, hp, eval, h.empty_edge p]

/-- Specify a row using a transverse word, a direction or a total. -/
inductive Tag where
  | chosenLower
  | edgeUpper
  | occupancy (p : Mask)
  | mixedChosen (p : Mask)
  | mixedJoint (p : Mask)
  | balance (p : Mask) (positive : Bool)
  | overlap (p : Mask) (i : Fin 4)
  | nonnegative (p : Mask) (i : Fin 4)

def Tag.allowed (P E : Finset Mask) : Tag → Bool
  | .mixedChosen p | .mixedJoint p => decide (p ∈ mixed P E)
  | _ => true

/-- Omit zero terms from the empty chosen banks before testing the linear combinations. -/
def Tag.row (E : Finset Mask) : Tag → Row 96
  | .chosenLower => ⟨(List.finRange 16).flatMap (fun p => chosen E p (-1)), -129⟩
  | .edgeUpper => ⟨(List.finRange 16).flatMap (fun p =>
      (List.finRange 4).flatMap (fun i => edge E p i 1)), 172⟩
  | .occupancy p => ⟨chosen E p 1 ++ opposite p 1, 17⟩
  | .mixedChosen p => ⟨chosen E p 1, 6⟩
  | .mixedJoint p => ⟨chosen E p 2 ++ opposite p 1, 21⟩
  | .balance p positive =>
    let s : ℤ := if positive then 1 else -1
    ⟨chosen E p (-3*s) ++ opposite p (3*s) ++
      (List.finRange 4).flatMap (fun i => edge E p i s) ++
      (List.finRange 4).flatMap (fun i => edge E (maskFlip p i) i (-s)), 0⟩
  | .overlap p i =>
    ⟨chosen E p 1 ++ opposite (maskFlip p i) 1 ++ edge E p i (-1), 16⟩
  | .nonnegative p i => ⟨edge E p i (-1), 0⟩

set_option maxHeartbeats 1200000 in
theorem Tag.valid {F : Flow} {P E : Finset Mask} (h : Feasible F P E)
    (tag : Tag) (ok : tag.allowed P E = true) :
    lhs (value F) (tag.row E) ≤ (tag.row E).rhs := by
  cases tag with
  | chosenLower =>
    change eval F ((List.finRange 16).flatMap (fun p => chosen E p (-1))) ≤ -129
    simp only [eval_flat, eval_chosen h, neg_mul, one_mul, sum_neg_distrib, ← Nat.cast_sum]
    rw [h.chosen_total]
    decide
  | edgeUpper =>
    change eval F ((List.finRange 16).flatMap (fun p =>
      (List.finRange 4).flatMap (fun i => edge E p i 1))) ≤ 172
    simp only [eval_flat, eval_edge h, one_mul, ← Nat.cast_sum]
    rw [h.edge_total]
    decide
  | occupancy p =>
    change eval F (chosen E p 1 ++ opposite p 1) ≤ 17
    simpa only [eval_append, eval_chosen h, eval_opposite, one_mul, ← Nat.cast_add] using
      (show (↑(F.chosen p + F.opposite p) : ℤ) ≤ 17 by exact_mod_cast h.occupancy p)
  | mixedChosen p =>
    change decide (p ∈ mixed P E) = true at ok
    change eval F (chosen E p 1) ≤ 6
    simp only [eval_chosen h, one_mul]
    exact_mod_cast h.mixed_chosen p (of_decide_eq_true ok)
  | mixedJoint p =>
    change decide (p ∈ mixed P E) = true at ok
    change eval F (chosen E p 2 ++ opposite p 1) ≤ 21
    simp only [eval_append, eval_chosen h, eval_opposite, one_mul]
    exact_mod_cast h.mixed_joint p (of_decide_eq_true ok)
  | balance p positive =>
    have hb := h.balance p
    cases positive <;>
      change eval F (_ ++ _ ++ _ ++ _) ≤ 0 <;>
      simp only [eval_append, eval_chosen h, eval_opposite, eval_flat, eval_edge h,
        Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one, neg_mul, neg_neg, one_mul,
        sum_neg_distrib, ← Nat.cast_sum] <;> omega
  | overlap p i =>
    have hb := h.overlap p i
    change eval F (chosen E p 1 ++ opposite (maskFlip p i) 1 ++ edge E p i (-1)) ≤ 16
    simp only [eval_append, eval_chosen h, eval_opposite, eval_edge h, neg_mul, one_mul]
    omega
  | nonnegative p i =>
    change eval F (edge E p i (-1)) ≤ 0
    simp [eval_edge h]

private def rows (E : Finset Mask) (certificate : List (Tag × ℕ)) : List (Row 96) :=
  certificate.map fun entry => entry.1.row E

private def combination (certificate : List (Tag × ℕ)) : Q9IntegerProfileReplay.Refutation 96 :=
  .combination (certificate.zipIdx.map fun (entry, i) => (i, entry.2))

def checked (P E : Finset Mask) (certificate : List (Tag × ℕ)) : Bool :=
  certificate.all (fun entry => entry.1.allowed P E) &&
    Q9IntegerProfileReplay.check (rows E certificate) (combination certificate)

/-- A checked certificate proves the flow constraints inconsistent. -/
theorem false_of_checked {F : Flow} {P E : Finset Mask} (h : Feasible F P E)
    (certificate : List (Tag × ℕ)) (ok : checked P E certificate = true) : False := by
  obtain ⟨hvalid, hcheck⟩ := Bool.and_eq_true_iff.mp ok
  apply Q9IntegerProfileReplay.false_of_checked (value F) (rows E certificate)
    (combination certificate) hcheck
  intro row hr
  obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hr
  exact entry.1.valid h (List.all_eq_true.mp hvalid entry hm)

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9EmptyBankRows
