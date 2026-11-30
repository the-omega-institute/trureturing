/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/OneEmpty/Q9OneEmptyUnionRows
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite incidence bound for the transverse eight-pure fibre exclusion. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyUnionProfile
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay

/-! Integer replay of direction-resolved union inequalities. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9OneEmptyUnionRows

open Finset
open scoped BigOperators
open Q9MonochromaticProfiles (Mask maskFlip)
open Q9EmptyBankFlow (mixed)
open Q9OneEmptyUnionProfile
open Q9IntegerProfileReplay (Row lhs)

inductive Atom where
  | chosen (p : Mask)
  | opposite (p : Mask)
  | free (p : Mask)
  | edge (p : Mask) (i : Fin 4)

def Atom.index : Atom → Fin 112
  | .chosen p => ⟨p.val, by omega⟩
  | .opposite p => ⟨16 + p.val, by omega⟩
  | .free p => ⟨32 + p.val, by omega⟩
  | .edge p i => ⟨48 + 4*p.val + i.val, by omega⟩

def Atom.mass (K : Profile) : Atom → ℕ
  | .chosen p => K.chosen p
  | .opposite p => K.opposite p
  | .free p => K.free p
  | .edge p i => K.edge p i

def value (K : Profile) (v : Fin 112) : ℤ :=
  if v.val < 16 then K.chosen (Fin.ofNat 16 v.val)
  else if v.val < 32 then K.opposite (Fin.ofNat 16 (v.val-16))
  else if v.val < 48 then K.free (Fin.ofNat 16 (v.val-32))
  else K.edge (Fin.ofNat 16 ((v.val-48)/4)) (Fin.ofNat 4 ((v.val-48)%4))

@[simp] theorem value_index (K : Profile) (a : Atom) : value K a.index = a.mass K := by
  cases a with
  | chosen p =>
    have h : p.val % 16 = p.val := Nat.mod_eq_of_lt p.isLt
    simp [value, Atom.index, Atom.mass, p.isLt, Fin.ofNat, h]
  | opposite p =>
    have h₁ : ¬ 16 + p.val < 16 := by omega
    have h₂ : 16 + p.val < 32 := by omega
    simp [value, Atom.index, Atom.mass, h₁, h₂, Fin.ofNat, Nat.mod_eq_of_lt p.isLt]
  | free p =>
    have h₁ : ¬ 32 + p.val < 16 := by omega
    have h₂ : ¬ 32 + p.val < 32 := by omega
    have h₃ : 32 + p.val < 48 := by omega
    simp [value, Atom.index, Atom.mass, h₁, h₂, h₃, Fin.ofNat, Nat.mod_eq_of_lt p.isLt]
  | edge p i =>
    have h₁ : ¬ 48 + 4*p.val + i.val < 16 := by omega
    have h₂ : ¬ 48 + 4*p.val + i.val < 32 := by omega
    have h₃ : ¬ 48 + 4*p.val + i.val < 48 := by omega
    have h₄ : (48 + 4*p.val + i.val - 48) / 4 % 16 = p.val := by omega
    have h₅ : (48 + 4*p.val + i.val - 48) % 4 % 4 = i.val := by omega
    simp [value, Atom.index, Atom.mass, h₁, h₂, h₃, Fin.ofNat, h₄, h₅]

abbrev Terms := List (Atom × ℤ)

def eval (K : Profile) (ts : Terms) : ℤ :=
  (ts.map (fun (a,w) => w * (a.mass K : ℤ))).sum

def makeRow (ts : Terms) (rhs : ℤ) : Row 112 :=
  ⟨ts.map (fun (a,w) => (a.index,w)), rhs⟩

theorem lhs_row (K : Profile) (ts : Terms) (rhs : ℤ) :
    lhs (value K) (makeRow ts rhs) = eval K ts := by
  induction ts with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨a,w⟩ := e
    change w * value K a.index + lhs (value K) (makeRow es rhs) =
      w * (a.mass K : ℤ) + eval K es
    rw [value_index, ih]

@[simp] theorem eval_append (K : Profile) (ts us : Terms) :
    eval K (ts ++ us) = eval K ts + eval K us := by simp [eval]

@[simp] theorem eval_single (K : Profile) (a : Atom) (w : ℤ) :
    eval K [(a,w)] = w * (a.mass K : ℤ) := by simp [eval]

theorem eval_flatMap (K : Profile) {m : ℕ} (f : Fin m → Terms) :
    eval K ((List.finRange m).flatMap f) = ∑ j, eval K (f j) := by
  have h (l : List (Fin m)) : eval K (l.flatMap f) = (l.map (eval K ∘ f)).sum := by
    induction l with
    | nil => rfl
    | cons j l ih => simp [ih]
  rw [h, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
  rfl

inductive Rule where
  | chosenTotal (upper : Bool)
  | oppositeTotal (upper : Bool)
  | freeTotal (upper : Bool)
  | directionTotal (i : Fin 4) (upper : Bool)
  | degree (p : Mask) (opposite upper : Bool)
  | occupancy (p : Mask)
  | mixedJoint (p : Mask)
  | exposedJoint (p : Mask)
  | exposedScore (p : Mask)
  | source (p : Mask) (i : Fin 4)
  | target (p : Mask) (i : Fin 4)
  | overlap (p : Mask) (i : Fin 4)
  | nonnegative (a : Atom)
  | massUpper (a : Atom)
  | mixedLower (p : Mask)
  | mixedUpper (p : Mask)
  | pureLower (p : Mask)
  | emptyUpper (p : Mask)

def Rule.allowed (P E : Finset Mask) : Rule → Bool
  | .mixedJoint p | .mixedLower p | .mixedUpper p => decide (p ∈ mixed P E)
  | .exposedJoint p | .exposedScore p =>
    decide (p ∈ P ∧ ∃ i, maskFlip p i ∈ mixed P E)
  | .pureLower p => decide (p ∈ P)
  | .emptyUpper p => decide (p ∈ E)
  | _ => true

private def sign (upper : Bool) : ℤ := if upper then 1 else -1

private def allWords (f : Mask → Atom) (s : ℤ) : Terms :=
  (List.finRange 16).flatMap (fun p => [(f p,s)])

private def degreeTerms (p : Mask) (opp : Bool) (s : ℤ) : Terms :=
  [(if opp then .opposite p else .chosen p,-3*s),(.free p,s)] ++
    (List.finRange 4).flatMap (fun i =>
      [(.edge (if opp then maskFlip p i else p) i,s)])

def Rule.row : Rule → Row 112
  | .chosenTotal upper => makeRow (allWords .chosen (sign upper)) (129*sign upper)
  | .oppositeTotal upper => makeRow (allWords .opposite (sign upper)) (129*sign upper)
  | .freeTotal upper => makeRow (allWords .free (sign upper)) (215*sign upper)
  | .directionTotal i upper =>
    makeRow (allWords (fun p => .edge p i) (sign upper)) (43*sign upper)
  | .degree p opp upper => makeRow (degreeTerms p opp (sign upper)) 0
  | .occupancy p => makeRow [(.chosen p,1),(.opposite p,1)] 17
  | .mixedJoint p => makeRow [(.chosen p,2),(.opposite p,1)] 21
  | .exposedJoint p => makeRow [(.chosen p,2),(.opposite p,1)] 29
  | .exposedScore p => makeRow [(.chosen p,5),(.free p,1)] 74
  | .source p i => makeRow [(.edge p i,1),(.chosen p,-1)] 0
  | .target p i => makeRow [(.edge p i,1),(.opposite (maskFlip p i),-1)] 0
  | .overlap p i => makeRow [(.chosen p,1),(.opposite (maskFlip p i),1),(.edge p i,-1)] 16
  | .nonnegative a => makeRow [(a,-1)] 0
  | .massUpper a => makeRow [(a,1)] (match a with | .free _ => 48 | _ => 16)
  | .mixedLower p => makeRow [(.chosen p,-1)] (-2)
  | .mixedUpper p => makeRow [(.chosen p,1)] 6
  | .pureLower p => makeRow [(.chosen p,-1)] (-1)
  | .emptyUpper p => makeRow [(.chosen p,1)] 0

private theorem eval_words (K : Profile) (f : Mask → Atom) (s : ℤ) :
    eval K (allWords f s) = s * ((∑ p, (f p).mass K : ℕ) : ℤ) := by
  simp only [allWords, eval_flatMap, eval_single, Nat.cast_sum, mul_sum]

set_option maxHeartbeats 1500000 in
theorem Rule.valid {K : Profile} {P E : Finset Mask} (h : Admissible K P E)
    (r : Rule) (ok : r.allowed P E = true) :
    lhs (value K) r.row ≤ r.row.rhs := by
  cases r with
  | chosenTotal upper =>
    change lhs (value K) (makeRow (allWords .chosen (sign upper)) _) ≤ _
    rw [lhs_row, eval_words]
    simp only [Atom.mass, h.chosen_total, Rule.row, makeRow]
    omega
  | oppositeTotal upper =>
    change lhs (value K) (makeRow (allWords .opposite (sign upper)) _) ≤ _
    rw [lhs_row, eval_words]
    simp only [Atom.mass, h.opposite_total, Rule.row, makeRow]
    omega
  | freeTotal upper =>
    change lhs (value K) (makeRow (allWords .free (sign upper)) _) ≤ _
    rw [lhs_row, eval_words]
    simp only [Atom.mass, h.free_total, Rule.row, makeRow]
    omega
  | directionTotal i upper =>
    change lhs (value K) (makeRow (allWords (fun p => .edge p i) (sign upper)) _) ≤ _
    rw [lhs_row, eval_words]
    simp only [Atom.mass, h.direction_total, Rule.row, makeRow]
    omega
  | degree p opp upper =>
    have ha := h.chosen_degree p
    have hb := h.opposite_degree p
    cases opp <;> cases upper <;>
      simp only [Rule.row, lhs_row] <;>
      simp only [makeRow, degreeTerms, sign, Bool.false_eq_true, ↓reduceIte,
        eval_append, eval_flatMap, eval_single, neg_mul, mul_one, one_mul, mul_neg,
        sum_neg_distrib, ← Nat.cast_sum, Atom.mass] <;>
      change _ ≤ (0 : ℤ) <;>
      simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Atom.mass, neg_mul, one_mul, add_zero] <;> omega
  | occupancy p =>
    have hh := h.occupancy p
    simp only [Rule.row, lhs_row]
    simp [makeRow, eval, Atom.mass]
    omega
  | mixedJoint p =>
    have hm : p ∈ mixed P E := of_decide_eq_true ok
    have hh := h.mixed_joint p hm
    simp only [Rule.row, lhs_row]
    simp [makeRow, eval, Atom.mass]
    omega
  | exposedJoint p =>
    have hp : p ∈ P ∧ ∃ i, maskFlip p i ∈ mixed P E := of_decide_eq_true ok
    have hh := h.exposed_joint p hp.1 hp.2
    simp only [Rule.row, lhs_row]
    simp [makeRow, eval, Atom.mass]
    omega
  | exposedScore p =>
    have hp : p ∈ P ∧ ∃ i, maskFlip p i ∈ mixed P E := of_decide_eq_true ok
    have hh := h.exposed_score p hp.1 hp.2
    simp only [Rule.row, lhs_row]
    simp [makeRow, eval, Atom.mass]
    omega
  | source p i =>
    have hh := h.source p i
    simp only [Rule.row, lhs_row]
    simp [makeRow, eval, Atom.mass]
    omega
  | target p i =>
    have hh := h.target p i
    simp only [Rule.row, lhs_row]
    simp [makeRow, eval, Atom.mass]
    omega
  | overlap p i =>
    have hh := h.overlap p i
    simp only [Rule.row, lhs_row]
    simp [makeRow, eval, Atom.mass]
    omega
  | nonnegative a =>
    simp only [Rule.row, lhs_row]
    simp [makeRow, eval]
  | massUpper a =>
    cases a with
    | chosen p =>
      have hh := h.chosen_cap p
      simp only [Rule.row, lhs_row]
      simp [makeRow, eval, Atom.mass]
      omega
    | opposite p =>
      have hh := h.opposite_cap p
      simp only [Rule.row, lhs_row]
      simp [makeRow, eval, Atom.mass]
      omega
    | free p =>
      have ha := h.chosen_degree p
      have hb := h.chosen_cap p
      simp only [Rule.row, lhs_row]
      simp [makeRow, eval, Atom.mass]
      omega
    | edge p i =>
      have hh := (h.source p i).trans (h.chosen_cap p)
      simp only [Rule.row, lhs_row]
      simp [makeRow, eval, Atom.mass]
      omega
  | mixedLower p =>
    have hm : p ∈ mixed P E := of_decide_eq_true ok
    have hh := h.mixed_chosen_pos p hm
    simp only [Rule.row, lhs_row]
    simp [makeRow, eval, Atom.mass]
    omega
  | mixedUpper p =>
    have hm : p ∈ mixed P E := of_decide_eq_true ok
    have hh := h.mixed_chosen p hm
    simp only [Rule.row, lhs_row]
    simp [makeRow, eval, Atom.mass]
    omega
  | pureLower p =>
    have hp : p ∈ P := of_decide_eq_true ok
    have hh := h.pure_nonzero p hp
    simp only [Rule.row, lhs_row]
    simp [makeRow, eval, Atom.mass]
    omega
  | emptyUpper p =>
    have hp : p ∈ E := of_decide_eq_true ok
    simp only [Rule.row, lhs_row]
    simp [makeRow, eval, Atom.mass, h.empty_chosen p hp]

private def rows (cert : List (Rule × ℕ)) : List (Row 112) :=
  cert.map fun entry => entry.1.row

private def combination (cert : List (Rule × ℕ)) : Q9IntegerProfileReplay.Refutation 112 :=
  .combination (cert.zipIdx.map fun (entry, i) => (i, entry.2))

def checked (P E : Finset Mask) (cert : List (Rule × ℕ)) : Bool :=
  cert.all (fun entry => entry.1.allowed P E) &&
    Q9IntegerProfileReplay.check (rows cert) (combination cert)

theorem false_of_checked {K : Profile} {P E : Finset Mask} (h : Admissible K P E)
    (cert : List (Rule × ℕ)) (ok : checked P E cert = true) : False := by
  obtain ⟨hvalid, hcheck⟩ := Bool.and_eq_true_iff.mp ok
  apply Q9IntegerProfileReplay.false_of_checked (value K) (rows cert) (combination cert) hcheck
  intro row hr
  obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hr
  exact entry.1.valid h (List.all_eq_true.mp hvalid entry hm)

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9OneEmptyUnionRows
