/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/OneEmpty/Q9OneEmptyColourRows
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/OneEmpty/Q9OneEmptyUnionCover
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite incidence bound for the transverse eight-pure fibre exclusion. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyColourProfile
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyUnionRows

/-! Check the linear inequalities for the two-colour incidence profile. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9OneEmptyColourRows

open Finset
open scoped BigOperators
open Q9MonochromaticProfiles (Mask maskFlip)
open Q9EmptyBankFlow (mixed)
open Q9OneEmptyColourProfile
open Q9OneEmptyUnionRows (Atom)
open Q9IntegerProfileReplay (Row lhs)

private def embedSide (c : Bool) (v : Fin 112) : Fin 225 :=
  ⟨(if c then 112 else 0) + v.val, by cases c <;> simp <;> omega⟩

def value (K : ColourProfile) (v : Fin 225) : ℤ :=
  if v.val < 112 then Q9OneEmptyUnionRows.value (K.side false) (Fin.ofNat 112 v.val)
  else if v.val < 224 then
    Q9OneEmptyUnionRows.value (K.side true) (Fin.ofNat 112 (v.val-112))
  else K.direction false

@[simp] private theorem value_side (K : ColourProfile) (c : Bool) (v : Fin 112) :
    value K (embedSide c v) = Q9OneEmptyUnionRows.value (K.side c) v := by
  cases c
  · have h : v.val % 112 = v.val := Nat.mod_eq_of_lt v.isLt
    simp [value, embedSide, v.isLt, Fin.ofNat, h]
  · have h₁ : ¬ 112 + v.val < 112 := by omega
    have h₂ : 112 + v.val < 224 := by omega
    simp [value, embedSide, h₁, h₂, Fin.ofNat, Nat.mod_eq_of_lt v.isLt]

private theorem union_value (K : ColourProfile) (v : Fin 112) :
    Q9OneEmptyUnionRows.value K.union v =
      Q9OneEmptyUnionRows.value (K.side false) v + Q9OneEmptyUnionRows.value (K.side true) v := by
  unfold Q9OneEmptyUnionRows.value
  repeat' split
  all_goals simp [ColourProfile.union]

private def liftUnion (r : Row 112) : Row 225 :=
  ⟨r.terms.flatMap (fun (v,w) => [(embedSide false v,w),(embedSide true v,w)]), r.rhs⟩

private theorem lhs_union (K : ColourProfile) (r : Row 112) :
    lhs (value K) (liftUnion r) = lhs (Q9OneEmptyUnionRows.value K.union) r := by
  rcases r with ⟨ts,rhs⟩
  induction ts with
  | nil => rfl
  | cons h t ih =>
    obtain ⟨v,w⟩ := h
    change w * value K (embedSide false v) +
      (w * value K (embedSide true v) + lhs (value K) (liftUnion ⟨t,rhs⟩)) =
        w * Q9OneEmptyUnionRows.value K.union v + lhs (Q9OneEmptyUnionRows.value K.union) ⟨t,rhs⟩
    rw [value_side, value_side, ih, union_value]
    ring

inductive Variable where
  | side (c : Bool) (a : Atom)
  | direction

def Variable.index : Variable → Fin 225
  | .side c a => embedSide c a.index
  | .direction => 224

def Variable.mass (K : ColourProfile) : Variable → ℕ
  | .side c a => a.mass (K.side c)
  | .direction => K.direction false

@[simp] private theorem value_variable (K : ColourProfile) (a : Variable) :
    value K a.index = a.mass K := by
  cases a with
  | side c a => simp [Variable.index, Variable.mass]
  | direction => rfl

private abbrev Terms := List (Variable × ℤ)

private def calcValue (K : ColourProfile) (ts : Terms) : ℤ :=
  (ts.map fun (a,w) => w * (a.mass K : ℤ)).sum

private def linearRow (ts : Terms) (rhs : ℤ) : Row 225 :=
  ⟨ts.map fun (a,w) => (a.index,w), rhs⟩

private theorem lhs_linear (K : ColourProfile) (ts : Terms) (rhs : ℤ) :
    lhs (value K) (linearRow ts rhs) = calcValue K ts := by
  induction ts with
  | nil => rfl
  | cons h t ih =>
    obtain ⟨a,w⟩ := h
    change w * value K a.index + lhs (value K) (linearRow t rhs) =
      w * (a.mass K : ℤ) + calcValue K t
    rw [value_variable, ih]

@[simp] private theorem calc_append (K : ColourProfile) (ts us : Terms) :
    calcValue K (ts ++ us) = calcValue K ts + calcValue K us := by simp [calcValue]

@[simp] private theorem calc_one (K : ColourProfile) (a : Variable) (w : ℤ) :
    calcValue K [(a,w)] = w * (a.mass K : ℤ) := by simp [calcValue]

private theorem calc_flat (K : ColourProfile) {m : ℕ} (f : Fin m → Terms) :
    calcValue K ((List.finRange m).flatMap f) = ∑ j, calcValue K (f j) := by
  have h (l : List (Fin m)) : calcValue K (l.flatMap f) = (l.map (calcValue K ∘ f)).sum := by
    induction l with
    | nil => rfl
    | cons j l ih => simp [ih]
  rw [h, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
  rfl

inductive SumKind where
  | chosen | opposite | free | direction (i : Fin 4)

private def SumKind.atom : SumKind → Mask → Atom
  | .chosen => .chosen
  | .opposite => .opposite
  | .free => .free
  | .direction i => fun p => .edge p i

private def SumKind.factor : SumKind → ℤ
  | .chosen | .opposite => 3
  | .free => 5
  | .direction _ => 1

inductive Rule where
  | union (r : Q9OneEmptyUnionRows.Rule)
  | total (c : Bool) (kind : SumKind) (upper : Bool)
  | zero (c : Bool) (p : Mask)
  | chosenMixed (c : Bool) (p : Mask) (upper : Bool)
  | mixedForeign (c : Bool) (p : Mask)
  | mixedBudget (c : Bool) (p : Mask)
  | mixedSkew (c : Bool) (p : Mask)
  | mixedFree (p : Mask)
  | exposedFree (c : Bool) (p : Mask)
  | exposedForeign (c : Bool) (p : Mask)
  | freeChosen (p : Mask)
  | freeOpposite (p : Mask)
  | degree (c : Bool) (p : Mask) (opp upper : Bool)
  | edgeSource (c : Bool) (p : Mask) (i : Fin 4)
  | edgeTarget (c : Bool) (p : Mask) (i : Fin 4)
  | crossChosen (c : Bool) (p : Mask) (i : Fin 4)
  | crossOpposite (c : Bool) (p : Mask) (i : Fin 4)
  | nonnegative (a : Variable)
  | directionBound (upper : Bool)

instance (P : Bool → Finset Mask) (E : Finset Mask) (c : Bool) (p : Mask) :
    Decidable (exposed P E c p) := by
  unfold exposed
  infer_instance

def Rule.allowed (P : Bool → Finset Mask) (E : Finset Mask) : Rule → Bool
  | .union r => r.allowed (P false ∪ P true) E
  | .zero c p => decide (p ∈ P (!c) ∨ p ∈ E)
  | .chosenMixed _ p _ | .mixedForeign _ p | .mixedBudget _ p | .mixedSkew _ p | .mixedFree p =>
    decide (p ∈ mixed (P false ∪ P true) E)
  | .exposedFree c p | .exposedForeign c p => decide (exposed P E c p)
  | _ => true

private def sign (upper : Bool) : ℤ := if upper then 1 else -1
private abbrev side := Variable.side

private def both (a : Atom) (w : ℤ) : Terms := [(side false a,w),(side true a,w)]

private def sumTerms (c : Bool) (kind : SumKind) (s : ℤ) : Terms :=
  (List.finRange 16).flatMap (fun p => [(side c (kind.atom p),s)])

private def degreeTerms (c : Bool) (p : Mask) (opp : Bool) (s : ℤ) : Terms :=
  [(side c (if opp then .opposite p else .chosen p),-3*s),(side c (.free p),s)] ++
    (List.finRange 4).flatMap (fun i => [(side c (.edge (if opp then maskFlip p i else p) i),s)])

def Rule.row : Rule → Row 225
  | .union r => liftUnion r.row
  | .total c kind upper =>
    let s := sign upper
    let m := kind.factor
    linearRow (sumTerms c kind s ++ [(.direction,(if c then m else -m)*s)])
      (if c then 43*m*s else 0)
  | .zero c p => linearRow [(side c (.chosen p),1)] 0
  | .chosenMixed c p upper =>
    linearRow [(side c (.chosen p),sign upper)] (if upper then 5 else -1)
  | .mixedForeign c p => linearRow [(side (!c) (.opposite p),1)] 9
  | .mixedBudget c p => linearRow [(side c (.chosen p),2),(side (!c) (.opposite p),1)] 13
  | .mixedSkew c p => linearRow [(side c (.chosen p),2),(side (!c) (.chosen p),1)] 11
  | .mixedFree p => linearRow (both (.free p) 1) 15
  | .exposedFree c p => linearRow [(side c (.chosen p),5),(side c (.free p),1)] 74
  | .exposedForeign c p => linearRow
    [(side c (.chosen p),2),(side c (.opposite p),1),(side (!c) (.opposite p),2)] 29
  | .freeChosen p => linearRow (both (.chosen p) 5 ++ both (.free p) 1) 81
  | .freeOpposite p => linearRow (both (.opposite p) 5 ++ both (.free p) 1) 81
  | .degree c p opp upper => linearRow (degreeTerms c p opp (sign upper)) 0
  | .edgeSource c p i => linearRow [(side c (.edge p i),1),(side c (.chosen p),-1)] 0
  | .edgeTarget c p i =>
    linearRow [(side c (.edge p i),1),(side c (.opposite (maskFlip p i)),-1)] 0
  | .crossChosen c p i =>
    linearRow [(side c (.chosen p),1),(side (!c) (.chosen (maskFlip p i)),1)] 16
  | .crossOpposite c p i =>
    linearRow [(side c (.chosen p),1),(side (!c) (.opposite (maskFlip p i)),1)] 16
  | .nonnegative a => linearRow [(a,-1)] 0
  | .directionBound upper => linearRow [(.direction,sign upper)] (if upper then 32 else -11)

private theorem sum_value (K : ColourProfile) (c : Bool) (kind : SumKind) (s : ℤ) :
    calcValue K (sumTerms c kind s) = s * ((∑ p, (kind.atom p).mass (K.side c) : ℕ) : ℤ) := by
  simp only [sumTerms, calc_flat, calc_one, Variable.mass, Nat.cast_sum, mul_sum]

set_option maxHeartbeats 1000000 in
private theorem sum_fact {K : ColourProfile} {P : Bool → Finset Mask} {E : Finset Mask}
    (h : Admissible K P E) (c : Bool) (kind : SumKind) :
    ((∑ p, (kind.atom p).mass (K.side c) : ℕ) : ℤ) = kind.factor * K.direction c := by
  cases kind with
  | chosen =>
    simp only [SumKind.atom, Atom.mass, SumKind.factor]
    exact_mod_cast h.chosen_total c
  | opposite =>
    simp only [SumKind.atom, Atom.mass, SumKind.factor]
    exact_mod_cast h.opposite_total c
  | free =>
    simp only [SumKind.atom, Atom.mass, SumKind.factor]
    exact_mod_cast h.free_total c
  | direction i =>
    simp only [SumKind.atom, Atom.mass, SumKind.factor, one_mul]
    exact_mod_cast h.direction_total c i

set_option maxHeartbeats 3000000 in
theorem Rule.valid {K : ColourProfile} {P : Bool → Finset Mask} {E : Finset Mask}
    (h : Admissible K P E) (r : Rule) (ok : r.allowed P E = true) :
    lhs (value K) r.row ≤ r.row.rhs := by
  let M := mixed (P false ∪ P true) E
  cases r with
  | union r =>
    change lhs (value K) (liftUnion r.row) ≤ r.row.rhs
    rw [lhs_union]
    exact r.valid h.union_profile ok
  | total c kind upper =>
    have hdir := h.direction_sum
    simp only [Rule.row, lhs_linear, calc_append, sum_value, sum_fact h, calc_one, Variable.mass]
    cases c <;> cases upper <;> cases kind <;>
      simp [linearRow, sign, SumKind.factor] <;> omega
  | zero c p =>
    have hx : p ∈ P (!c) ∨ p ∈ E := of_decide_eq_true ok
    have hn := hx.elim (h.chosen_zero_pure c p) (h.chosen_zero_empty c p)
    simp only [Rule.row, lhs_linear]
    simp [linearRow, calcValue, Variable.mass, Atom.mass, hn]
  | chosenMixed c p upper =>
    have hp : p ∈ M := of_decide_eq_true ok
    have hh := h.mixed_bounds c p hp
    cases upper <;> simp only [Rule.row, lhs_linear] <;>
      simp [linearRow, calcValue, Variable.mass, Atom.mass, sign] <;> omega
  | mixedForeign c p =>
    have hp : p ∈ M := of_decide_eq_true ok
    have hh := h.mixed_foreign c p hp
    simp only [Rule.row, lhs_linear]
    simp [linearRow, calcValue, Variable.mass, Atom.mass]
    omega
  | mixedBudget c p =>
    have hp : p ∈ M := of_decide_eq_true ok
    have hh := h.mixed_budget c p hp
    simp only [Rule.row, lhs_linear]
    simp [linearRow, calcValue, Variable.mass, Atom.mass]
    omega
  | mixedSkew c p =>
    have hp : p ∈ M := of_decide_eq_true ok
    have hh := h.mixed_skew c p hp
    simp only [Rule.row, lhs_linear]
    simp [linearRow, calcValue, Variable.mass, Atom.mass]
    omega
  | mixedFree p =>
    have hp : p ∈ M := of_decide_eq_true ok
    have hh := h.mixed_free p hp
    change (K.side false).free p + (K.side true).free p ≤ 15 at hh
    simp only [Rule.row, lhs_linear]
    simp [linearRow, both, calcValue, Variable.mass, Atom.mass]
    omega
  | exposedFree c p =>
    have hp : exposed P E c p := of_decide_eq_true ok
    have hh := h.exposed_free c p hp
    simp only [Rule.row, lhs_linear]
    simp [linearRow, calcValue, Variable.mass, Atom.mass]
    omega
  | exposedForeign c p =>
    have hp : exposed P E c p := of_decide_eq_true ok
    have hh := h.exposed_foreign c p hp
    simp only [Rule.row, lhs_linear]
    simp [linearRow, calcValue, Variable.mass, Atom.mass]
    omega
  | freeChosen p =>
    have hh := h.free_chosen p
    change 5*((K.side false).chosen p + (K.side true).chosen p) +
      ((K.side false).free p + (K.side true).free p) ≤ 81 at hh
    simp only [Rule.row, lhs_linear]
    simp [linearRow, both, calcValue, Variable.mass, Atom.mass]
    omega
  | freeOpposite p =>
    have hh := h.free_opposite p
    change 5*((K.side false).opposite p + (K.side true).opposite p) +
      ((K.side false).free p + (K.side true).free p) ≤ 81 at hh
    simp only [Rule.row, lhs_linear]
    simp [linearRow, both, calcValue, Variable.mass, Atom.mass]
    omega
  | degree c p opp upper =>
    have ha := h.chosen_degree c p
    have hb := h.opposite_degree c p
    cases opp <;> cases upper <;>
      simp only [Rule.row, lhs_linear] <;>
      simp only [linearRow, degreeTerms, sign, Bool.false_eq_true, ↓reduceIte,
        calc_append, calc_flat, calc_one, neg_mul, mul_one, one_mul, mul_neg,
        sum_neg_distrib, ← Nat.cast_sum, Variable.mass, Atom.mass] <;>
      simp only [calcValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Variable.mass, Atom.mass, neg_mul, one_mul, add_zero] <;> omega
  | edgeSource c p i =>
    have hh := h.edge_source c p i
    simp only [Rule.row, lhs_linear]
    simp [linearRow, calcValue, Variable.mass, Atom.mass]
    omega
  | edgeTarget c p i =>
    have hh := h.edge_target c p i
    simp only [Rule.row, lhs_linear]
    simp [linearRow, calcValue, Variable.mass, Atom.mass]
    omega
  | crossChosen c p i =>
    have hh := h.cross_chosen c p i
    simp only [Rule.row, lhs_linear]
    simp [linearRow, calcValue, Variable.mass, Atom.mass]
    omega
  | crossOpposite c p i =>
    have hh := h.cross_opposite c p i
    simp only [Rule.row, lhs_linear]
    simp [linearRow, calcValue, Variable.mass, Atom.mass]
    omega
  | nonnegative a =>
    simp only [Rule.row, lhs_linear]
    simp [linearRow, calcValue]
  | directionBound upper =>
    have h₀ := h.direction_lower false
    have h₁ := h.direction_lower true
    have ht := h.direction_sum
    cases upper <;> simp only [Rule.row, lhs_linear] <;>
      simp [linearRow, calcValue, Variable.mass, sign] <;> omega

private def rows (cert : List (Rule × ℕ)) : List (Row 225) :=
  cert.map fun entry => entry.1.row

private def combination (cert : List (Rule × ℕ)) : Q9IntegerProfileReplay.Refutation 225 :=
  .combination (cert.zipIdx.map fun (entry, i) => (i, entry.2))

def checked (P : Bool → Finset Mask) (E : Finset Mask) (cert : List (Rule × ℕ)) : Bool :=
  cert.all (fun entry => entry.1.allowed P E) &&
    Q9IntegerProfileReplay.check (rows cert) (combination cert)

theorem false_of_checked {K : ColourProfile} {P : Bool → Finset Mask} {E : Finset Mask}
    (h : Admissible K P E) (cert : List (Rule × ℕ)) (ok : checked P E cert = true) : False := by
  obtain ⟨hvalid, hcheck⟩ := Bool.and_eq_true_iff.mp ok
  apply Q9IntegerProfileReplay.false_of_checked (value K) (rows cert) (combination cert) hcheck
  intro row hr
  obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hr
  exact entry.1.valid h (List.all_eq_true.mp hvalid entry hm)

abbrev Layout := Finset Mask × Finset Mask × Mask

def layoutKeys (entries : List (Layout × List (Rule × ℕ))) : Finset Layout :=
  (entries.map Prod.fst).toFinset

def checkEntry (e : Layout × List (Rule × ℕ)) : Bool :=
  checked (fun c => if c then e.1.2.1 else e.1.1) {e.1.2.2} e.2

set_option maxHeartbeats 4000000 in
-- Elaborate the projection from the layout key to its corresponding checked row list.
theorem impossible_in_list (entries : List (Layout × List (Rule × ℕ)))
    (hchecked : entries.all checkEntry = true)
    (K : ColourProfile) (L R : Finset Mask) (p : Mask)
    (hp : (L,R,p) ∈ layoutKeys entries)
    (h : Admissible K (fun c => if c then R else L) {p}) : False := by
  have hl : (L,R,p) ∈ entries.map Prod.fst := List.mem_toFinset.mp hp
  obtain ⟨⟨layout, certificate⟩, hm, hkey⟩ := List.mem_map.mp hl
  have hv : checkEntry (layout, certificate) = true := List.all_eq_true.mp hchecked _ hm
  change layout = (L,R,p) at hkey
  subst layout
  exact false_of_checked h certificate hv

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9OneEmptyColourRows
