/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedRowCatalogue
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A checked incidence row is a consequence of the geometric counts. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedProfileRows
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9IntegerProfileReplay

/-! A checked incidence row is a consequence of the geometric counts. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9DisconnectedRowCatalogue

open Finset
open scoped BigOperators
open Q9MonochromaticProfiles (Mask maskFlip)
open Q9SevenPureNumericalProfile (Counts Admissible mixed exposed)
open Q9DisconnectedProfileCaps (Caps)
open Q9DisconnectedProfileRows (receiverCap receiver_row mixed_five_free_rows)
open Q9ProfileRows
open Q9IntegerProfileReplay (Row lhs)

private def masks := List.finRange 16
private def axes := List.finRange 4
private def colours := [false, true]
private def pairs : List (ℕ × ℕ) :=
  [(1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 1), (2, 2), (3, 1), (4, 1), (5, 1)]

private theorem pairsFinset :
    (⟨(pairs : Multiset (ℕ × ℕ)), by decide⟩ : Finset (ℕ × ℕ)) = mixedPairs := by decide

private def isExposed (P : Bool → Finset Mask) (p : Mask) : Bool :=
  axes.any (fun i => decide (maskFlip p i ∈ mixed P))

private theorem isExposed_eq (P : Bool → Finset Mask) (p : Mask) :
    isExposed P p = true ↔ exposed P p := by
  simp [isExposed, axes, exposed]

/-- Fixed order for the common columns, then mixed pairs in mask order. The order of
the exposure suffix is read from the saved instance. Its bank membership is checked. -/
def profileColumns (P : Bool → Finset Mask) (exposures : List (Bool × Mask)) : Array Variable :=
  let banks (v : Bool → Mask → Variable) := colours.flatMap fun c => masks.map (v c)
  (banks .chosen ++ banks .opposite ++ banks .free ++
    colours.flatMap (fun c => masks.flatMap (fun p => axes.map (Variable.edge c p))) ++
    colours.map Variable.direction ++
    masks.flatMap (fun p =>
      if p ∈ mixed P then pairs.map (fun ab => Variable.mix p ab.1 ab.2) else []) ++
    exposures.map (fun cp => Variable.exposure cp.1 cp.2)).toArray

/-- The exposure suffix can list the exposed pure columns in any order. -/
def checkExposures (P : Bool → Finset Mask) (exposures : List (Bool × Mask)) : Bool :=
  decide (exposures.Perm (colours.flatMap fun c =>
    (masks.filter fun p => decide (p ∈ P c) && isExposed P p).map (fun p => (c, p))))

/-- The equality variants carry a flag for their reverse inequality. -/
inductive Spec where
  | nonneg (v : Variable)
  | chosenLowerPure (c : Bool) (p : Mask)
  | chosenLowerMixed (c : Bool) (p : Mask)
  | chosenZero (c : Bool) (p : Mask)
  | chosenUpperMixed (c : Bool) (p : Mask)
  | chosenUpper (c : Bool) (p : Mask)
  | oppositeUpper (c : Bool) (p : Mask)
  | freeUpper (c : Bool) (p : Mask)
  | exposureUpper (c : Bool) (p : Mask)
  | edgeUpper (c : Bool) (p : Mask) (i : Fin 4)
  | directionLower (c : Bool)
  | directionUpper (c : Bool)
  | mixUpper (p : Mask) (a b : ℕ)
  | chosenSum (c : Bool) (reverse : Bool)
  | oppositeSum (c : Bool) (reverse : Bool)
  | freeSum (c : Bool) (reverse : Bool)
  | edgeSum (c : Bool) (i : Fin 4) (reverse : Bool)
  | chosenDegree (c : Bool) (p : Mask) (reverse : Bool)
  | oppositeDegree (c : Bool) (p : Mask) (reverse : Bool)
  | edgeSource (c : Bool) (p : Mask) (i : Fin 4)
  | edgeTarget (c : Bool) (p : Mask) (i : Fin 4)
  | edgeOtherSource (c : Bool) (p : Mask) (i : Fin 4)
  | edgeOtherTarget (c : Bool) (p : Mask) (i : Fin 4)
  | edgeOverlap (c : Bool) (p : Mask) (i : Fin 4)
  | crossChosen (c : Bool) (p : Mask) (i : Fin 4)
  | crossOpposite (c : Bool) (p : Mask) (i : Fin 4)
  | directionSum (reverse : Bool)
  | totalCap (p : Mask)
  | mixedOneHot (p : Mask) (reverse : Bool)
  | mixedChosen (c : Bool) (p : Mask) (reverse : Bool)
  | mixedOpposite (p : Mask)
  | mixedFree (c : Bool) (p : Mask)
  | receiver (c : Bool) (p : Mask)
  | mixedFiveFree (c : Bool) (p : Mask)
  | mixedFiveOpposite (c : Bool) (p : Mask)
  | exposedJoint (c : Bool) (p : Mask)
  | interiorJoint (c : Bool) (p : Mask)
  | oppositeZero (c : Bool) (p : Mask)
  | exposedChosen (c : Bool) (p : Mask)
  | exposureCap (c : Bool) (p : Mask)
  | exposureLink (c : Bool) (p : Mask) (i : Fin 4)
  | exposedFree (c : Bool) (p : Mask) (i : Fin 4)
  | exposedForeign (c : Bool) (p : Mask) (i : Fin 4)
  | midpointBank (p q r : Mask) (i j : Fin 4)
  | midpointJoint (p q r : Mask) (i j : Fin 4)

private def requirements (P : Bool → Finset Mask) : Spec → Prop
  | .chosenLowerPure c p => p ∈ P c
  | .chosenZero c p => p ∈ P (!c)
  | .chosenLowerMixed _ p | .chosenUpperMixed _ p | .mixedOneHot p _
    | .mixedChosen _ p _ | .mixedOpposite p | .mixedFree _ p | .receiver _ p
    | .mixedFiveFree _ p | .mixedFiveOpposite _ p => p ∈ mixed P
  | .exposedJoint c p | .exposedChosen c p | .exposureCap c p =>
    p ∈ P c ∧ isExposed P p = true
  | .interiorJoint c p => p ∈ P c ∧ isExposed P p = false
  | .oppositeZero c p =>
    p ∈ P c ∧ ((univ : Finset (Fin 4)).filter (fun i => maskFlip p i ∈ mixed P)).card ≤ 2
  | .exposureLink c p i | .exposedFree c p i | .exposedForeign c p i =>
    p ∈ P c ∧ maskFlip p i ∈ mixed P
  | .midpointBank p q r i j | .midpointJoint p q r i j =>
    p ∈ P false ∧ q ∈ P true ∧ r ∈ mixed P ∧ maskFlip r i = p ∧ maskFlip r j = q
  | _ => True

private instance (P : Bool → Finset Mask) (s : Spec) : Decidable (requirements P s) := by
  cases s <;> simp only [requirements] <;> infer_instance

private abbrev Terms := List (Variable × ℤ)
private abbrev Form := Terms × ℤ

private def weighted {α : Type} (xs : List α) (v : α → Variable) (w : α → ℤ) : Terms :=
  xs.map fun a => (v a, w a)

private def bankSum (v : Mask → Variable) (c : Bool) (w : ℤ) : Form :=
  (weighted masks v (fun _ => 1) ++ [(.direction c, -w)], 0)

private def degree (v : Variable) (c : Bool) (p : Mask) (target : Fin 4 → Mask) : Form :=
  ((v, 3) :: (.free c p, -1) :: weighted axes (fun i => .edge c (target i) i) (fun _ => -1), 0)

private def oppositeTerms (p : Mask) : Terms :=
  [(.opposite false p, 1), (.opposite true p, 1)]

private def jointTerms (p : Mask) : Terms :=
  [(.chosen false p, 2), (.chosen true p, 2)] ++ oppositeTerms p

private def largePair (c : Bool) : ℕ × ℕ := if c then (1, 5) else (5, 1)

private def largeMix (c : Bool) (p : Mask) : Variable :=
  .mix p (largePair c).1 (largePair c).2

private def selectors (p : Mask) (w : (ℕ × ℕ) → ℤ) : Terms :=
  weighted pairs (fun ab => .mix p ab.1 ab.2) w

private def orient (reverse : Bool) (row : Form) : Form :=
  if reverse then (row.1.map (fun t => (t.1, -t.2)), -row.2) else row

private def form : Spec → Form
  | .nonneg v => ([(v, -1)], 0)
  | .chosenLowerPure c p | .chosenLowerMixed c p => ([(.chosen c p, -1)], -1)
  | .chosenZero c p => ([(.chosen c p, 1)], 0)
  | .chosenUpperMixed c p => ([(.chosen c p, 1)], 5)
  | .chosenUpper c p => ([(.chosen c p, 1)], 16)
  | .oppositeUpper c p => ([(.opposite c p, 1)], 16)
  | .freeUpper c p => ([(.free c p, 1)], 48)
  | .exposureUpper c p => ([(.exposure c p, 1)], 1)
  | .edgeUpper c p i => ([(.edge c p i, 1)], 16)
  | .directionLower c => ([(.direction c, -1)], -11)
  | .directionUpper c => ([(.direction c, 1)], 32)
  | .mixUpper p a b => ([(.mix p a b, 1)], 1)
  | .chosenSum c r => orient r (bankSum (.chosen c) c 3)
  | .oppositeSum c r => orient r (bankSum (.opposite c) c 3)
  | .freeSum c r => orient r (bankSum (.free c) c 5)
  | .edgeSum c i r => orient r (bankSum (fun p => .edge c p i) c 1)
  | .chosenDegree c p r => orient r (degree (.chosen c p) c p (fun _ => p))
  | .oppositeDegree c p r => orient r (degree (.opposite c p) c p (maskFlip p))
  | .edgeSource c p i => ([(.edge c p i, 1), (.chosen c p, -1)], 0)
  | .edgeTarget c p i => ([(.edge c p i, 1), (.opposite c (maskFlip p i), -1)], 0)
  | .edgeOtherSource c p i => ([(.edge c p i, 1), (.chosen (!c) p, 1)], 16)
  | .edgeOtherTarget c p i => ([(.edge c p i, 1), (.opposite (!c) (maskFlip p i), 1)], 16)
  | .edgeOverlap c p i => ([(.chosen c p, 1), (.opposite c (maskFlip p i), 1), (.edge c p i, -1)], 16)
  | .crossChosen c p i => ([(.chosen c p, 1), (.chosen (!c) (maskFlip p i), 1)], 16)
  | .crossOpposite c p i => ([(.chosen c p, 1), (.opposite (!c) (maskFlip p i), 1)], 16)
  | .directionSum r => orient r ([(.direction false, 1), (.direction true, 1)], 43)
  | .totalCap p => ([(.chosen false p, 1), (.chosen true p, 1)] ++ oppositeTerms p, 17)
  | .mixedOneHot p r => orient r (selectors p (fun _ => 1), 1)
  | .mixedChosen c p r =>
    orient r ((.chosen c p, 1) :: selectors p (fun ab => -(mixedChosenWeight c ab : ℤ)), 0)
  | .mixedOpposite p =>
    (oppositeTerms p ++ selectors p (fun ab => -(mixedOppositeBudget ab : ℤ)), 0)
  | .mixedFree c p => ([(.free c p, 1), (largeMix c p, 3), (.chosen c p, -3)], 0)
  | .receiver c p =>
    ((.opposite (!c) p, 1) :: selectors p (fun ab => -(receiverCap (mixedChosenWeight c ab) : ℤ)), 0)
  | .mixedFiveFree c p => ([(.free c p, 1), (largeMix c p, 48), (.opposite c p, -2)], 48)
  | .mixedFiveOpposite c p => ([(.opposite c p, 2), (largeMix c p, 32), (.free c p, -1)], 32)
  | .exposedJoint _ p => (jointTerms p, 29)
  | .interiorJoint _ p => (jointTerms p, 30)
  | .oppositeZero c p => ([(.opposite (!c) p, 1)], 0)
  | .exposedChosen c p => ([(.chosen c p, 1)], 14)
  | .exposureCap c p => ([(.chosen c p, 1), (.exposure c p, 6)], 14)
  | .exposureLink c p i => ([(largeMix (!c) (maskFlip p i), 1), (.exposure c p, -1)], 0)
  | .exposedFree c p _ => ([(.free c p, 1), (.chosen c p, 5)], 74)
  | .exposedForeign c p _ => ([(.chosen c p, 2), (.opposite c p, 1), (.opposite (!c) p, 2)], 29)
  | .midpointBank p q r _ _ => ([(.chosen false p, 1), (.chosen true q, 1)] ++ oppositeTerms r, 32)
  | .midpointJoint p q r _ _ => (jointTerms p ++ jointTerms r ++ jointTerms q, 76)

private def evalTerms (x : Variable → ℤ) (ts : Terms) : ℤ :=
  (ts.map (fun t => t.2 * x t.1)).sum

@[simp] private theorem evalTerms_nil (x : Variable → ℤ) : evalTerms x [] = 0 := rfl

@[simp] private theorem evalTerms_cons (x : Variable → ℤ) (v : Variable) (a : ℤ) (ts : Terms) :
    evalTerms x ((v, a) :: ts) = a * x v + evalTerms x ts := rfl

@[simp] private theorem evalTerms_append (x : Variable → ℤ) (s t : Terms) :
    evalTerms x (s ++ t) = evalTerms x s + evalTerms x t := by
  simp only [evalTerms, List.map_append, List.sum_append_int]

private theorem evalTerms_neg (x : Variable → ℤ) (ts : Terms) :
    evalTerms x (ts.map (fun t => (t.1, -t.2))) = -evalTerms x ts := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨v, a⟩ := t
    simp [ih, neg_mul, add_comm]

private theorem evalTerms_finRange (x : Variable → ℤ) {n : ℕ}
    (v : Fin n → Variable) (w : Fin n → ℤ) :
    evalTerms x (weighted (List.finRange n) v w) = ∑ i : Fin n, w i * x (v i) := by
  simp [Fin.univ_def, Finset.sum_eq_multiset_sum, evalTerms, weighted, Function.comp_def]

private theorem evalTerms_selectors (x : Variable → ℤ) (p : Mask) (w : (ℕ × ℕ) → ℤ) :
    evalTerms x (selectors p w) = ∑ ab ∈ mixedPairs, w ab * x (.mix p ab.1 ab.2) := by
  simp [← pairsFinset, selectors, evalTerms, weighted, Function.comp_def]

private theorem orient_sound (x : Variable → ℤ) (r : Bool) (row : Form)
    (h : evalTerms x row.1 = row.2) : evalTerms x (orient r row).1 ≤ (orient r row).2 := by
  cases r <;> simp [orient, evalTerms_neg, h]

private theorem noExposure {P : Bool → Finset Mask} {p : Mask}
    (h : isExposed P p = false) : ¬ exposed P p := by
  intro he
  have ht := (isExposed_eq P p).mpr he
  simp [h] at ht

set_option maxHeartbeats 1200000 in
private theorem form_sound {K : Counts} {P : Bool → Finset Mask}
    (ha : Admissible K P false) (hb : Caps K P) (s : Spec) (hs : requirements P s) :
    evalTerms (eval K P) (form s).1 ≤ (form s).2 := by
  -- The finite sums are converted once per row family. The remaining goals are linear.
  cases s <;> simp only [requirements] at hs
  case nonneg v =>
    have h := eval_nonneg (K := K) (pure := P) v
    simp [form]
    omega
  case chosenLowerPure c p =>
    have h := chosen_lower_pure ha c p hs
    simp [form]
    omega
  case chosenLowerMixed c p =>
    have h := chosen_lower_mixed ha c p hs
    simp [form]
    omega
  case chosenZero c p =>
    simpa [form] using (le_of_eq (chosen_zero_of_other_pure ha c p hs))
  case chosenUpperMixed c p =>
    simpa [form] using chosen_upper_mixed ha c p hs
  case chosenUpper c p =>
    simpa [form] using chosen_upper (pure := P) hb.toProbeBounds c p
  case oppositeUpper c p =>
    simpa [form] using opposite_upper (pure := P) hb.toProbeBounds c p
  case freeUpper c p =>
    simpa [form] using free_upper (pure := P) hb.toProbeBounds c p
  case exposureUpper c p =>
    simpa [form] using exposure_upper (K := K) (pure := P) c p
  case edgeUpper c p i =>
    simpa [form] using edge_upper (pure := P) hb.toProbeBounds c p i
  case directionLower c =>
    have h := direction_lower ha c
    simp [form]
    omega
  case directionUpper c =>
    simpa [form] using direction_upper (pure := P) hb.toProbeBounds c
  case mixUpper p a b =>
    simpa [form] using mix_upper (K := K) (pure := P) p a b
  case chosenSum c r =>
    simp only [form]
    apply orient_sound
    have h := chosen_sum ha c
    simp [bankSum, masks, evalTerms_finRange]
    rw [h]
    omega
  case oppositeSum c r =>
    simp only [form]
    apply orient_sound
    have h := opposite_sum ha c
    simp [bankSum, masks, evalTerms_finRange]
    rw [h]
    omega
  case freeSum c r =>
    simp only [form]
    apply orient_sound
    have h := free_sum ha c
    simp [bankSum, masks, evalTerms_finRange]
    rw [h]
    omega
  case edgeSum c i r =>
    simp only [form]
    apply orient_sound
    have h := edge_sum ha c i
    simp [bankSum, masks, evalTerms_finRange]
    rw [h]
    omega
  case chosenDegree c p r =>
    simp only [form]
    apply orient_sound
    have h := chosen_degree ha c p
    simp [degree, axes, evalTerms_finRange, neg_one_mul, sum_neg_distrib]
    omega
  case oppositeDegree c p r =>
    simp only [form]
    apply orient_sound
    have h := opposite_degree ha c p
    simp [degree, axes, evalTerms_finRange, neg_one_mul, sum_neg_distrib]
    omega
  case edgeSource c p i =>
    have h := edge_source ha c p i
    simp [form]
    omega
  case edgeTarget c p i =>
    have h := edge_target ha c p i
    simp [form]
    omega
  case edgeOtherSource c p i =>
    simpa [form] using edge_other_source (pure := P) hb.toProbeBounds c p i
  case edgeOtherTarget c p i =>
    simpa [form] using edge_other_target (pure := P) hb.toProbeBounds c p i
  case edgeOverlap c p i =>
    have h := edge_overlap ha c p i
    simp [form]
    omega
  case crossChosen c p i =>
    have h := hb.crossChosen c p i
    simp [form, eval, value]
    omega
  case crossOpposite c p i =>
    have h := hb.crossOpposite c p i
    simp [form, eval, value]
    omega
  case directionSum r =>
    simp only [form]
    apply orient_sound
    simpa using direction_sum ha
  case totalCap p =>
    have h := total_cap ha p
    simp [total, totalChosen, totalOpposite] at h
    simpa [form, oppositeTerms, add_assoc] using h
  case mixedOneHot p r =>
    simp only [form]
    apply orient_sound
    simpa [evalTerms_selectors] using mixed_one_hot ha p hs
  case mixedChosen c p r =>
    simp only [form]
    apply orient_sound
    have h := mixed_chosen ha c p hs
    simp [evalTerms_selectors, neg_mul, sum_neg_distrib]
    omega
  case mixedOpposite p =>
    have h := mixed_opposite_cap ha p hs
    simp only [totalOpposite] at h
    simp [form, oppositeTerms, evalTerms_selectors, neg_mul, sum_neg_distrib]
    omega
  case mixedFree c p =>
    have h := mixed_free_selector ha c p hs
    change eval K P (.free c p) + 3 * eval K P (largeMix c p) ≤ 3 * eval K P (.chosen c p) at h
    simp [form]
    omega
  case receiver c p =>
    have h := receiver_row ha hb c p hs
    simp [form, evalTerms_selectors, neg_mul, sum_neg_distrib]
    omega
  case mixedFiveFree c p =>
    have h := (mixed_five_free_rows hb c p hs).1
    change eval K P (.free c p) + 48 * eval K P (largeMix c p) ≤ 48 + 2 * eval K P (.opposite c p) at h
    simp [form]
    omega
  case mixedFiveOpposite c p =>
    have h := (mixed_five_free_rows hb c p hs).2
    change 2 * eval K P (.opposite c p) + 32 * eval K P (largeMix c p) ≤ 32 + eval K P (.free c p) at h
    simp [form]
    omega
  case exposedJoint c p =>
    have h := exposed_joint_cap ha c p hs.1 ((isExposed_eq P p).mp hs.2)
    simp [joint, total, totalChosen, totalOpposite] at h
    simp [form, jointTerms, oppositeTerms]
    omega
  case interiorJoint c p =>
    have h := interior_joint_cap ha c p hs.1 (noExposure hs.2)
    simp [joint, total, totalChosen, totalOpposite] at h
    simp [form, jointTerms, oppositeTerms]
    omega
  case oppositeZero c p =>
    simpa [form] using opposite_zero_of_mixed_degree_le_two ha c p hs.1 hs.2
  case exposedChosen c p =>
    simpa [form] using exposed_chosen_cap ha c p hs.1 ((isExposed_eq P p).mp hs.2)
  case exposureCap c p =>
    simpa [form, add_assoc] using exposure_cap ha c p hs.1 ((isExposed_eq P p).mp hs.2)
  case exposureLink c p i =>
    have h := exposure_link c p i hs.1 hs.2 (K := K)
    cases c <;>
      simp [form, largeMix, largePair, mixedLargePairs_false, mixedLargePairs_true] at h ⊢ <;> omega
  case exposedFree c p i =>
    have h := hb.exposedFree c p hs.1 ⟨i, hs.2⟩
    simp [form, eval, value]
    omega
  case exposedForeign c p i =>
    have h := hb.exposedForeign c p hs.1 ⟨i, hs.2⟩
    simp [form, eval, value]
    omega
  case midpointBank p q r i j =>
    obtain ⟨hp, hq, hr, hi, hj⟩ := hs
    have h := (midpoint_caps ha p q r i j hp hq hr hi hj).1
    simpa [form, oppositeTerms, totalOpposite, add_assoc] using h
  case midpointJoint p q r i j =>
    obtain ⟨hp, hq, hr, hi, hj⟩ := hs
    have h := (midpoint_caps ha p q r i j hp hq hr hi hj).2
    simp [joint, total, totalChosen, totalOpposite] at h
    simp [form, jointTerms, oppositeTerms]
    omega

private def reindexTerms {n : ℕ} (columns : Fin n → Variable) (row : Row n) : Terms :=
  row.terms.map fun t => (columns t.1, t.2)

private def checkRow {n : ℕ} (P : Bool → Finset Mask) (columns : Fin n → Variable)
    (row : Row n) (s : Spec) : Bool :=
  decide (requirements P s) && decide (row.rhs = (form s).2) &&
    decide ((reindexTerms columns row).Perm (form s).1)

/-- A certificate carries one catalogue entry per static row, in replay order. -/
def checkRows {n : ℕ} (P : Bool → Finset Mask) (columns : Fin n → Variable) :
    List (Row n) → List Spec → Bool
  | [], [] => true
  | row :: rows, s :: specs => checkRow P columns row s && checkRows P columns rows specs
  | _, _ => false

private theorem checkRow_sound {n : ℕ} {K : Counts} {P : Bool → Finset Mask}
    (ha : Admissible K P false) (hb : Caps K P) (columns : Fin n → Variable)
    (row : Row n) (s : Spec) (h : checkRow P columns row s = true) :
    lhs (fun i => eval K P (columns i)) row ≤ row.rhs := by
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hs, hrhs⟩, hterms⟩ := h
  have heval := (hterms.map (fun t => t.2 * eval K P t.1)).sum_eq
  have hlhs : lhs (fun i => eval K P (columns i)) row = evalTerms (eval K P) (form s).1 := by
    simpa [reindexTerms, lhs, evalTerms, Function.comp_def] using heval
  rw [hlhs, hrhs]
  exact form_sound ha hb s hs

theorem checkRows_sound {n : ℕ} {K : Counts} {P : Bool → Finset Mask}
    (ha : Admissible K P false) (hb : Caps K P) (columns : Fin n → Variable)
    (rows : List (Row n)) (specs : List Spec) (h : checkRows P columns rows specs = true)
    (row : Row n) (hm : row ∈ rows) :
    lhs (fun i => eval K P (columns i)) row ≤ row.rhs := by
  induction rows generalizing specs with
  | nil => simp at hm
  | cons head tail ih =>
    cases specs with
    | nil => simp [checkRows] at h
    | cons s specs =>
      obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hm with he | he
      · subst row
        exact checkRow_sound ha hb columns head s hs
      · exact ih specs ht he

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9DisconnectedRowCatalogue
