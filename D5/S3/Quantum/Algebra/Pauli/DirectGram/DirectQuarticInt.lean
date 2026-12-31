/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/DirectQuarticInt
   generality: I
   mirror-B: none(waiver:Parameterized checking and soundness consumed on the actual input by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; instance=D5/S3/Quantum/Algebra/Pauli/DirectGram/DirectQuarticIntLiterals.integerGrams
   digest: Checking and soundness on the named actual input for the same complex four-qubit moment theorem. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectQuarticCheck
import Mathlib.Tactic

/-! Common-denominator integer checks. The rational route is unchanged.
No concrete finite equality is accepted from the Python generator. -/

namespace PauliDirectGramDraft.Quartic

structure CommonGramNumerators where
  denominator : Nat
  holoNumerators : Array (Array Int)
  mixedNumerators : Array (Array Int)
  holoMultipliers : Array Nat
  mixedMultipliers : Array Nat
  deriving Inhabited, Repr

def CommonGramNumerators.Hnum (S : CommonGramNumerators) (D : DirectQuarticRaw)
    (p q : Pair) : Int :=
  if D.pairXor p = D.pairXor q then
    let m := D.holoMaps[D.pairXor p]!
    let l := D.holoLocations[pairNumber p]!
    let r := D.holoLocations[pairNumber q]!
    l.sign * r.sign *
      (S.holoNumerators[m.representative]!)[
        l.localIndex * D.holoGrams[m.representative]!.dimension + r.localIndex]!
  else 0

def CommonGramNumerators.Knum (S : CommonGramNumerators) (D : DirectQuarticRaw)
    (a c b d : CoeffIndex) : Int :=
  if D.orderedXor a c = D.orderedXor b d then
    let m := D.mixedMaps[D.orderedXor a c]!
    let l := D.mixedLocations[orderedPairNumber a c]!
    let r := D.mixedLocations[orderedPairNumber b d]!
    l.sign * r.sign *
      (S.mixedNumerators[m.representative]!)[
        l.localIndex * D.mixedGrams[m.representative]!.dimension + r.localIndex]!
  else 0

def normNumerator (p q : Pair) : Int :=
  if p = q then 8 * (pairMultiplicity p : Int) else 0

def CommonGramNumerators.gramNumerator (S : CommonGramNumerators)
    (D : DirectQuarticRaw) (p q : Pair) : Int :=
  S.Hnum D p q +
    (((pairPerms p).flatMap fun ac => (pairPerms q).map fun bd =>
      S.Knum D ac.1 bd.1 bd.2 ac.2).sum)

def CommonGramNumerators.CoefficientIdentity (S : CommonGramNumerators)
    (D : DirectQuarticRaw) (p q : Pair) : Prop :=
  (D.quarticCoefficient p q).im = 0 ∧
    (S.denominator : Int) *
      (normNumerator p q - (D.quarticCoefficient p q).re) = S.gramNumerator D p q

instance (S : CommonGramNumerators) (D : DirectQuarticRaw) (p q : Pair) :
    Decidable (S.CoefficientIdentity D p q) := by
  unfold CommonGramNumerators.CoefficientIdentity
  infer_instance

/-- A single array equality proves numerator scaling at every index,
including total default-zero lookups outside the array. -/
theorem mapped_int_array_get (a : Array Int) (s : Int) (i : Nat) :
    (a.map (fun x => x * s))[i]! = a[i]! * s := by
  by_cases h : i < a.size
  · simp [h]
  · simp [h, getElem!_neg]

theorem denominator_mul_entry
    (g : ExactGram) (den k : Nat) (num : Array Int)
    (hg : 0 < g.denominator)
    (hden : den = g.denominator * k)
    (hnum : num = g.numerators.map (fun x => x * (k : Int))) (i j : Nat) :
    (den : ℚ) * g.entry i j = (num[i * g.dimension + j]! : ℚ) := by
  have hgn : (g.denominator : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hg)
  rw [hnum, mapped_int_array_get]
  simp only [ExactGram.entry, hden, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  field_simp [hgn]

/-- All compatibility checks are integer array multiplication/equality,
performed once for the ten representative Grams, not once per coefficient. -/
def CommonGramNumerators.Compatible (S : CommonGramNumerators)
    (D : DirectQuarticRaw) : Prop :=
  0 < S.denominator ∧
  S.holoNumerators.size = D.holoGrams.size ∧
  S.mixedNumerators.size = D.mixedGrams.size ∧
  (∀ r : Fin D.holoGrams.size,
    0 < D.holoGrams[r.val]!.denominator ∧
    S.denominator = D.holoGrams[r.val]!.denominator * S.holoMultipliers[r.val]! ∧
    S.holoNumerators[r.val]! = D.holoGrams[r.val]!.numerators.map
      (fun x => x * (S.holoMultipliers[r.val]! : Int))) ∧
  (∀ r : Fin D.mixedGrams.size,
    0 < D.mixedGrams[r.val]!.denominator ∧
    S.denominator = D.mixedGrams[r.val]!.denominator * S.mixedMultipliers[r.val]! ∧
    S.mixedNumerators[r.val]! = D.mixedGrams[r.val]!.numerators.map
      (fun x => x * (S.mixedMultipliers[r.val]! : Int)))

instance (S : CommonGramNumerators) (D : DirectQuarticRaw) :
    Decidable (S.Compatible D) := by
  unfold CommonGramNumerators.Compatible
  infer_instance

/-- Array scaling holds at every representative index, including default-zero
lookups beyond both compatible outer arrays. -/
theorem denominator_mul_array_entry
    (grams : Array ExactGram) (nums : Array (Array Int))
    (den : Nat) (multipliers : Array Nat)
    (hsize : nums.size = grams.size)
    (hscale : ∀ r : Fin grams.size,
      0 < grams[r.val]!.denominator ∧
      den = grams[r.val]!.denominator * multipliers[r.val]! ∧
      nums[r.val]! = grams[r.val]!.numerators.map
        (fun x => x * (multipliers[r.val]! : Int)))
    (r i j : Nat) :
    (den : ℚ) * grams[r]!.entry i j =
      ((nums[r]!)[i * grams[r]!.dimension + j]! : ℚ) := by
  by_cases hr : r < grams.size
  · have hc := hscale ⟨r,hr⟩
    exact denominator_mul_entry (grams[r]!) den (multipliers[r]!) (nums[r]!)
      hc.1 hc.2.1 hc.2.2 i j
  · have hn : ¬ r < nums.size := by
      rw [hsize]
      exact hr
    have hg : grams[r]! = (default : ExactGram) := getElem!_neg grams r hr
    have hnums : nums[r]! = (default : Array Int) := getElem!_neg nums r hn
    have hentry : (default : ExactGram).entry i j = 0 := by
      change ((#[] : Array Int)[i * 0 + j]! : ℚ) / (0 : ℚ) = 0
      exact div_zero _
    have hzero (k : Nat) : (default : Array Int)[k]! = (0 : Int) :=
      getElem!_neg (default : Array Int) k (Nat.not_lt_zero k)
    simp only [hg, hnums, hentry, hzero, Int.cast_zero, mul_zero]

/-- Signed entries consume array scaling without unfolding any concrete map. -/
theorem signed_denominator_mul_array_entry
    (grams : Array ExactGram) (nums : Array (Array Int))
    (den : Nat) (multipliers : Array Nat)
    (hsize : nums.size = grams.size)
    (hscale : ∀ r : Fin grams.size,
      0 < grams[r.val]!.denominator ∧
      den = grams[r.val]!.denominator * multipliers[r.val]! ∧
      nums[r.val]! = grams[r.val]!.numerators.map
        (fun x => x * (multipliers[r.val]! : Int)))
    (r i j : Nat) (sign : Int) :
    (den : ℚ) * ((sign : ℚ) * grams[r]!.entry i j) =
      ((sign * (nums[r]!)[i * grams[r]!.dimension + j]! : Int) : ℚ) := by
  calc
    (den : ℚ) * ((sign : ℚ) * grams[r]!.entry i j) =
        (sign : ℚ) * ((den : ℚ) * grams[r]!.entry i j) :=
      mul_left_comm _ _ _
    _ = (sign : ℚ) *
        ((nums[r]!)[i * grams[r]!.dimension + j]! : ℚ) :=
      congrArg (fun z : ℚ => (sign : ℚ) * z)
        (denominator_mul_array_entry grams nums den multipliers hsize hscale r i j)
    _ = ((sign * (nums[r]!)[i * grams[r]!.dimension + j]! : Int) : ℚ) :=
      (Int.cast_mul _ _).symm

theorem CommonGramNumerators.H_scaled
    (S : CommonGramNumerators) (D : DirectQuarticRaw) (h : S.Compatible D)
    (p q : Pair) : (S.denominator : ℚ) * D.H p q = (S.Hnum D p q : ℚ) := by
  by_cases hx : D.pairXor p = D.pairXor q
  · have he := signed_denominator_mul_array_entry
      D.holoGrams S.holoNumerators S.denominator S.holoMultipliers
      h.2.1 h.2.2.2.1 (D.holoMaps[D.pairXor p]!).representative
      D.holoLocations[pairNumber p]!.localIndex
      D.holoLocations[pairNumber q]!.localIndex
      (D.holoLocations[pairNumber p]!.sign * D.holoLocations[pairNumber q]!.sign)
    simpa only [DirectQuarticRaw.H, CommonGramNumerators.Hnum, if_pos hx] using he
  · simp only [DirectQuarticRaw.H, CommonGramNumerators.Hnum, if_neg hx,
      mul_zero, Int.cast_zero]

theorem CommonGramNumerators.K_scaled
    (S : CommonGramNumerators) (D : DirectQuarticRaw) (h : S.Compatible D)
    (a c b d : CoeffIndex) :
    (S.denominator : ℚ) * D.K a c b d = (S.Knum D a c b d : ℚ) := by
  by_cases hx : D.orderedXor a c = D.orderedXor b d
  · have he := signed_denominator_mul_array_entry
      D.mixedGrams S.mixedNumerators S.denominator S.mixedMultipliers
      h.2.2.1 h.2.2.2.2 (D.mixedMaps[D.orderedXor a c]!).representative
      D.mixedLocations[orderedPairNumber a c]!.localIndex
      D.mixedLocations[orderedPairNumber b d]!.localIndex
      (D.mixedLocations[orderedPairNumber a c]!.sign *
        D.mixedLocations[orderedPairNumber b d]!.sign)
    simpa only [DirectQuarticRaw.K, CommonGramNumerators.Knum, if_pos hx] using he
  · simp only [DirectQuarticRaw.K, CommonGramNumerators.Knum, if_neg hx,
      mul_zero, Int.cast_zero]

theorem scale_list_sum {α : Type*} (den : ℚ) (xs : List α)
    (f : α → ℚ) (g : α → Int)
    (h : ∀ x ∈ xs, den * f x = (g x : ℚ)) :
    den * (xs.map f).sum = (((xs.map g).sum : Int) : ℚ) := by
  revert h
  induction xs with
  | nil => intro h; simp
  | cons x xs ih =>
    intro h
    simp only [List.map_cons, List.sum_cons, mul_add, Int.cast_add]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem scale_double_list_sum {α β : Type*} (den : ℚ) (xs : List α) (ys : List β)
    (f : α → β → ℚ) (g : α → β → Int)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, den * f x y = (g x y : ℚ)) :
    den * ((xs.flatMap fun x => ys.map (f x)).sum) =
      (((xs.flatMap fun x => ys.map (g x)).sum : Int) : ℚ) := by
  revert h
  induction xs with
  | nil => intro h; simp
  | cons x xs ih =>
    intro h
    simp only [List.flatMap_cons, List.sum_append, mul_add, Int.cast_add]
    rw [scale_list_sum den ys (f x) (g x) (h x (by simp))]
    rw [ih (fun a ha => h a (by simp [ha]))]

theorem CommonGramNumerators.gram_scaled
    (S : CommonGramNumerators) (D : DirectQuarticRaw) (h : S.Compatible D)
    (p q : Pair) :
    (S.denominator : ℚ) * D.gramCoefficient p q = (S.gramNumerator D p q : ℚ) := by
  unfold DirectQuarticRaw.gramCoefficient CommonGramNumerators.gramNumerator
  rw [mul_add, S.H_scaled D h p q]
  rw [Int.cast_add]
  congr 1
  apply scale_double_list_sum
  intro ac _ bd _
  exact S.K_scaled D h ac.1 bd.1 bd.2 ac.2

theorem normCoefficient_eq_cast (D : DirectQuarticRaw) (p q : Pair) :
    D.normCoefficient p q = (normNumerator p q : ℚ) := by
  by_cases hp : p = q <;> simp [DirectQuarticRaw.normCoefficient,normNumerator,hp]

/-- Integer coefficient checking is a sound replacement for the old Rat
check once the one-time integer scaling compatibility is kernel checked. -/
theorem CommonGramNumerators.coefficient_sound
    (S : CommonGramNumerators) (D : DirectQuarticRaw) (hc : S.Compatible D)
    (p q : Pair) (h : S.CoefficientIdentity D p q) : D.CoefficientIdentity p q := by
  refine ⟨h.1,?_⟩
  have hd : (S.denominator : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hc.1)
  have he := congrArg (fun z : Int => (z : ℚ)) h.2
  push_cast at he
  apply mul_left_cancel₀ hd
  rw [S.gram_scaled D hc p q]
  simpa only [normCoefficient_eq_cast, mul_sub] using he

def checkIntRowColumns (S : CommonGramNumerators) (D : DirectQuarticRaw)
    (p : Pair) (columns : Array Nat) : Bool :=
  allFin columns.size fun k =>
    match D.decodePair columns[k.val]! with
    | none => false
    | some q => decide (S.CoefficientIdentity D p q)

def checkIntSupportedRow (S : CommonGramNumerators) (D : DirectQuarticRaw)
    (p : Pair) : Bool :=
  checkIntRowColumns S D p D.holoPairsByXor[D.pairXor p]!

theorem checkIntRowColumns_sound
    (S : CommonGramNumerators) (D : DirectQuarticRaw) (hc : S.Compatible D)
    (p : Pair) (columns : Array Nat) (h : checkIntRowColumns S D p columns = true)
    (k : Fin columns.size) (q : Pair) (hq : D.decodePair columns[k.val]! = some q) :
    D.CoefficientIdentity p q := by
  have hk := allFin_sound columns.size _ h k
  have hchecked : decide (S.CoefficientIdentity D p q) = true := by simpa only [hq] using hk
  exact S.coefficient_sound D hc p q (of_decide_eq_true hchecked)

end PauliDirectGramDraft.Quartic
