/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FixedCapSubcriticalDeterminant
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FixedCapAnchorRadial.fixed_cap_anchor_global_infimum; instance=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FixedCapSubcriticalDeterminant.clearedEntries_pos
   digest: Exact determinant positivity for a subcritical cap and separated depths. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapSubcritical.MeanCoefficients
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapSubcritical.GapAndMixedCoefficients

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapSubcriticalDeterminant

namespace RootCoefficient

def value (coef : RootCoefficient) (root : ℝ) : ℝ :=
  coef.constant + coef.linear * root + coef.quadratic * root^2

def add (a b : RootCoefficient) : RootCoefficient :=
  ⟨a.constant + b.constant, a.linear + b.linear, a.quadratic + b.quadratic⟩

def neg (a : RootCoefficient) : RootCoefficient :=
  ⟨-a.constant, -a.linear, -a.quadratic⟩

def mul (a b : RootCoefficient) : RootCoefficient :=
  let cubic := a.linear*b.quadratic + a.quadratic*b.linear
  let quartic := a.quadratic*b.quadratic
  ⟨a.constant*b.constant + 23040*cubic + 1221120*quartic,
   a.constant*b.linear + a.linear*b.constant - 1824*cubic - 73632*quartic,
   a.constant*b.quadratic + a.linear*b.linear + a.quadratic*b.constant + 53*cubic + 985*quartic⟩

@[simp] private theorem value_add (a b : RootCoefficient) (root : ℝ) :
    (add a b).value root = a.value root + b.value root := by
  simp [add, value]
  ring

@[simp] private theorem value_neg (a : RootCoefficient) (root : ℝ) :
    (neg a).value root = -a.value root := by
  simp [neg, value]
  ring

private theorem value_mul (a b : RootCoefficient) {root : ℝ}
    (hRoot : root^3 = 53*root^2 - 1824*root + 23040) :
    (mul a b).value root = a.value root * b.value root := by
  have hFourth : root^4 = 985*root^2 - 73632*root + 1221120 := by
    linear_combination hRoot * (root + 53)
  simp [mul, value]
  linear_combination
    -(a.linear*b.quadratic + a.quadratic*b.linear : ℝ)*hRoot
    -(a.quadratic*b.quadratic : ℝ)*hFourth

end RootCoefficient

def Term.value (term : Term) (root r s w : ℝ) : ℝ :=
  term.coefficient.value root * r^term.firstPower * s^term.secondPower * w^term.thirdPower

def Term.mul (a b : Term) : Term :=
  ⟨a.firstPower + b.firstPower, a.secondPower + b.secondPower,
    a.thirdPower + b.thirdPower,
    a.coefficient.mul b.coefficient⟩

private theorem Term.value_mul (a b : Term) {root r s w : ℝ}
    (hRoot : root^3 = 53*root^2 - 1824*root + 23040) :
    (a.mul b).value root r s w = a.value root r s w * b.value root r s w := by
  simp [Term.mul, value, RootCoefficient.value_mul _ _ hRoot, pow_add]
  ring

def value (table : List Term) (root r s w : ℝ) : ℝ :=
  (table.map fun term => term.value root r s w).sum

@[simp] private theorem value_nil (root r s w : ℝ) : value [] root r s w = 0 := rfl

@[simp] private theorem value_cons (term : Term) (terms : List Term) (root r s w : ℝ) :
    value (term :: terms) root r s w = term.value root r s w + value terms root r s w := rfl

private def key (term : Term) : ℕ :=
  1024*term.firstPower + 32*term.secondPower + term.thirdPower

private def bitSort : ℕ → List Term → List Term
  | 0, terms => terms
  | _+1, [] => []
  | _+1, [term] => [term]
  | n+1, terms@(_ :: _ :: _) =>
    let left := fun term => !(key term).testBit n
    bitSort n (terms.filter left) ++ bitSort n (terms.filter fun term => !left term)

private theorem bitSort_perm (n : ℕ) (terms : List Term) :
    (bitSort n terms).Perm terms := by
  induction n generalizing terms with
  | zero => rfl
  | succ n ih =>
    cases terms with
    | nil => rfl
    | cons term terms =>
      cases terms with
      | nil => rfl
      | cons hd tl =>
        simp only [bitSort]
        exact ((ih _).append (ih _)).trans (List.filter_append_perm _ _)

private def combineHead (term : Term) : List Term → List Term
  | [] => [term]
  | head :: tail =>
    if term.firstPower = head.firstPower ∧ term.secondPower = head.secondPower ∧
       term.thirdPower = head.thirdPower then
      {head with coefficient := term.coefficient.add head.coefficient} :: tail
    else term :: head :: tail

private theorem value_combineHead (term : Term) (terms : List Term) (root r s w : ℝ) :
    value (combineHead term terms) root r s w =
      term.value root r s w + value terms root r s w := by
  cases terms with
  | nil => simp [combineHead]
  | cons head tail =>
    simp only [combineHead]
    split
    · rename_i h
      simp [Term.value, h.1, h.2.1, h.2.2]
      ring
    · rfl

private def normalize (terms : List Term) : List Term :=
  (bitSort 15 terms).foldr combineHead []

private theorem value_normalize (terms : List Term) (root r s w : ℝ) :
    value (normalize terms) root r s w = value terms root r s w := by
  have hFold (xs : List Term) :
      value (xs.foldr combineHead []) root r s w = value xs root r s w := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [List.foldr_cons, value_combineHead, ih, value_cons]
  unfold normalize
  rw [hFold]
  exact ((bitSort_perm 15 terms).map _).sum_eq

private theorem value_append (a b : List Term) (root r s w : ℝ) :
    value (a ++ b) root r s w = value a root r s w + value b root r s w := by
  simp [value]

def add (a b : List Term) : List Term := normalize (a ++ b)

private theorem value_add (a b : List Term) (root r s w : ℝ) :
    value (add a b) root r s w = value a root r s w + value b root r s w := by
  rw [add, value_normalize, value_append]

private theorem value_scaleTerm (a : Term) (terms : List Term) {root r s w : ℝ}
    (hRoot : root^3 = 53*root^2 - 1824*root + 23040) :
    value (terms.map a.mul) root r s w = a.value root r s w * value terms root r s w := by
  induction terms with
  | nil => simp
  | cons head tail ih =>
    simp only [List.map_cons, value_cons, Term.value_mul _ _ hRoot, ih, mul_add]

def mul (a b : List Term) : List Term :=
  normalize (a.flatMap (fun term => b.map term.mul))

private theorem value_mul (a b : List Term) {root r s w : ℝ}
    (hRoot : root^3 = 53*root^2 - 1824*root + 23040) :
    value (mul a b) root r s w = value a root r s w * value b root r s w := by
  rw [mul, value_normalize]
  induction a with
  | nil => simp
  | cons head tail ih =>
    simp only [List.flatMap_cons, value_append, value_scaleTerm _ _ hRoot, ih, value_cons, add_mul]

structure SparsePolynomial where
  terms : List Term

namespace SparsePolynomial

def constant (n : ℤ) : SparsePolynomial := ⟨[⟨0, 0, 0, ⟨n,0,0⟩⟩]⟩

def root : SparsePolynomial := ⟨[⟨0, 0, 0, ⟨0,1,0⟩⟩]⟩
def first : SparsePolynomial := ⟨[⟨1, 0, 0, ⟨1,0,0⟩⟩]⟩
def second : SparsePolynomial := ⟨[⟨0, 1, 0, ⟨1,0,0⟩⟩]⟩
def third : SparsePolynomial := ⟨[⟨0, 0, 1, ⟨1,0,0⟩⟩]⟩

instance (n : ℕ) : OfNat SparsePolynomial n := ⟨constant n⟩
instance : Add SparsePolynomial := ⟨fun a b => ⟨add a.terms b.terms⟩⟩
instance : Mul SparsePolynomial := ⟨fun a b => ⟨mul a.terms b.terms⟩⟩
instance : Neg SparsePolynomial := ⟨fun a => ⟨a.terms.map fun x =>
  {x with coefficient := x.coefficient.neg}⟩⟩
instance : Sub SparsePolynomial := ⟨fun a b => a + -b⟩

def pow (a : SparsePolynomial) : ℕ → SparsePolynomial
  | 0 => 1
  | n+1 => pow a n * a

instance : Pow SparsePolynomial ℕ := ⟨pow⟩

def value (p : SparsePolynomial) (root r s w : ℝ) : ℝ :=
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapSubcriticalDeterminant.value p.terms root r s w

@[simp] private theorem value_ofNat (n : ℕ) (root r s w : ℝ) :
    (OfNat.ofNat n : SparsePolynomial).value root r s w = n := by
  change D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapSubcriticalDeterminant.value [⟨0,0,0,⟨(n : ℤ),0,0⟩⟩] root r s w = _
  simp [Term.value, RootCoefficient.value]

@[simp] private theorem root_value (z r s w : ℝ) : root.value z r s w = z := by
  simp [root, value, Term.value, RootCoefficient.value]

@[simp] private theorem first_value (z r s w : ℝ) : first.value z r s w = r := by
  simp [first, value, Term.value, RootCoefficient.value]

@[simp] private theorem second_value (z r s w : ℝ) : second.value z r s w = s := by
  simp [second, value, Term.value, RootCoefficient.value]

@[simp] private theorem third_value (z r s w : ℝ) : third.value z r s w = w := by
  simp [third, value, Term.value, RootCoefficient.value]

@[simp] private theorem add_value (a b : SparsePolynomial) (z r s w : ℝ) :
    (a + b).value z r s w = a.value z r s w + b.value z r s w :=
  value_add a.terms b.terms z r s w

@[simp] private theorem mul_value (a b : SparsePolynomial) {z r s w : ℝ}
    (hz : z^3 = 53*z^2 - 1824*z + 23040) :
    (a * b).value z r s w = a.value z r s w * b.value z r s w :=
  value_mul a.terms b.terms hz

@[simp] private theorem neg_value (a : SparsePolynomial) (z r s w : ℝ) :
    (-a).value z r s w = -a.value z r s w := by
  rcases a with ⟨a⟩
  change D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapSubcriticalDeterminant.value
    (a.map fun x => {x with coefficient := x.coefficient.neg}) z r s w =
    -D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapSubcriticalDeterminant.value a z r s w
  induction a with
  | nil => simp
  | cons head tail ih =>
    simp [ih, Term.value, add_comm]

@[simp] private theorem sub_value (a b : SparsePolynomial) (z r s w : ℝ) :
    (a - b).value z r s w = a.value z r s w - b.value z r s w := by
  change (a + -b).value z r s w = _
  rw [add_value, neg_value, sub_eq_add_neg]

@[simp] private theorem pow_value (a : SparsePolynomial) (n : ℕ) {z r s w : ℝ}
    (hz : z^3 = 53*z^2 - 1824*z + 23040) :
    (a ^ n).value z r s w = a.value z r s w ^ n := by
  induction n with
  | zero =>
    change (1 : SparsePolynomial).value z r s w = _
    rw [pow_zero]
    exact (value_ofNat 1 z r s w).trans Nat.cast_one
  | succ n ih =>
    change ((a ^ n) * a).value z r s w = _
    rw [mul_value _ _ hz, ih, pow_succ]

end SparsePolynomial

open SparsePolynomial in
def subcriticalEntries : SparsePolynomial × SparsePolynomial × SparsePolynomial :=
  let T := 24*(1+first)
  let C := root*first
  let s := second
  let Z := 1+s
  let S := 1+third
  let Y := T*S*(1+2*s)
  let X := C*Z
  let L := Y-X
  let Q := 8*T^2-7*C*T+6*C^2
  let W := (T-C)*S^4
  let mean := 6*X^4*(s^4*Z^2+6*s^2*Z^4+Z^6)
    + X^3*Y*(s^6-22*s^4*Z^2-99*s^2*Z^4-24*Z^6)
    + X^2*Y^2*(18*s^4*Z^2+108*s^2*Z^4+66*Z^6)
    + X*Y^3*(-s^4*Z^2-74*s^2*Z^4-69*Z^6)
    + 24*Y^4*(s^2*Z^4+Z^6)
  let mixed := 24*X^3*(s^3*Z^2+s*Z^4)
    + X^2*Y*(-s^5-42*s^3*Z^2-53*s*Z^4)
    + X*Y^2*(20*s^3*Z^2+76*s*Z^4)
    - Y^3*(8*s^3*Z^2+40*s*Z^4)
  let gap := 6*X^2*(s^4+6*s^2*Z^2+Z^4)
    - X*Y*(3*s^4+38*s^2*Z^2+7*Z^4)
    + Y^2*(40*s^2*Z^2+8*Z^4)
  let A := W*mean-Q*L^3*Z^3
  let D := W*gap-Q*L*Z
  let B := W*mixed
  (A,D,B)

private def bucket (buckets : Array (List Term)) (width i j : ℕ) : List Term :=
  if j < width then buckets[i*width+j]?.getD [] else []

def bucketProduct (a b : Array (List Term)) (aw bw r w : ℕ) : List Term :=
  (List.range (r+1)).flatMap fun i =>
    (List.range (w+1)).flatMap fun j =>
      (bucket a aw i j).flatMap fun t =>
        (bucket b bw (r-i) (w-j)).map t.mul

def determinantCoefficients (r w : ℕ) : Array RootCoefficient :=
  let positive := bucketProduct meanTableBuckets gapTableBuckets meanTableWidth gapTableWidth r w
  let negative := bucketProduct mixedTableBuckets mixedTableBuckets mixedTableWidth mixedTableWidth r w
  let withPositive := positive.foldl (fun rows t => rows.modify t.secondPower
    (fun c => c.add t.coefficient)) (Array.replicate 17 (⟨0,0,0⟩ : RootCoefficient))
  negative.foldl (fun rows t => rows.modify t.secondPower
    (fun c => c.add t.coefficient.neg)) withPositive

def determinantBucket (r w : ℕ) : List Term :=
  normalize (bucketProduct meanTableBuckets gapTableBuckets meanTableWidth gapTableWidth r w ++
    (bucketProduct mixedTableBuckets mixedTableBuckets mixedTableWidth mixedTableWidth r w).map fun t =>
      {t with coefficient := t.coefficient.neg})

private def lower (coef : RootCoefficient) : ℚ :=
  let lo : ℚ := 24 * (82224 / 100000)
  let hi : ℚ := 24 * (82225 / 100000)
  coef.constant +
    coef.linear * (if 0 ≤ coef.linear then lo else hi) +
    coef.quadratic * (if 0 ≤ coef.quadratic then lo^2 else hi^2)

def checkBucket (r w : ℕ) : Bool :=
  (determinantCoefficients r w).toList.all fun coefficient => decide (0 ≤ lower coefficient)

open Finset

private def coefficientRead (rows : Array RootCoefficient) (i : Nat) : RootCoefficient :=
  rows[i]?.getD ⟨0,0,0⟩

private def valueCoefficients (rows : Array RootCoefficient) (root s : ℝ) : ℝ :=
  ∑ i ∈ range rows.size, (coefficientRead rows i).value root * s^i

private theorem value_modify (rows : Array RootCoefficient) (i : ℕ) (hi : i < rows.size)
    (c : RootCoefficient) (root s : ℝ) :
    valueCoefficients (rows.modify i (fun b => b.add c)) root s =
      valueCoefficients rows root s + c.value root * s^i := by
  unfold valueCoefficients
  rw [Array.size_modify]
  have he (j : ℕ) (hj : j ∈ range rows.size) :
      (coefficientRead (rows.modify i (fun b => b.add c)) j).value root * s^j =
        (coefficientRead rows j).value root * s^j +
          if i = j then c.value root * s^j else 0 := by
    by_cases h : i = j
    · subst j
      simp [coefficientRead, Array.getElem_modify_self, getElem?_pos, hi, add_mul]
    · simp [coefficientRead, Array.getElem?_modify, h]
  rw [sum_congr rfl he, sum_add_distrib]
  simp [sum_ite_eq, mem_range.mpr hi]

private def addTerm (rows : Array RootCoefficient) (t : Term) : Array RootCoefficient :=
  rows.modify t.secondPower fun c => c.add t.coefficient

private theorem size_addTerm (rows : Array RootCoefficient) (t : Term) :
    (addTerm rows t).size = rows.size :=
  Array.size_modify

private theorem value_foldAdd (terms : List Term) (rows : Array RootCoefficient)
    (root s : ℝ) (h : ∀ t ∈ terms, t.secondPower < rows.size) :
    valueCoefficients (terms.foldl addTerm rows) root s =
      valueCoefficients rows root s + value terms root 1 s 1 := by
  induction terms generalizing rows with
  | nil => simp
  | cons t tail ih =>
    simp only [List.foldl_cons, value_cons]
    have ht := h t (by simp)
    have hTail : ∀ u ∈ tail, u.secondPower < (addTerm rows t).size := by
      intro u hu
      rw [size_addTerm]
      exact h u (List.mem_cons_of_mem _ hu)
    rw [ih (addTerm rows t) hTail]
    unfold addTerm
    rw [value_modify rows t.secondPower ht]
    simp [Term.value, add_assoc]

private theorem value_flatMap {A : Type} (indices : List A) (table : A → List Term)
    (root r s w : ℝ) :
    value (indices.flatMap table) root r s w =
      (indices.map fun i => value (table i) root r s w).sum := by
  induction indices with
  | nil => rfl
  | cons a tail ih =>
    simp only [List.flatMap_cons, value_append, ih, List.map_cons, List.sum_cons]

private theorem value_range (indices : Nat) (table : Nat → List Term) (root r s w : ℝ) :
    value ((List.range indices).flatMap table) root r s w =
      ∑ i ∈ Finset.range indices, value (table i) root r s w := by
  rw [value_flatMap]
  have hRange : (List.range indices).toFinset = Finset.range indices := by
    ext k
    simp
  rw [← hRange]
  exact (List.sum_toFinset (fun i => value (table i) root r s w) List.nodup_range).symm

private theorem value_bucketProduct (a b : Array (List Term)) (aw bw i j : ℕ) {root r s w : ℝ}
    (hRoot : root^3 = 53*root^2 - 1824*root + 23040) :
    value (bucketProduct a b aw bw i j) root r s w =
      ∑ k ∈ Finset.range (i+1), ∑ l ∈ Finset.range (j+1),
        value (bucket a aw k l) root r s w * value (bucket b bw (i-k) (j-l)) root r s w := by
  unfold bucketProduct
  rw [value_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [value_range]
  apply Finset.sum_congr rfl
  intro l _
  rw [value_flatMap]
  simp only [value_scaleTerm _ _ hRoot, List.sum_map_mul_right]
  rfl

private theorem value_flatten (rows : List (List Term)) (root r s w : ℝ) :
    value rows.flatten root r s w = (rows.map fun terms => value terms root r s w).sum := by
  simpa using value_flatMap rows id root r s w

private theorem value_buckets_sum (buckets : Array (List Term)) {n width : ℕ}
    (hSize : buckets.size = n*width) (root r s w : ℝ) :
    value buckets.toList.flatten root r s w =
      ∑ i : Fin n, ∑ j : Fin width, value (bucket buckets width i j) root r s w := by
  let g : Fin (n*width) → ℝ := fun k =>
    value (buckets[k.val]?.getD []) root r s w
  have hData : (List.ofFn fun k : Fin (n*width) => buckets[k.val]?.getD []) =
      buckets.toList := by
    apply List.ext_getElem
    · simp [hSize]
    · intro i hi ho
      simp [List.getElem_ofFn, hSize, getElem?_pos]
  calc
    _ = (List.ofFn g).sum := by
      rw [value_flatten, ← hData]
      simp [g, List.map_ofFn, Function.comp_def]
    _ = ∑ k, g k := List.sum_ofFn
    _ = ∑ p : Fin n × Fin width, g (finProdFinEquiv p) :=
      (finProdFinEquiv.sum_comp g).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp [bucket, g, Nat.mul_comm, Nat.add_comm]

open Finset
open scoped BigOperators

private theorem finite_convolution {R : Type*} [CommSemiring R] (a b : ℕ → R) (m n : ℕ)
    (ha : ∀ i, m ≤ i → a i = 0) (hb : ∀ j, n ≤ j → b j = 0) :
    (∑ i ∈ range m, a i) * (∑ j ∈ range n, b j) =
      ∑ k ∈ range (m+n), ∑ i ∈ range (k+1), a i * b (k-i) := by
  classical
  let p := (range m) ×ˢ (range n)
  have hMap (pair : ℕ × ℕ) (h : pair ∈ p) : pair.1+pair.2 ∈ range (m+n) := by
    obtain ⟨hi,hj⟩ := mem_product.mp h
    exact mem_range.mpr (Nat.add_lt_add (mem_range.mp hi) (mem_range.mp hj))
  rw [sum_mul_sum, ← sum_product']
  change (∑ ij ∈ p, a ij.1*b ij.2) = _
  rw [← sum_fiberwise_of_maps_to hMap]
  apply sum_congr rfl
  intro k _
  rw [← Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i*b j) k]
  apply sum_subset
  · intro ij hij
    exact HasAntidiagonal.mem_antidiagonal.mpr (mem_filter.mp hij).2
  · intro ij hij hNo
    have hSum := HasAntidiagonal.mem_antidiagonal.mp hij
    have hOut : ¬ ij ∈ p := fun h => hNo (mem_filter.mpr ⟨h,hSum⟩)
    by_cases hi : ij.1 < m
    · have hj : n ≤ ij.2 := by
        by_contra! hj
        exact hOut (mem_product.mpr ⟨mem_range.mpr hi, mem_range.mpr hj⟩)
      rw [hb _ hj, mul_zero]
    · rw [ha _ (Nat.le_of_not_lt hi), zero_mul]

private theorem finite_bivariate_convolution {R : Type*} [CommSemiring R]
    (a b : ℕ → ℕ → R) (a₁ a₂ b₁ b₂ : ℕ)
    (ha₁ : ∀ i j, a₁ ≤ i → a i j = 0) (ha₂ : ∀ i j, a₂ ≤ j → a i j = 0)
    (hb₁ : ∀ i j, b₁ ≤ i → b i j = 0) (hb₂ : ∀ i j, b₂ ≤ j → b i j = 0) :
    (∑ i ∈ range a₁, ∑ j ∈ range a₂, a i j) *
      (∑ i ∈ range b₁, ∑ j ∈ range b₂, b i j) =
      ∑ r ∈ range (a₁+b₁), ∑ s ∈ range (a₂+b₂),
        ∑ i ∈ range (r+1), ∑ j ∈ range (s+1), a i j * b (r-i) (s-j) := by
  have hA i (hi : a₁ ≤ i) : (∑ j ∈ range a₂, a i j) = 0 := by simp [ha₁ i _ hi]
  have hB i (hi : b₁ ≤ i) : (∑ j ∈ range b₂, b i j) = 0 := by simp [hb₁ i _ hi]
  rw [finite_convolution (fun i => ∑ j ∈ range a₂, a i j)
    (fun i => ∑ j ∈ range b₂, b i j) a₁ b₁ hA hB]
  apply sum_congr rfl
  intro r _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  exact finite_convolution (a i) (b (r-i)) a₂ b₂ (ha₂ i) (hb₂ (r-i))

private theorem value_bucket_rect (buckets : Array (List Term)) {n width : ℕ}
    (hSize : buckets.size = n*width) (root r s w : ℝ) :
    value buckets.toList.flatten root r s w =
      ∑ i ∈ range n, ∑ j ∈ range width, value (bucket buckets width i j) root r s w := by
  rw [value_buckets_sum buckets hSize]
  have hRow (i : Fin n) :
      (∑ j : Fin width, value (bucket buckets width i j) root r s w) =
        ∑ j ∈ range width, value (bucket buckets width i j) root r s w :=
    Fin.sum_univ_eq_sum_range (fun j : ℕ => value (bucket buckets width i j) root r s w) width
  simp_rw [hRow]
  exact Fin.sum_univ_eq_sum_range
    (fun i : ℕ => ∑ j ∈ range width, value (bucket buckets width i j) root r s w) n

private theorem value_bounded_bucket (buckets : Array (List Term)) {n width : Nat}
    (hSize : buckets.size = n*width) (root r s w : ℝ) :
    (∀ i j, n ≤ i → value (bucket buckets width i j) root r s w = 0) ∧
      (∀ i j, width ≤ j → value (bucket buckets width i j) root r s w = 0) := by
  constructor
  · intro i j hi
    have h : ¬ i*width+j < buckets.size := by
      rw [hSize]
      have hm := Nat.mul_le_mul_right width hi
      omega
    simp [bucket, getElem?_neg, h]
  · intro i j hj
    simp [bucket, Nat.not_lt.mpr hj]

private theorem value_tableMul_buckets (a b : Array (List Term)) {an aw bn bw : Nat}
    (ha : a.size = an*aw) (hb : b.size = bn*bw) {root r s w : ℝ}
    (hRoot : root^3 = 53*root^2 - 1824*root + 23040) :
    value a.toList.flatten root r s w * value b.toList.flatten root r s w =
      ∑ i ∈ range (an+bn), ∑ j ∈ range (aw+bw),
        value (bucketProduct a b aw bw i j) root r s w := by
  rw [value_bucket_rect a ha, value_bucket_rect b hb]
  obtain ⟨hA₁,hA₂⟩ := value_bounded_bucket a ha root r s w
  obtain ⟨hB₁,hB₂⟩ := value_bounded_bucket b hb root r s w
  rw [finite_bivariate_convolution _ _ _ _ _ _ hA₁ hA₂ hB₁ hB₂]
  simp only [value_bucketProduct _ _ _ _ _ _ hRoot]

private theorem value_determinant_buckets_equal {root r s w : ℝ}
    (hRoot : root^3 = 53*root^2 - 1824*root + 23040) :
    value meanTableBuckets.toList.flatten root r s w * value gapTableBuckets.toList.flatten root r s w -
        value mixedTableBuckets.toList.flatten root r s w ^ 2 =
      ∑ i ∈ range 10, ∑ j ∈ range 16, value (determinantBucket i j) root r s w := by
  rw [pow_two, value_tableMul_buckets meanTableBuckets gapTableBuckets
    (show meanTableBuckets.size = 6 * meanTableWidth from rfl)
    (show gapTableBuckets.size = 4 * gapTableWidth from rfl) hRoot,
    value_tableMul_buckets mixedTableBuckets mixedTableBuckets
    (show mixedTableBuckets.size = 5 * mixedTableWidth from rfl)
    (show mixedTableBuckets.size = 5 * mixedTableWidth from rfl) hRoot]
  simp only [meanTableWidth, gapTableWidth, mixedTableWidth, show 6+4=10 by decide,
    show 9+7=16 by decide, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [determinantBucket, value_normalize, value_append, sub_eq_add_neg]
  congr 1
  exact (SparsePolynomial.neg_value ⟨bucketProduct mixedTableBuckets mixedTableBuckets
    mixedTableWidth mixedTableWidth i j⟩ root r s w).symm

private def tableValid (table : Array (List Term)) (width bound : ℕ) : Bool :=
  (List.range table.size).all fun k =>
    (table[k]?.getD []).all fun t =>
      decide (t.firstPower = k / width ∧ t.thirdPower = k % width ∧ t.secondPower ≤ bound)

private theorem bucketValid {table : Array (List Term)} {width bound i j : ℕ}
    (hTable : tableValid table width bound = true) {t : Term}
    (ht : t ∈ bucket table width i j) :
    t.firstPower = i ∧ t.thirdPower = j ∧ t.secondPower ≤ bound := by
  by_cases hj : j < width
  · have hk : i*width+j < table.size := by
      by_contra! hn
      simp [bucket, hj, getElem?_neg, hn] at ht
    rw [bucket, ite_eq_left hj] at ht
    have hp := List.all_eq_true.mp (List.all_eq_true.mp hTable _ (List.mem_range.mpr hk)) t ht
    obtain ⟨hFirst, hThird, hSupport⟩ := of_decide_eq_true hp
    have hDiv : (i*width+j) / width = i := by
      rw [Nat.mul_comm, Nat.mul_add_div (show 0 < width from Nat.zero_lt_of_lt hj),
        Nat.div_eq_of_lt hj, add_zero]
    have hMod : (i*width+j) % width = j := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    exact ⟨hFirst.trans hDiv, hThird.trans hMod, hSupport⟩
  · simp [bucket, hj] at ht

private theorem bucketProduct_valid
    {a b : Array (List Term)} {aw bw ab bb i j : ℕ}
    (ha : tableValid a aw ab = true) (hb : tableValid b bw bb = true)
    {t : Term} (ht : t ∈ bucketProduct a b aw bw i j) :
    t.firstPower = i ∧ t.thirdPower = j ∧ t.secondPower ≤ ab+bb := by
  unfold bucketProduct at ht
  obtain ⟨k,hk,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨l,hl,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨u,hu,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hu₁,hu₃,hu₂⟩ := bucketValid ha hu
  obtain ⟨hv₁,hv₃,hv₂⟩ := bucketValid hb hv
  have hi := List.mem_range.mp hk
  have hj := List.mem_range.mp hl
  simp only [Term.mul, hu₁, hu₃, hv₁, hv₃]
  omega

private theorem meanTable_valid : tableValid meanTableBuckets meanTableWidth 10 = true := by
  decide +kernel

private theorem gapTable_valid : tableValid gapTableBuckets gapTableWidth 6 = true := by
  decide +kernel

private theorem mixedTable_valid : tableValid mixedTableBuckets mixedTableWidth 8 = true := by
  decide +kernel

private theorem value_fixedPowers (terms : List Term) (i j : ℕ) (z r s w : ℝ)
    (h : ∀ t ∈ terms, t.firstPower = i ∧ t.thirdPower = j) :
    value terms z r s w = r^i*w^j*value terms z 1 s 1 := by
  induction terms with
  | nil => simp
  | cons t terms ih =>
    obtain ⟨hf,ht⟩ := h t (by simp)
    have hRest : ∀ u ∈ terms, u.firstPower = i ∧ u.thirdPower = j :=
      fun u hu => h u (List.mem_cons_of_mem _ hu)
    rw [value_cons, value_cons, ih hRest]
    simp only [Term.value, hf, ht, one_pow, mul_one]
    ring

private def negateTerm (t : Term) : Term := { t with coefficient := t.coefficient.neg }

private theorem foldl_negateTerms (terms : List Term) (coeffs : Array RootCoefficient) :
    (terms.map negateTerm).foldl addTerm coeffs =
      terms.foldl (fun rows t => rows.modify t.secondPower
        (fun c => c.add t.coefficient.neg)) coeffs := by
  rw [List.foldl_map]
  rfl

private theorem value_zeroArray (n : Nat) (z s : ℝ) :
    valueCoefficients (Array.replicate n (⟨0,0,0⟩ : RootCoefficient)) z s = 0 := by
  unfold valueCoefficients
  apply Finset.sum_eq_zero
  intro i hi
  simp only [Array.size_replicate, Finset.mem_range] at hi
  simp [coefficientRead, getElem?_pos, hi, RootCoefficient.value]

private theorem value_determinantCoefficients (i j : ℕ) (z r s w : ℝ) :
    value (determinantBucket i j) z r s w =
      r^i*w^j*valueCoefficients (determinantCoefficients i j) z s := by
  let p := bucketProduct meanTableBuckets gapTableBuckets meanTableWidth gapTableWidth i j
  let n := bucketProduct mixedTableBuckets mixedTableBuckets mixedTableWidth mixedTableWidth i j
  let terms := p ++ n.map negateTerm
  have hTerms t (ht : t ∈ terms) :
      t.firstPower = i ∧ t.thirdPower = j ∧ t.secondPower ≤ 16 := by
    rcases List.mem_append.mp ht with hp | hn
    · exact bucketProduct_valid meanTable_valid gapTable_valid hp
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hn
      obtain ⟨h1,h3,h2⟩ :=
        bucketProduct_valid (t := u) mixedTable_valid mixedTable_valid hu
      exact ⟨h1,h3,h2⟩
  let init := Array.replicate 17 (⟨0,0,0⟩ : RootCoefficient)
  have hLen (t : Term) (ht : t ∈ terms) : t.secondPower < init.size := by
    change t.secondPower < (Array.replicate 17 (⟨0,0,0⟩ : RootCoefficient)).size
    rw [Array.size_replicate]
    exact Nat.lt_succ_of_le (hTerms t ht).2.2
  have hFold : terms.foldl addTerm init = determinantCoefficients i j := by
    change (p ++ n.map negateTerm).foldl addTerm init = _
    rw [List.foldl_append, foldl_negateTerms]
    rfl
  rw [determinantBucket,value_normalize]
  change value terms z r s w = _
  rw [value_fixedPowers terms i j z r s w
    (fun t ht => ⟨(hTerms t ht).1, (hTerms t ht).2.1⟩), ← hFold,
    value_foldAdd terms init z s hLen]
  change _ = r^i*w^j*(valueCoefficients
    (Array.replicate 17 (⟨0,0,0⟩ : RootCoefficient)) z s + _)
  rw [value_zeroArray,zero_add]

private def lo : ℚ := 24 * (82224 / 100000)
private def hi : ℚ := 24 * (82225 / 100000)

private theorem lowerFactor_le {a : ℤ} {lo hi : ℚ} {x : ℝ}
    (hl : (lo : ℝ) ≤ x) (hh : x ≤ hi) :
    (((a : ℚ) * (if 0 ≤ a then lo else hi) : ℚ) : ℝ) ≤ a * x := by
  rw [Rat.cast_mul, Rat.cast_intCast]
  split_ifs with ha
  · exact mul_le_mul_of_nonneg_left hl (by exact_mod_cast ha)
  · exact mul_le_mul_of_nonpos_left hh (by exact_mod_cast le_of_not_ge ha)

private theorem lower_le (coef : RootCoefficient) {x : ℝ} (hl : (lo : ℝ) ≤ x)
    (hh : x ≤ hi) : (lower coef : ℝ) ≤ coef.value x := by
  have hlo : (0 : ℝ) ≤ lo := by norm_num [lo]
  have hslo : ((lo^2 : ℚ) : ℝ) ≤ x^2 := by
    rw [Rat.cast_pow]
    exact pow_le_pow_left₀ hlo hl _
  have hshi : x^2 ≤ ((hi^2 : ℚ) : ℝ) := by
    rw [Rat.cast_pow]
    exact pow_le_pow_left₀ (hlo.trans hl) hh _
  change ((coef.constant + coef.linear * (if 0 ≤ coef.linear then lo else hi) +
    coef.quadratic * (if 0 ≤ coef.quadratic then lo^2 else hi^2) : ℚ) : ℝ) ≤ coef.value x
  unfold RootCoefficient.value
  push_cast
  have hLin := lowerFactor_le (a := coef.linear) hl hh
  have hQuad := lowerFactor_le (a := coef.quadratic) hslo hshi
  push_cast at hLin hQuad
  exact add_le_add (add_le_add le_rfl hLin) hQuad

private theorem checked_coefficients_nonneg {rows : Array RootCoefficient} {z : ℝ}
    (hl : (lo : ℝ) ≤ z) (hh : z ≤ hi)
    (h : (rows.toList.all fun coefficient => decide (0 ≤ lower coefficient)) = true)
    {i : ℕ} (hi' : i < rows.size) : 0 ≤ (coefficientRead rows i).value z := by
  have hMem : coefficientRead rows i ∈ rows.toList := by
    simp [coefficientRead, getElem?_pos, hi']
  have hLower : 0 ≤ lower (coefficientRead rows i) :=
    of_decide_eq_true (List.all_eq_true.mp h _ hMem)
  exact (by exact_mod_cast hLower : (0 : ℝ) ≤ lower (coefficientRead rows i)).trans
    (lower_le _ hl hh)

private theorem checked_bucket_nonneg {i j : ℕ} {z s : ℝ}
    (hl : (lo : ℝ) ≤ z) (hh : z ≤ hi) (hs : 0 ≤ s)
    (hCheck : checkBucket i j = true) :
    0 ≤ valueCoefficients (determinantCoefficients i j) z s := by
  apply Finset.sum_nonneg
  intro k hk
  exact mul_nonneg (checked_coefficients_nonneg hl hh hCheck (mem_range.mp hk)) (pow_nonneg hs _)

private theorem size_determinantCoefficients (i j : ℕ) :
    (determinantCoefficients i j).size = 17 := by
  have size_fold (terms : List Term) (rows : Array RootCoefficient)
      (f : Term → RootCoefficient → RootCoefficient) :
      (terms.foldl (fun rows t => rows.modify t.secondPower (f t)) rows).size = rows.size := by
    induction terms generalizing rows with
    | nil => rfl
    | cons a tail ih => simp [ih,Array.size_modify]
  unfold determinantCoefficients
  rw [size_fold, size_fold, Array.size_replicate]

private theorem witness_lower : 0 < lower (coefficientRead (determinantCoefficients 0 0) 2) := by
  decide +kernel

private theorem checked_determinant_pos {z r s w : ℝ}
    (hz : z^3 = 53*z^2 - 1824*z + 23040) (hl : (lo : ℝ) ≤ z) (hh : z ≤ hi)
    (hr : 0 ≤ r) (hs : 0 < s) (hw : 0 ≤ w)
    (hAll : ∀ i < 10, ∀ j < 16, checkBucket i j = true) :
    0 < value meanTableBuckets.toList.flatten z r s w * value gapTableBuckets.toList.flatten z r s w -
        value mixedTableBuckets.toList.flatten z r s w ^ 2 := by
  rw [value_determinant_buckets_equal hz]
  have hTerm i (hi' : i ∈ range 10) j (hj' : j ∈ range 16) :
      0 ≤ value (determinantBucket i j) z r s w := by
    rw [value_determinantCoefficients]
    exact mul_nonneg (mul_nonneg (pow_nonneg hr _) (pow_nonneg hw _))
      (checked_bucket_nonneg hl hh hs.le (hAll i (mem_range.mp hi') j (mem_range.mp hj')))
  apply Finset.sum_pos'
  · intro i hi'
    exact Finset.sum_nonneg (hTerm i hi')
  · refine ⟨0, by simp, ?_⟩
    apply Finset.sum_pos'
    · exact hTerm 0 (by simp)
    · refine ⟨0, by simp, ?_⟩
      rw [value_determinantCoefficients, pow_zero, pow_zero, one_mul, one_mul]
      unfold valueCoefficients
      apply Finset.sum_pos'
      · intro k hk
        exact mul_nonneg (checked_coefficients_nonneg hl hh (hAll 0 (by decide) 0 (by decide))
          (mem_range.mp hk)) (pow_nonneg hs.le _)
      · refine ⟨2, by rw [size_determinantCoefficients]; decide, ?_⟩
        have h : (0 : ℝ) < lower (coefficientRead (determinantCoefficients 0 0) 2) := by
          exact_mod_cast witness_lower
        exact mul_pos (h.trans_le (lower_le _ hl hh)) (pow_pos hs _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem meanTable_correct :
    subcriticalEntries.1.terms = bitSort 15 meanTableBuckets.toList.flatten := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem gapTable_correct :
    subcriticalEntries.2.1.terms = bitSort 15 gapTableBuckets.toList.flatten := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem mixedTable_correct :
    subcriticalEntries.2.2.terms = bitSort 15 mixedTableBuckets.toList.flatten := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkRow0 (j : ℕ) (hj : j < 16) : checkBucket 0 j = true := by
  interval_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkRow1 (j : ℕ) (hj : j < 16) : checkBucket 1 j = true := by
  interval_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkRow2 (j : ℕ) (hj : j < 16) : checkBucket 2 j = true := by
  interval_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkRow3 (j : ℕ) (hj : j < 16) : checkBucket 3 j = true := by
  interval_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkRow4 (j : ℕ) (hj : j < 16) : checkBucket 4 j = true := by
  interval_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkRow5 (j : ℕ) (hj : j < 16) : checkBucket 5 j = true := by
  interval_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkRow6 (j : ℕ) (hj : j < 16) : checkBucket 6 j = true := by
  interval_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkRow7 (j : ℕ) (hj : j < 16) : checkBucket 7 j = true := by
  interval_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkRow8 (j : ℕ) (hj : j < 16) : checkBucket 8 j = true := by
  interval_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkRow9 (j : ℕ) (hj : j < 16) : checkBucket 9 j = true := by
  interval_cases j <;> decide +kernel

private theorem check_all_signs (i : ℕ) (hi : i < 10) (j : ℕ) (hj : j < 16) :
    checkBucket i j = true := by
  interval_cases i
  · exact checkRow0 j hj
  · exact checkRow1 j hj
  · exact checkRow2 j hj
  · exact checkRow3 j hj
  · exact checkRow4 j hj
  · exact checkRow5 j hj
  · exact checkRow6 j hj
  · exact checkRow7 j hj
  · exact checkRow8 j hj
  · exact checkRow9 j hj

set_option maxHeartbeats 1600000 in
open SparsePolynomial in
theorem clearedEntries_pos {z r s w : ℝ}
    (hz : z^3 = 53*z^2 - 1824*z + 23040)
    (hl : 24*(82224/100000) ≤ z) (hh : z ≤ 24*(82225/100000))
    (hr : 0 ≤ r) (hs : 0 < s) (hw : 0 ≤ w)
    :
    let T := 24*(1+r)
    let C := z*r
    let Z := 1+s
    let S := 1+w
    let Y := T*S*(1+2*s)
    let X := C*Z
    let L := Y-X
    let Q := 8*T^2-7*C*T+6*C^2
    let W := (T-C)*S^4
    let mean := 6*X^4*(s^4*Z^2+6*s^2*Z^4+Z^6)
      + X^3*Y*(s^6-22*s^4*Z^2-99*s^2*Z^4-24*Z^6)
      + X^2*Y^2*(18*s^4*Z^2+108*s^2*Z^4+66*Z^6)
      + X*Y^3*(-s^4*Z^2-74*s^2*Z^4-69*Z^6)
      + 24*Y^4*(s^2*Z^4+Z^6)
    let mixed := 24*X^3*(s^3*Z^2+s*Z^4)
      + X^2*Y*(-s^5-42*s^3*Z^2-53*s*Z^4)
      + X*Y^2*(20*s^3*Z^2+76*s*Z^4)
      - Y^3*(8*s^3*Z^2+40*s*Z^4)
    let gap := 6*X^2*(s^4+6*s^2*Z^2+Z^4)
      - X*Y*(3*s^4+38*s^2*Z^2+7*Z^4)
      + Y^2*(40*s^2*Z^2+8*Z^4)
    0 < (W*mean-Q*L^3*Z^3)*(W*gap-Q*L*Z)-(W*mixed)^2 := by
  have hlo : (lo : ℝ) ≤ z := by norm_num [lo] at hl ⊢; exact hl
  have hhi : z ≤ (hi : ℝ) := by norm_num [hi] at hh ⊢; exact hh
  have h := checked_determinant_pos hz hlo hhi hr hs hw check_all_signs
  have hMean := ((bitSort_perm 15 meanTableBuckets.toList.flatten).symm.map fun t => Term.value t z r s w).sum_eq
  have hGap := ((bitSort_perm 15 gapTableBuckets.toList.flatten).symm.map fun t => Term.value t z r s w).sum_eq
  have hMixed := ((bitSort_perm 15 mixedTableBuckets.toList.flatten).symm.map fun t => Term.value t z r s w).sum_eq
  change value meanTableBuckets.toList.flatten z r s w = value (bitSort 15 meanTableBuckets.toList.flatten) z r s w at hMean
  change value gapTableBuckets.toList.flatten z r s w = value (bitSort 15 gapTableBuckets.toList.flatten) z r s w at hGap
  change value mixedTableBuckets.toList.flatten z r s w = value (bitSort 15 mixedTableBuckets.toList.flatten) z r s w at hMixed
  rw [hMean,hGap,hMixed,← meanTable_correct,← gapTable_correct,← mixedTable_correct] at h
  change 0 < subcriticalEntries.1.value z r s w * subcriticalEntries.2.1.value z r s w -
    subcriticalEntries.2.2.value z r s w ^ 2 at h
  simp only [subcriticalEntries, add_value, mul_value _ _ hz, sub_value, neg_value,
    pow_value _ _ hz, first_value, second_value, third_value, root_value, Prod.fst, Prod.snd,
    value_ofNat 1, value_ofNat 2, value_ofNat 3, value_ofNat 6, value_ofNat 7,
    value_ofNat 8, value_ofNat 18, value_ofNat 20, value_ofNat 22, value_ofNat 24,
    value_ofNat 38, value_ofNat 40, value_ofNat 42, value_ofNat 53, value_ofNat 66,
    value_ofNat 69, value_ofNat 74, value_ofNat 76, value_ofNat 99, value_ofNat 108,
    Nat.cast_ofNat, Nat.cast_one] at h
  exact h

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapSubcriticalDeterminant
