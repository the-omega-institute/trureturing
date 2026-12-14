/- GID: D5/S3/Combinatorics/Partitions/KumarEquationOneFive
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/KumarEquationOneFive
   mirror-E: none(waiver:pure-combinatorics)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Fin]
   utility: none
   digest: A weighted Durfee bijection proves Kumar's Gaussian binomial identity by a combinatorial decomposition. -/

import D5.S3.Combinatorics.Partitions.KumarEquationOneFive.DurfeeStep
import D5.S3.Combinatorics.CylindricPartition.LiUncuRectangle

/-! The combinatorial proof-method question after Kumar's Theorem 1.10,
arXiv:1912.10725v2, pp. 5–6. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Partitions.KumarEquationOneFive

open Polynomial
open D5.S3.Combinatorics.Partitions.FerrersRowCoordinates (Rows)
open D5.S3.Combinatorics.CylindricPartition.LiUncuDefs (gauss)
open D5.S3.Combinatorics.CylindricPartition.LiUncu
  (gauss_rectangle gauss_symmetry gauss_hook gauss_zero_of_lt)
open scoped BigOperators

open DurfeeStep (State weight stepWeight localStep terminal)

/-! ## Composition on the remaining sum -/

/-- Each positive step strictly decreases the remaining size. -/
private theorem childSize_lt {c r : ℕ} (d : CutIndex c r) : r - d.val < r := by
  have hpos := d.property.1
  have hle := (le_min_iff.mp d.property.2).2
  omega

/-- A positive weakly decreasing chain with current part `c` and tail sum `r`.
The public equivalences require the first part to be positive. -/
inductive Shape : ℕ → ℕ → Type
  | last (c : ℕ) : Shape c 0
  | next {c r : ℕ} (d : CutIndex c r) (tail : Shape d.val (r - d.val)) : Shape c r

/-- Each transition, including the last part to zero, gets its own rectangle. -/
def Decoration (s : ℕ) : {c r : ℕ} → Shape c r → Type
  | _, _, .last c => Rows c (s - c)
  | c, _, .next d tail => Rows (c - d.val) (s - c) × Decoration s tail

private abbrev Decorated (s c r : ℕ) := Σ shape : Shape c r, Decoration s shape

/-- The weight is the sum of the decoration areas and the offsets on adjacent parts. -/
private def chainWeight {s : ℕ} : {c r : ℕ} → (shape : Shape c r) → Decoration s shape → ℕ
  | _, _, .last _, A => area A
  | c, _, .next d tail, D =>
      (s - c) * d.val + area D.1 + chainWeight tail D.2

private def decoratedWeight {s c r : ℕ} (chain : Decorated s c r) : ℕ :=
  chainWeight chain.1 chain.2

/-- At remainder zero only the final decoration remains. -/
private def lastLayer (s c : ℕ) : Rows c (s - c) ≃ Decorated s c 0 where
  toFun A := ⟨.last c, A⟩
  invFun := by
    rintro ⟨shape, A⟩
    cases shape with
    | last => exact A
    | next d _ => exact (Nat.not_lt_zero _ (childSize_lt d)).elim
  left_inv _ := rfl
  right_inv := by
    rintro ⟨shape, A⟩
    cases shape with
    | last => rfl
    | next d _ => exact (Nat.not_lt_zero _ (childSize_lt d)).elim

/-- A positive layer prepends a decoration and records the next part. -/
private def nextLayer {s c r : ℕ} (hr : 0 < r) :
    (Σ d : CutIndex c r, Decorated s d.val (r - d.val) × Rows (c - d.val) (s - c)) ≃
      Decorated s c r where
  toFun := fun ⟨d, ⟨⟨tail, rest⟩, T⟩⟩ => ⟨.next d tail, (T, rest)⟩
  invFun := by
    rintro ⟨shape, A⟩
    cases shape with
    | last => exact (Nat.lt_irrefl 0 hr).elim
    | next d tail => exact ⟨d, (⟨tail, A.2⟩, A.1)⟩
  left_inv := by rintro ⟨d, ⟨⟨tail, rest⟩, T⟩⟩; rfl
  right_inv := by
    rintro ⟨shape, A⟩
    cases shape with
    | last => exact (Nat.lt_irrefl 0 hr).elim
    | next d tail => rcases A with ⟨T, rest⟩; rfl

/-- Compose the local equivalences by well-founded recursion on the remaining sum.
In the inverse, remove the leading decoration, invert the tail, and undo the local cut. -/
private noncomputable def stateChain (s c r : ℕ) (hcs : c ≤ s) (hc : 0 < c) :
    {e : State s c r ≃ Decorated s c r //
      ∀ X, weight X = decoratedWeight (e X)} := by
  by_cases hz : r = 0
  · subst r
    let finish := terminal s c
    exact ⟨finish.val.trans (lastLayer s c), finish.property⟩
  · have hr : 0 < r := Nat.pos_of_ne_zero hz
    let step := localStep hcs hc hr
    let localEquiv := step.val
    let child (d : CutIndex c r) :=
      stateChain s d.val (r - d.val) (le_trans (le_min_iff.mp d.property.2).1 hcs)
        d.property.1
    let children := Equiv.sigmaCongrRight fun d =>
      (child d).val.prodCongr (Equiv.refl (Rows (c - d.val) (s - c)))
    refine ⟨localEquiv.trans (children.trans (nextLayer hr)), ?_⟩
    intro X
    have hstep := step.property X
    cases he : localEquiv X with
    | mk d pieces =>
      rcases pieces with ⟨childState, T⟩
      have hchild := (child d).property childState
      change weight X = stepWeight (localEquiv X) at hstep
      rw [he] at hstep
      change weight X = decoratedWeight (nextLayer hr (children (localEquiv X)))
      rw [he]
      change weight X =
        (s - c) * d.val + area T + decoratedWeight ((child d).val childState)
      rw [hstep, ← hchild]
      change weight childState + (s - c) * d.val + area T = _
      ac_rfl
termination_by r
decreasing_by exact childSize_lt d

/-- The padded empty diagram in the initial upper rectangle. -/
private def emptyUpper (s : ℕ) : Rows s 0 := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

/-- Insert the empty upper diagram before the first cut. -/
private def initialState (s r : ℕ) : Rows r (s - 1) ≃ State s s r where
  toFun B := (by simpa only [Nat.sub_self] using emptyUpper s, B)
  invFun := Prod.snd
  left_inv _ := rfl
  right_inv X := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      apply Fin.ext
      have zero (j : Fin (s - s + 1)) : j.val = 0 := by have := j.isLt; omega
      exact (zero _).trans (zero _).symm
    · rfl

/-- The rectangle-to-decorated-chain bijection with initial part `s` and tail sum `r`. -/
private noncomputable def rectangleChain {s r : ℕ} (hs : 0 < s) :
    Rows r (s - 1) ≃ Decorated s s r :=
  (initialState s r).trans (stateChain s s r le_rfl hs).val

private theorem rectangleChain_weight {s r : ℕ} (hs : 0 < s) (B : Rows r (s - 1)) :
    area B = decoratedWeight (rectangleChain hs B) := by
  have h := (stateChain s s r le_rfl hs).property (initialState s r B)
  have hzero : ∀ i, (((initialState s r B).1.val i).val) = 0 := by
    intro i
    have hi := ((initialState s r B).1.val i).isLt
    omega
  change area B = decoratedWeight ((stateChain s s r le_rfl hs).val (initialState s r B))
  change area (initialState s r B).1 + area B + (s - s) * r = _ at h
  simpa [area, hzero] using h

/-! ## Partitions with the printed first part -/

private def Shape.tailParts : {c r : ℕ} → Shape c r → List ℕ
  | _, _, .last _ => []
  | _, _, .next d tail => d.val :: tail.tailParts

private theorem Shape.sum_tailParts {c r : ℕ} (shape : Shape c r) : shape.tailParts.sum = r := by
  induction shape with
  | last => rfl
  | next d tail ih =>
    have hd := (le_min_iff.mp d.property.2).2
    rw [Shape.tailParts, List.sum_cons, ih]
    omega

private theorem Shape.chain_parts {c r : ℕ} (shape : Shape c r) :
    (c :: shape.tailParts).IsChain (· ≥ ·) := by
  induction shape with
  | last => exact List.IsChain.singleton _
  | next d tail ih =>
    exact List.isChain_cons_cons.mpr ⟨(le_min_iff.mp d.property.2).1, ih⟩

private theorem Shape.pos_tailParts {c r : ℕ} (shape : Shape c r) :
    ∀ d ∈ shape.tailParts, 0 < d := by
  induction shape with
  | last => simp [Shape.tailParts]
  | next d tail ih =>
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · exact h.symm ▸ d.property.1
    · exact ih a h

/-- A partition with a fixed first part, represented by its tail of positive parts. -/
private abbrev PartitionTail (c r : ℕ) :=
  {l : List ℕ // l.sum = r ∧ (c :: l).SortedGE ∧ ∀ d ∈ l, 0 < d}

private def shapeOfTail (l : List ℕ) (c r : ℕ) (hsum : l.sum = r)
    (hchain : (c :: l).IsChain (· ≥ ·)) (hpos : ∀ d ∈ l, 0 < d) : Shape c r :=
  match l with
  | [] => hsum ▸ Shape.last c
  | d :: tail =>
    let h := List.isChain_cons_cons.mp hchain
    let cut : CutIndex c r :=
      ⟨d, hpos d List.mem_cons_self, le_min h.1 (by simp only [List.sum_cons] at hsum; omega)⟩
    Shape.next cut (shapeOfTail tail d (r - d)
      (by simp only [List.sum_cons] at hsum; omega) h.2
      (fun x hx => hpos x (List.mem_cons_of_mem d hx)))

private theorem tailParts_shapeOfTail (l : List ℕ) (c r : ℕ) (hsum : l.sum = r)
    (hchain : (c :: l).IsChain (· ≥ ·)) (hpos : ∀ d ∈ l, 0 < d) :
    (shapeOfTail l c r hsum hchain hpos).tailParts = l := by
  induction l generalizing c r with
  | nil =>
    change 0 = r at hsum
    subst r
    rfl
  | cons d tail ih =>
    rw [shapeOfTail, Shape.tailParts, ih]

private theorem shapeOfTail_tailParts {c r : ℕ} (shape : Shape c r) :
    shapeOfTail shape.tailParts c r shape.sum_tailParts shape.chain_parts shape.pos_tailParts =
      shape := by
  induction shape with
  | last => rfl
  | @next c r d tail ih =>
    have hsum : (d.val :: tail.tailParts).sum = r := by
      rw [List.sum_cons, tail.sum_tailParts]
      have hd := (le_min_iff.mp d.property.2).2
      omega
    have hchain : (c :: d.val :: tail.tailParts).IsChain (· ≥ ·) :=
      List.isChain_cons_cons.mpr ⟨(le_min_iff.mp d.property.2).1, tail.chain_parts⟩
    have hpos : ∀ a ∈ d.val :: tail.tailParts, 0 < a := by
      intro a ha
      rcases List.mem_cons.mp ha with h | h
      · exact h.symm ▸ d.property.1
      · exact tail.pos_tailParts a h
    change shapeOfTail (d.val :: tail.tailParts) c r hsum hchain hpos = Shape.next d tail
    rw [shapeOfTail.eq_def]
    exact congrArg (Shape.next d) ih

/-- The chain indexes exactly the positive tails of partitions with first part `c`. -/
private def shapePartition (c r : ℕ) : Shape c r ≃ PartitionTail c r where
  toFun shape := ⟨shape.tailParts, shape.sum_tailParts,
    shape.chain_parts.sortedGE, shape.pos_tailParts⟩
  invFun l := shapeOfTail l.val c r l.property.1 l.property.2.1.isChain l.property.2.2
  left_inv := shapeOfTail_tailParts
  right_inv l := Subtype.ext (tailParts_shapeOfTail l.val c r l.property.1
    l.property.2.1.isChain l.property.2.2)

/-- The paper's partitions of `n + 1` with first part `k + 1`. -/
abbrev PrintedPartition (n k : ℕ) :=
  {l : List ℕ // l.head? = some (k + 1) ∧ l.sum = n + 1 ∧ l.SortedGE ∧ ∀ d ∈ l, 0 < d}

/-- Prepending the first part gives precisely the full partitions in (1.5). -/
def printedPartition {n k : ℕ} (hk : k ≤ n) :
    Shape (k + 1) (n - k) ≃ PrintedPartition n k :=
  (shapePartition _ _).trans
    { toFun := fun tail => ⟨(k + 1) :: tail.val, rfl,
        by rw [List.sum_cons, tail.property.1]; omega,
        tail.property.2.1,
        fun d hd => by
          rcases List.mem_cons.mp hd with h | h
          · omega
          · exact tail.property.2.2 d h⟩
      invFun := fun p => by
        rcases p with ⟨l, hhead, hsum, hsorted, hpos⟩
        cases l with
        | nil => simp at hhead
        | cons c tail =>
          have hc : c = k + 1 := Option.some.inj hhead
          subst c
          exact ⟨tail, by rw [List.sum_cons] at hsum; omega,
            hsorted, fun d hd => hpos d (List.mem_cons_of_mem _ hd)⟩
      left_inv := by rintro ⟨l, h⟩; rfl
      right_inv := by
        rintro ⟨l, hhead, hsum, hsorted, hpos⟩
        cases l with
        | nil => simp at hhead
        | cons c tail =>
          have hc : c = k + 1 := Option.some.inj hhead
          subst c
          rfl }

/-- A partition named as in the paper carries the decorations of its unique chain. -/
abbrev PrintedDecorated {n k : ℕ} (hk : k ≤ n) :=
  Σ part : PrintedPartition n k, Decoration (k + 1) ((printedPartition hk).symm part)

noncomputable def printedBijection {n k : ℕ} (hk : k ≤ n) :
    Rows (n - k) k ≃ PrintedDecorated hk :=
  (rectangleChain (show 0 < k + 1 by omega)).trans
    (Equiv.sigmaCongr (printedPartition hk) (fun shape =>
      Equiv.cast (congrArg (Decoration (k + 1)) ((printedPartition hk).symm_apply_apply shape).symm)))

/-- The same pointwise weight, attached directly to a partition in (1.5). -/
def printedWeight {n k : ℕ} {hk : k ≤ n} (C : PrintedDecorated hk) : ℕ :=
  chainWeight ((printedPartition hk).symm C.1) C.2

private theorem chainWeight_cast {s c r : ℕ} {shape target : Shape c r}
    (h : shape = target) (D : Decoration s shape) :
    chainWeight target ((Equiv.cast (congrArg (Decoration s) h)) D) =
      chainWeight shape D := by
  subst target
  rfl

private theorem printedBijection_weight {n k : ℕ} (hk : k ≤ n) (B : Rows (n - k) k) :
    area B = printedWeight (printedBijection hk B) := by
  let C : Decorated (k + 1) (k + 1) (n - k) :=
    rectangleChain (by omega : 0 < k + 1) B
  let e := printedPartition hk
  change area B =
    chainWeight (e.symm (e C.1))
      ((Equiv.cast (congrArg (Decoration (k + 1)) (e.symm_apply_apply C.1).symm)) C.2)
  rw [chainWeight_cast (e.symm_apply_apply C.1).symm]
  exact rectangleChain_weight (by omega : 0 < k + 1) B

/-! ## Polynomial enumeration -/

private def positiveShapeLayer {c r : ℕ} (hr : 0 < r) :
    (Σ d : CutIndex c r, Shape d.val (r - d.val)) ≃ Shape c r where
  toFun := fun ⟨d, tail⟩ => .next d tail
  invFun := by
    intro shape
    cases shape with
    | last => exact (Nat.lt_irrefl 0 hr).elim
    | next d tail => exact ⟨d, tail⟩
  left_inv := by rintro ⟨d, tail⟩; rfl
  right_inv := by
    intro shape
    cases shape with
    | last => exact (Nat.lt_irrefl 0 hr).elim
    | next d tail => rfl

set_option warn.classDefReducibility false in
private noncomputable instance shapeFintype (c r : ℕ) : Fintype (Shape c r) := by
  classical
  by_cases hz : r = 0
  · subst r
    exact Fintype.ofEquiv Unit
      { toFun := fun _ => .last c
        invFun := fun _ => ()
        left_inv := fun _ => rfl
        right_inv := by
          intro shape
          cases shape with
          | last => rfl
          | next d _ => exact (Nat.not_lt_zero _ (childSize_lt d)).elim }
  · letI : Fintype (CutIndex c r) :=
      Fintype.ofFinset (Finset.Icc 1 (min c r)) (fun _ => Finset.mem_Icc)
    letI : ∀ d : CutIndex c r, Fintype (Shape d.val (r - d.val)) :=
      fun d => shapeFintype d.val (r - d.val)
    exact Fintype.ofEquiv _ (positiveShapeLayer (Nat.pos_of_ne_zero hz))
termination_by r
decreasing_by exact childSize_lt d

private noncomputable instance decorationFintype (s : ℕ) {c r : ℕ} (shape : Shape c r) :
    Fintype (Decoration s shape) := by
  classical
  induction shape with
  | last c => exact (inferInstance : Fintype (Rows c (s - c)))
  | @next c r d tail ih =>
    letI : Fintype (Decoration s tail) := ih
    exact (inferInstance : Fintype (Rows (c - d.val) (s - c) × Decoration s tail))

/-- The factor indexed by the adjacent parts `c = λᵢ` and `d = λᵢ₊₁` in (1.5). -/
private noncomputable def gaussianFactor (s c d : ℕ) : ℤ[X] :=
  X ^ ((s - c) * d) * gauss (s - d) (s - c)

private def adjacentProduct {R : Type} [Monoid R] (factor : ℕ → ℕ → R) :
    ℕ → List ℕ → R
  | c, [] => factor c 0
  | c, d :: tail => factor c d * adjacentProduct factor d tail

private theorem adjacentProduct_eq_zip {R : Type} [Monoid R] (factor : ℕ → ℕ → R)
    (c : ℕ) (tail : List ℕ) :
    adjacentProduct factor c tail = ((c :: tail).zipWith factor (tail ++ [0])).prod := by
  induction tail generalizing c with
  | nil => simp [adjacentProduct]
  | cons d tail ih => simp [adjacentProduct, ih d]

private theorem rectangleEnumerator (h w : ℕ) :
    (∑ D : Rows h w, (X : ℤ[X]) ^ area D) = gauss (w + h) w := by
  classical
  rw [gauss_symmetry (w + h) w (by omega), show w + h - w = h by omega]
  exact (gauss_rectangle w h).symm

/-- Summing over the decorations of a fixed shape yields its printed product. -/
private theorem sum_decoration {s c r : ℕ} (shape : Shape c r) (hcs : c ≤ s) :
    (∑ D : Decoration s shape, (X : ℤ[X]) ^ chainWeight shape D) =
      adjacentProduct (gaussianFactor s) c shape.tailParts := by
  classical
  induction shape with
  | last c =>
    change (∑ D : Rows c (s - c), (X : ℤ[X]) ^ area D) = _
    rw [rectangleEnumerator, show s - c + c = s by omega]
    simp [Shape.tailParts, adjacentProduct, gaussianFactor]
  | @next c r d tail ih =>
    have hd := (le_min_iff.mp d.property.2).1
    change (∑ D : Rows (c - d.val) (s - c) × Decoration s tail,
      (X : ℤ[X]) ^ ((s - c) * d.val + area D.1 + chainWeight tail D.2)) = _
    rw [Fintype.sum_prod_type]
    simp only [pow_add, ← Finset.mul_sum]
    rw [ih (hd.trans hcs), ← Finset.sum_mul, ← Finset.mul_sum, rectangleEnumerator,
      show s - c + (c - d.val) = s - d.val by omega]
    rfl

@[instance_reducible] noncomputable def printedFintype {n k : ℕ} (hk : k ≤ n) : Fintype (PrintedPartition n k) :=
  Fintype.ofEquiv _ (printedPartition hk)

/-- The polynomial form of Kumar (1.5), with a final adjacent pair `(λₗ, 0)`. -/
private theorem equation15_polynomial {n k : ℕ} (hk : k ≤ n)
    (e : Rows (n - k) k ≃ PrintedDecorated hk) (hweight : ∀ B, area B = printedWeight (e B)) :
    let := printedFintype hk
    gauss n k = ∑ part : PrintedPartition n k,
      (part.val.zipWith (gaussianFactor (k + 1)) (part.val.tail ++ [0])).prod := by
  classical
  let := printedFintype hk
  change gauss n k = _
  calc
    gauss n k = ∑ B : Rows (n - k) k, (X : ℤ[X]) ^ area B := by
      rw [rectangleEnumerator, show k + (n - k) = n by omega]
    _ = ∑ C : PrintedDecorated hk, X ^ printedWeight C := by
      rw [← e.sum_comp]
      exact Finset.sum_congr rfl (fun B _ => congrArg ((X : ℤ[X]) ^ ·) (hweight B))
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro part _
      let shape := (printedPartition hk).symm part
      have hparts : (k + 1) :: shape.tailParts = part.val :=
        congrArg Subtype.val ((printedPartition hk).apply_symm_apply part)
      change (∑ D : Decoration (k + 1) shape, X ^ chainWeight shape D) = _
      rw [sum_decoration shape le_rfl, adjacentProduct_eq_zip, ← hparts]
      rfl

/-! ## Evaluation of the Gaussian polynomials -/

/-- Kumar's quotient in Definition 1.6, with the empty product at lower index zero. -/
def paperBinomial (p : ℚ) (n k : ℕ) : ℚ :=
  if k ≤ n then
    (∏ i ∈ Finset.range k, (p ^ (n - i) - 1)) /
      (∏ i ∈ Finset.range k, (p ^ (i + 1) - 1))
  else 0

private def evaluate (q : ℚ) : ℤ[X] →+* ℚ :=
  eval₂RingHom (Int.castRingHom ℚ) q

@[simp] private theorem evaluate_X (q : ℚ) : evaluate q X = q :=
  eval₂_X _ _

private theorem gauss_lower_hook (n k : ℕ) (hk : k ≤ n) :
    (1 - (X : ℤ[X]) ^ (k + 1)) * gauss (n + 1) (k + 1) =
      (1 - X ^ (n + 1)) * gauss n k := by
  have h := gauss_hook (n + 1) ((n + 1) - (k + 1)) (by omega)
  rw [show n + 1 - (n + 1 - (k + 1)) = k + 1 by omega,
    show n + 1 - 1 = n by omega,
    gauss_symmetry n (n + 1 - (k + 1)) (by omega),
    show n - (n + 1 - (k + 1)) = k by omega] at h
  rw [gauss_symmetry (n + 1) (k + 1) (by omega)]
  exact h

private theorem evaluate_mul_denominator (q : ℚ) {n k : ℕ} (hk : k ≤ n) :
    evaluate q (gauss n k) * (∏ i ∈ Finset.range k, (q ^ (i + 1) - 1)) =
      ∏ i ∈ Finset.range k, (q ^ (n - i) - 1) := by
  induction k generalizing n with
  | zero => simp [gauss]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h := congrArg (evaluate q) (gauss_lower_hook n k (by omega))
      simp only [map_mul, map_sub, map_one, map_pow, evaluate_X] at h
      have step :
          (q ^ (k + 1) - 1) * evaluate q (gauss (n + 1) (k + 1)) =
            (q ^ (n + 1) - 1) * evaluate q (gauss n k) := by
        linear_combination -h
      rw [Finset.prod_range_succ, Finset.prod_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      calc
        evaluate q (gauss (n + 1) (k + 1)) *
            ((∏ i ∈ Finset.range k, (q ^ (i + 1) - 1)) * (q ^ (k + 1) - 1)) =
          ((q ^ (k + 1) - 1) * evaluate q (gauss (n + 1) (k + 1))) *
            (∏ i ∈ Finset.range k, (q ^ (i + 1) - 1)) := by ring
        _ = (∏ i ∈ Finset.range k, (q ^ (n - i) - 1)) * (q ^ (n + 1) - 1) := by
          rw [step, mul_assoc, ih (by omega)]
          exact mul_comm _ _

/-- Evaluation at `q > 1` gives the paper's actual product quotient. -/
private theorem evaluate_gauss_eq_paperBinomial (q : ℚ) (hq : 1 < q) (n k : ℕ) :
    evaluate q (gauss n k) = paperBinomial q n k := by
  classical
  by_cases hk : k ≤ n
  · rw [paperBinomial, ite_eq_left hk]
    apply (eq_div_iff ?_).mpr (evaluate_mul_denominator q hk)
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro i _
    exact (sub_pos.mpr (one_lt_pow₀ hq (Nat.succ_ne_zero i))).ne'
  · rw [paperBinomial, ite_eq_right hk, gauss_zero_of_lt n k (by omega), map_zero]

/-- The weighted bijection to Kumar's decorated partitions proves (1.5) at every
prime using the product quotient of Definition 1.6. The equivalence carries
both inverse laws, and the last factor pairs the final positive part with zero. -/
theorem result {n k p : ℕ} (hk : k ≤ n) (hp : Nat.Prime p) :
    ∃ e : Rows (n - k) k ≃ PrintedDecorated hk,
      (∀ B, area B = printedWeight (e B)) ∧
      (letI := printedFintype hk
       paperBinomial (p : ℚ) n k = ∑ part : PrintedPartition n k,
         (part.val.zipWith (fun c d =>
           (p : ℚ) ^ ((k + 1 - c) * d) * paperBinomial (p : ℚ) (k + 1 - d) (k + 1 - c))
           (part.val.tail ++ [0])).prod) := by
  classical
  let e := printedBijection hk
  have hweight : ∀ B, area B = printedWeight (e B) := printedBijection_weight hk
  refine ⟨e, hweight, ?_⟩
  let := printedFintype hk
  have hp' : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
  have h := congrArg (evaluate (p : ℚ)) (equation15_polynomial hk e hweight)
  simpa only [map_sum, map_list_prod, List.map_zipWith, gaussianFactor, map_mul,
    map_pow, evaluate_X, evaluate_gauss_eq_paperBinomial _ hp'] using h

end D5.S3.Combinatorics.Partitions.KumarEquationOneFive
