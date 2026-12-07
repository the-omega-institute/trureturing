/- GID: D5/S3/Geometry/AngularReadouts/BinaryMatchingExtension
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BinaryMatchingExtension
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Adding one private matched pair with a single incoming row realizes a row update, and two such pairs implement binary doubling with unit weights. -/
import D5.S3.Geometry.AngularReadouts.SignedMatchingCounts
import Mathlib.GroupTheory.Perm.Option

namespace D5.S3.Geometry.AngularReadouts.BinaryMatchingExtension
open Finset Equiv
set_option autoImplicit false
universe u
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R : Type*} [CommSemiring R]

/-- The new row and column have a private unit edge. Only row r can use
the new column. Its edge weight is u, and the new row carries v. -/
def extend (A : Matrix ι ι R) (r : ι) (u : R) (v : ι → R) : Matrix (Option ι) (Option ι) R
  | none, none => 1
  | some i, none => if i = r then u else 0
  | none, some j => v j
  | some i, some j => A i j

private def rest (A : Matrix ι ι R) (p : Perm ι) (k : ι) :=
  ∏ j ∈ univ.erase k, A (p j) j

private def term (B : Matrix (Option ι) (Option ι) R) (q : Option ι) (p : Perm ι) :=
  ∏ j, B (Perm.decomposeOption.symm (q,p) j) j

private theorem at_none (A : Matrix ι ι R) (r : ι) (u : R) (v : ι → R) (p : Perm ι) :
    term (extend A r u v) none p = ∏ j, A (p j) j := by
  simp [term,Fintype.prod_option,extend]

private theorem at_some (A : Matrix ι ι R) (r : ι) (u : R) (v : ι → R) (p : Perm ι) (i : ι) :
    term (extend A r u v) (some i) p = (if i = r then u else 0)*v (p.symm i)*rest A p (p.symm i) := by
  let k := p.symm i
  let q := Perm.decomposeOption.symm (some i,p)
  have a : q none = some i := by simp [q,Perm.decomposeOption_symm_apply]
  have b : q (some k) = none := by simp [q,k,Perm.decomposeOption_symm_apply]
  have other (j : ι) (h : j ≠ k) : q (some j) = some (p j) := by
    have ne : p j ≠ i := fun e => h (p.eq_symm_apply.mpr e)
    simp [q,Perm.decomposeOption_symm_apply,Equiv.swap_apply_of_ne_of_ne,ne]
  unfold term
  rw [Fintype.prod_option]
  change extend A r u v (q none) none * (∏ j, extend A r u v (q (some j)) (some j)) = _
  rw [← Finset.mul_prod_erase univ _ (mem_univ k),a,b]
  have rem : (∏ j ∈ univ.erase k, extend A r u v (q (some j)) (some j)) = rest A p k := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [other j (mem_erase.mp hj).1]
    rfl
  rw [rem]
  change _ * (v k * rest A p k) = _ * v k * rest A p k
  rw [mul_assoc]
  rfl

/-- Eliminating the private pair adds u times its row to the one incoming row. -/
theorem permanent_extend (A : Matrix ι ι R) (r : ι) (u : R) (v : ι → R) :
    (extend A r u v).permanent = (Matrix.of (fun i j => A i j + if i = r then u*v j else 0)).permanent := by
  classical
  let B := extend A r u v
  have reindex : B.permanent = ∑ p : Perm ι, ∑ q : Option ι, term B q p :=
    (Fintype.sum_equiv Perm.decomposeOption _ (fun x => term B x.1 x.2) (fun _ => by simp [term])).trans
      (Fintype.sum_prod_type_right _)
  rw [reindex]
  apply Finset.sum_congr rfl
  intro p _
  let k := p.symm r
  simp only [B,Fintype.sum_option,at_none,at_some,ite_mul,zero_mul,Finset.sum_ite_eq',mem_univ,ite_true]
  rw [← Finset.mul_prod_erase univ (fun j => A (p j) j) (mem_univ k)]
  change _ = ∏ j, (A (p j) j + (if p j = r then u*v j else 0))
  rw [← Finset.mul_prod_erase univ _ (mem_univ k)]
  have rem : (∏ j ∈ univ.erase k, (A (p j) j + if p j = r then u*v j else 0)) = rest A p k := by
    apply Finset.prod_congr rfl
    intro j hj
    have ne : p j ≠ r := fun e => (mem_erase.mp hj).1 (p.eq_symm_apply.mpr e)
    simp [ne]
  rw [rem]
  have pk : p k = r := p.apply_symm_apply r
  simp only [pk,ite_true]
  change A r k * rest A p k + u * v k * rest A p k = _
  ring

/-- Replace one entry while preserving all other coefficients. -/
def put (A : Matrix ι ι ℚ) (r c : ι) (q : ℚ) : Matrix ι ι ℚ :=
  Matrix.of fun i j => if i = r ∧ j = c then q else A i j

private def spike (c : ι) (q : ℚ) (j : ι) := if j = c then q else 0

abbrev Lift (ι : Type*) := Option (Option ι)
def carryRow (ι : Type*) : Lift ι := some none
def carryCol (c : ι) : Lift ι := some (some c)

/-- Replace the binary weight b+2h by two private pairs. The only pending
coefficient h sits at the private carry row and the lifted original column. -/
def digit (A : Matrix ι ι ℚ) (r c : ι) (b : Bool) (h : ℚ) : Matrix (Lift ι) (Lift ι) ℚ :=
  extend (extend (put A r c b.toNat) r 1 (spike c h)) (some r) 1 (spike none 1)

omit [Fintype ι] in
theorem carry_put (A : Matrix ι ι ℚ) (r c : ι) (b : Bool) (h : ℚ) :
    put (digit A r c b 0) (carryRow ι) (carryCol c) h = digit A r c b h := by
  ext i j
  rcases i with _|(_|i) <;> rcases j with _|(_|j) <;>
    simp [put,digit,extend,carryRow,carryCol,spike]

theorem permanent_digit (A : Matrix ι ι ℚ) (r c : ι) (b : Bool) (h : ℚ) :
    (digit A r c b h).permanent = (put A r c (b.toNat+2*h)).permanent := by
  unfold digit
  rw [permanent_extend]
  let B := put A r c b.toNat
  have fold : Matrix.of (fun (i j : Option ι) => extend B r 1 (spike c h) i j +
      (if i = some r then 1 * spike none 1 j else 0)) = extend B r 2 (spike c h) := by
    ext i j
    rcases i with _|i <;> rcases j with _|j <;> simp [extend,spike]
    split_ifs <;> norm_num
  rw [fold,permanent_extend]
  congr 1
  ext i j
  by_cases hi : i = r <;> by_cases hj : j = c <;> simp [B,put,spike,hi,hj]

def binaryValue : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * binaryValue bs

def Domain : ℕ → Type u → Type u
  | 0, ι => ι
  | k+1, ι => Domain k (Lift ι)

instance domainFinite (k : ℕ) (ι : Type*) [Fintype ι] : Fintype (Domain k ι) := by
  induction k generalizing ι with
  | zero => exact inferInstanceAs (Fintype ι)
  | succ k ih => exact ih (Lift ι)

instance domainEq (k : ℕ) (ι : Type*) [DecidableEq ι] : DecidableEq (Domain k ι) := by
  induction k generalizing ι with
  | zero => exact inferInstanceAs (DecidableEq ι)
  | succ k ih => exact ih (Lift ι)

theorem dimension (k : ℕ) (ι : Type*) [Fintype ι] :
    Fintype.card (Domain k ι) = Fintype.card ι + 2*k := by
  induction k generalizing ι with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact Fintype.card_congr (Equiv.refl ι)
  | succ k ih =>
    change Fintype.card (Domain k (Lift ι)) = _
    rw [ih]
    simp only [Lift,Fintype.card_option]
    omega

def compile : (bits : List Bool) → {α : Type u} → [DecidableEq α] →
    Matrix α α ℚ → α → α → Matrix (Domain bits.length α) (Domain bits.length α) ℚ
  | [], _, _, A, r, c => put A r c 0
  | b::bs, α, _, A, r, c => compile bs (digit A r c b 0) (carryRow α) (carryCol c)

theorem permanent_compile (bits : List Bool) (A : Matrix ι ι ℚ) (r c : ι) :
    (compile bits A r c).permanent = (put A r c (binaryValue bits)).permanent := by
  induction bits generalizing ι with
  | nil => rfl
  | cons b bs ih =>
    change (compile bs (digit A r c b 0) (carryRow ι) (carryCol c)).permanent = _
    rw [ih,carry_put,permanent_digit]
    simp [binaryValue]

theorem value_bits (w : ℕ) : binaryValue w.bits = w := by
  induction w using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h]
    cases b <;> simp [binaryValue,ih,Nat.bit]; omega

def old : (k : ℕ) → {α : Type u} → α → Domain k α
  | 0, _, x => x
  | k+1, _, x => old k (some (some x))

def IsBit (x : ℚ) := x = 0 ∨ x = 1

omit [Fintype ι] in
private theorem digit_local (A : Matrix ι ι ℚ) (r c : ι) (b : Bool) (i j : Lift ι) :
    IsBit (digit A r c b 0 i j) ∨
    ∃ x y, i = some (some x) ∧ j = some (some y) ∧ ¬(x = r ∧ y = c) ∧
      digit A r c b 0 i j = A x y := by
  rcases i with _|(_|i) <;> rcases j with _|(_|j)
  all_goals try { left; simp [digit,extend,spike,IsBit] }
  all_goals try { left; by_cases h : i = r <;> simp [digit,extend,IsBit,h] }
  by_cases h : i = r ∧ j = c
  · left
    cases b <;> simp [digit,extend,put,h,IsBit]
  · exact Or.inr ⟨i,j,rfl,rfl,h,by simp [digit,extend,put,h]⟩

omit [Fintype ι] in
/-- Every remaining non-binary entry comes from an untouched original position. -/
theorem compile_local (bits : List Bool) (A : Matrix ι ι ℚ) (r c : ι)
    (i j : Domain bits.length ι) :
    IsBit (compile bits A r c i j) ∨
      ∃ x y, i = old bits.length x ∧ j = old bits.length y ∧ ¬(x = r ∧ y = c) ∧
        compile bits A r c i j = A x y := by
  induction bits generalizing ι with
  | nil =>
    change IsBit (put A r c 0 i j) ∨ _
    by_cases h : i = r ∧ j = c
    · exact Or.inl (Or.inl (ite_eq_left h))
    · exact Or.inr ⟨i,j,rfl,rfl,h,ite_eq_right h⟩
  | cons b bs ih =>
    rcases ih (digit A r c b 0) (carryRow ι) (carryCol c) i j with h|⟨x,y,hi,hj,_,he⟩
    · exact Or.inl h
    rcases digit_local A r c b x y with hu|⟨x',y',hx,hy,hne,ha⟩
    · exact Or.inl (he.symm ▸ hu)
    · subst x
      subst y
      exact Or.inr ⟨x',y',hi,hj,hne,he.trans ha⟩

end D5.S3.Geometry.AngularReadouts.BinaryMatchingExtension
