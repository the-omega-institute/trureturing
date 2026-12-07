/- GID: D5/S3/Geometry/AngularReadouts/BooleanLookupFormula
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BooleanLookupFormula
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Binary interpolation implements a Boolean lookup table by a division-free arithmetic formula with explicit gate and formal degree bounds. -/
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Data.Fin.Tuple.Basic

namespace D5.S3.Geometry.AngularReadouts.BooleanLookupFormula
set_option autoImplicit false

/-- Scalar and variable leaves cost zero binary gates. Every internal operation costs one. -/
inductive Formula (σ : Type*) where
  | scalar (q : ℚ)
  | var (i : σ)
  | add (a b : Formula σ)
  | sub (a b : Formula σ)
  | mul (a b : Formula σ)

namespace Formula
variable {σ : Type*}

def eval {R : Type*} [CommRing R] (c : ℚ →+* R) (v : σ → R) : Formula σ → R
  | .scalar q => c q
  | .var i => v i
  | .add a b => a.eval c v + b.eval c v
  | .sub a b => a.eval c v - b.eval c v
  | .mul a b => a.eval c v * b.eval c v

def gates : Formula σ → ℕ
  | .scalar _ | .var _ => 0
  | .add a b | .sub a b | .mul a b => a.gates + b.gates + 1

def degree : Formula σ → ℕ
  | .scalar _ => 0
  | .var _ => 1
  | .add a b | .sub a b => max a.degree b.degree
  | .mul a b => a.degree + b.degree

def product : List (Formula σ) → Formula σ
  | [] => .scalar 1
  | a :: xs => .mul a (product xs)

theorem eval_product {R : Type*} [CommRing R] (c : ℚ →+* R) (v : σ → R) (xs : List (Formula σ)) :
    (product xs).eval c v = (xs.map (eval c v)).prod := by
  induction xs with
  | nil => simp [product,eval]
  | cons a xs ih => simp [product,eval,ih]

theorem product_bounds (xs : List (Formula σ)) (g d : ℕ)
    (h : ∀ x ∈ xs, x.gates ≤ g ∧ x.degree ≤ d) :
    (product xs).gates ≤ (g+1)*xs.length ∧ (product xs).degree ≤ d*xs.length := by
  induction xs with
  | nil => simp [product,gates,degree]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := h x (by simp)
    obtain ⟨c,e⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [product,gates,degree,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

def sum : List (Formula σ) → Formula σ
  | [] => .scalar 0
  | a :: xs => .add a (sum xs)

theorem eval_sum {R : Type*} [CommRing R] (c : ℚ →+* R) (v : σ → R) (xs : List (Formula σ)) :
    (sum xs).eval c v = (xs.map (eval c v)).sum := by
  induction xs with
  | nil => simp [sum,eval]
  | cons a xs ih => simp [sum,eval,ih]

theorem sum_bounds (xs : List (Formula σ)) (g d : ℕ)
    (h : ∀ x ∈ xs, x.gates ≤ g ∧ x.degree ≤ d) :
    (sum xs).gates ≤ (g+1)*xs.length ∧ (sum xs).degree ≤ d := by
  induction xs with
  | nil => simp [sum,gates,degree]
  | cons a xs ih =>
    obtain ⟨ag,ad⟩ := h a (by simp)
    obtain ⟨sg,sd⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [sum,gates,degree,List.length_cons,Nat.mul_add,Nat.mul_one,sup_le_iff]
    omega

/-- At each node the next bit selects the low or high half of the table. -/
def lookup : (k : ℕ) → (Fin k → Formula σ) → ((Fin k → Bool) → Formula σ) → Formula σ
  | 0, _, f => f Fin.elim0
  | k+1, z, f =>
    .add (.mul (.sub (.scalar 1) (z 0)) (lookup k (fun j => z j.succ) (fun w => f (Fin.cons false w))))
      (.mul (z 0) (lookup k (fun j => z j.succ) (fun w => f (Fin.cons true w))))

theorem eval_lookup {R : Type*} [CommRing R] (c : ℚ →+* R) (v : σ → R)
    (k : ℕ) (z : Fin k → Formula σ) (f : (Fin k → Bool) → Formula σ) (b : Fin k → Bool)
    (hz : ∀ i, (z i).eval c v = if b i then 1 else 0) :
    (lookup k z f).eval c v = (f b).eval c v := by
  induction k with
  | zero => exact congrArg (fun t => (f t).eval c v) (Subsingleton.elim _ _)
  | succ k ih =>
    have split : Fin.cons (b 0) (fun j => b j.succ) = b := by ext i; refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
    simp only [lookup,eval,map_one,hz,ih _ _ (fun j => b j.succ) (fun j => hz j.succ)]
    cases h : b 0 <;> simp [h] at split ⊢ <;> rw [split]

theorem lookup_bounds (k : ℕ) (z : Fin k → Formula σ) (f : (Fin k → Bool) → Formula σ) (g d : ℕ)
    (hz : ∀ i, (z i).gates = 0 ∧ (z i).degree ≤ 1)
    (hf : ∀ b, (f b).gates ≤ g ∧ (f b).degree ≤ d) :
    (lookup k z f).gates + 4 ≤ 2^k*(g+4) ∧ (lookup k z f).degree ≤ k+d := by
  induction k with
  | zero => simpa [lookup] using
      And.intro (Nat.add_le_add_right (hf Fin.elim0).1 4) (hf Fin.elim0).2
  | succ k ih =>
    have go (b : Bool) := ih (fun j => z j.succ) (fun s => f (Fin.cons b s))
      (fun j => hz j.succ) (fun s => hf (Fin.cons b s))
    obtain ⟨lg,ld⟩ := go false
    obtain ⟨rg,rd⟩ := go true
    have zdeg := (hz 0).2
    simp only [lookup,gates,degree,(hz 0).1,zero_add,Nat.zero_max,pow_succ]
    rw [Nat.mul_right_comm (2^k) 2 (g+4)]
    omega

end Formula
end D5.S3.Geometry.AngularReadouts.BooleanLookupFormula
