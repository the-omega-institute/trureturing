/- GID: D5/S3/Geometry/AngularReadouts/FiniteRegisterFormula
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/FiniteRegisterFormula
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Balanced products of finite deterministic transition tables give bounded-degree formulas for register endpoints with no auxiliary witness bits. -/
import D5.S3.Geometry.AngularReadouts.BooleanLookupFormula
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace D5.S3.Geometry.AngularReadouts.FiniteRegisterFormula
open BooleanLookupFormula
set_option autoImplicit false
variable {σ I R : Type*} [CommRing R] {s : ℕ}

def table (letter : I → Fin s → Fin s → Formula σ) :
    ℕ → List I → Fin s → Fin s → Formula σ
  | 0,[],u,v => if u=v then .scalar 1 else .scalar 0
  | 0,i::_,u,v => letter i u v
  | k+1,is,u,v => Formula.sum (List.ofFn fun t =>
      .mul (table letter k (is.take (2^k)) u t) (table letter k (is.drop (2^k)) t v))

theorem evaluate (letter : I → Fin s → Fin s → Formula σ) (c : ℚ →+* R) (val : σ → R)
    (next : Fin s → I → Fin s) (reads : ∀ i u v, (letter i u v).eval c val=if next u i=v then 1 else 0)
    (k : ℕ) (is : List I) (len : is.length≤2^k) (u v : Fin s) :
    (table letter k is u v).eval c val=if is.foldl next u=v then 1 else 0 := by
  induction k generalizing is u v with
  | zero =>
    match is with
    | [] => by_cases h : u=v <;> simp [table,h,Formula.eval]
    | [i] => exact reads i u v
    | _::_::_ => simp at len
  | succ k ih =>
    have hl : (is.take (2^k)).length≤2^k := by simp
    have hr : (is.drop (2^k)).length≤2^k := by simp [pow_succ] at len; simp; omega
    rw [table,Formula.eval_sum,List.map_ofFn,List.sum_ofFn]
    simp only [Function.comp_apply,Formula.eval,ih _ hl,ih _ hr,ite_mul,one_mul,zero_mul]
    rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _)]
    rw [← List.foldl_append,List.take_append_drop]

theorem bounds (letter : I → Fin s → Fin s → Formula σ) (g d : ℕ)
    (base : ∀ i u v, (letter i u v).gates≤g ∧ (letter i u v).degree≤d)
    (k : ℕ) (is : List I) (u v : Fin s) :
    (table letter k is u v).gates+1≤(2*s+1)^k*(g+1) ∧
      (table letter k is u v).degree≤2^k*d := by
  induction k generalizing is u v with
  | zero =>
    cases is with
    | nil => unfold table; split <;> simp [Formula.gates,Formula.degree]
    | cons i _ => simpa [table] using base i u v
  | succ k ih =>
    let M := (2*s+1)^k*(g+1)
    let D := 2^k*d
    have pair (t : Fin s) :
        let f := Formula.mul (table letter k (is.take (2^k)) u t) (table letter k (is.drop (2^k)) t v)
        f.gates≤2*M-1 ∧ f.degree≤2*D := by
      obtain ⟨ga,da⟩ := ih (is.take (2^k)) u t
      obtain ⟨gb,db⟩ := ih (is.drop (2^k)) t v
      dsimp [Formula.gates,Formula.degree,M,D]
      omega
    have bound := Formula.sum_bounds (List.ofFn fun t =>
      (table letter k (is.take (2^k)) u t).mul (table letter k (is.drop (2^k)) t v))
      (2*M-1) (2*D) (by intro f hf; obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hf; exact pair t)
    rw [List.length_ofFn] at bound
    change (table letter (k+1) is u v).gates≤_ ∧ (table letter (k+1) is u v).degree≤_ at bound
    have pos : 0<M := by dsimp [M]; positivity
    have eq : (2*s+1)^(k+1)*(g+1)=2*M*s+M := by dsimp [M]; rw [pow_succ]; ring
    have eq' : 2^(k+1)*d=2*D := by dsimp [D]; rw [pow_succ]; ring
    rw [eq,eq']
    rw [show 2*M-1+1=2*M by omega] at bound
    exact ⟨by omega,bound.2⟩

/-- Nine states cover both the mod-nine register and the three cyclic offsets. -/
theorem binary_depth (n : ℕ) : 2^n.size≤2*(n+1) := by
  cases h : n.size with
  | zero => simp; omega
  | succ k =>
    have le := (Nat.lt_size (m:=k) (n:=n)).mp (by omega)
    rw [pow_succ]; omega

theorem nine_state_bound (s n : ℕ) (hs : s≤9) :
    (2*s+1)^n.size≤(2*(n+1))^5 := by
  have small : 2*s+1≤2^5 := by omega
  calc
    _ ≤ (2^5)^n.size := Nat.pow_le_pow_left small _
    _ = (2^n.size)^5 := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left (binary_depth n) _

end D5.S3.Geometry.AngularReadouts.FiniteRegisterFormula
