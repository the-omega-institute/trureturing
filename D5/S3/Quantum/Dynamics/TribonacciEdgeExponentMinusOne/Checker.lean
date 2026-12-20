/- GID: D5/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/Checker
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/Checker
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/MixedWordTrace.mixed_word_trace_ne_exponent_minus_one; instance=D5/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/Certificate4.certificate_4_0
   digest: An integer branch-and-bound checker with exact cubic evaluation and spectral diagnostics for Tribonacci edge words. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Real.Sqrt

namespace TribonacciEdgeInterval

noncomputable def termLower (c lo hi : ℝ) : ℝ := if 0 ≤ c then c*lo else c*hi
noncomputable def termUpper (c lo hi : ℝ) : ℝ := if 0 ≤ c then c*hi else c*lo

private theorem term_sandwich (c lo x hi : ℝ) (h₀ : lo ≤ x) (h₁ : x ≤ hi) :
    termLower c lo hi ≤ c*x ∧ c*x ≤ termUpper c lo hi := by
  by_cases hc : 0 ≤ c
  · simpa [termLower,termUpper,hc] using
      And.intro (mul_le_mul_of_nonneg_left h₀ hc) (mul_le_mul_of_nonneg_left h₁ hc)
  · have hc' : c ≤ 0 := le_of_lt (lt_of_not_ge hc)
    simpa [termLower,termUpper,hc] using
      And.intro (mul_le_mul_of_nonpos_left h₁ hc') (mul_le_mul_of_nonpos_left h₀ hc')

private theorem signed_cubic_basis_bounds (a b c lo x hi : ℝ)
    (hlo : 0 ≤ lo) (h₀ : lo ≤ x) (h₁ : x ≤ hi) :
    a + termLower b lo hi + termLower c (lo^2) (hi^2) ≤ a+b*x+c*x^2 ∧
    a+b*x+c*x^2 ≤ a + termUpper b lo hi + termUpper c (lo^2) (hi^2) := by
  have hx : 0 ≤ x := hlo.trans h₀
  have hh : 0 ≤ hi := hx.trans h₁
  have hl2 : lo^2 ≤ x^2 := pow_le_pow_left₀ hlo h₀ 2
  have hh2 : x^2 ≤ hi^2 := pow_le_pow_left₀ hx h₁ 2
  obtain ⟨l,u⟩ := term_sandwich b lo x hi h₀ h₁
  obtain ⟨l',u'⟩ := term_sandwich c (lo^2) (x^2) (hi^2) hl2 hh2
  constructor <;> linarith

def reciprocalPolynomial (x : ℝ) : ℝ := x^3+x^2+x-1

private theorem reciprocal_increasing_on_nonneg (x y : ℝ) (hx : 0 ≤ x) (h : x < y) :
    reciprocalPolynomial x < reciprocalPolynomial y := by
  have hy : 0 ≤ y := hx.trans h.le
  have q2 : x^2 ≤ y^2 := pow_le_pow_left₀ hx h.le 2
  have q3 : x^3 ≤ y^3 := pow_le_pow_left₀ hx h.le 3
  unfold reciprocalPolynomial
  linarith

private theorem bracket_real_root (lo hi x : ℝ) (_hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (hx : 0 ≤ x)
    (hl : reciprocalPolynomial lo < 0) (hh : 0 < reciprocalPolynomial hi)
    (he : reciprocalPolynomial x = 0) : lo ≤ x ∧ x ≤ hi := by
  constructor
  · by_contra! H
    have h := reciprocal_increasing_on_nonneg x lo hx H
    linarith
  · by_contra! H
    have h := reciprocal_increasing_on_nonneg hi x hhi H
    linarith

def D : ℤ := 33554432
def L : ℤ := 18243176
def U : ℤ := 18243177

def lowerZ (a b c : ℤ) : ℤ :=
  a*D^2 + b*(if 0 ≤ b then L else U)*D + c*(if 0 ≤ c then L else U)^2
def upperZ (a b c : ℤ) : ℤ :=
  a*D^2 + b*(if 0 ≤ b then U else L)*D + c*(if 0 ≤ c then U else L)^2

private theorem actual_root_bracket (x : ℝ) (hx : 0 ≤ x) (h : x^3 = 1-x-x^2) :
    (L : ℝ)/D ≤ x ∧ x ≤ (U : ℝ)/D := by
  apply bracket_real_root _ _ _ (by norm_num [L,D]) (by norm_num [U,D]) hx
  · norm_num [reciprocalPolynomial,L,D]
  · norm_num [reciprocalPolynomial,U,D]
  · unfold reciprocalPolynomial
    linarith

private theorem integer_bounds (a b c : ℤ) (x : ℝ) (hx : 0 ≤ x) (he : x^3=1-x-x^2) :
    (lowerZ a b c : ℝ) / (D : ℝ)^2 ≤ (a : ℝ)+b*x+c*x^2 ∧
    (a : ℝ)+b*x+c*x^2 ≤ (upperZ a b c : ℝ) / (D : ℝ)^2 := by
  obtain ⟨l,u⟩ := actual_root_bracket x hx he
  obtain ⟨hl,hu⟩ := signed_cubic_basis_bounds (a : ℝ) b c _ x _
    (by norm_num [L,D]) l u
  set r : ℝ := (D : ℝ)^2
  constructor
  · calc
      _ = (a : ℝ)+termLower b ((L : ℝ)/D) ((U : ℝ)/D)+
          termLower c (((L : ℝ)/D)^2) (((U : ℝ)/D)^2) := by
        by_cases hb : 0 ≤ b <;> by_cases hc : 0 ≤ c <;>
          simp [lowerZ,termLower,hb,hc,r,D,L,U] <;> push_cast <;> norm_num <;> ring
      _ ≤ _ := hl
  · calc
      _ ≤ (a : ℝ)+termUpper b ((L : ℝ)/D) ((U : ℝ)/D)+
          termUpper c (((L : ℝ)/D)^2) (((U : ℝ)/D)^2) := hu
      _ = _ := by
        by_cases hb : 0 ≤ b <;> by_cases hc : 0 ≤ c <;>
          simp [upperZ,termUpper,hb,hc,r,D,L,U] <;> push_cast <;> norm_num <;> ring

end TribonacciEdgeInterval

namespace TribonacciEdgeReplay
open TribonacciEdgeInterval

structure K where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq

def zero : K := ⟨0,0,0⟩
def one : K := ⟨1,0,0⟩
def lam : K := ⟨0,1,0⟩
def theta : K := ⟨1,1,1⟩
def plus (p q : K) : K := ⟨p.a+q.a,p.b+q.b,p.c+q.c⟩
def smul (s : Int) (p : K) : K := ⟨s*p.a,s*p.b,s*p.c⟩
def times (p q : K) : K :=
  let u := p.b*q.c + p.c*q.b
  let v := p.c*q.c
  ⟨p.a*q.a+u-v,p.a*q.b+p.b*q.a-u+2*v,p.a*q.c+p.b*q.b+p.c*q.a-u⟩
def pow : Nat → K
  | 0 => one
  | n+1 => times lam (pow n)
def series : Nat → K
  | 0 => zero
  | n+1 => plus (series n) (pow (n+1))

structure M where
  a : K
  b : K
  c : K
  d : K

def prod (p q : M) : M :=
  ⟨plus (times p.a q.a) (times p.b q.c),
   plus (times p.a q.b) (times p.b q.d),
   plus (times p.c q.a) (times p.d q.c),
   plus (times p.c q.b) (times p.d q.d)⟩

def block (n : Nat) : M :=
  match n with
  | 0 => ⟨⟨1,2,1⟩,zero,⟨2,0,0⟩,zero⟩
  | m+1 => ⟨series (m+1),pow (m+1),one,zero⟩

def coeff (ns : List Nat) : K :=
  let M := ns.foldl (fun m n => prod m (block n)) ⟨one,zero,zero,one⟩
  let zeros := ns.count 0
  let target := if zeros > 0 then smul (2^zeros) theta else plus theta (pow (ns.sum+1))
  plus (plus M.a M.d) (smul (-1) target)

def positive (p : K) : Bool := decide (0 < lowerZ p.a p.b p.c)
def negative (p : K) : Bool := decide (upperZ p.a p.b p.c < 0)
def isZero (p : K) : Bool := decide (p = zero)

def fork (key : Int) : List Int → Option (List Int × List Int)
  | [] => none
  | x::xs => if x = key then some ((-x)::xs,(x-1)::xs)
    else (fork key xs).map (fun (l,r) => (x::l,x::r))

def scan : Nat → List Int → Bool
  | 0, _ => false
  | fuel+1, v =>
    let low := coeff (v.map Int.natAbs)
    if positive low then true else
      if !negative low then false else
        let top := coeff (v.map Int.toNat)
        let key := (v.filter (· < 0)).foldl max (-10000)
        if negative top || (isZero top && v.any (· < 0)) then true
        else
          match fork key v with
          | none => false
          | some (l,r) => scan fuel l && scan fuel r

def Allows (x : Int) (n : Nat) : Prop := if x < 0 then -x ≤ (n : Int) else x = (n : Int)
def Inside (box : List Int) (ns : List Nat) : Prop := List.Forall₂ Allows box ns

private theorem fork_cover (key : Int) (hk : key < 0) (box l r : List Int)
    (hf : fork key box = some (l,r)) (ns : List Nat) (hs : Inside box ns) :
    Inside l ns ∨ Inside r ns := by
  induction box generalizing l r ns with
  | nil => simp [fork] at hf
  | cons x xs ih =>
    cases hs with
    | @cons _ n _ tail ha ht =>
      by_cases he : x = key
      · subst x
        simp [fork] at hf
        obtain ⟨rfl,rfl⟩ := hf
        have hn : -key ≤ (n : Int) := by simpa [Allows,hk] using ha
        by_cases hEq : -key = (n : Int)
        · left
          have hp : ¬ -key < 0 := by omega
          exact .cons (by rw [Allows,ite_eq_right hp]; exact hEq) ht
        · right
          have hp : key-1 < 0 := by omega
          exact .cons (by simp only [Allows,ite_eq_left hp]; omega) ht
      · simp only [fork,ite_eq_right he] at hf
        cases hh : fork key xs with
        | none => simp [hh] at hf
        | some w =>
          rcases w with ⟨l',r'⟩
          simp [hh] at hf
          obtain ⟨rfl,rfl⟩ := hf
          rcases ih l' r' hh tail ht with hl | hr
          · exact Or.inl (.cons ha hl)
          · exact Or.inr (.cons ha hr)

theorem scan_sound (P : List Nat → Prop)
    (above : ∀ (v : List Int), positive (coeff (v.map Int.natAbs)) = true →
      ∀ ns, Inside v ns → P ns)
    (below : ∀ (v : List Int), negative (coeff (v.map Int.toNat)) = true →
      ∀ ns, Inside v ns → P ns)
    (atLimit : ∀ (v : List Int), isZero (coeff (v.map Int.toNat)) = true →
      v.any (· < 0) = true → ∀ ns, Inside v ns → P ns)
    (fuel : Nat) (v : List Int) (hv : scan fuel v = true)
    (ns : List Nat) (hn : Inside v ns) : P ns := by
  induction fuel generalizing v with
  | zero => simp [scan] at hv
  | succ fuel ih =>
    dsimp only [scan] at hv
    split at hv
    · exact above v (by assumption) ns hn
    next hpos =>
      split at hv
      · contradiction
      next hneg =>
        split at hv
        next ht =>
          simp only [Bool.or_eq_true,Bool.and_eq_true] at ht
          rcases ht with hh|⟨hz,ht⟩
          · exact below v hh ns hn
          · exact atLimit v hz ht ns hn
        next htop =>
          split at hv
          · contradiction
          next l r hh =>
            simp only [Bool.and_eq_true] at hv
            let key := (v.filter (· < 0)).foldl max (-10000)
            have hkey : key < 0 := by
              have aux : ∀ (xs : List Int) (i : Int), i < 0 →
                  (∀ x ∈ xs, x < 0) → xs.foldl max i < 0 := by
                intro xs
                induction xs with
                | nil => simp
                | cons x xs is =>
                  intro i hi hx
                  exact is (max i x) (max_lt hi (hx _ (by simp))) (fun n hn => hx n (by simp [hn]))
              exact aux _ _ (by decide) (fun x hx => by
                simpa using (List.mem_filter.mp hx).2)
            rcases fork_cover key hkey v l r hh ns hn with hl|hr
            · exact ih l hv.1 hl
            · exact ih r hv.2 hr


end TribonacciEdgeReplay

namespace TribonacciEdgeReplay
open TribonacciEdgeInterval

def K.eval (p : K) (x : ℝ) : ℝ := p.a + p.b*x + p.c*x^2
theorem signs_sound (p : K) (x : ℝ) (hx : 0 ≤ x) (he : x^3=1-x-x^2) :
    (positive p = true → 0 < p.eval x) ∧
    (negative p = true → p.eval x < 0) ∧
    (isZero p = true → p.eval x = 0) := by
  obtain ⟨hl,hu⟩ := integer_bounds p.a p.b p.c x hx he
  have hp : 0 < (D : ℝ)^2 := by norm_num [D]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h' : (0 : ℝ) < (lowerZ p.a p.b p.c : ℝ) := by exact_mod_cast of_decide_eq_true h
    exact (div_pos h' hp).trans_le hl
  · intro h
    have h' : (upperZ p.a p.b p.c : ℝ) < 0 := by exact_mod_cast of_decide_eq_true h
    exact hu.trans_lt (div_neg_of_neg_of_pos h' hp)
  · intro h
    have h' : p = zero := of_decide_eq_true h
    rw [h']
    simp [K.eval,zero]

private theorem eval_plus (p q : K) (x : ℝ) : (plus p q).eval x = p.eval x + q.eval x := by
  simp [plus,K.eval]
  push_cast
  ring
private theorem eval_smul (p : K) (m : Int) (x : ℝ) : (smul m p).eval x = m*p.eval x := by
  simp [smul,K.eval]
  push_cast
  ring

private theorem eval_times (p q : K) (x : ℝ) (h : x^3 = 1-x-x^2) :
    (times p q).eval x = p.eval x * q.eval x := by
  have hh : x^4 = -1+2*x := by
    calc
      x^4 = x*x^3 := by ring
      _ = x*(1-x-x^2) := by rw [h]
      _ = x-x^2-x^3 := by ring
      _ = _ := by rw [h]; ring
  have expand : p.eval x*q.eval x =
    (p.a : ℝ)*q.a + (p.a*q.b+p.b*q.a : ℝ)*x +
    (p.a*q.c+p.b*q.b+p.c*q.a : ℝ)*x^2 +
    (p.b*q.c+p.c*q.b : ℝ)*x^3 + (p.c : ℝ)*q.c*x^4 := by
      unfold K.eval
      ring
  rw [expand,h,hh]
  simp only [times,K.eval]
  push_cast
  ring

end TribonacciEdgeReplay

namespace TribonacciEdgeReplay

@[simp] theorem eval_zero (x : ℝ) : zero.eval x = 0 := by simp [zero,K.eval]
@[simp] theorem eval_one (x : ℝ) : one.eval x = 1 := by simp [one,K.eval]
@[simp] theorem eval_lam (x : ℝ) : lam.eval x = x := by simp [lam,K.eval]
private theorem eval_pow (x : ℝ) (h : x^3 = 1-x-x^2) (n : Nat) :
    (pow n).eval x = x^n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => rw [pow,eval_times _ _ _ h,eval_lam,ih,pow_succ']

private theorem eval_series (x : ℝ) (h : x^3 = 1-x-x^2) (n : Nat) :
    (1-x)*(series n).eval x = x*(1-x^n) := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [series,eval_plus,eval_pow _ h,mul_add,ih,pow_succ]
    ring

private theorem eval_theta (x : ℝ) (hn : x ≠ 0) (h : x^3 = 1-x-x^2) :
    theta.eval x = 1/x := by
  apply (eq_div_iff hn).mpr
  simp [theta,K.eval]
  nlinarith

private theorem limit_diag (x : ℝ) (hn : x ≠ 1) (h : x^3 = 1-x-x^2) :
    (1+2*x+x^2) = 2*(x/(1-x)) := by
  have hh : 1-x ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
  rw [← mul_div_assoc]
  apply (eq_div_iff hh).mpr
  nlinarith

structure RM where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def RM.mul (p q : RM) : RM :=
  ⟨p.a*q.a+p.b*q.c,p.a*q.b+p.b*q.d,p.c*q.a+p.d*q.c,p.c*q.b+p.d*q.d⟩
def RM.one : RM := ⟨1,0,0,1⟩
def M.eval (p : M) (x : ℝ) : RM := ⟨p.a.eval x,p.b.eval x,p.c.eval x,p.d.eval x⟩

private theorem eval_prod (p q : M) (x : ℝ) (h : x^3 = 1-x-x^2) :
    (prod p q).eval x = (p.eval x).mul (q.eval x) := by
  simp [prod,M.eval,RM.mul,eval_plus,eval_times _ _ _ h]

noncomputable def rblock (x : ℝ) (n : Nat) : RM :=
  if n = 0 then ⟨2*(x/(1-x)),0,2,0⟩ else ⟨(x/(1-x))*(1-x^n),x^n,1,0⟩

private theorem eval_block (x : ℝ) (hn : x ≠ 1) (h : x^3 = 1-x-x^2) (n : Nat) :
    (block n).eval x = rblock x n := by
  cases n with
  | zero => simpa [block,M.eval,rblock,K.eval,zero] using limit_diag x hn h
  | succ n =>
      simp [block,M.eval,rblock,eval_pow _ h]
      have hh : 1-x ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff hh).mpr
      rw [mul_comm]
      exact eval_series x h (n+1)

private theorem eval_fold (x : ℝ) (hn : x ≠ 1) (h : x^3 = 1-x-x^2) (ns : List Nat) (p : M) :
    (ns.foldl (fun q n => prod q (block n)) p).eval x =
      ns.foldl (fun q n => q.mul (rblock x n)) (p.eval x) := by
  induction ns generalizing p with
  | nil => rfl
  | cons n ns ih =>
      simp only [List.foldl_cons]
      rw [ih,eval_prod _ _ _ h,eval_block x hn h]

private theorem eval_coeff (x : ℝ) (h0 : x ≠ 0) (h1 : x ≠ 1) (h : x^3 = 1-x-x^2) (ns : List Nat) :
    (coeff ns).eval x =
      let P := ns.foldl (fun q n => q.mul (rblock x n)) RM.one
      P.a + P.d - (if ns.count 0 > 0 then (2 : ℝ)^(ns.count 0)*(1/x) else 1/x+x^(ns.sum+1)) := by
  let p : M := ⟨one,zero,zero,one⟩
  have he : p.eval x = RM.one := by simp [p,M.eval,RM.one]
  let Q := ns.foldl (fun q n => prod q (block n)) p
  have hf := eval_fold x h1 h ns p
  rw [he] at hf
  change Q.eval x = _ at hf
  have ha := congrArg RM.a hf
  have hd := congrArg RM.d hf
  change Q.a.eval x = _ at ha
  change Q.d.eval x = _ at hd
  unfold coeff
  rw [eval_plus,eval_plus,ha,hd,eval_smul]
  push_cast
  split <;> simp [eval_plus,eval_smul,eval_theta x h0 h,eval_pow _ h,sub_eq_add_neg]

end TribonacciEdgeReplay

open TribonacciEdgeReplay
namespace TribonacciEdgePairBridge

noncomputable def A (C u : ℝ) : RM := ⟨u,C*(1-u),0,1⟩
noncomputable def B (C u : ℝ) : RM := ⟨1,0,C*(1-u),u⟩
noncomputable def T (C u : ℝ) : RM := ⟨C*(1-u),u,1,0⟩
def scl (a : ℝ) (M : RM) : RM := ⟨a*M.a,a*M.b,a*M.c,a*M.d⟩
def tr (M : RM) : ℝ := M.a+M.d
def det (M : RM) : ℝ := M.a*M.d-M.b*M.c
noncomputable def u (x : ℝ) (n : Nat) : ℝ := if n = 0 then 0 else x^n
noncomputable def scale (n : Nat) : ℝ := if n = 0 then 2 else 1
theorem pair (C u v : ℝ) : (T C u).mul (T C v) = (A C u).mul (B C v) := by
  simp only [RM.mul,T,A,B,RM.mk.injEq]
  constructor
  · ring
  · exact ⟨by ring,by ring,by ring⟩
private theorem scl_mul (a b : ℝ) (P Q : RM) :
    (scl a P).mul (scl b Q) = scl (a*b) (P.mul Q) := by
  simp only [scl,RM.mul,RM.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring⟩
private theorem block_scale (x : ℝ) (n : Nat) :
    rblock x n = scl (scale n) (T (x/(1-x)) (u x n)) := by
  by_cases h : n = 0 <;> simp [rblock,scl,scale,T,u,h]
private theorem paired_rblock (x : ℝ) (n m : Nat) :
    (rblock x n).mul (rblock x m) =
      scl (scale n*scale m) ((A (x/(1-x)) (u x n)).mul (B (x/(1-x)) (u x m))) := by
  rw [block_scale x n,block_scale x m,scl_mul,pair]
theorem mul_assoc (P Q R : RM) : (P.mul Q).mul R = P.mul (Q.mul R) := by
  simp only [RM.mul,RM.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring⟩
theorem mul_one (P : RM) : P.mul RM.one = P := by cases P; simp [RM.one,RM.mul]
theorem one_mul (P : RM) : RM.one.mul P = P := by cases P; simp [RM.one,RM.mul]
noncomputable def runPairs (x : ℝ) : List (Nat × Nat) → RM
  | [] => RM.one
  | (n,m)::ps => ((A (x/(1-x)) (u x n)).mul (B (x/(1-x)) (u x m))).mul (runPairs x ps)
def flatten : List (Nat × Nat) → List Nat
  | [] => []
  | (n,m)::ps => n::m::flatten ps
private theorem fold_scaled (x : ℝ) (ps : List (Nat × Nat)) (P : RM) :
    (flatten ps).foldl (fun q n => q.mul (rblock x n)) P =
      P.mul (scl (2^(List.count 0 (flatten ps))) (runPairs x ps)) := by
  induction ps generalizing P with
  | nil =>
      simp only [flatten,List.foldl_nil,List.count_nil,pow_zero,runPairs]
      have hs : scl 1 RM.one = RM.one := by simp [scl,RM.one]
      rw [hs,mul_one]
  | cons nm ps ih =>
      obtain ⟨n,m⟩ := nm
      simp only [flatten,List.foldl_cons]
      rw [ih,mul_assoc P,paired_rblock,mul_assoc P,scl_mul]
      congr 2
      by_cases hn : n = 0 <;> by_cases hm : m = 0 <;>
        simp [scale,hn,hm,pow_succ] <;> ring
theorem det_mul (P Q : RM) : det (P.mul Q) = det P*det Q := by simp [det,RM.mul]; ring
private theorem det_A (C p : ℝ) : det (A C p) = p := by simp [det,A]
private theorem det_B (C p : ℝ) : det (B C p) = p := by simp [det,B]
theorem det_runPairs (x : ℝ) (ps : List (Nat × Nat)) :
    det (runPairs x ps) = if (flatten ps).count 0 > 0 then 0 else x^(flatten ps).sum := by
  induction ps with
  | nil => simp [runPairs,flatten,det,RM.one]
  | cons nm ps ih =>
    obtain ⟨n,m⟩ := nm
    simp only [runPairs,det_mul,det_A,det_B,ih,flatten,List.sum_cons,List.count_cons]
    by_cases hn : n = 0 <;> by_cases hm : m = 0
    · simp [hn,hm,u]
    · simp [hn,hm,u]
    · simp [hn,hm,u]
    · simp only [u, hn, hm, ite_false, Nat.add_zero]
      split <;> simp_all [pow_add, _root_.mul_assoc]

theorem eval_coeff_pair (x : ℝ) (h0 : x ≠ 0) (h1 : x ≠ 1)
    (h : x^3 = 1-x-x^2) (ps : List (Nat × Nat)) :
    (coeff (flatten ps)).eval x =
      (2 : ℝ)^((flatten ps).count 0) *
        (tr (runPairs x ps) - (1/x + x * det (runPairs x ps))) := by
  rw [eval_coeff x h0 h1 h,fold_scaled,one_mul,det_runPairs]
  dsimp [scl,tr]
  split
  · ring
  · rename_i hh
    have hz : (flatten ps).count 0 = 0 := by omega
    rw [hz,pow_zero,pow_succ]
    ring
end TribonacciEdgePairBridge

open TribonacciEdgeReplay
namespace TribonacciEdgePairBridge
noncomputable def rootPlus (P : RM) : ℝ := (tr P + Real.sqrt ((P.a-P.d)^2+4*P.b*P.c))/2
noncomputable def rootMinus (P : RM) : ℝ := (tr P - Real.sqrt ((P.a-P.d)^2+4*P.b*P.c))/2
private theorem roots (P : RM) (hdisc : 0 ≤ (P.a-P.d)^2+4*P.b*P.c) :
    rootPlus P + rootMinus P = tr P ∧ rootPlus P * rootMinus P = det P ∧
    rootMinus P ≤ rootPlus P := by
  have h := Real.sq_sqrt hdisc
  have hn := Real.sqrt_nonneg ((P.a-P.d)^2+4*P.b*P.c)
  simp only [rootPlus,rootMinus,tr,det]
  exact ⟨by ring,by nlinarith,by linarith⟩
theorem trace_threshold (P : RM) (t : ℝ) (ht : 1 < t) (hdet : det P ≤ 1)
    (hdisc : 0 ≤ (P.a-P.d)^2+4*P.b*P.c) :
    let δ := tr P - (t + det P/t)
    ((0 < δ) ↔ t < rootPlus P) ∧ ((δ < 0) ↔ rootPlus P < t) ∧
      ((δ = 0) ↔ rootPlus P = t) := by
  obtain ⟨hs,hm,ho⟩ := roots P hdisc
  have hlt : rootMinus P < t := by
    by_contra! hn
    have hp : 1 < rootMinus P := ht.trans_le hn
    have hq : 1 < rootPlus P := hp.trans_le ho
    have hmul := mul_lt_mul_of_pos_right hq (show 0 < rootMinus P by linarith)
    have hbig : 1 < rootPlus P * rootMinus P := by linarith
    linarith
  have ht0 : 0 < t := by linarith
  have hf : tr P - (t + det P/t) =
      (rootPlus P - t)*((t-rootMinus P)/t) := by
    rw [← hs, ← hm]
    field_simp
    <;> ring
  have hh : 0 < (t-rootMinus P)/t := div_pos (sub_pos.mpr hlt) ht0
  dsimp only
  rw [hf]
  constructor
  · constructor
    · intro h
      have hh' := lt_of_mul_lt_mul_right (show 0*((t-rootMinus P)/t) <
          (rootPlus P - t)*((t-rootMinus P)/t) by simpa using h) hh.le
      linarith
    · intro h
      exact mul_pos (sub_pos.mpr h) hh
  constructor
  · constructor
    · intro h
      have hh' := lt_of_mul_lt_mul_right (show (rootPlus P - t)*((t-rootMinus P)/t) <
          0*((t-rootMinus P)/t) by simpa using h) hh.le
      linarith
    · intro h
      exact mul_neg_of_neg_of_pos (sub_neg.mpr h) hh
  · rw [mul_eq_zero]
    simp [ne_of_gt hh,sub_eq_zero]
end TribonacciEdgePairBridge

namespace TribonacciEdgeCertificate
open TribonacciEdgeReplay
theorem join_scan (fuel : Nat) (v l r : List Int)
    (hp : positive (coeff (v.map Int.natAbs)) = false)
    (hn : negative (coeff (v.map Int.natAbs)) = true)
    (ht : let top := coeff (v.map Int.toNat)
      (negative top || (isZero top && v.any (· < 0))) = false)
    (hf : fork ((v.filter (· < 0)).foldl max (-10000)) v = some (l,r))
    (hl : scan fuel l = true) (hr : scan fuel r = true) :
    scan (fuel+1) v = true := by
  simp [scan,hp,hn,ht,hf,hl,hr]
end TribonacciEdgeCertificate
