/- GID: D5/S3/Combinatorics/TwoColorPartition/OmegaZagierCount
   generality: G
   mirror-B: D5/B/S3/Combinatorics/TwoColorPartition/OmegaZagierCount
   mirror-E: none(waiver:external-partition-conjecture)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Intervals,mathlib/module/Mathlib.Algebra.BigOperators.Ring.Finset,mathlib/module/Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries,mathlib/module/Mathlib.Data.Int.ModEq,mathlib/module/Mathlib.FieldTheory.Finite.Basic,mathlib/module/Mathlib.Order.Filter.AtTopBot.Finset,mathlib/module/Mathlib.RingTheory.Ideal.Quotient.Defs,mathlib/module/Mathlib.RingTheory.Ideal.Span,mathlib/module/Mathlib.RingTheory.PowerSeries.Expand,mathlib/module/Mathlib.RingTheory.PowerSeries.Inverse,mathlib/module/Mathlib.Tactic.IntervalCases,mathlib/module/Mathlib.Tactic.Linarith,mathlib/module/Mathlib.Tactic.LinearCombination,mathlib/module/Mathlib.Tactic.Positivity,mathlib/module/Mathlib.Tactic.Ring]
   utility: none
   digest: Zagier’s involution pairs the divisor counts from Watson’s expansion. -/

import D5.S3.Combinatorics.TwoColorPartition.OmegaOddModFour
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.Data.Int.ModEq
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.TwoColorPartition.OmegaZagierCount

open Finset OmegaOddModFour
open OmegaOddModFour.TwoColorCount (Triple oddSq8 decode hit)
namespace LimitingEight.Zagier
open Finset

private def valid (m : ℤ) (p : Triple) :=
  0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1%2=1 ∧
  p.1^2 + 4*p.2.1*p.2.2 = m

private def zag (p : Triple) : Triple :=
  let x := p.1
  let y := p.2.1
  let z := p.2.2
  if x < y-z then (x+2*z,z,y-x-z)
  else if x < 2*y then (2*y-x,y,x+z-y)
  else (x-2*y,x+z-y,y)

private theorem spec (m : ℤ) (hm : m%8=5) (p : Triple) (hp : valid m p) :
    valid m (zag p) ∧ zag (zag p) = p ∧ (zag p = p ↔ p.1 = p.2.1) := by
  rcases p with ⟨x,y,z⟩
  simp only [valid] at hp ⊢
  obtain ⟨hx,hy,hz,ox,e⟩ := hp
  have ne : x ≠ y-z := by
    intro h
    have a : (x+2*z)^2 = m := by rw [show y=x+z by omega] at e;linear_combination e
    have b := oddSq8 (x+2*z) (by omega)
    omega
  unfold zag
  dsimp only
  split_ifs <;> dsimp only at * <;> simp only [Prod.mk.injEq,true_and,and_true] <;>
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩ <;> first | omega | linear_combination e

private lemma parity {α : Type*} (S : Finset α) (f : α → α) (P : α → Prop) [DecidablePred P]
    (hf : ∀ a ∈ S, f a ∈ S ∧ f (f a) = a ∧ (f a = a ↔ P a)) :
    (∑ a ∈ S, if P a then (1:ZMod 2) else 0) = ∑ _ ∈ S, (1:ZMod 2) := by
  have e : (∑ a ∈ S, (if P a then (1:ZMod 2) else 0)) - ∑ _ ∈ S, (1:ZMod 2) = 0 := by
    rw [← sum_sub_distrib]
    refine sum_involution (fun a _ => f a) ?_ ?_ (fun a h => (hf a h).1) (fun a h => (hf a h).2.1)
    · intro a h
      have t := hf a h
      have eq : P (f a) ↔ P a := by rw [← (hf _ t.1).2.2,t.2.1,← t.2.2,eq_comm]
      simp only [eq]
      split <;> decide
    · intro a h nz he
      exact nz (by rw [ite_eq_left ((hf a h).2.2.mp he),sub_self])
  exact sub_eq_zero.mp e
end LimitingEight.Zagier
namespace LimitingEight.Zagier
open Finset
noncomputable section
open scoped Classical

private def pos (K : ℤ) (p : Triple) : Prop :=
  0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1%2=1 ∧ p.2.1%2=1 ∧ p.2.2%2=1 ∧
  p.1*p.2.1+p.2.2^2=K

private def solutions (K : ℤ) : Finset Triple :=
  (Icc 1 K ×ˢ Icc 1 K ×ˢ Icc 1 K).filter (pos K)

private lemma memSol (K : ℤ) (p : Triple) : p ∈ solutions K ↔ pos K p := by
  rw [solutions,mem_filter,and_iff_right_iff_imp]
  rcases p with ⟨a,d,b⟩
  rintro ⟨ha,hd,hb,_,_,_,h⟩
  change a*d+b^2=K at h
  change 0 < a at ha
  change 0 < d at hd
  change 0 < b at hb
  simp only [mem_product,mem_Icc]
  have t : 1 ≤ a := ha
  have u : 1 ≤ d := hd
  have v : 1 ≤ b := hb
  exact ⟨⟨t,by nlinarith⟩,⟨u,by nlinarith⟩,⟨v,by nlinarith⟩⟩

private def valid4 (K : ℤ) (p : ℤ × Triple) := 0 < p.1 ∧ p.1%2=1 ∧ valid (K-p.1^2) p.2
private def pool (K : ℤ) : Finset (ℤ × Triple) :=
  (Icc 1 K ×ˢ Icc 1 K ×ˢ Icc 1 K ×ˢ Icc 1 K).filter (valid4 K)

private lemma memPool (K : ℤ) (p : ℤ × Triple) : p ∈ pool K ↔ valid4 K p := by
  rw [pool,mem_filter,and_iff_right_iff_imp]
  rcases p with ⟨b,x,y,z⟩
  simp only [valid4,valid,mem_product,mem_Icc]
  rintro ⟨hb,_,hx,hy,hz,_,e⟩
  have t : 1 ≤ b := hb
  have u : 1 ≤ x := hx
  have v : 1 ≤ y := hy
  have w : 1 ≤ z := hz
  have a : y ≤ y*z := by nlinarith
  have c : z ≤ y*z := by nlinarith
  exact ⟨⟨t,by nlinarith⟩,⟨u,by nlinarith⟩,⟨v,by nlinarith⟩,⟨w,by nlinarith⟩⟩

private def fixedA (K : ℤ) := (pool K).filter fun p => p.2.1 = p.2.2.1
private def fixedB (K : ℤ) := (pool K).filter fun p => p.2.2.1 = p.2.2.2
private def fixedC (K : ℤ) := (fixedB K).filter fun p => p.1 = p.2.1
private def ordered (K : ℤ) := (solutions K).filter fun p => p.1 < p.2.1

private lemma fixedParity {α : Type*} (S : Finset α) (f : α → α) (P : α → Prop) [DecidablePred P]
    (hf : ∀ a ∈ S, f a ∈ S ∧ f (f a) = a ∧ (f a = a ↔ P a)) :
    ((S.filter P).card : ZMod 2) = (S.card : ZMod 2) := by
  simpa only [← sum_filter,sum_const,nsmul_eq_mul,mul_one] using parity S f P hf

private lemma poolParity (K : ℤ) (hk : K%8=6) :
    ((fixedA K).card : ZMod 2) = ((fixedC K).card : ZMod 2) := by
  have a : ((fixedA K).card : ZMod 2) = ((pool K).card : ZMod 2) := by
    apply fixedParity _ (fun p => (p.1,zag p.2))
    rintro ⟨b,p⟩ hp
    rw [memPool] at hp
    obtain ⟨hb,ob,h⟩ := hp
    have t := oddSq8 b ob
    obtain ⟨h1,h2,h3⟩ := spec (K-b^2) (by omega) p h
    exact ⟨(memPool _ _).mpr ⟨hb,ob,h1⟩,by simp [h2],by simp [h3]⟩
  have c : ((fixedB K).card : ZMod 2) = ((pool K).card : ZMod 2) := by
    apply fixedParity _ (fun p => (p.1,p.2.1,p.2.2.2,p.2.2.1))
    rintro ⟨b,x,y,z⟩ hp
    simp only [memPool,valid4,valid] at hp
    obtain ⟨hb,ob,hx,hy,hz,ox,h⟩ := hp
    exact ⟨(memPool _ _).mpr ⟨hb,ob,hx,hz,hy,ox,by dsimp;linear_combination h⟩,rfl,by simp [eq_comm]⟩
  rw [a,← c]
  symm
  apply fixedParity _ (fun p => (p.2.1,p.1,p.2.2.1,p.2.2.2))
  rintro ⟨b,x,y,z⟩ hp
  simp only [fixedB,mem_filter,memPool,valid4,valid] at hp
  obtain ⟨⟨hb,ob,hx,hy,hz,ox,h⟩,e⟩ := hp
  exact ⟨mem_filter.mpr ⟨(memPool _ _).mpr ⟨hx,ox,hb,hy,hz,ob,by dsimp;linear_combination h⟩,e⟩,
    rfl,by simp [eq_comm]⟩
end
end LimitingEight.Zagier
namespace LimitingEight.Zagier
open Finset
noncomputable section
open scoped Classical
private lemma sameMod {a d b K : ℤ} (ha : a%2=1) (hb : b%2=1) (e : a*d+b^2=K) (hk : K%4=2) :
    d%4=a%4 := by
  have t := oddSq8 b hb
  have q : a*d%4=1 := by omega
  rw [Int.mul_emod] at q
  have u : a%4=1 ∨ a%4=3 := by omega
  rcases u with h|h <;> rw [h] at q <;> omega

private lemma orderCard (K : ℤ) (hk : K%8=6) : (ordered K).card = (fixedA K).card := by
  refine card_bij' (fun p _ => (p.2.2,p.1,p.1,(p.2.1-p.1)/4))
    (fun p _ => (p.2.1,p.2.1+4*p.2.2.2,p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨a,d,b⟩ hp
    simp only [ordered,mem_filter,memSol,pos] at hp
    obtain ⟨⟨ha,hd,hb,oa,od,ob,e⟩,l⟩ := hp
    have t := sameMod oa ob e (by omega)
    have h : d=a+4*((d-a)/4) := by omega
    simp only [fixedA,mem_filter,memPool,valid4,valid]
    refine ⟨⟨hb,ob,ha,ha,by omega,oa,?_⟩,trivial⟩
    linear_combination e-a*h
  · rintro ⟨b,x,y,z⟩ hp
    simp only [fixedA,mem_filter,memPool,valid4,valid] at hp
    obtain ⟨⟨hb,ob,hx,hy,hz,ox,h⟩,rfl⟩ := hp
    simp only [ordered,mem_filter,memSol,pos]
    refine ⟨⟨hx,by omega,hb,ox,by omega,ob,?_⟩,by omega⟩
    linear_combination h
  · rintro ⟨a,d,b⟩ hp
    simp only [ordered,mem_filter,memSol,pos] at hp
    have t := sameMod hp.1.2.2.2.1 hp.1.2.2.2.2.2.1 hp.1.2.2.2.2.2.2 (by omega)
    simp only [Prod.mk.injEq,true_and,and_true]
    omega
  · rintro ⟨b,x,y,z⟩ hp
    simp only [fixedA,mem_filter,memPool,valid4,valid] at hp
    simp only [Prod.mk.injEq,true_and,and_true]
    omega

private def diag (K : ℤ) := (solutions K).filter fun p => p.1 = p.2.1
private def line (K : ℤ) := (diag K).filter fun p => p.1 = p.2.2

private lemma diagParity (K : ℤ) : ((solutions K).card : ZMod 2) = ((line K).card : ZMod 2) := by
  have a : ((diag K).card : ZMod 2) = ((solutions K).card : ZMod 2) := by
    apply fixedParity _ (fun p => (p.2.1,p.1,p.2.2))
    rintro ⟨a,d,b⟩ hp
    simp only [memSol,pos] at hp
    obtain ⟨ha,hd,hb,oa,od,ob,h⟩ := hp
    exact ⟨(memSol _ _).mpr ⟨hd,ha,hb,od,oa,ob,by dsimp;linear_combination h⟩,rfl,by simp [eq_comm]⟩
  rw [← a]
  symm
  apply fixedParity _ (fun p => (p.2.2,p.2.2,p.1))
  rintro ⟨a,d,b⟩ hp
  simp only [diag,mem_filter,memSol,pos] at hp
  obtain ⟨⟨ha,hd,hb,oa,od,ob,h⟩,rfl⟩ := hp
  exact ⟨mem_filter.mpr ⟨(memSol _ _).mpr ⟨hb,hb,ha,ob,ob,oa,by dsimp;linear_combination h⟩,rfl⟩,
    rfl,by simp [eq_comm]⟩
end
end LimitingEight.Zagier
namespace LimitingEight.Zagier
open Finset
noncomputable section
open scoped Classical
private def chi (a : ℤ) : ℤ := if a%4=1 then 1 else -1
private def total (K : ℤ) : ℤ := ∑ p ∈ solutions K, chi p.1

private lemma chiOdd (a : ℤ) : (↑(chi a) : ZMod 2) = 1 := by
  unfold chi
  split <;> simp

private lemma chiSum (S : Finset Triple) : (↑(∑ p ∈ S, chi p.1) : ZMod 2) = S.card := by
  simp only [Int.cast_sum,chiOdd,sum_const,nsmul_eq_mul,mul_one]

private lemma totalParity (K : ℤ) : (↑(total K) : ZMod 2) = (line K).card :=
  (chiSum _).trans (diagParity K)

private lemma twiceOrder (K : ℤ) (hk : K%8=6) : total K = 2*∑ p ∈ ordered K, chi p.1 := by
  have t : ∑ p ∈ (solutions K).filter (fun p => ¬ p.1 < p.2.1), chi p.1 =
      ∑ p ∈ ordered K, chi p.1 := by
    refine sum_bij' (fun p _ => (p.2.1,p.1,p.2.2)) (fun p _ => (p.2.1,p.1,p.2.2))
      ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
    · rintro ⟨a,d,b⟩ hp
      simp only [mem_filter,memSol,pos] at hp
      obtain ⟨⟨ha,hd,hb,oa,od,ob,e⟩,l⟩ := hp
      have ne : d ≠ a := by
        intro eq
        subst d
        rw [← sq] at e
        have := oddSq8 a oa
        have := oddSq8 b ob
        omega
      simp only [ordered,mem_filter,memSol,pos]
      exact ⟨⟨hd,ha,hb,od,oa,ob,by rw [mul_comm d];exact e⟩,by omega⟩
    · rintro ⟨a,d,b⟩ hp
      simp only [ordered,mem_filter,memSol,pos] at hp
      obtain ⟨⟨ha,hd,hb,oa,od,ob,e⟩,l⟩ := hp
      simp only [mem_filter,memSol,pos]
      exact ⟨⟨hd,ha,hb,od,oa,ob,by rw [mul_comm d];exact e⟩,by omega⟩
    · rintro ⟨a,d,b⟩ hp
      simp only [mem_filter,memSol,pos] at hp
      obtain ⟨⟨ha,hd,hb,oa,od,ob,e⟩,l⟩ := hp
      simp only [chi,sameMod oa ob e (by omega)]
  rw [total,← sum_filter_add_sum_filter_not (solutions K) (fun p => p.1 < p.2.1),t,two_mul]
  rfl

private lemma totalMod (K : ℤ) (hk : K%8=6) : total K ≡ 2*((fixedC K).card:ℤ) [ZMOD 4] := by
  have h : (↑(∑ p ∈ ordered K, chi p.1) : ZMod 2) = ↑((fixedC K).card:ℤ) := by
    rw [chiSum,orderCard K hk,poolParity K hk,Int.cast_natCast]
  have b := (ZMod.intCast_zmod_eq_zero_iff_dvd ((∑ p ∈ ordered K, chi p.1)-((fixedC K).card:ℤ)) 2).mp
    (by rw [Int.cast_sub,h,sub_self])
  rw [twiceOrder K hk,Int.modEq_iff_dvd]
  omega
end
end LimitingEight.Zagier
namespace LimitingEight.Zagier
open Finset TwoColorCount
private def domain (n : ℕ) (p : Triple) :=
  0 < p.1 ∧ p.1%2=1 ∧ p.2.1%2=1 ∧ p.2.2%2=1 ∧ p.1 < p.2.1+p.2.2 ∧
    p.1*p.2.1+p.2.2^2=(n:ℤ)

private lemma hitIff (n i j : ℕ) (hn : n%2=0) :
    hit n i j = 1 ↔ ∃ k : ℕ,
      3*(2*j+1)^2+(2*i+1)^2+4*(2*j+1)*(2*k+1)=4*n := by
  have h := oddOffset i j
  have eq (k : ℕ) :
      3*(2*j+1)^2+(2*i+1)^2+4*(2*j+1)*(2*k+1) =
      4*(offset i j+(2*j+1)*(2*k+1)) := by unfold offset; ring
  simp only [hit,ite_eq_left_iff,zero_ne_one,imp_false,not_not]
  constructor
  · rintro ⟨hlt,t,ht⟩
    have he : t%2=1 := by
      have hh : (2*j+1)*t%2 = t%2 := by
        rw [show (2*j+1)*t=t+2*(j*t) by ring,Nat.add_mul_mod_self_left]
      omega
    exact ⟨t/2, by rw [eq, show 2*(t/2)+1=t by omega]; omega⟩
  · rintro ⟨k,hk⟩
    rw [eq] at hk
    have hp : 0 < (2*j+1)*(2*k+1) := by positivity
    exact ⟨by omega,2*k+1,by omega⟩

private lemma decode_inj (n : ℕ) : Set.InjOn decode {p | domain n p} := by
  rintro ⟨a,d,b⟩ ⟨pa,oa,od,ob,_,eq⟩ ⟨a',d',b'⟩ ⟨pa',oa',od',ob',_,eq'⟩ h
  dsimp only at *
  simp only [decode,Prod.mk.injEq] at h
  have ea : a=a' := by omega
  subst a'
  have eb : b=b' := by omega
  subst b'
  have ed := mul_left_cancel₀ pa.ne' (add_right_cancel (eq.trans eq'.symm))
  rw [ed]

private lemma decode_hit (n : ℕ) (hn : n%2=0) (p : Triple) (h : domain n p) :
    hit n (decode p).1 (decode p).2 = 1 := by
  rcases p with ⟨a,d,b⟩
  simp only [domain] at h
  obtain ⟨pa,oa,od,ob,hl,eq⟩ := h
  apply (hitIff _ _ _ hn).mpr
  refine ⟨(d+b-a).toNat/2,?_⟩
  let i := (2*b-a).natAbs/2
  let j := a.toNat/2
  let k := (d+b-a).toNat/2
  change 3*(2*j+1)^2+(2*i+1)^2+4*(2*j+1)*(2*k+1)=4*n
  have hi : 2*(i:ℤ)+1=2*b-a ∨ 2*(i:ℤ)+1=-(2*b-a) := by unfold i; omega
  have hj : 2*(j:ℤ)+1=a := by unfold j; omega
  have hk : 2*(k:ℤ)+1=d+b-a := by unfold k; omega
  have hz : 3*(2*(j:ℤ)+1)^2+(2*(i:ℤ)+1)^2+4*(2*(j:ℤ)+1)*(2*(k:ℤ)+1)=4*(n:ℤ) := by
    rw [hj,hk]
    rcases hi with e|e <;> rw [e] <;> linear_combination 4 * eq
  exact_mod_cast hz

private lemma lift_hit (n i j : ℕ) (hn : n%2=0) (h : hit n i j = 1) :
    ∃ p, domain n p ∧ decode p = (i,j) := by
  obtain ⟨k,hk⟩ := (hitIff _ _ _ hn).mp h
  have he : 3*(2*(j:ℤ)+1)^2+(2*(i:ℤ)+1)^2+4*(2*(j:ℤ)+1)*(2*(k:ℤ)+1)=4*(n:ℤ) := by
    exact_mod_cast hk
  let a : ℤ := 2*j+1
  let b : ℤ := if ((i:ℤ)+j)%2=0 then (i:ℤ)+j+1 else (j:ℤ)-i
  let d : ℤ := 2*k+1+a-b
  have ob : b%2=1 := by unfold b; split <;> omega
  have eq : a*d+b^2=(n:ℤ) := by
    unfold d a b
    split <;> linarith only [he]
  refine ⟨(a,d,b),?_,?_⟩
  · simp only [domain]
    refine ⟨?_,?_,?_,ob,?_,eq⟩
    · unfold a; omega
    · unfold a; omega
    · unfold d a; omega
    · unfold d; omega
  · simp only [decode,Prod.mk.injEq]
    unfold a b
    split <;> constructor <;> omega

end LimitingEight.Zagier
namespace LimitingEight.Zagier
open Finset
private def canon (p : Triple) : Triple :=
  if p.2.2 < 0 then (p.2.1,p.1,-p.2.2) else p
private def back (p : Triple) : Triple :=
  if p.2.1+p.2.2 < p.1 then (p.2.1,p.1,-p.2.2) else p
private def rev (p : Triple) : Triple := (-p.2.1,-p.1,p.2.2)

private lemma forward (K : ℕ) (hk : (K:ℤ)%4=2) (p : Triple) (hp : domain K p) (hd : 0 < p.2.1) :
    pos K (canon p) ∧ back (canon p) = p ∧ chi p.1 = chi (canon p).1 := by
  rcases p with ⟨a,d,b⟩
  simp only [domain] at hp
  change 0 < d at hd
  obtain ⟨ha,oa,od,ob,l,e⟩ := hp
  have t := sameMod oa ob e hk
  by_cases h : b < 0
  · have r : canon (a,d,b) = (d,a,-b) := by simp [canon,h]
    rw [r]
    refine ⟨?_,?_,?_⟩
    · simp only [pos]
      exact ⟨hd,ha,by omega,od,oa,by omega,by rw [neg_sq,mul_comm d];exact e⟩
    · simp [back,show a + -b < d by omega]
    · simp only [chi,t]
  · have r : canon (a,d,b) = (a,d,b) := by simp [canon,h]
    rw [r]
    exact ⟨⟨ha,hd,show 0 < b by omega,oa,od,ob,e⟩,by simp [back,not_lt.mpr l.le],rfl⟩

private lemma backward (K : ℕ) (p : Triple) (hp : pos K p) :
    domain K (back p) ∧ 0 < (back p).2.1 ∧ canon (back p) = p := by
  rcases p with ⟨a,d,b⟩
  simp only [pos] at hp
  obtain ⟨ha,hd,hb,oa,od,ob,e⟩ := hp
  by_cases h : d+b < a
  · have r : back (a,d,b) = (d,a,-b) := by simp [back,h]
    rw [r]
    refine ⟨?_,ha,by simp [canon,hb]⟩
    simp only [domain]
    exact ⟨hd,od,oa,by omega,by omega,by rw [neg_sq,mul_comm d];exact e⟩
  · have r : back (a,d,b) = (a,d,b) := by simp [back,h]
    rw [r]
    exact ⟨⟨ha,oa,od,ob,show a < d+b by omega,e⟩,hd,by simp [canon,not_lt.mpr hb.le]⟩

private lemma negative (K : ℕ) (hk : (K:ℤ)%4=2) (p : Triple) (hp : domain K p) (hd : ¬ 0 < p.2.1) :
    domain K (rev p) ∧ ¬ 0 < (rev p).2.1 ∧ chi p.1 + chi (rev p).1 = 0 := by
  rcases p with ⟨a,d,b⟩
  simp only [domain] at hp
  change ¬ 0 < d at hd
  obtain ⟨ha,oa,od,ob,l,e⟩ := hp
  have t := sameMod oa ob e hk
  simp only [domain,rev,chi]
  refine ⟨⟨by omega,by omega,by omega,ob,by omega,by rw [neg_mul_neg,mul_comm d];exact e⟩,by omega,?_⟩
  split_ifs <;> omega
end LimitingEight.Zagier
namespace LimitingEight.Zagier
open Finset TwoColorCount
noncomputable section
open scoped Classical
private lemma sumDomain (K : ℕ) (hk : (K:ℤ)%4=2) (S : Finset Triple) (hs : ∀ p, p ∈ S ↔ domain K p) :
    (∑ p ∈ S, chi p.1) = total K := by
  rw [← sum_filter_add_sum_filter_not S (fun p => 0 < p.2.1)]
  have z : ∑ p ∈ S.filter (fun p => ¬ 0 < p.2.1), chi p.1 = 0 := by
    have neg (p) (hp : p ∈ S.filter (fun p => ¬ 0 < p.2.1)) :=
      negative K hk p ((hs _).mp (mem_filter.mp hp).1) (mem_filter.mp hp).2
    refine sum_involution (fun p _ => rev p) (fun p hp => (neg p hp).2.2) ?_ ?_ ?_
    · intro p hp nz e
      have h := (neg p hp).2.2
      rw [e] at h
      omega
    · intro p hp
      exact mem_filter.mpr ⟨(hs _).mpr (neg p hp).1,(neg p hp).2.1⟩
    · intro p _
      simp [rev]
  rw [z,add_zero,total]
  have f (p) (hp : p ∈ S.filter (fun p => 0 < p.2.1)) :=
    forward K hk p ((hs _).mp (mem_filter.mp hp).1) (mem_filter.mp hp).2
  have g (p) (hp : p ∈ solutions K) := backward K p ((memSol _ _).mp hp)
  exact sum_bij' (fun p _ => canon p) (fun p _ => back p)
    (fun p h => (memSol _ _).mpr (f p h).1)
    (fun p h => mem_filter.mpr ⟨(hs _).mpr (g p h).1,(g p h).2.1⟩)
    (fun p h => (f p h).2.1) (fun p h => (g p h).2.2) (fun p h => (f p h).2.2)

private def grid (K : ℕ) := (range (K+1) ×ˢ range (K+1)).filter fun z => hit K z.1 z.2 = 1

private lemma inside (K : ℕ) (hk : K%2=0) (p : Triple) (h : domain K p) : decode p ∈ grid K := by
  have a := decode_hit K hk p h
  refine mem_filter.mpr ⟨?_,a⟩
  unfold hit at a
  split at a
  next he =>
    have t := he.1
    unfold offset at t
    have hi : (decode p).1 ≤ (decode p).1*((decode p).1+1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hj := Nat.le_self_pow (by decide : 2 ≠ 0) (decode p).2
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  next => omega

private lemma gridSum (K : ℕ) (hk : (K:ℤ)%4=2) :
    (∑ z ∈ grid K, (-1:ℤ)^z.2) = total K := by
  have ev : K%2=0 := by omega
  have lifts (z : ℕ × ℕ) (hz : z ∈ grid K) : ∃ p, domain K p ∧ decode p=z :=
    lift_hit K z.1 z.2 ev (mem_filter.mp hz).2
  choose g hg ge using lifts
  let S := (grid K).attach.image (fun z => g z.val z.property)
  have hs (p) : p ∈ S ↔ domain K p := by
    constructor
    · intro hp
      obtain ⟨z,_,rfl⟩ := mem_image.mp hp
      exact hg _ _
    · intro hp
      let z : ↥(grid K) := ⟨decode p,inside K ev p hp⟩
      exact mem_image.mpr ⟨z,mem_attach _ _,decode_inj K (hg _ _) hp (ge _ _)⟩
  rw [← sumDomain K hk S hs]
  symm
  refine sum_bij (fun p _ => decode p) (fun p h => inside K ev p ((hs p).mp h))
    (fun p hp q hq => decode_inj K ((hs p).mp hp) ((hs q).mp hq))
    (fun z hz => ⟨g z hz,(hs _).mpr (hg z hz),ge z hz⟩) ?_
  rintro ⟨a,d,b⟩ hp
  have h := (hs _).mp hp
  simp only [domain] at h
  simp only [chi,decode]
  split
  · exact (show Even (a.toNat/2) from Nat.even_iff.mpr (by omega)).neg_one_pow.symm
  · exact (show Odd (a.toNat/2) from Nat.odd_iff.mpr (by omega)).neg_one_pow.symm
end
end LimitingEight.Zagier

namespace LimitingEight.Zagier
open Finset
noncomputable section
open scoped Classical

private lemma memLine (K : ℤ) (a d b : ℤ) :
    (a,d,b) ∈ line K ↔ 0 < a ∧ a%2=1 ∧ 2*a^2=K ∧ a=d ∧ a=b := by
  simp only [line,diag,mem_filter,memSol,pos]
  constructor
  · rintro ⟨⟨⟨ha,_,_,oa,_,_,h⟩,rfl⟩,rfl⟩
    exact ⟨ha,oa,by linear_combination h,rfl,rfl⟩
  · rintro ⟨ha,oa,h,rfl,rfl⟩
    exact ⟨⟨⟨ha,ha,ha,oa,oa,oa,by linear_combination h⟩,rfl⟩,rfl⟩

private lemma memC (K b x y z : ℤ) :
    (b,x,y,z) ∈ fixedC K ↔ 0 < b ∧ b%2=1 ∧ 0 < z ∧ 2*b^2+4*z^2=K ∧ b=x ∧ y=z := by
  simp only [fixedC,fixedB,mem_filter,memPool,valid4,valid]
  constructor
  · rintro ⟨⟨⟨hb,ob,hx,hy,hz,ox,h⟩,rfl⟩,rfl⟩
    exact ⟨hb,ob,hz,by linear_combination h,rfl,rfl⟩
  · rintro ⟨hb,ob,hz,h,rfl,rfl⟩
    exact ⟨⟨⟨hb,ob,hb,hz,hz,ob,by linear_combination h⟩,rfl⟩,rfl⟩

private def linesAt (K i : ℕ) := line ((K:ℤ)-4*((i:ℤ)+1)^2)

private theorem lineCard (K : ℕ) : (∑ i ∈ range (K+1), (linesAt K i).card) = (fixedC K).card := by
  rw [← card_sigma]
  refine card_bij' (fun p _ => (p.2.1,p.2.1,(p.1:ℤ)+1,(p.1:ℤ)+1))
    (fun p _ => ⟨p.2.2.2.toNat-1,p.1,p.1,p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i,a,d,b⟩ hp
    simp only [mem_sigma,linesAt,memLine] at hp
    rw [memC]
    exact ⟨hp.2.1,hp.2.2.1,by omega,by linarith only [hp.2.2.2.1],rfl,rfl⟩
  · rintro ⟨b,x,y,z⟩ hp
    rw [memC] at hp
    obtain ⟨hb,ob,hz,e,rfl,rfl⟩ := hp
    rw [mem_sigma,mem_range,linesAt,memLine]
    have h : ((y.toNat-1:ℕ):ℤ)+1=y := by omega
    have t : y ≤ K := by nlinarith
    dsimp only
    rw [h]
    exact ⟨by omega,hb,ob,by omega,rfl,rfl⟩
  · rintro ⟨i,a,d,b⟩ hp
    simp only [mem_sigma,linesAt,memLine] at hp
    obtain ⟨_,_,_,_,rfl,rfl⟩ := hp
    simp
  · rintro ⟨b,x,y,z⟩ hp
    rw [memC] at hp
    obtain ⟨hb,ob,hz,e,rfl,rfl⟩ := hp
    simp only [Prod.mk.injEq,true_and]
    omega
end
end LimitingEight.Zagier
namespace LimitingEight.Zagier
open Finset
noncomputable section
open scoped Classical
private lemma diagonalSum (K : ℕ) (f : ℕ → ℕ → ZMod 2) (hf : ∀ i j, f i j = f j i) :
    (∑ i ∈ range (K+1), ∑ j ∈ range (K+1), f i j) =
      ∑ i ∈ range (K+1), f i i := by
  let S := range (K+1) ×ˢ range (K+1)
  let g := fun p : ℕ × ℕ => if p.1=p.2 then 0 else f p.1 p.2
  have z : ∑ p ∈ S, g p = 0 := by
    refine sum_involution (fun p _ => p.swap) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨i,j⟩ _
      simp only [g,Prod.swap_prod_mk,hf j i,eq_comm (a:=j) (b:=i)]
      split <;> simp [← two_mul,show (2:ZMod 2)=0 by decide]
    · rintro ⟨i,j⟩ _ nz h
      have t : j=i := congrArg Prod.fst h
      exact nz (by simp [g,t])
    · rintro ⟨i,j⟩ h
      exact mem_product.mpr ⟨(mem_product.mp h).2,(mem_product.mp h).1⟩
  rw [show S = range (K+1) ×ˢ range (K+1) from rfl,sum_product] at z
  rw [← add_zero (∑ i ∈ range (K+1), f i i),← z,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← add_sum_erase _ _ hi,← add_sum_erase _ (fun j => g (i,j)) hi]
  simp only [g,ite_eq_left rfl,zero_add]
  congr 1
  exact sum_congr rfl fun j hj => (ite_eq_right (Ne.symm (mem_erase.mp hj).1)).symm

private def shift (K i j : ℕ) : ℤ := (K:ℤ)-4*((i:ℤ)+1)*(j+1)
private def corr (K : ℕ) : ℤ :=
  ∑ i ∈ range (K+1), ∑ j ∈ range (K+1), total (shift K i j)

private lemma corrMod (K : ℕ) : (↑(corr K) : ZMod 2) = (fixedC K).card := by
  simp only [corr,Int.cast_sum]
  rw [diagonalSum K _ (by intro i j;rw [show shift K i j = shift K j i by unfold shift; ring]),
    ← lineCard,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [totalParity,linesAt,show shift K i i = (K:ℤ)-4*((i:ℤ)+1)^2 by unfold shift;ring]

private lemma emptyTotal (k : ℤ) (hk : k < 0) : total k = 0 := by
  apply sum_eq_zero
  intro p hp
  obtain ⟨ha,hd,hb,_,_,_,h⟩ := (memSol _ _).mp hp
  have t := mul_pos ha hd
  nlinarith
end
end LimitingEight.Zagier

open LimitingEight.Zagier

/-- Watson's signed divisor count after the triangular shift. -/
def signed (K : ℕ) : ℤ :=
  ∑ i ∈ range (K+1), ∑ j ∈ range (K+1), (-1:ℤ)^j * hit K i j

/-- The Lambert convolution, with all shifts by positive multiples of four. -/
def correction (K : ℕ) : ℤ :=
  ∑ i ∈ range (K+1), ∑ j ∈ range (K+1),
    if 4*((i+1)*(j+1)) ≤ K then signed (K-4*((i+1)*(j+1))) else 0

private lemma signedEq (K : ℕ) (hk : K%4=2) : signed K = total K := by
  rw [← gridSum K (by omega),grid,sum_filter,sum_product,signed]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [hit]
  split <;> simp

private lemma correctionEq (K : ℕ) (hk : K%4=2) : correction K = corr K := by
  unfold correction corr
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have h : shift K i j = (K:ℤ)-↑(4*((i+1)*(j+1)):ℕ) := by
    unfold shift
    push_cast
    ring
  rw [h]
  split
  next he => rw [signedEq _ (by omega),Nat.cast_sub he]
  next he => rw [emptyTotal _ (by omega)]

/-- The surviving diagonal cancels the Lambert correction modulo four. -/
theorem result : ∀ n : ℕ, (4:ℤ) ∣ signed (8*n+6) + 2*correction (8*n+6) := by
  intro n
  let K := 8*n+6
  have hk : K%8=6 := by unfold K; omega
  have a := Int.modEq_iff_dvd.mp (totalMod K (by omega))
  have b := (ZMod.intCast_zmod_eq_zero_iff_dvd (corr K-((fixedC K).card:ℤ)) 2).mp
    (by rw [Int.cast_sub,corrMod,Int.cast_natCast,sub_self])
  change (4:ℤ) ∣ signed K + 2*correction K
  rw [signedEq K (by omega),correctionEq K (by omega)]
  omega

namespace ShiftedDivisorBridge

export LimitingEight.Zagier (ordered memSol orderCard poolParity fixedC memC fixedParity)

end ShiftedDivisorBridge

end D5.S3.Combinatorics.TwoColorPartition.OmegaZagierCount
