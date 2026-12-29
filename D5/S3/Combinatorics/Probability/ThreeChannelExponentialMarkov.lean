/- GID: D5/S3/Combinatorics/Probability/ThreeChannelExponentialMarkov
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/ThreeChannelExponentialMarkov
   mirror-E: none(waiver:categorical-three-channel-integer-fibres)
   anchors: []
   utility: none
   digest: Three actual categorical channels force an exponential primitive degree on a sparse rank-one nonnegative integer fibre. -/
import D5.S3.Combinatorics.Probability.MeetCompletionMarkov
import Mathlib.Tactic

set_option autoImplicit false
open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.ThreeChannelExponentialMarkov
open D5.S3.Combinatorics.Probability.ControlledMeetObservation
open D5.S3.Combinatorics.Probability.MeetCompletionMarkov (changeDegree)

abbrev Cell (n : ℕ) := Fin (n+1) × Bool × Bool

def third {n : ℕ} (p : Cell n) : Fin (n+1) :=
  if p.2.1=p.2.2 then p.1
  else if p.2.1=false ∧ p.2.2=true ∧ 0<p.1.val then
    ⟨p.1.val-1,by omega⟩
  else Fin.last n

noncomputable def firstLabel {n : ℕ} (p : Cell n) : Finset (Fin (n+1) × Bool) :=
  {(p.1,p.2.1)}
noncomputable def secondLabel {n : ℕ} (p : Cell n) : Finset (Fin (n+1) × Bool) :=
  {(p.1,p.2.2)}
noncomputable def thirdLabel {n : ℕ} (p : Cell n) : Finset (Fin (n+1)) :=
  {third p}

def signed {n : ℕ} (p : Cell n) : ℤ :=
  if p.2.1=p.2.2 then (2:ℤ)^p.1.val else -(2:ℤ)^p.1.val

def pos {n : ℕ} (p : Cell n) : ℕ :=
  if p.2.1=p.2.2 then 2^p.1.val else 0
def neg {n : ℕ} (p : Cell n) : ℕ :=
  if p.2.1=p.2.2 then 0 else 2^p.1.val

def marginal {I P : Type*} [Fintype I] [DecidableEq P] (f : I → P)
    (x : I → ℤ) (q : P) : ℤ :=
  ∑ i, if f i=q then x i else 0

def row {n : ℕ} (x : Cell n → ℤ) (i : Fin (n+1)) (a : Bool) : ℤ :=
  x (i,a,false)+x (i,a,true)
def col {n : ℕ} (x : Cell n → ℤ) (i : Fin (n+1)) (b : Bool) : ℤ :=
  x (i,false,b)+x (i,true,b)

theorem marginal_first {n : ℕ} (x : Cell n → ℤ) (i : Fin (n+1)) (a : Bool) :
    marginal (fun p => (p.1,p.2.1)) x (i,a) = row x i a := by
  classical
  unfold marginal row
  simp only [Fintype.sum_prod_type, Prod.mk.injEq]
  cases a <;> simp [add_comm,Finset.sum_add_distrib]

theorem marginal_second {n : ℕ} (x : Cell n → ℤ) (i : Fin (n+1)) (b : Bool) :
    marginal (fun p => (p.1,p.2.2)) x (i,b) = col x i b := by
  classical
  unfold marginal col
  simp only [Fintype.sum_prod_type, Prod.mk.injEq]
  cases b <;> simp [add_comm]

theorem marginal_third_nonlast {n : ℕ} (x : Cell n → ℤ) (j : Fin n) :
    marginal third x j.castSucc =
      x (j.castSucc,false,false)+x (j.castSucc,true,true)+x (j.succ,false,true) := by
  classical
  have h1 (i : Fin (n+1)) : third (i,false,false) = j.castSucc ↔ i=j.castSucc := by simp [third]
  have h2 (i : Fin (n+1)) : third (i,true,true) = j.castSucc ↔ i=j.castSucc := by simp [third]
  have h3 (i : Fin (n+1)) : third (i,false,true) = j.castSucc ↔ i=j.succ := by
    simp only [third, Bool.false_eq_true, false_and, ite_false, true_and]
    by_cases hi : 0 < i.val
    · simp only [hi,ite_true,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]
      omega
    · have hj := j.isLt
      have hiv : i.val=0 := by omega
      simp only [hi,ite_false,Fin.ext_iff,Fin.val_last,Fin.val_castSucc,Fin.val_succ]
      omega
  have h4 (i : Fin (n+1)) : third (i,true,false) ≠ j.castSucc := by
    simp [third,Fin.ext_iff]
    omega
  unfold marginal
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,h1,h2,h3,h4,ite_false,zero_add,add_zero]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  simp
  ring

theorem alternating_block {n : ℕ} (x : Cell n → ℤ)
    (hr : ∀ i a, row x i a=0) (hc : ∀ i b, col x i b=0)
    (i : Fin (n+1)) (a b : Bool) :
    x (i,a,b) = if a=b then x (i,false,false) else -x (i,false,false) := by
  have h1 := hr i false
  have h2 := hr i true
  have h3 := hc i false
  have h4 := hc i true
  simp only [row,col] at h1 h2 h3 h4
  cases a <;> cases b <;> simp <;> omega

theorem exponential_kernel {n : ℕ} (x : Cell n → ℤ)
    (hr : ∀ i a, row x i a=0) (hc : ∀ i b, col x i b=0)
    (ht : ∀ j : Fin n, marginal third x j.castSucc=0) :
    ∀ p, x p=x (0,false,false)*signed p := by
  have hrec (j : Fin n) : x (j.succ,false,false)=2*x (j.castSucc,false,false) := by
    have h := ht j
    rw [marginal_third_nonlast] at h
    have H1 := alternating_block x hr hc j.castSucc true true
    have H2 := alternating_block x hr hc j.succ false true
    simp at H1 H2
    omega
  have hd (i : Fin (n+1)) : x (i,false,false)=x (0,false,false)*(2:ℤ)^i.val := by
    let P := fun k : ℕ => ∀ h : k<n+1, x (⟨k,h⟩,false,false)=x (0,false,false)*(2:ℤ)^k
    have hh (k : ℕ) : P k := by
      induction k with
      | zero => intro h; simp
      | succ k ih =>
        intro h
        have hk : k<n := by omega
        have he := hrec ⟨k,hk⟩
        have hi := ih (by omega : k<n+1)
        change x (⟨k+1,h⟩,false,false)=_
        rw [show (⟨k+1,h⟩ : Fin (n+1)) = (⟨k,hk⟩ : Fin n).succ by rfl,he]
        have hv : (⟨k,hk⟩ : Fin n).castSucc = (⟨k,by omega⟩ : Fin (n+1)) := rfl
        rw [hv,hi,pow_succ]
        ring
    exact hh i.val i.isLt
  rintro ⟨i,a,b⟩
  rw [alternating_block x hr hc,hd]
  by_cases h : a=b <;> simp [signed,h]


noncomputable def realTable {I : Type*} (w : I → ℕ) (p : I) : ℝ := w p
def intTable {I : Type*} (w : I → ℕ) (p : I) : ℤ := w p

theorem actual_marginal_iff {I P : Type*} [Fintype I] [Fintype P] [DecidableEq P]
    (f : I → P) (w z : I → ℕ) (k : ℕ) (hk : 0 < k) :
    observation (fun p => ({f p} : Finset P)) (realTable w) k =
      observation (fun p => ({f p} : Finset P)) (realTable z) k ↔
      ∀ a, marginal f (intTable w) a = marginal f (intTable z) a := by
  classical
  rw [actual_observation_eq_iff_push _ (realTable w) (realTable z)
    (fun i => Nat.cast_nonneg _) (fun i => Nat.cast_nonneg _) k hk]
  constructor
  · intro h a
    have hh := congrFun h ({a} : Finset P)
    simp only [push,Finset.singleton_inj,realTable] at hh
    unfold marginal intTable
    exact_mod_cast hh
  · intro h
    funext S
    by_cases hs : ∃ a : P, ({a} : Finset P)=S
    · obtain ⟨a,rfl⟩ := hs
      have hh := h a
      simp only [marginal,intTable] at hh
      simp only [push,Finset.singleton_inj,realTable]
      exact_mod_cast hh
    · have hnone (p : I) : ({f p} : Finset P) ≠ S := fun h => hs ⟨f p,h⟩
      simp [push,hnone]

theorem marginal_sub {I P : Type*} [Fintype I] [DecidableEq P]
    (f : I → P) (w z : I → ℤ) (a : P) :
    marginal f (w-z) a = marginal f w a - marginal f z a := by
  classical
  unfold marginal
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : f i=a <;> simp [h]

theorem actual_exponential_kernel {n : ℕ} (w z : Cell n → ℕ) (k : ℕ) (hk : 0 < k)
    (h1 : observation firstLabel (realTable w) k = observation firstLabel (realTable z) k)
    (h2 : observation secondLabel (realTable w) k = observation secondLabel (realTable z) k)
    (h3 : observation thirdLabel (realTable w) k = observation thirdLabel (realTable z) k) :
    ∀ p, (w p : ℤ)-(z p : ℤ)=((w (0,false,false) : ℤ)-(z (0,false,false) : ℤ))*signed p := by
  have hr := (actual_marginal_iff (fun p : Cell n => (p.1,p.2.1)) w z k hk).mp h1
  have hc := (actual_marginal_iff (fun p : Cell n => (p.1,p.2.2)) w z k hk).mp h2
  have ht := (actual_marginal_iff third w z k hk).mp h3
  let d := intTable w-intTable z
  have hrow (i : Fin (n+1)) (a : Bool) : row d i a=0 := by
    rw [← marginal_first,marginal_sub,hr (i,a),sub_self]
  have hcol (i : Fin (n+1)) (b : Bool) : col d i b=0 := by
    rw [← marginal_second,marginal_sub,hc (i,b),sub_self]
  have hthird (j : Fin n) : marginal third d j.castSucc=0 := by
    rw [marginal_sub,ht _,sub_self]
  exact exponential_kernel d hrow hcol hthird

theorem actual_two_point_upper {n : ℕ} (w : Cell n → ℕ) (k : ℕ) (hk : 0 < k)
    (h1 : observation firstLabel (realTable w) k = observation firstLabel (realTable neg) k)
    (h2 : observation secondLabel (realTable w) k = observation secondLabel (realTable neg) k)
    (h3 : observation thirdLabel (realTable w) k = observation thirdLabel (realTable neg) k) :
    w=pos ∨ w=neg := by
  have h := actual_exponential_kernel w neg k hk h1 h2 h3
  let t : ℤ := w (0,false,false)
  have ht : ∀ p, (w p : ℤ)-(neg p : ℤ)=t*signed p := by
    intro p
    simpa [t,neg] using h p
  have hb := ht (0,false,true)
  simp [neg,signed] at hb
  have hh : t=0 ∨ t=1 := by
    have h0 : 0 ≤ t := Nat.cast_nonneg _
    omega
  rcases hh with h0|h1
  · right
    funext p
    have hp := ht p
    rw [h0,zero_mul] at hp
    omega
  · left
    funext p
    have hp := ht p
    rw [h1,one_mul] at hp
    rcases p with ⟨i,a,b⟩
    have hpow : ((2^i.val : ℕ) : ℤ) = (2:ℤ)^i.val := by norm_cast
    by_cases he : a=b
    · simp [neg,pos,signed,he] at hp ⊢
      rw [← hpow] at hp
      exact_mod_cast hp
    · simp [neg,pos,signed,he] at hp ⊢
      exact hp


theorem marginal_total {I P : Type*} [Fintype I] [Fintype P] [DecidableEq P]
    (f : I → P) (x : I → ℤ) : ∑ a, marginal f x a = ∑ i, x i := by
  classical
  unfold marginal
  rw [Finset.sum_comm]
  simp

theorem pos_neg_row {n : ℕ} (i : Fin (n+1)) (a : Bool) :
    row (intTable pos) i a = row (intTable neg) i a := by
  cases a <;> simp [row,intTable,pos,neg]
theorem pos_neg_col {n : ℕ} (i : Fin (n+1)) (b : Bool) :
    col (intTable pos) i b = col (intTable neg) i b := by
  cases b <;> simp [col,intTable,pos,neg]

theorem pos_neg_third_nonlast {n : ℕ} (j : Fin n) :
    marginal third (intTable pos) j.castSucc = marginal third (intTable neg) j.castSucc := by
  rw [marginal_third_nonlast,marginal_third_nonlast]
  simp [intTable,pos,neg,Fin.val_succ,Fin.val_castSucc,pow_succ]
  ring

theorem pos_neg_third {n : ℕ} (a : Fin (n+1)) :
    marginal third (intTable pos) a = marginal third (intTable neg) a := by
  have htotal : (∑ a : Fin (n+1), marginal third (intTable pos) a) =
      ∑ a : Fin (n+1), marginal third (intTable neg) a := by
    rw [marginal_total,marginal_total]
    simp [Fintype.sum_prod_type,Fintype.sum_bool,intTable,pos,neg,add_comm,two_mul]
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc] at htotal
  simp_rw [pos_neg_third_nonlast] at htotal
  have hlast := add_left_cancel htotal
  refine Fin.lastCases ?_ (fun j => pos_neg_third_nonlast j) a
  exact hlast

theorem actual_pair_equal {n : ℕ} (k : ℕ) (hk : 0 < k) :
    observation (@firstLabel n) (realTable pos) k = observation firstLabel (realTable neg) k ∧
    observation (@secondLabel n) (realTable pos) k = observation secondLabel (realTable neg) k ∧
    observation (@thirdLabel n) (realTable pos) k = observation thirdLabel (realTable neg) k := by
  refine ⟨?_,?_,?_⟩
  · apply (actual_marginal_iff (fun p : Cell n => (p.1,p.2.1)) pos neg k hk).mpr
    rintro ⟨i,a⟩
    rw [marginal_first,marginal_first,pos_neg_row]
  · apply (actual_marginal_iff (fun p : Cell n => (p.1,p.2.2)) pos neg k hk).mpr
    rintro ⟨i,b⟩
    rw [marginal_second,marginal_second,pos_neg_col]
  · exact (actual_marginal_iff third pos neg k hk).mpr pos_neg_third

theorem actual_two_point_fibre {n : ℕ} (w : Cell n → ℕ) (k : ℕ) (hk : 0 < k) :
    (observation firstLabel (realTable w) k = observation firstLabel (realTable neg) k ∧
     observation secondLabel (realTable w) k = observation secondLabel (realTable neg) k ∧
     observation thirdLabel (realTable w) k = observation thirdLabel (realTable neg) k) ↔
    w=pos ∨ w=neg := by
  constructor
  · rintro ⟨h1,h2,h3⟩
    exact actual_two_point_upper w k hk h1 h2 h3
  · rintro (rfl|rfl)
    · exact actual_pair_equal k hk
    · exact ⟨rfl,rfl,rfl⟩

private theorem pow_sum (n : ℕ) : (∑ i : Fin n, (2:ℕ)^i.val) = 2^n-1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,pow_succ]
    have h : 0 < (2:ℕ)^n := pow_pos (by decide) _
    omega

theorem exponential_move_degree (n : ℕ) :
    changeDegree (@pos n) neg = 2*(2^(n+1)-1) ∧
    changeDegree (@neg n) pos = 2*(2^(n+1)-1) := by
  have hpos (p : Cell n) : pos p-neg p=pos p := by
    rcases p with ⟨i,a,b⟩
    by_cases h : a=b <;> simp [pos,neg,h]
  have hneg (p : Cell n) : neg p-pos p=neg p := by
    rcases p with ⟨i,a,b⟩
    by_cases h : a=b <;> simp [pos,neg,h]
  constructor
  · unfold changeDegree
    simp_rw [hpos]
    simp [Fintype.sum_prod_type,Fintype.sum_bool,pos,← two_mul,← Finset.mul_sum,pow_sum]
  · unfold changeDegree
    simp_rw [hneg]
    simp [Fintype.sum_prod_type,Fintype.sum_bool,neg,← two_mul,← Finset.mul_sum,pow_sum]


theorem actual_exponential_indispensable {n : ℕ} (w z : Cell n → ℕ) (k : ℕ) (hk : 0 < k)
    (hw : observation firstLabel (realTable w) k = observation firstLabel (realTable neg) k ∧
     observation secondLabel (realTable w) k = observation secondLabel (realTable neg) k ∧
     observation thirdLabel (realTable w) k = observation thirdLabel (realTable neg) k)
    (hz : observation firstLabel (realTable z) k = observation firstLabel (realTable neg) k ∧
     observation secondLabel (realTable z) k = observation secondLabel (realTable neg) k ∧
     observation thirdLabel (realTable z) k = observation thirdLabel (realTable neg) k)
    (hne : w≠z) :
    changeDegree w z = 2*(2^(n+1)-1) ∧ changeDegree z w = 2*(2^(n+1)-1) := by
  rcases (actual_two_point_fibre w k hk).mp hw with rfl|rfl <;>
    rcases (actual_two_point_fibre z k hk).mp hz with rfl|rfl
  · exact (hne rfl).elim
  · exact exponential_move_degree n
  · exact (exponential_move_degree n).symm
  · exact (hne rfl).elim

#print axioms actual_exponential_indispensable
#print axioms actual_two_point_fibre
#print axioms exponential_move_degree

#print axioms actual_exponential_kernel
#print axioms actual_two_point_upper

#print axioms exponential_kernel
end D5.S3.Combinatorics.Probability.ThreeChannelExponentialMarkov
