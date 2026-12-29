/- GID: D5/S3/Combinatorics/Probability/FixedAlphabetMarkov
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/FixedAlphabetMarkov
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact fixed third alphabet three-marginal incidence fibre and geometric degree. -/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.FixedAlphabetMarkov
abbrev Local (l : ℕ) := Fin (l+1)
abbrev Cell (r l : ℕ) := Fin (r+1) × Local l × Bool

def nxt {l : ℕ} (k : Local l) : Local l :=
  ⟨(k.val+1) % (l+1), Nat.mod_lt _ (by omega)⟩

def first {r l : ℕ} (p : Cell r l) : Fin (r+1) × Local l := (p.1,p.2.1)

def second {r l : ℕ} (p : Cell r l) : Fin (r+1) × Local l :=
  (p.1, if p.2.2 then p.2.1 else nxt p.2.1)

private theorem nxt_inj {l : ℕ} : Function.Injective (@nxt l) := by
  intro a b h
  apply Fin.ext
  have av := a.isLt
  have bv := b.isLt
  have hh := congrArg Fin.val h
  change (a.val+1) % (l+1) = (b.val+1) % (l+1) at hh
  by_cases ha : a.val+1 < l+1 <;> by_cases hb : b.val+1 < l+1
  · rwa [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,Nat.add_right_cancel_iff] at hh
  · rw [Nat.mod_eq_of_lt ha,show b.val+1=l+1 by omega,Nat.mod_self] at hh
    omega
  · rw [Nat.mod_eq_of_lt hb,show a.val+1=l+1 by omega,Nat.mod_self] at hh
    omega
  · omega

def marginal {I T : Type*} [Fintype I] [DecidableEq T] (lab : I → T)
    (x : I → ℤ) (a : T) : ℤ := ∑ p, if lab p = a then x p else 0

theorem first_marginal {r l : ℕ} (x : Cell r l → ℤ) (i : Fin (r+1)) (k : Local l) :
    marginal first x (i,k) = x (i,k,true)+x (i,k,false) := by
  classical
  unfold marginal
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,first,Prod.mk.injEq]
  have inner (j : Fin (r+1)) (b : Bool) :
      (∑ y : Local l, if j = i ∧ y = k then x (j,y,b) else 0) =
        if j = i then x (j,k,b) else 0 := by
    by_cases h : j = i <;> simp [h]
  simp only [Finset.sum_add_distrib,inner]
  simp [add_comm]

theorem second_marginal {r l : ℕ} (x : Cell r l → ℤ) (i : Fin (r+1)) (k : Local l) :
    marginal second x (i,nxt k) = x (i,nxt k,true)+x (i,k,false) := by
  classical
  have hn (y : Local l) : nxt y = nxt k ↔ y = k := nxt_inj.eq_iff
  unfold marginal
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,second,Prod.mk.injEq,
    Bool.false_eq_true,ite_false,ite_true,hn]
  simp [Finset.sum_add_distrib,ite_and,add_comm]

def third {r l : ℕ} (p : Cell r l) : Fin (r+1) :=
  if p.2.2 then p.1
  else if p.2.1 = 0 ∧ 0 < p.1.val then ⟨p.1.val-1,by omega⟩
  else Fin.last r

def thirdMarg {r l : ℕ} (x : Cell r l → ℤ) (h : Fin (r+1)) : ℤ :=
  ∑ p, if third p = h then x p else 0

theorem thirdMarg_nondefault {r l : ℕ} (x : Cell r l → ℤ) (j : Fin r) :
    thirdMarg x j.castSucc =
      (∑ k : Local l, x (j.castSucc,k,true)) + x (j.succ,0,false) := by
  classical
  have hp (i : Fin (r+1)) (k : Local l) :
      third (i,k,true) = j.castSucc ↔ i = j.castSucc := by simp [third]
  have hn (i : Fin (r+1)) (k : Local l) :
      third (i,k,false) = j.castSucc ↔ i = j.succ ∧ k = 0 := by
    by_cases hb : k = 0 ∧ 0 < i.val
    · have h0 := hb.1
      have hi := hb.2
      have he : third (i,k,false) = (⟨i.val-1, by omega⟩ : Fin (r+1)) := by
        simp [third,h0,hi]
      rw [he]
      simp only [h0,and_true,Fin.ext_iff]
      change i.val - 1 = j.val ↔ i.val = j.val + 1
      omega
    · have he : third (i,k,false) = Fin.last r := by
        simp only [third,Bool.false_eq_true,ite_false]
        split
        · rename_i he; exact (hb he).elim
        · rfl
      rw [he]
      have hj := j.isLt
      simp only [Fin.ext_iff, Fin.val_last, Fin.val_castSucc, Fin.val_succ,
        Fin.val_zero] at hb ⊢
      omega
  unfold thirdMarg
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,hp,hn]
  simp only [Finset.sum_add_distrib]
  simp [ite_and,add_comm]

def RowZero {r l : ℕ} (x : Cell r l → ℤ) :=
  ∀ i k, x (i,k,true) + x (i,k,false) = 0

def ColZero {r l : ℕ} (x : Cell r l → ℤ) :=
  ∀ i k, x (i,nxt k,true) + x (i,k,false) = 0

theorem cyclic_constant {r l : ℕ} (x : Cell r l → ℤ)
    (hr : RowZero x) (hc : ColZero x) (i : Fin (r+1)) (k : Local l) :
    x (i,k,true) = x (i,0,true) := by
  have hstep (j : Local l) : x (i,nxt j,true) = x (i,j,true) := by
    have h := hr i j
    have H := hc i j
    omega
  let P := fun j : ℕ => ∀ h : j < l+1, x (i,⟨j,h⟩,true) = x (i,0,true)
  have hh (j : ℕ) : P j := by
    induction j with
    | zero => intro h; rfl
    | succ j ih =>
      intro h
      have hj : j < l+1 := by omega
      have he : nxt (⟨j,hj⟩ : Local l) = ⟨j+1,h⟩ := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt h
      rw [← he,hstep]
      exact ih hj
  exact hh k.val k.isLt

def gen (r l : ℕ) (p : Cell r l) : ℤ :=
  if p.2.2 then (l+1 : ℤ)^p.1.val else - (l+1 : ℤ)^p.1.val

theorem actual_three_channel_kernel {r l : ℕ} (x : Cell r l → ℤ)
    (hr : RowZero x) (hc : ColZero x) (ht : ∀ j, thirdMarg x j = 0) (p : Cell r l) :
    x p = x (0,0,true)*gen r l p := by
  have hrec (j : Fin r) :
      x (j.succ,0,true) = (l+1 : ℤ)*x (j.castSucc,0,true) := by
    have h := ht j.castSucc
    rw [thirdMarg_nondefault] at h
    simp_rw [cyclic_constant x hr hc j.castSucc] at h
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
      Nat.cast_one] at h
    have H := hr j.succ 0
    omega
  let P := fun j : ℕ => ∀ h : j < r+1,
    x (⟨j,h⟩,0,true) = x (0,0,true)*(l+1 : ℤ)^j
  have hw (j : ℕ) : P j := by
    induction j with
    | zero => intro h; simp
    | succ j ih =>
      intro h
      have hj : j < r := by omega
      have he := hrec ⟨j,hj⟩
      change x (⟨j+1,h⟩,0,true) = _
      rw [show (⟨j+1,h⟩ : Fin (r+1)) = (⟨j,hj⟩ : Fin r).succ by rfl, he]
      rw [show (⟨j,hj⟩ : Fin r).castSucc = (⟨j,by omega⟩ : Fin (r+1)) by rfl,
        ih (by omega),pow_succ]
      ring
  rcases p with ⟨i,k,b⟩
  have h := (cyclic_constant x hr hc i k).trans (hw i.val i.isLt)
  cases b
  · have H := hr i k
    simp only [gen,Bool.false_eq_true,ite_false,mul_neg]
    omega
  · simpa [gen] using h

def pos (r l : ℕ) (p : Cell r l) : ℕ := if p.2.2 then (l+1)^p.1.val else 0
def neg (r l : ℕ) (p : Cell r l) : ℕ := if p.2.2 then 0 else (l+1)^p.1.val

def diff {r l : ℕ} (w z : Cell r l → ℕ) (p : Cell r l) : ℤ := (w p : ℤ) - z p

def SameFib {r l : ℕ} (w z : Cell r l → ℕ) : Prop :=
  RowZero (diff w z) ∧ ColZero (diff w z) ∧ ∀ j, thirdMarg (diff w z) j = 0

private theorem diff_parts (r l : ℕ) : diff (pos r l) (neg r l) = gen r l := by
  ext ⟨i,k,b⟩
  cases b <;> simp [diff,pos,neg,gen]

theorem primitive_pair_shares_fibre (r l : ℕ) : SameFib (pos r l) (neg r l) := by
  unfold SameFib
  rw [diff_parts]
  refine ⟨?_, ?_, ?_⟩
  · intro i k; simp [gen]
  · intro i k; simp [gen]
  · have ht (j : Fin r) : thirdMarg (gen r l) j.castSucc = 0 := by
      rw [thirdMarg_nondefault]
      simp [gen,pow_succ,mul_comm]
    have hsum : (∑ j, thirdMarg (gen r l) j) = 0 := by
      unfold thirdMarg
      rw [Finset.sum_comm]
      simp [Fintype.sum_prod_type,gen]
    rw [Fin.sum_univ_castSucc] at hsum
    simp [ht] at hsum
    exact Fin.lastCases hsum ht

theorem primitive_fibre_at_most_two {r l : ℕ} (w : Cell r l → ℕ)
    (h : SameFib w (neg r l)) : w = pos r l ∨ w = neg r l := by
  have H := actual_three_channel_kernel _ h.1 h.2.1 h.2.2
  have h01 : w (0,0,true) = 0 ∨ w (0,0,true) = 1 := by
    have hb := H (0,0,false)
    simp [diff,gen,neg] at hb
    omega
  rcases h01 with h0 | h1
  · right
    funext p
    have hp : (w p : ℤ) - (neg r l p : ℤ) = 0 := by
      have he : diff w (neg r l) (0,0,true) = 0 := by simp [diff,neg,h0]
      have hh := H p
      rw [he, zero_mul] at hh
      exact hh
    omega
  · left
    funext p
    rcases p with ⟨i,k,b⟩
    have hp := H (i,k,b)
    cases b <;> simp [diff,neg,pos,gen,h1] at hp ⊢
    · omega
    · exact_mod_cast hp

theorem primitive_degree (r l : ℕ) :
    (∑ p, pos r l p) = (l+1) * ∑ j : Fin (r+1), (l+1)^j.val := by
  simp [Fintype.sum_prod_type,pos,Finset.mul_sum]

theorem literal_incidence_fibre_at_most_two {r l : ℕ} (w : Cell r l → ℕ)
    (hf : ∀ a, marginal first (diff w (neg r l)) a = 0)
    (hs : ∀ a, marginal second (diff w (neg r l)) a = 0)
    (ht : ∀ a, thirdMarg (diff w (neg r l)) a = 0) :
    w = pos r l ∨ w = neg r l := by
  apply primitive_fibre_at_most_two w
  refine ⟨?_,?_,ht⟩
  · intro i k; rw [← first_marginal]; exact hf _
  · intro i k; rw [← second_marginal]; exact hs _

def SameLiteral {r l : ℕ} (w z : Cell r l → ℕ) : Prop :=
  (∀ a, marginal first (diff w z) a = 0) ∧
  (∀ a, marginal second (diff w z) a = 0) ∧
  (∀ a, thirdMarg (diff w z) a = 0)

theorem literal_incidence_exact_two_fibre {r l : ℕ} (w : Cell r l → ℕ) :
    SameLiteral w (neg r l) ↔ w = pos r l ∨ w = neg r l := by
  constructor
  · intro h
    exact literal_incidence_fibre_at_most_two w h.1 h.2.1 h.2.2
  · rintro (rfl | rfl)
    · have h := primitive_pair_shares_fibre r l
      refine ⟨?_,?_,h.2.2⟩
      · rintro ⟨i,k⟩
        rw [first_marginal]; exact h.1 i k
      · rintro ⟨i,k⟩
        obtain ⟨k',rfl⟩ := Finite.surjective_of_injective nxt_inj k
        rw [second_marginal]
        exact h.2.1 i k'
    · simp [SameLiteral,marginal,thirdMarg,diff]

end D5.S3.Combinatorics.Probability.FixedAlphabetMarkov
