/- GID: D5/S3/Combinatorics/SubspaceCodes/UnaryWalshCount
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SubspaceCodes/UnaryWalshCount
   mirror-E: none(waiver:symbolic-unary-walsh-count-readout)
   anchors: []
   utility: none
   digest: Unary-weight signed readout decodes a level count, and the marked bipartite shell detects perfect matchings. -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators

namespace D5.S3.Combinatorics.SubspaceCodes.UnaryWalshCount

def signSum {n : ℕ} (w : Fin n → ℤ) (s : Fin n → Bool) : ℤ :=
  ∑ i, if s i then w i else -w i

def globalFlip (n : ℕ) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun s i := !s i
  invFun s i := !s i
  left_inv s := by funext i; simp
  right_inv s := by funext i; simp

theorem signSum_flip {n : ℕ} (w : Fin n → ℤ) (s : Fin n → Bool) :
    signSum w (globalFlip n s) = -signSum w s := by
  unfold signSum
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (if !s i then w i else -w i) = -(if s i then w i else -w i)
  cases s i <;> simp

/-- One exceptional all-minus sign assignment creates the entire carry bit. -/
def rareTail {r : ℕ} (s : Fin r → Bool) : ℤ :=
  2 * ((Finset.univ.filter fun i => s i).card : ℤ) - 1

theorem rareTail_abs (r : ℕ) :
    (∑ s : Fin r → Bool, |rareTail s|) = (2:ℤ)^r*((r:ℤ)-1)+2 := by
  classical
  have htail (s : Fin r → Bool) : rareTail s = (r:ℤ)-1+signSum (fun _ => 1) s := by
    unfold rareTail signSum
    have hsum : (∑ i : Fin r, (if s i then (1:ℤ) else -1)) =
        2 * ((Finset.univ.filter (fun i => s i)).card : ℤ) - (r:ℤ) := by
      calc
        _ = ∑ i : Fin r, ((if s i then (2:ℤ) else 0) - 1) := by
          apply Finset.sum_congr rfl
          intro i _
          cases s i <;> decide
        _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
          simp [mul_comm]
    rw [hsum]
    omega
  have hsign : (∑ s : Fin r → Bool, signSum (fun _ => 1) s) = 0 := by
    have H := Equiv.sum_comp (globalFlip r) (signSum (fun _ => (1:ℤ)))
    simp only [signSum_flip, Finset.sum_neg_distrib] at H
    omega
  have hpoint (s : Fin r → Bool) :
      |rareTail s| = rareTail s + if s = fun _ => false then 2 else 0 := by
    by_cases hs : s = fun _ => false
    · subst s
      simp [rareTail]
    · have hne : (Finset.univ.filter fun i => s i).Nonempty := by
        by_contra hn
        apply hs
        funext i
        cases h : s i
        · rfl
        · exact False.elim (hn ⟨i,by simp [h]⟩)
      have hp : 0 < (Finset.univ.filter fun i => s i).card := Finset.card_pos.mpr hne
      rw [abs_of_nonneg (by unfold rareTail; omega),ite_eq_right hs,add_zero]
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib]
  have hd : (∑ s : Fin r → Bool, (if s = (fun _ => false) then (2:ℤ) else 0)) = 2 := by simp
  rw [hd]
  simp_rw [htail]
  rw [Finset.sum_add_distrib, hsign]
  simp [mul_comm, sub_mul]

def unaryReadout (r : ℕ) (x : ℤ) : ℤ :=
  ∑ s : Fin r → Bool, (|(2*(r:ℤ))*x+rareTail s|+|(2*(r:ℤ))*x-rareTail s|)

theorem rareTail_range {r : ℕ} (s : Fin r → Bool) :
    -1 ≤ rareTail s ∧ rareTail s ≤ 2*(r:ℤ)-1 := by
  have h := Finset.card_le_univ (Finset.univ.filter fun i => s i)
  have hh : (Finset.univ.filter fun i => s i).card ≤ r := by simpa using h
  have hc : ((Finset.univ.filter fun i => s i).card : ℤ) ≤ r := by exact_mod_cast hh
  have hz : 0 ≤ ((Finset.univ.filter fun i => s i).card : ℤ) := Int.natCast_nonneg _
  unfold rareTail
  omega

/-- With k+1 independent unit signs, the cleared physical numerator carries
one copy of the coincidence count in its low k bits. The tail weights are units. -/
theorem unaryReadout_formula (k : ℕ) (x : ℤ) :
    unaryReadout (k+1) x =
      4*((2:ℤ)^k*((2*((k:ℤ)+1))*|x|)+(if x=0 then (2:ℤ)^k*k+1 else 0)) := by
  classical
  unfold unaryReadout
  by_cases hx : x=0
  · subst x
    simp only [mul_zero, zero_add, zero_sub, abs_neg, abs_zero, ite_true, zero_add]
    simp_rw [← two_mul]
    rw [← Finset.mul_sum, rareTail_abs, pow_succ]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  · have hp (s : Fin (k+1) → Bool) :
        |(2*((k+1:ℕ):ℤ))*x+rareTail s|+|(2*((k+1:ℕ):ℤ))*x-rareTail s| =
        2*(2*((k+1:ℕ):ℤ))*|x| := by
      obtain ⟨hlo,hhi⟩ := rareTail_range s
      rcases lt_or_gt_of_ne hx with hf | hf
      · have hm : (2*((k+1:ℕ):ℤ))*x ≤ -(2*((k+1:ℕ):ℤ)) := by
          have h : x ≤ -1 := by omega
          have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ (2*((k+1:ℕ):ℤ)) by omega)
          simpa using hm
        rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega), abs_of_neg hf]
        ring
      · have hm : (2*((k+1:ℕ):ℤ)) ≤ (2*((k+1:ℕ):ℤ))*x := by
          have h : 1 ≤ x := by omega
          have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ (2*((k+1:ℕ):ℤ)) by omega)
          simpa using hm
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega), abs_of_pos hf]
        ring
    simp_rw [hp]
    simp [hx, pow_succ, mul_comm, mul_left_comm, mul_assoc]

theorem unaryReadout_lowBits {ι : Type*} (S : Finset ι) (f : ι → ℤ) (t : ℤ)
    (k : ℕ) (hk : (S.card : ℤ) < (2:ℤ)^k) :
    ((∑ i ∈ S, unaryReadout (k+1) (f i-t))/4) % (2:ℤ)^k =
      ((S.filter (fun i => f i=t)).card : ℤ) := by
  classical
  let Z : ℤ := (S.filter (fun i => f i=t)).card
  have hz : 0 ≤ Z := Int.natCast_nonneg _
  have hzK : Z < (2:ℤ)^k := by
    have hle : Z ≤ S.card := by
      dsimp [Z]
      exact_mod_cast Finset.card_filter_le S (fun i => f i=t)
    exact hle.trans_lt hk
  have hsum :
      (∑ i ∈ S, unaryReadout (k+1) (f i-t)) =
      4*((2:ℤ)^k*(((2*((k:ℤ)+1))*∑ i ∈ S, |f i-t|)+(k:ℤ)*Z)+Z) := by
    simp_rw [unaryReadout_formula, sub_eq_zero]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul]
    dsimp [Z]
    ring
  rw [hsum, Int.mul_comm 4, Int.mul_ediv_cancel _ (by decide : (4:ℤ) ≠ 0),
    Int.add_emod, Int.mul_emod_right, zero_add]
  rw [Int.emod_eq_of_lt hz hzK]
  exact Int.emod_eq_of_lt hz hzK

theorem unaryReadout_even (r : ℕ) (x : ℤ) :
    unaryReadout r (-x) = unaryReadout r x := by
  unfold unaryReadout
  apply Finset.sum_congr rfl
  intro s _
  rw [show 2*(r:ℤ)*(-x)+rareTail s = -(2*(r:ℤ)*x-rareTail s) by ring,
    show 2*(r:ℤ)*(-x)-rareTail s = -(2*(r:ℤ)*x+rareTail s) by ring,
    abs_neg, abs_neg, add_comm]

/-- The full single evaluation uses a fresh independent target selector,
a shifted tail and k+1 unit signs. Divide the exact aggregate by eight, then decode its low bits. -/
theorem unarySingleReadout_count {ι : Type*} [Fintype ι]
    (f : ι → ℤ) (flip : ι ≃ ι) (hf : ∀ i, f (flip i) = -f i)
    (t : ℤ) (k : ℕ) (hM : (Fintype.card ι : ℤ) < (2:ℤ)^k) :
    ((∑ i : ι, (unaryReadout (k+1) (f i+|t|) +
      unaryReadout (k+1) (f i-|t|)))/8) % (2:ℤ)^k =
      ((Finset.univ.filter (fun i => f i=t)).card : ℤ) := by
  classical
  have hs : (∑ i : ι, unaryReadout (k+1) (f i+t)) =
      ∑ i : ι, unaryReadout (k+1) (f i-t) := by
    rw [← Equiv.sum_comp flip (fun i => unaryReadout (k+1) (f i+t))]
    apply Finset.sum_congr rfl
    intro i _
    rw [hf, show -f i+t = -(f i-t) by omega, unaryReadout_even]
  have he :
      (∑ i : ι, (unaryReadout (k+1) (f i+|t|) + unaryReadout (k+1) (f i-|t|))) =
        2*(∑ i : ι, unaryReadout (k+1) (f i-t)) := by
    rw [Finset.sum_add_distrib]
    rcases le_or_gt 0 t with h|h
    · rw [abs_of_nonneg h, hs]
      omega
    · simp only [abs_of_neg h, sub_eq_add_neg, neg_neg] at hs ⊢
      rw [hs]
      omega
  rw [he, show (2*(∑ i : ι, unaryReadout (k+1) (f i-t)))/8 =
      (∑ i : ι, unaryReadout (k+1) (f i-t))/4 by omega]
  exact unaryReadout_lowBits Finset.univ f t k (by simpa using hM)

/-- A family of positive degrees on m vertices totaling m has all degrees one. -/
theorem allDegrees_one (m : ℕ) (deg : Fin m → ℕ)
    (hdeg : ∀ i, 0 < deg i) (htot : (∑ i, deg i) = m) :
    ∀ i, deg i = 1 := by
  intro i
  have hsumRest : ((Finset.univ : Finset (Fin m)).erase i).card ≤
      ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i, deg j := by
    simpa using
      (Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin m)).erase i) =>
        hdeg j : (∑ _j ∈ (Finset.univ : Finset (Fin m)).erase i, (1:ℕ)) ≤ _)
  have hg := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin m)))
    (f := deg) (Finset.mem_univ i)
  have hc : ((Finset.univ : Finset (Fin m)).erase i).card+1=m := by
    simpa using Finset.card_erase_add_one (Finset.mem_univ i)
  have hdi := hdeg i
  rw [htot] at hg
  omega

/-- Graph level: an m-edge odd-degree subset in a square bipartite graph is
a perfect matching. The degree conditions mean exactly one selected edge
is incident at each vertex, without a choice of matching presentation. -/
theorem oddEdgeShell_perfectMatching {m : ℕ} (A : Finset (Fin m × Fin m))
    (hA : A.card=m)
    (hL : ∀ i, (A.filter fun e => e.1=i).card % 2=1)
    (hR : ∀ i, (A.filter fun e => e.2=i).card % 2=1) :
    (∀ i, (A.filter fun e => e.1=i).card=1) ∧
    (∀ i, (A.filter fun e => e.2=i).card=1) := by
  have hsum (f : Fin m × Fin m → Fin m) :
      (∑ i, (A.filter fun e => f e=i).card)=m := by
    have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := A)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    exact h.symm.trans hA
  exact ⟨allDegrees_one m _ (fun i => by have h := hL i; omega) (hsum Prod.fst),
         allDegrees_one m _ (fun i => by have h := hR i; omega) (hsum Prod.snd)⟩

/-- Admissible edge subsets with odd degree at every vertex on both sides. -/
def oddBipartiteShell {m : ℕ} (E : Finset (Fin m × Fin m)) :
    Finset (Finset (Fin m × Fin m)) :=
  E.powerset.filter fun A =>
    (∀ i, (A.filter fun e => e.1 = i).card % 2 = 1) ∧
    (∀ i, (A.filter fun e => e.2 = i).card % 2 = 1)

/-- Over the odd-degree shell, decoding edge cardinality m counts all perfect
matchings of the finite bipartite graph E. -/
theorem unaryReadout_bipartite_matchings {m : ℕ} (E : Finset (Fin m × Fin m)) (k : ℕ)
    (hsize : ((oddBipartiteShell E).card : ℤ) < (2 : ℤ) ^ k) :
    ((∑ A ∈ oddBipartiteShell E, unaryReadout (k + 1) ((A.card : ℤ) - m)) / 4) %
        (2 : ℤ) ^ k =
      ((E.powerset.filter fun A =>
        (∀ i, (A.filter fun e => e.1 = i).card = 1) ∧
        (∀ i, (A.filter fun e => e.2 = i).card = 1)).card : ℤ) := by
  have hShell :
      (oddBipartiteShell E).filter (fun A => (A.card : ℤ) = m) =
        E.powerset.filter (fun A =>
          (∀ i, (A.filter fun e => e.1 = i).card = 1) ∧
          (∀ i, (A.filter fun e => e.2 = i).card = 1)) := by
    ext A
    simp only [oddBipartiteShell, Finset.mem_filter, Finset.mem_powerset, Int.natCast_inj]
    constructor
    · rintro ⟨⟨hsub, hLeft, hRight⟩, hcard⟩
      exact ⟨hsub, oddEdgeShell_perfectMatching A hcard hLeft hRight⟩
    · rintro ⟨hsub, hLeft, hRight⟩
      have hcard := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := A)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      refine ⟨⟨hsub, fun i => by simp [hLeft i], fun i => by simp [hRight i]⟩, ?_⟩
      simpa [hLeft] using hcard
  rw [unaryReadout_lowBits (oddBipartiteShell E) (fun A => A.card) (m : ℤ) k hsize, hShell]


end D5.S3.Combinatorics.SubspaceCodes.UnaryWalshCount
