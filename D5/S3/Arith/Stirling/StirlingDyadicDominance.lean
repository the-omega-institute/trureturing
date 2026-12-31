/- GID: D5/S3/Arith/Stirling/StirlingDyadicDominance
   generality: G
   mirror-B: D5/B/S3/Arith/Stirling/StirlingDyadicDominance
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Dyadic block carry stability and one strictly dominant signed rational partition term give an exact h-independent exception budget. The formal-residue identity to the actual Stirling sequence is explicit. -/
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Sigma
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

open Finset
open scoped BigOperators Nat
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace D5.S3.Arith.Stirling.StirlingDyadicDominance
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

def weight (n : ℕ) : ℕ := (Nat.digits 2 n).sum

private theorem weight_bit (a b : ℕ) (hb : b < 2) : weight (b + 2*a) = b + weight a := by
  by_cases ha : b = 0 ∧ a = 0
  · simp [ha.1,ha.2,weight]
  · have hne : b ≠ 0 ∨ a ≠ 0 := by omega
    simp only [weight, Nat.digits_add 2 (by decide) b a hb hne, List.sum_cons]

theorem weight_block (c b h : ℕ) (hb : b < 2^h) :
    weight (c*2^h + b) = weight c + weight b := by
  induction h generalizing b with
  | zero =>
    have hb0 : b = 0 := by simp at hb; omega
    simp [hb0,weight]
  | succ h ih =>
    have hb' : b/2 < 2^h := by
      rw [pow_succ] at hb
      omega
    have he : c*2^(h+1)+b = b%2+2*(c*2^h+b/2) := by
      calc
        c*2^(h+1)+b = 2*(c*2^h)+b := by rw [pow_succ]; ring
        _ = b%2+2*(c*2^h+b/2) := by have hdiv := Nat.mod_add_div b 2; omega
    rw [he,weight_bit _ _ (Nat.mod_lt _ (by decide)),ih (b/2) hb']
    have hbe : weight b = b%2+weight (b/2) := by
      conv_lhs => rw [← Nat.mod_add_div b 2]
      exact weight_bit _ _ (Nat.mod_lt _ (by decide))
    omega

theorem factorial_valuation (n : ℕ) : padicValNat 2 n ! + weight n = n := by
  have h := sub_one_mul_padicValNat_factorial (p := 2) n
  have hle := Nat.digit_sum_le 2 n
  have heq : padicValNat 2 n ! = n-weight n := by simpa [weight] using h
  change weight n ≤ n at hle
  omega

theorem carry (a b : ℕ) :
    padicValNat 2 ((a+b).choose b) + weight (a+b) = weight a + weight b := by
  have hchoose := Nat.choose_ne_zero (Nat.le_add_left b a)
  have h := congrArg (padicValNat 2) (Nat.add_choose_mul_factorial_mul_factorial a b)
  rw [padicValNat.mul (mul_ne_zero hchoose (Nat.factorial_ne_zero a)) (Nat.factorial_ne_zero b),
    padicValNat.mul hchoose (Nat.factorial_ne_zero a)] at h
  have ha := factorial_valuation a
  have hb := factorial_valuation b
  have hab := factorial_valuation (a+b)
  omega

theorem block_carry (c t b h : ℕ) (hb : b < 2^h) :
    padicValNat 2 ((c*2^h+(t*2^h+b)).choose (c*2^h)) =
    padicValNat 2 ((c+t).choose c) := by
  have h₁ := carry (t*2^h+b) (c*2^h)
  have h₂ := carry t c
  have he : t*2^h+b+c*2^h = (t+c)*2^h+b := by ring
  have hw : weight (t*2^h+b+c*2^h) = weight (t+c)+weight b := by
    rw [he,weight_block _ _ _ hb]
  have hwc : weight (c*2^h) = weight c := by
    have h := weight_block c 0 h (by positivity)
    simpa [weight] using h
  rw [hw,weight_block _ _ _ hb,hwc] at h₁
  rw [add_comm c t]
  rw [add_comm (c*2^h) (t*2^h+b)]
  omega


private theorem two_mul_le_pow_two (r : ℕ) : 2*r ≤ 2^r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [pow_succ]
    by_cases hr : r=0
    · simp [hr]
    · have hp : 2 ≤ 2^r := by
        simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ r))
      omega

theorem denominator_digit_bound (i : ℕ) :
    2*padicValNat 2 (i+2) ≤ i+2 := by
  have h : 2^padicValNat 2 (i+2) ≤ i+2 :=
    Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  exact (two_mul_le_pow_two _).trans h

private theorem denominator_digit_le (i : ℕ) :
    padicValNat 2 (i+2) ≤ i+1 := by
  have h := denominator_digit_bound i
  omega

private theorem denominator_digit_strict (i : ℕ) (hi : 0 < i) :
    padicValNat 2 (i+2) < i+1 := by
  have h := denominator_digit_bound i
  omega

def degree {N : ℕ} (u : Fin (N+1) → ℕ) : ℕ := ∑ i, u i

def wt {N : ℕ} (u : Fin (N+1) → ℕ) : ℕ := ∑ i, (i.val+1)*u i

def dval {N : ℕ} (u : Fin (N+1) → ℕ) : ℕ :=
  ∑ i, u i * padicValNat 2 (i.val+2)

def leading (N : ℕ) : Fin (N+1) → ℕ := fun i => if i=0 then N else 0

theorem degree_le_wt {N : ℕ} (u : Fin (N+1) → ℕ) : degree u ≤ wt u := by
  unfold degree wt
  apply Finset.sum_le_sum
  intro i _
  have h := Nat.mul_le_mul_right (u i) (by omega : 1 ≤ i.val+1)
  simpa using h

theorem dval_le_wt {N : ℕ} (u : Fin (N+1) → ℕ) : dval u ≤ wt u := by
  unfold dval wt
  apply Finset.sum_le_sum
  intro i _
  simpa [Nat.mul_comm] using Nat.mul_le_mul_left (u i) (denominator_digit_le i.val)

theorem dval_double_bound {N : ℕ} (u : Fin (N+1) → ℕ) :
    2*dval u ≤ wt u+degree u := by
  unfold dval wt degree
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  calc
    2*(u i * padicValNat 2 (i.val+2)) = u i*(2*padicValNat 2 (i.val+2)) := by ring
    _ ≤ u i*(i.val+2) := Nat.mul_le_mul_left _ (denominator_digit_bound _)
    _ = (i.val+1)*u i+u i := by ring

private theorem leading_degree (N : ℕ) : degree (leading N)=N := by
  simp [degree,leading]

private theorem leading_wt (N : ℕ) : wt (leading N)=N := by
  unfold wt
  rw [Finset.sum_eq_single (0 : Fin (N+1))]
  · simp [leading]
  · intro i _ hi
    simp [leading,hi]
  · simp

private theorem leading_dval (N : ℕ) : dval (leading N)=N := by
  unfold dval
  rw [Finset.sum_eq_single (0 : Fin (N+1))]
  · simp [leading]
  · intro i _ hi
    simp [leading,hi]
  · simp

theorem dval_lt_of_not_leading {N : ℕ} (u : Fin (N+1) → ℕ)
    (hw : wt u ≤ N) (hu : u ≠ leading N) : dval u < N := by
  have hd := dval_le_wt u
  by_contra hn
  have he : dval u=wt u := by omega
  have hzero (i : Fin (N+1)) (hi : i≠0) : u i=0 := by
    by_contra hui
    have hp : 0 < i.val := by
      by_contra hz
      apply hi
      apply Fin.ext
      change i.val=0
      omega
    have hlt : dval u < wt u := by
      unfold dval wt
      apply Finset.sum_lt_sum
      · intro j _
        simpa [Nat.mul_comm] using Nat.mul_le_mul_left (u j) (denominator_digit_le j.val)
      · refine ⟨i,Finset.mem_univ i,?_⟩
        have h := Nat.mul_lt_mul_of_pos_left (denominator_digit_strict i.val hp)
          (Nat.pos_of_ne_zero hui)
        simpa [Nat.mul_comm] using h
    omega
  have hw0 : wt u = u 0 := by
    unfold wt
    rw [Finset.sum_eq_single (0 : Fin (N+1))]
    · simp
    · intro i _ hi
      simp [hzero i hi]
    · simp
  apply hu
  funext i
  by_cases hi : i=0
  · subst i
    simp [leading]
    omega
  · simp [leading,hi,hzero i hi]


/-- Sequential multinomial: each multiplicity is chosen from the remaining suffix. -/
private def suffixDegree {N : ℕ} (u : Fin (N+1) → ℕ) (i : Fin (N+1)) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j => i ≤ j), u j

def multCoeff {N : ℕ} (u : Fin (N+1) → ℕ) : ℕ :=
  ∏ i, (suffixDegree u i).choose (u i)

private theorem multCoeff_ne_zero {N : ℕ} (u : Fin (N+1) → ℕ) : multCoeff u ≠ 0 := by
  unfold multCoeff
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Nat.choose_ne_zero
  unfold suffixDegree
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp)

private theorem multCoeff_leading (N : ℕ) : multCoeff (leading N)=1 := by
  unfold multCoeff
  apply Finset.prod_eq_one
  intro i _
  by_cases hi : i=0
  · subst i
    have hs : suffixDegree (leading N) 0 = N := by
      simp [suffixDegree,leading]
    simp [hs,leading]
  · simp [leading,hi]

def denom {N : ℕ} (u : Fin (N+1) → ℕ) : ℚ :=
  ∏ i, ((i.val+2 : ℕ) : ℚ) ^ u i

private theorem denom_ne_zero {N : ℕ} (u : Fin (N+1) → ℕ) : denom u ≠ 0 := by
  unfold denom
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (by positivity))

private theorem val_prod {α : Type*} (s : Finset α) (f : α → ℚ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValRat 2 (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat 2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self i s)
    have hfs j (hj : j∈s) := hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi,Finset.sum_insert hi,
      padicValRat.mul hfi (Finset.prod_ne_zero_iff.mpr hfs),ih hfs]

theorem denom_val {N : ℕ} (u : Fin (N+1) → ℕ) :
    padicValRat 2 (denom u) = (dval u : ℤ) := by
  unfold denom dval
  rw [val_prod _ _ (fun i _ => pow_ne_zero _ (by positivity))]
  push_cast
  simp only [padicValRat.pow]

/-- Literal signed rational partition term, with sequential multinomial coefficient. -/
def term {N : ℕ} (n : ℕ) (u : Fin (N+1) → ℕ) : ℚ :=
  (-1 : ℚ)^(N+degree u) * ((n+degree u).choose n : ℚ) *
    (multCoeff u : ℚ) / denom u

theorem term_ne_zero {N : ℕ} (n : ℕ) (u : Fin (N+1) → ℕ) : term n u ≠ 0 := by
  unfold term
  apply div_ne_zero
  · apply mul_ne_zero
    · apply mul_ne_zero (pow_ne_zero _ (by decide))
      exact_mod_cast Nat.choose_ne_zero (Nat.le_add_right n (degree u))
    · exact_mod_cast multCoeff_ne_zero u
  · exact denom_ne_zero u

theorem term_val {N : ℕ} (n : ℕ) (u : Fin (N+1) → ℕ) :
    padicValRat 2 (term n u) =
      (padicValNat 2 ((n+degree u).choose n) : ℤ) +
      (padicValNat 2 (multCoeff u) : ℤ) - dval u := by
  have hb : ((n+degree u).choose n : ℚ) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero (Nat.le_add_right n (degree u))
  have hm : (multCoeff u : ℚ) ≠ 0 := by exact_mod_cast multCoeff_ne_zero u
  have hs : (-1 : ℚ)^(N+degree u) ≠ 0 := pow_ne_zero _ (by decide)
  unfold term
  rw [padicValRat.div (mul_ne_zero (mul_ne_zero hs hb) hm) (denom_ne_zero u),
    padicValRat.mul (mul_ne_zero hs hb) hm,padicValRat.mul hs hb,denom_val,
    padicValRat.pow,padicValRat.neg,padicValRat.one,padicValRat.of_nat,padicValRat.of_nat]
  simp

def blockV (c t : ℕ) : ℕ := padicValNat 2 ((c+t).choose c)

theorem leading_term_val (c t B h N : ℕ) (hN : N=t*2^h+B) (hB : B<2^h) :
    padicValRat 2 (term (c*2^h) (leading N)) = (blockV c t : ℤ)-N := by
  rw [term_val,leading_degree,leading_dval,multCoeff_leading]
  rw [hN,block_carry c t B h hB]
  simp [blockV]

theorem term_strict_dominance {N : ℕ} (c t B h : ℕ)
    (hN : N=t*2^h+B) (hB : B<2^h) (hgood : 2*blockV c t≤B)
    (u : Fin (N+1) → ℕ) (hw : wt u≤N) (hu : u≠leading N) :
    (blockV c t : ℤ)-N < padicValRat 2 (term (c*2^h) u) := by
  rw [term_val]
  have hd := (degree_le_wt u).trans hw
  have hlt := dval_lt_of_not_leading u hw hu
  by_cases hT : t*2^h≤degree u
  · let b := degree u-t*2^h
    have he : degree u=t*2^h+b := by dsimp [b]; omega
    have hb : b<2^h := by dsimp [b]; omega
    rw [he,block_carry c t b h hb]
    unfold blockV
    omega
  · have hdouble := dval_double_bound u
    omega


private theorem sum_strict_or_zero {α : Type*} (s : Finset α) (f : α→ℚ) (v : ℤ)
    (hf : ∀ i∈s, f i=0 ∨ v<padicValRat 2 (f i)) :
    (∑ i∈s,f i)=0 ∨ v<padicValRat 2 (∑ i∈s,f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h₁ := hf i (Finset.mem_insert_self i s)
    have h₂ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi]
    rcases h₁ with h₁|h₁
    · simpa [h₁] using h₂
    · rcases h₂ with h₂|h₂
      · simp [h₂,h₁]
      · by_cases hz : f i+(∑ j∈s,f j)=0
        · exact Or.inl hz
        · exact Or.inr (lt_of_lt_of_le (lt_min h₁ h₂)
            (padicValRat.min_le_padicValRat_add hz))

theorem sum_unique_val {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α→ℚ) (a : α) (ha : a∈s) (h0 : f a≠0)
    (hgt : ∀ i∈s, i≠a → padicValRat 2 (f a)<padicValRat 2 (f i)) :
    (∑ i∈s,f i)≠0 ∧ padicValRat 2 (∑ i∈s,f i)=padicValRat 2 (f a) := by
  let r := ∑ i∈s.erase a,f i
  have hr : r=0 ∨ padicValRat 2 (f a)<padicValRat 2 r := by
    apply sum_strict_or_zero
    intro i hi
    exact Or.inr (hgt i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi))
  have hs : (∑ i∈s,f i)=f a+r := by
    unfold r
    rw [← Finset.add_sum_erase _ _ ha]
  rw [hs]
  rcases hr with hz|hv
  · simp [hz,h0]
  · by_cases hz : r=0
    · simp [hz,h0]
    · have hsum : f a+r≠0 := by
        intro he
        have hneg : f a = -r := eq_neg_of_add_eq_zero_left he
        rw [hneg,padicValRat.neg] at hv
        omega
      exact ⟨hsum,padicValRat.add_eq_of_lt hsum h0 hz hv⟩

/-- Actual bounded partition family: the extra index of weight N+1 must vanish. -/
def partitionFamily (N : ℕ) : Finset (Fin (N+1) → Fin (N+1)) :=
  Finset.univ.filter (fun u => wt (fun i => (u i).val)≤N)

private def leadingFin (N : ℕ) : Fin (N+1) → Fin (N+1) :=
  fun i => if i=0 then ⟨N,by omega⟩ else 0

private theorem leadingFin_val (N : ℕ) :
    (fun i => ((leadingFin N) i).val) = leading N := by
  funext i
  by_cases hi : i=0
  · simp [leadingFin,leading,hi]
  · simp [leadingFin,leading,hi]

private theorem leadingFin_mem (N : ℕ) : leadingFin N∈partitionFamily N := by
  simp [partitionFamily,leadingFin_val,leading_wt]

theorem partition_repr {N : ℕ} (u : Fin (N+1)→ℕ) (hu : wt u≤N) :
    ∃! v : Fin (N+1)→Fin (N+1),
      v∈partitionFamily N ∧ (fun i => (v i).val)=u := by
  have hb (i : Fin (N+1)) : u i≤N := by
    have hd := (degree_le_wt u).trans hu
    have hsum : u i≤degree u := by
      unfold degree
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact hsum.trans hd
  let v := fun i => (⟨u i,by have := hb i; omega⟩ : Fin (N+1))
  refine ⟨v,⟨?_,rfl⟩,?_⟩
  · simp [partitionFamily,v,hu]
  · intro w hw
    funext i
    apply Fin.ext
    exact congrFun hw.2 i

def coeffSum (n N : ℕ) : ℚ :=
  ∑ u∈partitionFamily N, term n (fun i => (u i).val)

theorem coeffSum_val (c t B h N : ℕ) (hN : N=t*2^h+B)
    (hB : B<2^h) (hgood : 2*blockV c t≤B) :
    coeffSum (c*2^h) N≠0 ∧
    padicValRat 2 (coeffSum (c*2^h) N)=(blockV c t : ℤ)-N := by
  let f := fun u : Fin (N+1)→Fin (N+1) => term (c*2^h) (fun i => (u i).val)
  have hlead : padicValRat 2 (f (leadingFin N))=(blockV c t : ℤ)-N := by
    dsimp [f]
    rw [leadingFin_val,leading_term_val c t B h N hN hB]
  have hgt (u) (hu : u∈partitionFamily N) (hne : u≠leadingFin N) :
      padicValRat 2 (f (leadingFin N))<padicValRat 2 (f u) := by
    rw [hlead]
    apply term_strict_dominance c t B h hN hB hgood
    · exact (Finset.mem_filter.mp hu).2
    · intro he
      apply hne
      funext i
      apply Fin.ext
      rw [congrFun he i,← congrFun (leadingFin_val N) i]
  have h := sum_unique_val (partitionFamily N) f (leadingFin N)
    (leadingFin_mem N) (term_ne_zero _ _) hgt
  simpa [coeffSum,f,hlead] using h


/-- The explicit h-independent number of potentially exceptional positive columns. -/
def exceptionBudget (c : ℕ) : ℕ := ∑ t∈Finset.range c, 2*blockV c t

def badRemainders (c h : ℕ) : Finset ℕ :=
  (Finset.range (c*2^h)).filter (fun N => N%2^h<2*blockV c (N/2^h))

theorem badRemainders_card (c h : ℕ) :
    (badRemainders c h).card≤exceptionBudget c := by
  let H := 2^h
  let s := badRemainders c h
  let t := (Finset.range c).sigma (fun j => Finset.range (2*blockV c j))
  let f : ℕ→Σ _ : ℕ,ℕ := fun N => ⟨N/H,N%H⟩
  have hp : 0<H := by dsimp [H]; positivity
  have hm : Set.MapsTo f ↑s ↑t := by
    intro N hN
    change N∈badRemainders c h at hN
    obtain ⟨hNr,hbad⟩ := Finset.mem_filter.mp hN
    have hlt := Finset.mem_range.mp hNr
    change f N∈t
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_range.mpr ?_,Finset.mem_range.mpr hbad⟩
    exact (Nat.div_lt_iff_lt_mul hp).mpr hlt
  have hi : Set.InjOn f ↑s := by
    intro a _ b _ he
    have hq : a/H=b/H := congrArg (fun z : Σ _ : ℕ,ℕ => z.1) he
    have hB : a%H=b%H := congrArg (fun z : Σ _ : ℕ,ℕ => z.2) he
    have ha := Nat.mod_add_div a H
    have hb := Nat.mod_add_div b H
    rw [hq,hB] at ha
    exact ha.symm.trans hb
  have hc := Finset.card_le_card_of_injOn f hm hi
  have ht : t.card=exceptionBudget c := by
    rw [Finset.card_sigma]
    simp [exceptionBudget]
  exact ht ▸ hc

/-- The finite rational residue expansion, normalized by n!/k!. -/
def stirlingProxy (n k : ℕ) : ℚ :=
  (n.factorial : ℚ)/(k.factorial : ℚ)*coeffSum n (n-k)

def predictedVal (c h k : ℕ) : ℤ :=
  (weight k : ℤ)-weight c+padicValNat 2 ((2*(c*2^h)-k).choose (c*2^h))

theorem proxy_correct (c h k : ℕ) (hk : k≤c*2^h)
    (hgood : 2*blockV c ((c*2^h-k)/2^h) ≤ (c*2^h-k)%2^h) :
    stirlingProxy (c*2^h) k≠0 ∧
    padicValRat 2 (stirlingProxy (c*2^h) k)=predictedVal c h k := by
  let n := c*2^h
  let N := n-k
  let t := N/2^h
  let B := N%2^h
  have hN : N=t*2^h+B := by
    change n-k=((n-k)/2^h)*2^h+(n-k)%2^h
    simpa [Nat.mul_comm,Nat.add_comm] using (Nat.mod_add_div (n-k) (2^h)).symm
  have hB : B<2^h := Nat.mod_lt _ (by positivity)
  obtain ⟨h0,hval⟩ := coeffSum_val c t B h N hN hB hgood
  have hn0 : (n.factorial : ℚ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hk0 : (k.factorial : ℚ)≠0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hc : padicValNat 2 ((2*n-k).choose n)=blockV c t := by
    have he : 2*n-k=n+N := by dsimp [N]; omega
    rw [he,hN]
    exact block_carry c t B h hB
  have hw : weight n=weight c := by
    have he := weight_block c 0 h (by positivity)
    simpa [n,weight] using he
  have hfN := factorial_valuation n
  have hfk := factorial_valuation k
  have hcast : (N : ℤ)=(n : ℤ)-k := by
    change ((n-k:ℕ):ℤ)=(n:ℤ)-(k:ℤ)
    exact Int.ofNat_sub hk
  constructor
  · exact mul_ne_zero (div_ne_zero hn0 hk0) h0
  · change padicValRat 2 ((n.factorial : ℚ)/(k.factorial : ℚ)*coeffSum n N)=predictedVal c h k
    rw [padicValRat.mul (div_ne_zero hn0 hk0) h0,padicValRat.div hn0 hk0,
      padicValRat.of_nat,padicValRat.of_nat,hval]
    change _ = (weight k : ℤ)-weight c+padicValNat 2 ((2*n-k).choose n)
    rw [hc]
    omega

def proxyFailures (c h : ℕ) : Finset ℕ :=
  (Finset.range (c*2^h+1)).filter (fun k => 0<k ∧
    ¬(stirlingProxy (c*2^h) k≠0 ∧
      padicValRat 2 (stirlingProxy (c*2^h) k)=predictedVal c h k))

theorem proxyFailures_card (c h : ℕ) :
    (proxyFailures c h).card≤exceptionBudget c := by
  let n := c*2^h
  let f : ℕ→ℕ := fun k => n-k
  have hmaps : Set.MapsTo f ↑(proxyFailures c h) ↑(badRemainders c h) := by
    intro k hk
    change k∈proxyFailures c h at hk
    obtain ⟨hkr,hkpos,hbad⟩ := Finset.mem_filter.mp hk
    have hkn : k≤n := by
      have h := Finset.mem_range.mp hkr
      change k<n+1 at h
      omega
    change f k∈badRemainders c h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_,?_⟩
    · dsimp [f]
      omega
    · dsimp [f,n]
      by_contra hn
      exact hbad (proxy_correct c h k hkn (by omega))
  have hinj : Set.InjOn f ↑(proxyFailures c h) := by
    intro a ha b hb he
    have ha' : a≤n := by
      have h := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      change a<n+1 at h
      omega
    have hb' : b≤n := by
      have h := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      change b<n+1 at h
      omega
    dsimp [f] at he
    omega
  exact (Finset.card_le_card_of_injOn f hmaps hinj).trans (badRemainders_card c h)


private theorem suffix_zero {N : ℕ} (u : Fin (N+1)→ℕ) : suffixDegree u 0=degree u := by
  simp [suffixDegree,degree]

private theorem suffix_succ {N : ℕ} (u : Fin (N+2)→ℕ) (i : Fin (N+1)) :
    suffixDegree u i.succ = suffixDegree (fun j => u j.succ) i := by
  unfold suffixDegree
  simp_rw [Finset.sum_filter]
  rw [Fin.sum_univ_succ]
  simp

theorem sequential_multinomial_spec {N : ℕ} (u : Fin (N+1)→ℕ) :
    multCoeff u * (∏ i, (u i).factorial) = (degree u).factorial := by
  induction N with
  | zero =>
    simp [multCoeff,suffixDegree,degree]
  | succ N ih =>
    let v : Fin (N+1)→ℕ := fun j => u j.succ
    have hd : degree u = u 0+degree v := by
      unfold degree
      rw [Fin.sum_univ_succ]
    have hm : multCoeff u = (degree u).choose (u 0)*multCoeff v := by
      unfold multCoeff
      rw [Fin.prod_univ_succ,suffix_zero]
      simp_rw [suffix_succ]
      rfl
    have hf : (∏ i, (u i).factorial)=(u 0).factorial*(∏ j, (v j).factorial) := by
      rw [Fin.prod_univ_succ]
    rw [hm,hf,hd]
    have hs := ih v
    calc
      _ = ((u 0+degree v).choose (u 0))*(u 0).factorial*
            (multCoeff v * ∏ j, (v j).factorial) := by ring
      _ = _ := by
        rw [hs]
        simpa [Nat.add_comm,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using Nat.add_choose_mul_factorial_mul_factorial (degree v) (u 0)


/-- The exact analytic coefficient identity is deliberately explicit here.
The written proof derives it by formal residue substitution. -/
def residueBridge (n k : ℕ) : Prop :=
  (Nat.stirlingSecond n k : ℚ)=stirlingProxy n k

theorem stirling_correct_of_bridge (c h k : ℕ) (hk : k≤c*2^h)
    (hgood : 2*blockV c ((c*2^h-k)/2^h) ≤ (c*2^h-k)%2^h)
    (bridge : residueBridge (c*2^h) k) :
    Nat.stirlingSecond (c*2^h) k≠0 ∧
    (padicValNat 2 (Nat.stirlingSecond (c*2^h) k) : ℤ)=predictedVal c h k := by
  obtain ⟨hn,hv⟩ := proxy_correct c h k hk hgood
  unfold residueBridge at bridge
  rw [← bridge] at hn hv
  exact ⟨by exact_mod_cast hn,by simpa only [padicValRat.of_nat] using hv⟩

def stirlingFailures (c h : ℕ) : Finset ℕ :=
  (Finset.range (c*2^h+1)).filter (fun k => 0<k ∧
    ¬(Nat.stirlingSecond (c*2^h) k≠0 ∧
      (padicValNat 2 (Nat.stirlingSecond (c*2^h) k) : ℤ)=predictedVal c h k))

theorem stirlingFailures_card_of_bridge (c h : ℕ)
    (bridge : ∀ k, 0<k → k≤c*2^h → residueBridge (c*2^h) k) :
    (stirlingFailures c h).card≤exceptionBudget c := by
  apply le_trans (Finset.card_le_card ?_) (proxyFailures_card c h)
  intro k hk
  obtain ⟨hkr,hpos,hbad⟩ := Finset.mem_filter.mp hk
  have hkn : k≤c*2^h := by have h := Finset.mem_range.mp hkr; omega
  apply Finset.mem_filter.mpr
  refine ⟨hkr,hpos,?_⟩
  intro h
  have hb := bridge k hpos hkn
  unfold residueBridge at hb
  rw [← hb] at h
  exact hbad ⟨by exact_mod_cast h.1,by simpa only [padicValRat.of_nat] using h.2⟩

end D5.S3.Arith.Stirling.StirlingDyadicDominance
