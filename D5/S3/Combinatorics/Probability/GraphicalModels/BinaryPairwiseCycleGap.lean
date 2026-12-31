/- GID: D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleGap
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleGap
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Actual binary pairwise odd-cycle upper bounds, integer numerator parity and exact fractional cap denominators, with sharp pentagon margin certificates. -/
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import D5.S3.Combinatorics.Probability.FixedAlphabetMarkov

set_option autoImplicit false
open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.GraphicalModels.BinaryPairwiseCycleGap
open SimpleGraph
open D5.S3.Combinatorics.Probability.FixedAlphabetMarkov

variable {V : Type} {G : SimpleGraph V}

def bit (b : Bool) : Nat := if b then 1 else 0

def flip (x : V → Bool) (a b : V) : Bool := x a != x b

def markCount (m : Sym2 V → Bool) {a b : V} : G.Walk a b → Nat
  | .nil => 0
  | @Walk.cons _ _ u v w h p => bit (m (s(u,v))) + markCount m p

def deviation (x : V → Bool) (m : Sym2 V → Bool) {a b : V} : G.Walk a b → Nat
  | .nil => 0
  | @Walk.cons _ _ u v w h p => bit (flip x u v != m (s(u,v))) + deviation x m p

theorem deviation_parity (x : V → Bool) (m : Sym2 V → Bool)
    {a b : V} (p : G.Walk a b) :
    (deviation x m p + markCount m p) % 2 = bit (flip x a b) := by
  induction p with
  | nil => simp [deviation, markCount, flip, bit]
  | @cons u v w h p ih =>
    simp only [deviation, markCount] at *
    cases hu : x u <;> cases hv : x v <;> cases hw : x w <;>
      cases hm : m (s(u,v)) <;> simp [flip, bit, hu, hv, hw, hm] at * <;> omega

theorem zero_deviation (m : Sym2 V → Bool)
    {a b : V} (p : G.Walk a b) :
    deviation (fun _ => false) m p = markCount m p := by
  induction p with
  | nil => rfl
  | @cons u v w h p ih =>
    cases hm : m (s(u,v)) <;> simp [deviation,markCount,flip,bit,hm,ih]

theorem odd_closed_walk_deviation (x : V → Bool) (m : Sym2 V → Bool)
    {v : V} (p : G.Walk v v) (hm : markCount m p % 2 = 1) :
    1 ≤ deviation x m p := by
  have h := deviation_parity x m p
  simp [flip,bit] at h
  omega

section RealMargins
variable [Fintype V] [DecidableEq V]

def total (t : (V → Bool) → ℝ) : ℝ := ∑ x, t x

def disagreement (t : (V → Bool) → ℝ) (a b : V) : ℝ :=
  ∑ x, if flip x a b then t x else 0

def edge00 (t : (V → Bool) → ℝ) (a b : V) : ℝ :=
  ∑ x, if x a = false ∧ x b = false then t x else 0

def vertex0 (t : (V → Bool) → ℝ) (a : V) : ℝ :=
  ∑ x, if x a = false then t x else 0

def oddCutMass (t : (V → Bool) → ℝ) (m : Sym2 V → Bool)
    {a b : V} : G.Walk a b → ℝ
  | .nil => 0
  | @Walk.cons _ _ u v w h p =>
    (if m (s(u,v)) then total t - disagreement t u v else disagreement t u v) +
      oddCutMass t m p

theorem oddCutMass_eq_sum (t : (V → Bool) → ℝ) (m : Sym2 V → Bool)
    {a b : V} (p : G.Walk a b) :
    oddCutMass t m p = ∑ x, t x * (deviation x m p : ℝ) := by
  induction p with
  | nil => simp [oddCutMass,deviation]
  | @cons u v w h p ih =>
    simp only [oddCutMass,deviation,Nat.cast_add,mul_add,Finset.sum_add_distrib,ih]
    congr 1
    cases hm : m (s(u,v))
    · simp only [Bool.false_eq_true,ite_false]
      unfold disagreement
      apply Finset.sum_congr rfl
      intro x hx
      cases flip x u v <;> simp [bit]
    · simp only [ite_true]
      unfold total disagreement
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      cases flip x u v <;> simp [bit]

/-- Odd-mark cuts constrain actual nonnegative real table marginals, with
the enhanced zero-row coefficient retained (no convex-hull hypothesis). -/
theorem actual_odd_cycle_zero_cell_bound
    (t : (V → Bool) → ℝ) (ht : ∀ x, 0 ≤ t x)
    (m : Sym2 V → Bool) {v : V} (p : G.Walk v v)
    (hm : markCount m p % 2 = 1) :
    total t + ((markCount m p : ℝ) - 1) * t (fun _ => false)
      ≤ oddCutMass t m p := by
  rw [oddCutMass_eq_sum]
  let z : V → Bool := fun _ => false
  have hz : z ∈ (Finset.univ : Finset (V → Bool)) := Finset.mem_univ _
  have hothers : (∑ x ∈ Finset.univ.erase z, t x) ≤
      ∑ x ∈ Finset.univ.erase z, t x * (deviation x m p : ℝ) := by
    apply Finset.sum_le_sum
    intro x hx
    have hp : (1 : ℝ) ≤ (deviation x m p : ℝ) := by
      exact_mod_cast odd_closed_walk_deviation x m p hm
    calc
      t x = t x * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (ht x)
  have hL := Finset.sum_erase_add (s:=Finset.univ) (f:=t) hz
  have hR := Finset.sum_erase_add (s:=Finset.univ) (f:=fun x =>
      t x * (deviation x m p : ℝ)) hz
  have hzero : deviation z m p = markCount m p := zero_deviation m p
  rw [hzero] at hR
  unfold total
  change (∑ x, t x) + ((markCount m p : ℝ)-1) * t z ≤ _
  linarith

theorem actual_vertex_zero_bound (t : (V → Bool) → ℝ)
    (ht : ∀ x, 0 ≤ t x) (v : V) : t (fun _ => false) ≤ vertex0 t v := by
  classical
  let f (x : V → Bool) := if x v = false then t x else 0
  have h : ∀ x ∈ (Finset.univ : Finset (V → Bool)), 0 ≤ f x := by
    intro x hx
    unfold f
    split
    · exact ht x
    · exact le_rfl
  have H := Finset.single_le_sum h (Finset.mem_univ (fun _ : V => false))
  simpa [vertex0,f] using H

theorem actual_edge00_bound (t : (V → Bool) → ℝ)
    (ht : ∀ x, 0 ≤ t x) {a b : V} (_h : G.Adj a b) :
    t (fun _ => false) ≤ edge00 t a b := by
  classical
  let f (x : V → Bool) := if x a = false ∧ x b = false then t x else 0
  have h : ∀ x ∈ (Finset.univ : Finset (V → Bool)), 0 ≤ f x := by
    intro x hx
    unfold f
    split
    · exact ht x
    · exact le_rfl
  have H := Finset.single_le_sum h (Finset.mem_univ (fun _ : V => false))
  simpa [edge00,f] using H
end RealMargins

section IntegerMargins
variable [Fintype V] [DecidableEq V]

/-- Actual graph edge-disagreement pushforward via protected categorical marginal. -/
def integerDisagreement (t : (V → Bool) → ℤ) (a b : V) : ℤ :=
  marginal (fun x => flip x a b) t true

def signedMargin (t : (V → Bool) → ℤ) (m : Sym2 V → Bool)
    {a b : V} : G.Walk a b → ℤ
  | .nil => 0
  | @Walk.cons _ _ u v w h p =>
      (if m (s(u,v)) then integerDisagreement t u v else -integerDisagreement t u v) +
        signedMargin t m p

theorem signedMargin_eq_sum (t : (V → Bool) → ℤ) (m : Sym2 V → Bool)
    {a b : V} (p : G.Walk a b) :
    signedMargin t m p =
      ∑ x, t x * ((markCount m p : ℤ) - (deviation x m p : ℤ)) := by
  induction p with
  | nil => simp [signedMargin,markCount,deviation]
  | @cons u v w h p ih =>
    simp only [signedMargin,markCount,deviation,Nat.cast_add]
    rw [ih]
    have H (x : V → Bool) :
         t x * ((↑(bit (m (s(u,v)))) + ↑(markCount m p) : ℤ) -
           (↑(bit (flip x u v != m (s(u,v)))) + ↑(deviation x m p))) =
         t x * ((bit (m (s(u,v))) : ℤ) - (bit (flip x u v != m (s(u,v))) : ℤ)) +
         t x * ((markCount m p : ℤ) - (deviation x m p : ℤ)) := by ring
    simp_rw [H]
    rw [Finset.sum_add_distrib]
    congr 1
    cases hm : m (s(u,v))
    · simp only [Bool.false_eq_true,ite_false]
      unfold integerDisagreement marginal
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      cases hf : flip x u v <;> simp [bit,hf]
    · simp only [ite_true]
      unfold integerDisagreement marginal
      apply Finset.sum_congr rfl
      intro x hx
      cases hf : flip x u v <;> simp [bit,hf]

theorem actual_signed_cycle_numerator_even (t : (V → Bool) → ℤ)
    (m : Sym2 V → Bool) {v : V} (p : G.Walk v v) :
    (2 : ℤ) ∣ signedMargin t m p := by
  rw [signedMargin_eq_sum]
  apply Finset.dvd_sum
  intro x hx
  have hp := deviation_parity x m p
  simp [flip,bit] at hp
  have h : (2 : ℤ) ∣ ((markCount m p : ℤ) - (deviation x m p : ℤ)) := by omega
  exact dvd_mul_of_dvd_right h _

omit [Fintype V] [DecidableEq V] in
theorem markCount_le_length (m : Sym2 V → Bool) {a b : V}
    (p : G.Walk a b) : markCount m p ≤ p.length := by
  induction p with
  | nil => simp [markCount,Walk.length]
  | @cons u v w h p ih =>
    cases hm : m (s(u,v)) <;> simp [markCount,Walk.length,bit,hm] <;> omega

/-- The exact rational cycle-cap denominator is no larger than half the
cycle length minus one, after the forced cancellation of the even numerator. -/
theorem actual_cycle_cap_denominator (t : (V → Bool) → ℤ)
    (m : Sym2 V → Bool) {v : V} (p : G.Walk v v)
    (hm : markCount m p % 2 = 1) (h3 : 3 ≤ markCount m p) :
    ∃ q : ℕ, 0 < q ∧ q ≤ (p.length - 1) / 2 ∧
      ∃ z : ℤ, markCount m p - 1 = 2 * q ∧ signedMargin t m p = 2 * z := by
  obtain ⟨z,hz⟩ := actual_signed_cycle_numerator_even t m p
  have hle := markCount_le_length m p
  refine ⟨(markCount m p - 1)/2,by omega,by omega,z,by omega,hz⟩

/-- The signed integer numerator and real cut expression are attached to the
same graph walk whenever the literal edge-disagreement marginals agree. -/
theorem actual_cut_expression_of_integer_margins
    (t : (V → Bool) → ℝ) (z : (V → Bool) → ℤ)
    (hd : ∀ a b, G.Adj a b → disagreement t a b = (integerDisagreement z a b : ℝ))
    (m : Sym2 V → Bool) {a b : V} (p : G.Walk a b) :
    oddCutMass t m p = (markCount m p : ℝ) * total t - (signedMargin z m p : ℝ) := by
  induction p with
  | nil => simp [oddCutMass,markCount,signedMargin]
  | @cons u v w h p ih =>
    simp only [oddCutMass,markCount,signedMargin, Nat.cast_add,Int.cast_add,ih, hd u v h]
    cases m (s(u,v)) <;> simp [bit] <;> ring

/-- Literal graph-marginal cut cap with denominator cancellation; no
normality hypothesis, no abstract cut-polytope membership premise. -/
theorem actual_cycle_divided_upper_bound
    (t : (V → Bool) → ℝ) (ht : ∀ x, 0 ≤ t x)
    (z : (V → Bool) → ℤ)
    (hd : ∀ a b, G.Adj a b → disagreement t a b = (integerDisagreement z a b : ℝ))
    (m : Sym2 V → Bool) {v : V} (p : G.Walk v v)
    (hm : markCount m p % 2 = 1) (h3 : 3 ≤ markCount m p) :
    ∃ q : ℕ, 0 < q ∧ q ≤ (p.length - 1) / 2 ∧
      ∃ c : ℤ, markCount m p - 1 = 2*q ∧ signedMargin z m p = 2*c ∧
        t (fun _ => false) ≤ total t - (c : ℝ) / q := by
  obtain ⟨q,hq,hql,c,hmc,hc⟩ := actual_cycle_cap_denominator z m p hm h3
  have H := actual_odd_cycle_zero_cell_bound t ht m p hm
  rw [actual_cut_expression_of_integer_margins t z hd m p,hc,Int.cast_mul] at H
  have h3' : 1 ≤ markCount m p := by omega
  have hm' : (markCount m p : ℝ) - 1 = 2 * (q : ℝ) := by
    exact_mod_cast (show (markCount m p : ℤ) - 1 = 2 * (q : ℤ) by omega)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨q,hq,hql,c,hmc,hc,?_⟩
  have H' : (t (fun _ => false) - total t) * q ≤ -(c : ℝ) := by
    rw [hm'] at H
    have HH : (markCount m p : ℝ) = 2 * q + 1 := by linarith
    rw [HH] at H
    norm_num at H
    nlinarith
  apply (le_sub_iff_add_le).mpr
  have HH := (le_div_iff₀ hq').mpr H'
  have HHH : (-(c : ℝ)) / (q : ℝ) = -(c / (q : ℝ)) := by ring
  rw [HHH] at HH
  linarith


/-- Euclidean quotient-remainder realization of the fractional part of
each actual odd-cycle cap over an integer total. -/
theorem actual_cycle_cap_fractional_part (t : (V → Bool) → ℤ)
    (m : Sym2 V → Bool) {v : V} (p : G.Walk v v)
    (hm : markCount m p % 2 = 1) (h3 : 3 ≤ markCount m p) (N : ℤ) :
    ∃ q : ℕ, 0 < q ∧ q ≤ (p.length - 1)/2 ∧
      ∃ c n : ℤ, ∃ r : ℕ, r < q ∧
        signedMargin t m p = 2*c ∧ markCount m p - 1 = 2*q ∧
        (N : ℝ) - (c : ℝ)/q = (n : ℝ) + (r : ℝ)/q ∧
        (n : ℝ) ≤ (N : ℝ) - (c : ℝ)/q ∧
        (N : ℝ) - (c : ℝ)/q < (n : ℝ) + 1 := by
  obtain ⟨q,hq,hql,c,hmc,hc⟩ := actual_cycle_cap_denominator t m p hm h3
  let a : ℤ := (q : ℤ)*N-c
  let n : ℤ := a/(q : ℤ)
  let r : ℕ := (a%(q : ℤ)).toNat
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have hnneg := Int.emod_nonneg a (ne_of_gt hqz)
  have hrr : (r : ℤ) = a%(q : ℤ) := Int.toNat_of_nonneg hnneg
  have hr : r < q := by exact_mod_cast (show (r : ℤ) < q by
    rw [hrr]; exact Int.emod_lt_of_pos a hqz)
  have hd : (r : ℤ) + (q : ℤ)*n = (q : ℤ)*N-c := by
    rw [hrr]
    exact Int.emod_add_mul_ediv a q
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hdR : (r : ℝ) + (q : ℝ)*n = (q : ℝ)*N-c := by exact_mod_cast hd
  have hform : (N : ℝ) - (c : ℝ)/q = (n : ℝ) + (r : ℝ)/q := by
    apply (mul_right_cancel₀ (ne_of_gt hqR))
    calc
      ((N : ℝ) - (c : ℝ)/q)*(q : ℝ) = (N : ℝ)*q-c := by
        rw [sub_mul,div_mul_cancel₀ _ (ne_of_gt hqR)]
      _ = (n : ℝ)*q+r := by linarith
      _ = ((n : ℝ)+(r : ℝ)/q)*q := by
        rw [add_mul,div_mul_cancel₀ _ (ne_of_gt hqR)]
  have hlow : (0 : ℝ) ≤ (r : ℝ)/q := div_nonneg (Nat.cast_nonneg _) hqR.le
  have hhigh : (r : ℝ)/q < 1 := (div_lt_iff₀ hqR).mpr (by
    simpa using (show (r : ℝ) < q by exact_mod_cast hr))
  refine ⟨q,hq,hql,c,n,r,hr,hc,hmc,hform,?_,?_⟩ <;> rw [hform] <;> linarith

end IntegerMargins


section SharpPentagon
def pentagonAdj (a b : Fin 5) : Prop :=
  (a.val+1)%5 = b.val ∨ (b.val+1)%5 = a.val

instance (a b : Fin 5) : Decidable (pentagonAdj a b) := by
  unfold pentagonAdj; infer_instance

def pentagon : SimpleGraph (Fin 5) where
  Adj := pentagonAdj
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

def pentagonWalk : pentagon.Walk 0 0 :=
  Walk.cons (show pentagonAdj 0 1 by decide)
    (Walk.cons (show pentagonAdj 1 2 by decide)
      (Walk.cons (show pentagonAdj 2 3 by decide)
        (Walk.cons (show pentagonAdj 3 4 by decide)
          (Walk.cons (show pentagonAdj 4 0 by decide) Walk.nil))))

def ordinaryRows : List (Fin 5 → Bool) :=
  [fun i => i.val == 0 || i.val == 2,
   fun i => i.val == 1 || i.val == 3,
   fun i => i.val == 4]

def doubledFractionalRows : List (Fin 5 → Bool) :=
  [fun i => i.val == 0 || i.val == 2,
   fun i => i.val == 1 || i.val == 3,
   fun i => i.val == 2 || i.val == 4,
   fun i => i.val == 3 || i.val == 0,
   fun i => i.val == 4 || i.val == 1,
   fun _ => false]

def witnessTable (rows : List (Fin 5 → Bool)) (x : Fin 5 → Bool) : ℤ :=
  (rows.count x : ℤ)

def pairMarginal (t : (Fin 5 → Bool) → ℤ) (a b : Fin 5)
    (y : Bool × Bool) : ℤ := marginal (fun x => (x a,x b)) t y

theorem pentagon_sharp_discrete_certificate :
    (∑ x, witnessTable ordinaryRows x) = 3 ∧
    (∑ x, witnessTable doubledFractionalRows x) = 6 ∧
    witnessTable ordinaryRows (fun _ => false) = 0 ∧
    witnessTable doubledFractionalRows (fun _ => false) = 1 ∧
    (∀ v : Fin 5, ∀ b : Bool,
      marginal (fun x => x v) (witnessTable doubledFractionalRows) b =
      2 * marginal (fun x => x v) (witnessTable ordinaryRows) b) ∧
    (∀ a b : Fin 5, pentagonAdj a b → ∀ y : Bool × Bool,
      pairMarginal (witnessTable doubledFractionalRows) a b y =
      2 * pairMarginal (witnessTable ordinaryRows) a b y) := by
  decide

theorem pentagon_all_mark_numerator :
    markCount (fun _ => true) pentagonWalk = 5 ∧
    signedMargin (witnessTable ordinaryRows) (fun _ => true) pentagonWalk = 10 := by
  decide

/-- Every nonnegative real table with the literal pentagon disagreement
margins of the integer three-row witness has zero mass at most one half. -/
theorem pentagon_margin_cap (t : (Fin 5 → Bool) → ℝ)
    (ht : ∀ x, 0 ≤ t x) (hN : total t = 3)
    (hd : ∀ a b, pentagon.Adj a b →
      disagreement t a b = (integerDisagreement (witnessTable ordinaryRows) a b : ℝ)) :
    t (fun _ => false) ≤ 1/2 := by
  have H := actual_odd_cycle_zero_cell_bound t ht (fun _ => true) pentagonWalk
    (show markCount (fun _ => true) pentagonWalk % 2 = 1 by decide)
  rw [actual_cut_expression_of_integer_margins t (witnessTable ordinaryRows) hd
      (fun _ => true) pentagonWalk, hN,
      pentagon_all_mark_numerator.1, pentagon_all_mark_numerator.2] at H
  norm_num at H
  linarith

end SharpPentagon

#print axioms deviation_parity
#print axioms actual_odd_cycle_zero_cell_bound
#print axioms actual_vertex_zero_bound
#print axioms actual_edge00_bound
#print axioms actual_signed_cycle_numerator_even
#print axioms actual_cycle_cap_denominator
#print axioms actual_cut_expression_of_integer_margins
#print axioms actual_cycle_divided_upper_bound
#print axioms actual_cycle_cap_fractional_part
#print axioms pentagon_sharp_discrete_certificate
#print axioms pentagon_all_mark_numerator
#print axioms pentagon_margin_cap

end D5.S3.Combinatorics.Probability.GraphicalModels.BinaryPairwiseCycleGap
