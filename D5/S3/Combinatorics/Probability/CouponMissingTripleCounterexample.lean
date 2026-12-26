/- GID: D5/S3/Combinatorics/Probability/CouponMissingTripleCounterexample
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/CouponMissingTripleCounterexample
   mirror-E: none(waiver:finite-iid-missing-set-law)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Probability/CouponMissingTripleCounterexample.claim; result=D5/S3/Combinatorics/Probability/CouponMissingTripleCounterexample.result; claim=D5/S3/Combinatorics/Probability/CouponMissingTripleCounterexample.claim
   digest: Exact eight-atom missing-triple coupon law refutes simultaneous canonical domination at horizons 3 and 400. -/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.CouponMissingTripleCounterexample
set_option autoImplicit false
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- Unnormalised iid failure mass, with the current set of uncollected labels.
At each independent draw intersect with the atom's missing set. -/
def mass {I J R : Type*} [Fintype I] [DecidableEq J] [Semiring R]
    (A : I → Finset J) (w : I → R) : ℕ → Finset J → R
  | 0, S => if S.Nonempty then 1 else 0
  | k+1, S => ∑ i : I, w i * mass A w k (S ∩ A i)

def atoms : Fin 8 → Finset (Fin 7) :=
  ![{0,1,2}, {3,4,5}, {1,2,6}, {0,2,6}, {0,1,6},
    {4,5,6}, {3,5,6}, {3,4,6}]

def tickets : Fin 8 → ℕ := ![47,47,1,1,1,1,1,1]

def full : Finset (Fin 7) := Finset.univ

def weights (i : Fin 8) : ℝ := (tickets i : ℝ)/100

/-- Canonical three-plus-four family; the first atom is the isolated triple. -/
def canonicalAtoms : Fin 5 → Finset (Fin 7) :=
  ![{0,1,2}, {3,4,5}, {4,5,6}, {3,5,6}, {3,4,6}]

def canonicalWeights (q : ℝ) (i : Fin 5) : ℝ :=
  if i=0 then q else (1-q)/4

def failure (k : ℕ) : ℝ := mass atoms weights k full

def canonicalFailure (q : ℝ) (k : ℕ) : ℝ :=
  mass canonicalAtoms (canonicalWeights q) k full

private theorem mass_nonneg {I J : Type*} [Fintype I] [DecidableEq J]
    (A : I → Finset J) (w : I → ℝ) (hw : ∀ i, 0≤w i) (k : ℕ) (S : Finset J) :
    0 ≤ mass A w k S := by
  induction k generalizing S with
  | zero => simp only [mass]; split <;> norm_num
  | succ k ih =>
    simp only [mass]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (ih _))

private theorem mass_scaled (k : ℕ) (S : Finset (Fin 7)) :
    mass atoms weights k S = ((mass atoms tickets k S : ℕ):ℝ) / (100:ℝ)^k := by
  induction k generalizing S with
  | zero => by_cases h : S.Nonempty <;> simp [mass,h]
  | succ k ih =>
    simp only [mass, weights, ih, Nat.cast_sum, Nat.cast_mul, pow_succ,
      div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    field_simp <;> ring

def marginal {I J : Type*} [Fintype I] [DecidableEq J]
    (A : I → Finset J) (w : I → ℝ) (j : J) : ℝ :=
  ∑ i : I, if j∈A i then w i else 0

private theorem mass_union_bound {I J : Type*} [Fintype I] [DecidableEq J]
    (A : I → Finset J) (w : I → ℝ) (hw : ∀ i, 0≤w i)
    (k : ℕ) (S : Finset J) :
    mass A w k S ≤ ∑ j ∈ S, (marginal A w j)^k := by
  induction k generalizing S with
  | zero =>
    simp only [mass, pow_zero]
    by_cases h : S.Nonempty
    · rw [if_pos h]
      simpa using (show (1:ℝ) ≤ (S.card:ℝ) from by
        exact_mod_cast Finset.card_pos.mpr h)
    · rw [if_neg h]
      exact Finset.sum_nonneg (fun _ _ => by norm_num)
  | succ k ih =>
    simp only [mass]
    calc
      _ ≤ ∑ i : I, w i * ∑ j ∈ S ∩ A i, (marginal A w j)^k :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ih _) (hw i))
      _ = ∑ i : I, ∑ j ∈ S, (if j∈A i then w i else 0) * (marginal A w j)^k := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        rw [show S∩A i = S.filter (fun j => j∈A i) from by ext j; simp]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j∈A i <;> simp [h]
      _ = ∑ j ∈ S, marginal A w j ^ (k+1) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_succ', marginal, Finset.sum_mul]

private theorem mass_atom_lower {I J : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq J] (A : I → Finset J) (w : I → ℝ) (hw : ∀ i, 0≤w i)
    (i : I) (hi : (A i).Nonempty) (k : ℕ) (S : Finset J) (hS : A i ⊆ S) :
    w i ^ k ≤ mass A w k S := by
  induction k generalizing S with
  | zero =>
    have h : S.Nonempty := hi.mono hS
    simp [mass,h]
  | succ k ih =>
    simp only [mass]
    have hsub : A i ⊆ S∩A i := fun j hj => Finset.mem_inter.mpr ⟨hS hj,hj⟩
    calc
      w i ^ (k+1) = w i * w i^k := pow_succ' _ _
      _ ≤ w i * mass A w k (S∩A i) :=
        mul_le_mul_of_nonneg_left (ih _ hsub) (hw i)
      _ ≤ _ := Finset.single_le_sum (f:=fun j : I => w j * mass A w k (S∩A j))
        (fun j _ => mul_nonneg (hw j) (mass_nonneg A w hw k _)) (Finset.mem_univ i)

theorem actual_eight_atom_law :
    (∀ i, (atoms i).card=3) ∧ (∀ i, 0≤weights i) ∧ ∑ i : Fin 8, weights i=1 := by
  refine ⟨by decide, fun i => by unfold weights; positivity, ?_⟩
  norm_num [weights,tickets,Fin.sum_univ_succ]

theorem actual_failure_three : failure 3=125081/500000 := by
  unfold failure
  rw [mass_scaled]
  have h : mass atoms tickets 3 full=250162 := by decide
  rw [h]
  norm_num

theorem actual_failure_four_hundred : failure 400 ≤ 7*(49/100)^400 := by
  unfold failure
  have hm : ∀ j : Fin 7, 0 ≤ marginal atoms weights j ∧
      marginal atoms weights j ≤ 49/100 := by
    intro j
    fin_cases j <;> norm_num [marginal,atoms,weights,tickets,Fin.sum_univ_succ]
  calc
    _ ≤ ∑ j ∈ full, marginal atoms weights j ^ 400 :=
      mass_union_bound atoms weights actual_eight_atom_law.2.1 400 full
    _ ≤ ∑ j ∈ full, (49/100:ℝ)^400 :=
      Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (hm j).1 (hm j).2 _)
    _ = _ := by simp [full]

private theorem canonical_three (q : ℝ) :
    canonicalFailure q 3=q^3+(1-q)^3 := by
  norm_num [canonicalFailure,mass,canonicalAtoms,canonicalWeights,full,
    Fin.sum_univ_succ] <;> ring

private theorem canonical_late (q : ℝ) (hq : 0≤q) (hq' : q≤1) :
    q^400 ≤ canonicalFailure q 400 := by
  have hw (i : Fin 5) : 0≤canonicalWeights q i := by
    unfold canonicalWeights
    split <;> linarith
  have h := mass_atom_lower canonicalAtoms (canonicalWeights q) hw
    (0:Fin 5) (by decide) 400 full (Finset.subset_univ _)
  simpa [canonicalFailure,canonicalWeights] using h

/-- Negative answer to the simultaneous missing-set domination question:
every canonical parameter loses at at least one of two explicit horizons. -/
theorem no_simultaneous_canonical_domination (q : ℝ) (hq : 0≤q) (hq' : q≤1) :
    failure 3 < canonicalFailure q 3 ∨
      failure 400 < canonicalFailure q 400 := by
  by_cases h : q≤197/400
  · left
    rw [actual_failure_three,canonical_three]
    have h₁ : 0≤(197/400-q)*(203/400-q) := by
      apply mul_nonneg <;> linarith
    nlinarith
  · right
    have hpow : (197/400:ℝ)^400 < q^400 :=
      pow_lt_pow_left₀ (lt_of_not_ge h) (by norm_num) (by decide)
    have hn : 7*196^400 < (197:ℕ)^400 := by decide
    have hr : (7:ℝ)*196^400 < (197:ℝ)^400 := by exact_mod_cast hn
    have hc : 7*(49/100:ℝ)^400 < (197/400:ℝ)^400 := by
      calc
        _ = (7*196^400:ℝ)/400^400 := by
          rw [show (49/100:ℝ)=196/400 from by norm_num,div_pow]
          ring
        _ < (197:ℝ)^400/400^400 := div_lt_div_of_pos_right hr (by positivity)
        _ = _ := by rw [div_pow]
    exact lt_of_le_of_lt actual_failure_four_hundred
      (lt_trans hc (lt_of_lt_of_le hpow (canonical_late q hq hq')))

/-- The published family would have a parameter dominating this particular
normalised eight-atom law at every horizon (in the failure convention). -/
def claim : Prop := ∃ q : ℝ, 0≤q ∧ q≤1 ∧ ∀ k : ℕ, canonicalFailure q k ≤ failure k

/-- Refutation of the necessary simultaneous-domination claim for this law. -/
theorem result : ¬claim := by
  rintro ⟨q,hq,hq',h⟩
  rcases no_simultaneous_canonical_domination q hq hq' with hf | hf
  · exact (not_lt_of_ge (h 3)) hf
  · exact (not_lt_of_ge (h 400)) hf

#print axioms actual_eight_atom_law
#print axioms actual_failure_three
#print axioms actual_failure_four_hundred
#print axioms no_simultaneous_canonical_domination
#print axioms result
end
end D5.S3.Combinatorics.Probability.CouponMissingTripleCounterexample
