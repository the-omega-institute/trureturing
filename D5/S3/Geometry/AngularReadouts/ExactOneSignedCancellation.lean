/- GID: D5/S3/Geometry/AngularReadouts/ExactOneSignedCancellation
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneSignedCancellation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The masked coordinate sum can vanish at fixed edge signs and positive rational magnitudes exactly for empty support or opposite matching signs. Opposite signs already yield bounded positive integer magnitudes. -/
import D5.S3.Geometry.AngularReadouts.SignedMatchingCancellation
import D5.S3.Geometry.AngularReadouts.ExactOneMatchingWeights

namespace D5.S3.Geometry.AngularReadouts.ExactOneSignedCancellation
open SignedMatchingIsolation SignedMatchingCancellation ExactOneMatchingSupport ExactOneMatchingWeights Finset
set_option autoImplicit false

/-- The Boolean sign table marks negative edges. -/
def signed {n : ℕ} (neg : Edges n) (w : Matrix (Fin n) (Fin n) ℚ) :
    Matrix (Fin n) (Fin n) ℚ := fun i j => if neg i j then -w i j else w i j

def signMatrix {n : ℕ} (E neg : Edges n) : Weights n :=
  fun i j => if E i j then (if neg i j then -1 else 1) else 0

def coefficient {n : ℕ} (E neg : Edges n) (p : Perm n) := monomial (signMatrix E neg) p

theorem unit_bound {n : ℕ} (E neg : Edges n) (p : Perm n) : |coefficient E neg p| ≤ 1 := by
  unfold coefficient monomial
  rw [Finset.abs_prod]
  have one (j : Fin n) : |signMatrix E neg (p j) j| ≤ 1 := by
    cases e : E (p j) j <;> cases s : neg (p j) j <;> simp [signMatrix,e,s]
  simpa using Finset.prod_le_prod₀ (s:=Finset.univ) (fun j _ => abs_nonneg _) (fun j _ => one j)

theorem supported_iff {n : ℕ} (E neg : Edges n) (p : Perm n) :
    coefficient E neg p≠0 ↔ Supported E p := by
  unfold coefficient monomial Supported
  have nz (j : Fin n) : (if neg (p j) j then (-1 : ℤ) else 1) ≠ 0 := by split <;> decide
  simp [Finset.prod_ne_zero_iff,signMatrix,nz]

theorem expansion {n : ℕ} (E neg : Edges n) (w : Matrix (Fin n) (Fin n) ℚ) :
    total E (signed neg w)=∑ p : Perm n, (coefficient E neg p:ℚ)*(∏ j, w (p j) j) := by
  rw [masked_permanent,Matrix.permanent]
  apply Finset.sum_congr rfl
  intro p _
  simp only [coefficient,monomial,Int.cast_prod,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  cases e : E (p j) j <;> cases s : neg (p j) j <;> simp [masked,signed,signMatrix,e,s]

def Mixed {n : ℕ} (E neg : Edges n) := (∃ p, coefficient E neg p=1) ∧ ∃ q, coefficient E neg q= -1

/-- A uniform binary field width for a magnitude, including orders zero and one. -/
theorem witness_bits (n : ℕ) : witnessBound n < (2:ℤ)^((n+2)^3) := by
  have fac : n.factorial ≤ 2^(n*n) := by
    calc
      n.factorial ≤ n^n := n.factorial_le_pow
      _ ≤ (2^n)^n := Nat.pow_le_pow_left n.lt_two_pow_self.le n
      _ = _ := (pow_mul _ _ _).symm
  have fac' : (n.factorial:ℤ) ≤ (2:ℤ)^(n*n) := by exact_mod_cast fac
  have high : height n ≤ (2:ℤ)^(n*n+1) := by
    have h : 0 < (2:ℤ)^(n*n) := by positivity
    unfold height; rw [pow_succ]; omega
  have factor := pow_le_pow_left₀ (height_pos n).le high (n+1)
  calc
    witnessBound n = 2*((n.factorial:ℤ)*height n^(n+1)) := by unfold witnessBound budget; rw [pow_succ]; ring
    _ ≤ 2*((2:ℤ)^(n*n)*((2:ℤ)^(n*n+1))^(n+1)) := by
      apply mul_le_mul_of_nonneg_left _ (by decide)
      exact mul_le_mul fac' factor (pow_nonneg (height_pos n).le _) (by positivity)
    _ = (2:ℤ)^((n*n+(n*n+1)*(n+1))+1) := by rw [pow_succ, pow_add, pow_mul]; ring
    _ < _ := by
      apply pow_lt_pow_right₀ (by decide)
      ring_nf
      omega

theorem integer_witness {n : ℕ} (E neg : Edges n) (h : Mixed E neg) :
    ∃ w : Weights n, Box (witnessBound n) w ∧ total E (signed neg (fun i j => (w i j : ℚ)))=0 := by
  obtain ⟨⟨p,hp⟩,q,hq⟩ := h
  obtain ⟨w,box,zero⟩ := bounded_zero _ (unit_bound E neg) p q hp hq
  refine ⟨w,box,?_⟩
  rw [expansion E neg (fun i j => (w i j : ℚ))]
  unfold eval monomial at zero
  exact_mod_cast zero

private theorem signs_of_zero {ι : Type} [Fintype ι] (c : ι → ℤ) (bound : ∀ p, |c p|≤1)
    (m : ι → ℚ) (pos : ∀ p : ι, 0 < m p) (zero : ∑ p, (c p:ℚ)*m p=0) :
    (∀ p, c p=0) ∨ (∃ p, c p=1) ∧ ∃ q, c q= -1 := by
  classical
  by_cases h : ∀ p, c p=0
  · exact Or.inl h
  obtain ⟨u,nonzero⟩ := Classical.not_forall.mp h
  right
  constructor
  · by_contra! none
    have nonpos (p) : c p≤0 := by have := (abs_le.mp (bound p)).2; have := none p; omega
    have lt : (∑ p, (c p:ℚ)*m p)<0 := by
      apply Finset.sum_neg'
      · exact fun p _ => mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast nonpos p) (pos p).le
      · refine ⟨u,mem_univ _,mul_neg_of_neg_of_pos ?_ (pos _)⟩
        exact_mod_cast lt_of_le_of_ne (nonpos u) nonzero
    linarith
  · by_contra! none
    have nonneg (p) : 0≤c p := by have := (abs_le.mp (bound p)).1; have := none p; omega
    have lt : 0<(∑ p, (c p:ℚ)*m p) := by
      apply Finset.sum_pos'
      · exact fun p _ => mul_nonneg (by exact_mod_cast nonneg p) (pos p).le
      · refine ⟨u,mem_univ _,mul_pos ?_ (pos _)⟩
        exact_mod_cast lt_of_le_of_ne (nonneg u) (Ne.symm nonzero)
    linarith

theorem cancellation_iff {n : ℕ} (E neg : Edges n) :
    (∃ w : Matrix (Fin n) (Fin n) ℚ, (∀ i j, 0<w i j) ∧ total E (signed neg w)=0) ↔
    (¬ ∃ p, Feasible E p) ∨ Mixed E neg := by
  constructor
  · rintro ⟨w,pos,zero⟩
    rw [expansion] at zero
    rcases signs_of_zero _ (unit_bound E neg) _ (fun p => Finset.prod_pos (fun j _ => pos (p j) j)) zero with none|both
    · left
      rintro ex
      obtain ⟨σ,ok⟩ := (decision E).mp ex
      exact (supported_iff E neg σ).mpr ok (none σ)
    · exact Or.inr both
  · rintro (empty|both)
    · refine ⟨fun _ _ => 1,fun _ _ => zero_lt_one,?_⟩
      rw [expansion E neg (fun _ _ => 1)]
      apply Finset.sum_eq_zero
      intro p _
      have no : ¬ Supported E p := fun h => empty ((decision E).mpr ⟨p,h⟩)
      have zero : coefficient E neg p=0 := Classical.byContradiction fun h => no ((supported_iff ..).mp h)
      simp [zero]
    · obtain ⟨w,box,h⟩ := integer_witness E neg both
      exact ⟨fun i j => (w i j:ℚ),fun i j => by change 0 < (w i j : ℚ); exact_mod_cast (box i j).1,h⟩

end D5.S3.Geometry.AngularReadouts.ExactOneSignedCancellation
