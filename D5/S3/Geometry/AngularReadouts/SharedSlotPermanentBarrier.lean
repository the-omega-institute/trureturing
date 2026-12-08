/- GID: D5/S3/Geometry/AngularReadouts/SharedSlotPermanentBarrier
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SharedSlotPermanentBarrier
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Even rational monomial substitutions cannot project a degree-D shared slot box to the generic n by n permanent when n! exceeds (D+1)^36. -/
import D5.S3.Geometry.AngularReadouts.SharedSlotBoxVP

namespace D5.S3.Geometry.AngularReadouts.SharedSlotPermanentBarrier
open MvPolynomial BoxCoefficientTickets IntervalSlotReader IntervalTape RunCoefficientWitness
set_option autoImplicit false
variable {ι τ : Type} {v n : ℕ}

private theorem prod_terms (s : Finset ι) (e : ι → τ →₀ ℕ) (q : ι → ℚ) :
    ∏ i ∈ s, monomial (e i) (q i) = monomial (∑ i ∈ s, e i) (∏ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi,ih,monomial_mul_monomial]

/-- Includes variables identified with each other, rational constants, and zero. -/
noncomputable def dest (e : Fin v → τ →₀ ℕ) (m : Fin v →₀ ℕ) := ∑ i, m i • e i

theorem substituted_term (e : Fin v → τ →₀ ℕ) (q : Fin v → ℚ) (m : Fin v →₀ ℕ) (a : ℚ) :
    aeval (fun i => monomial (e i) (q i)) (monomial m a)=
      monomial (dest e m) (a*∏ i, (q i)^(m i)) := by
  classical
  rw [aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [monomial_pow,prod_terms]
  change C a * monomial (dest e m) _=_
  rw [← monomial_zero',monomial_mul_monomial,zero_add]

open scoped Classical in
theorem projected_support [DecidableEq τ] (p : MvPolynomial (Fin v) ℚ) (e : Fin v → τ →₀ ℕ) (q : Fin v → ℚ) :
    (aeval (fun i => monomial (e i) (q i)) p).support ⊆ p.support.image (dest e) := by
  classical
  let sub : MvPolynomial (Fin v) ℚ →ₐ[ℚ] MvPolynomial τ ℚ := aeval (fun i => monomial (e i) (q i))
  intro m hm
  have ne := mem_support_iff.mp hm
  rw [p.as_sum] at ne
  rw [map_sum,coeff_sum] at ne
  obtain ⟨d,hd,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  rw [show sub (monomial d (p.coeff d))=_ from substituted_term e q d (p.coeff d),coeff_monomial] at h
  split at h
  · exact Finset.mem_image.mpr ⟨d,hd,by assumption⟩
  · contradiction

theorem projected_card (p : MvPolynomial (Fin v) ℚ) (e : Fin v → τ →₀ ℕ) (q : Fin v → ℚ) :
    (aeval (fun i => monomial (e i) (q i)) p).support.card≤p.support.card := by
  classical
  have cover := projected_support p e q
  exact (Finset.card_le_card cover).trans Finset.card_image_le

noncomputable def matching (π : Equiv.Perm (Fin n)) : (Fin n × Fin n) →₀ ℕ :=
  ∑ i, Finsupp.single (π i,i) 1

theorem entry (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    matching π (j,i) = if π i=j then 1 else 0 := by
  classical
  simp only [matching,Finsupp.finsetSum_apply,Finsupp.single_apply,Prod.mk.injEq]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ ne; simp [ne]
  · simp

private theorem matching_injective : Function.Injective (@matching n) := by
  intro a b eq
  apply Equiv.ext
  intro i
  have h := congrArg (fun m : (Fin n × Fin n) →₀ ℕ => m (a i,i)) eq
  exact (show b i=a i by simpa [entry] using h).symm

theorem permanent_sum (n : ℕ) :
    Statement.perm ℚ n=∑ π : Equiv.Perm (Fin n), monomial (matching π) 1 := by
  classical
  have prod (π : Equiv.Perm (Fin n)) :
      (∏ i, X (π i,i) : MvPolynomial (Fin n × Fin n) ℚ)=monomial (matching π) 1 := by
    simpa [matching,X] using prod_terms Finset.univ (fun i => Finsupp.single (π i,i) 1) (fun _ => (1 : ℚ))
  simp only [Statement.perm,prod]

theorem matching_coeff (π : Equiv.Perm (Fin n)) : (Statement.perm ℚ n).coeff (matching π)=1 := by
  classical
  simp [permanent_sum,coeff_monomial,matching_injective.eq_iff]

theorem permanent_support (n : ℕ) : (Statement.perm ℚ n).support=Finset.univ.image matching := by
  classical
  ext m
  simp only [mem_support_iff,permanent_sum,coeff_sum,coeff_monomial]
  constructor
  · intro h
    obtain ⟨π,hπ,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    by_cases eq : matching π=m
    · exact Finset.mem_image.mpr ⟨π,hπ,eq⟩
    · simp [eq] at h
  · intro h
    obtain ⟨π,_,rfl⟩ := Finset.mem_image.mp h
    simp [matching_injective.eq_iff]

theorem permanent_card (n : ℕ) : (Statement.perm ℚ n).support.card=n.factorial := by
  classical
  rw [permanent_support,Finset.card_image_of_injective _ matching_injective,Finset.card_univ,Fintype.card_perm,Fintype.card_fin]

theorem obstruction (cap depth : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (D : ℕ) (degrees : (polynomial cap depth c ws row).totalDegree≤D)
    (e : Fin v → (Fin n × Fin n) →₀ ℕ) (q : Fin v → ℚ) (large : (D+1)^36<n.factorial) :
    aeval (fun i => monomial (e i) (q i)) (polynomial cap depth c ws row)≠Statement.perm ℚ n := by
  intro eq
  have bound := (projected_card (polynomial cap depth c ws row) e q).trans
    (SharedSlotBoxSupport.support_bound cap depth c ws row D degrees)
  rw [eq,permanent_card] at bound
  omega

private theorem factorial_gap (A d N : ℕ) : ∃ n≥N, A*(n+1)^d<n.factorial := by
  let m := A*2^d+d+N+1
  refine ⟨m+m,by dsimp [m]; omega,?_⟩
  have big := Nat.factorial_mul_pow_le_factorial (m := m) (n := m)
  have one : 1 ≤ Nat.factorial m := Nat.factorial_pos m
  have base := Nat.pow_le_pow_left (show m+m+1≤2*(m+1) by omega) d
  rw [mul_pow] at base
  have a : A*2^d < m+1 := by dsimp [m]; omega
  have dsmall : d+1 ≤ m := by dsimp [m]; omega
  calc
    A*(m+m+1)^d ≤ A*(2^d*(m+1)^d) := Nat.mul_le_mul_left _ base
    _ = (A*2^d)*(m+1)^d := by ring
    _ < (m+1)*(m+1)^d := Nat.mul_lt_mul_of_pos_right a (by positivity)
    _ = (m+1)^(d+1) := by rw [pow_succ']
    _ ≤ (m+1)^m := Nat.pow_le_pow_right (by omega) dsmall
    _ ≤ m.factorial*(m+1)^m := by simpa using Nat.mul_le_mul_right ((m+1)^m) one
    _ ≤ _ := big

/-- At arbitrarily large orders a polynomial envelope on the source degree
    contradicts the support required by the target, even after polynomial reindexing
    whenever the reindexed degrees satisfy that envelope. -/
theorem orders (C k N : ℕ) : ∃ n≥N, (C*(n+1)^k+1)^36<n.factorial := by
  obtain ⟨n,large,h⟩ := factorial_gap ((C+1)^36) (k*36) N
  refine ⟨n,large,lt_of_le_of_lt ?_ h⟩
  have pos : 0<(n+1)^k := by positivity
  have le : C*(n+1)^k+1≤(C+1)*(n+1)^k := by rw [Nat.add_mul,one_mul]; omega
  simpa only [mul_pow,← pow_mul] using Nat.pow_le_pow_left le 36

end D5.S3.Geometry.AngularReadouts.SharedSlotPermanentBarrier
