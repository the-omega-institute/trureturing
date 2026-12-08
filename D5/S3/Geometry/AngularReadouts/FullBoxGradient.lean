/- GID: D5/S3/Geometry/AngularReadouts/FullBoxGradient
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/FullBoxGradient
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On a complete box, five orbit sums with constant partials in six selected matrix entries cannot yield the generic permanent over the rationals. -/
import D5.S3.Geometry.AngularReadouts.FullBoxResidues
import D5.S3.Geometry.AngularReadouts.SaturatedWindowObstruction
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace D5.S3.Geometry.AngularReadouts.FullBoxGradient
open SharedSlotPermanentBarrier SaturatedSlotMultiplicity MvPolynomial
open FullBoxResidues IntervalTape IntervalSlotReader FreeSlotPolynomial
set_option autoImplicit false
open scoped Classical
variable {n : ℕ}
abbrev Poly (n : ℕ) := MvPolynomial (Cell n) ℚ

noncomputable def partialSum (S : Finset (Equiv.Perm (Fin n))) : Poly n :=
  ∑ π ∈ S, monomial (matching π) 1

/-- An accepted matching with one cell removed singles out its derivative,
    even after some permutations have been deleted. -/
theorem separator (S : Finset (Equiv.Perm (Fin n))) (u : Cell n) (π : Equiv.Perm (Fin n))
    (keep : π∈S) (contains : π u.2=u.1) : ∃ tail : Cell n →₀ ℕ, ∀ v,
    (pderiv v (partialSum S)).coeff tail = if v=u then 1 else 0 := by
  classical
  have one : matching π u=1 := by simpa only [contains,ite_true] using (entry π u.2 u.1)
  let tail := matching π-Finsupp.single u 1
  have le : Finsupp.single u 1 ≤ matching π := Finsupp.single_le_iff.mpr one.ge
  have add : tail+Finsupp.single u 1=matching π := tsub_add_cancel_of_le le
  have zero : tail u=0 := by simp [tail,one]
  refine ⟨tail,fun v => ?_⟩
  rw [coeff_pderiv]
  by_cases eq : v=u
  · subst v; simp [add,zero,partialSum,coeff_monomial,matching_injective.eq_iff,keep]
  · have off (σ : Equiv.Perm (Fin n)) : matching σ≠tail+Finsupp.single v 1 := by
      intro same
      exact eq ((SaturatedWindowObstruction.same_cell _ _ tail π σ
        ((add_comm ..).trans add) ((add_comm ..).trans same.symm)).symm)
    simp [partialSum,coeff_monomial,off,eq]

theorem partial_independent {I : Type} [Fintype I] (cell : I ↪ Cell n)
    (S : Finset (Equiv.Perm (Fin n))) (cover : ∀ i, ∃ π∈S, π (cell i).2=(cell i).1) :
    LinearIndependent ℚ (fun i => pderiv (cell i) (partialSum S)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g relation i
  obtain ⟨π,keep,hit⟩ := cover i
  obtain ⟨m,isolates⟩ := separator S (cell i) π keep hit
  have coefficient := congrArg (fun p : Poly n => p.coeff m) relation
  simpa [coeff_sum,coeff_smul,isolates,cell.injective.eq_iff] using coefficient

theorem independent {I : Type} [Fintype I] (cell : I ↪ Cell n) :
    LinearIndependent ℚ (fun i => pderiv (cell i) (Statement.perm ℚ n)) := by
  rw [permanent_sum]
  exact partial_independent cell Finset.univ (fun i => ⟨Equiv.swap (cell i).2 (cell i).1,
    Finset.mem_univ _,Equiv.swap_apply_left ..⟩)

private theorem apply_sum {I : Type} (s : Finset I) (g : I → ℚ) (cell : I → Cell n) (p : Poly n) :
    (∑ i ∈ s, g i • pderiv (cell i)) p=∑ i ∈ s, g i • pderiv (cell i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih => simp [h,Derivation.smul_apply,ih]

theorem annihilator {I J : Type} [Fintype I] [Fintype J] (cell : I ↪ Cell n)
    (large : Fintype.card J < Fintype.card I) (target : Poly n)
    (indep : LinearIndependent ℚ (fun i => pderiv (cell i) target)) (forms : J → Poly n)
    (constant : ∀ i j, ∃ a : ℚ, pderiv (cell i) (forms j)=C a) :
    ∃ D : Derivation ℚ (Poly n) (Poly n), (∀ j, D (forms j)=0) ∧ D target≠0 := by
  classical
  choose a constant using constant
  have dep : ¬LinearIndependent ℚ a := by
    intro lin
    have bound := lin.fintype_card_le_finrank
    rw [Module.finrank_pi] at bound
    omega
  obtain ⟨g,rel,i,nonzero⟩ := Fintype.not_linearIndependent_iff.mp dep
  let D : Derivation ℚ (Poly n) (Poly n) := ∑ i, g i • pderiv (cell i)
  have kill (j) : D (forms j)=0 := by
    have val := congrFun rel j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at val
    change (∑ i, g i • pderiv (cell i)) (forms j)=0
    rw [apply_sum]
    simp only [constant,smul_eq_C_mul,←map_mul,←map_sum,val,map_zero]
  refine ⟨D,kill,fun zero => nonzero (Fintype.linearIndependent_iff.mp indep g ?_ i)⟩
  change (∑ i, g i • pderiv (cell i)) _=0 at zero
  rwa [apply_sum] at zero

private theorem product_zero {J : Type} (D : Derivation ℚ (Poly n) (Poly n))
    (s : Finset J) (term : J → Poly n) (zero : ∀ i ∈ s, D (term i)=0) :
    D (∏ i ∈ s, term i)=0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s h ih =>
    rw [Finset.prod_insert h,Derivation.leibniz,zero x (by simp),ih (fun i hi => zero i (by simp [hi]))]
    simp

theorem window_zero (D : Derivation ℚ (Poly n) (Poly n)) (T : ℕ) (ws : List Window)
    (forms : Fin 5 → Poly n) (kill : ∀ j, D (forms j)=0) : D (windowSum T ws forms)=0 := by
  classical
  unfold windowSum
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro u _
  split
  · exact product_zero D _ _ (fun j _ => kill _)
  · exact map_zero D

/-- Coefficients may have either sign. The other matrix entries can enter
    the five generators with arbitrary degrees. -/
theorem window_obstruction {I : Type} [Fintype I] (cell : I ↪ Cell n) (large : 5<Fintype.card I)
    (target : Poly n) (indep : LinearIndependent ℚ (fun i => pderiv (cell i) target))
    (T : ℕ) (ws : List Window) (forms : Fin 5 → Poly n) (a : I → Fin 5 → ℚ)
    (constant : ∀ i j, pderiv (cell i) (forms j)=C (a i j)) :
    windowSum T ws forms≠target := by
  classical
  obtain ⟨D,kill,nonzero⟩ := annihilator cell (by simpa using large : Fintype.card (Fin 5)<_)
    target indep forms (fun i j => ⟨a i j,constant i j⟩)
  intro equal
  exact nonzero (equal ▸ window_zero D T ws forms kill)

theorem complete {I : Type} [Fintype I] (cell : I ↪ Cell n) (large : 5<Fintype.card I)
    (target : Poly n) (indep : LinearIndependent ℚ (fun i => pderiv (cell i) target))
    (T : ℕ) (ws : List Window) (weights : Name → Poly n)
    (constant : ∀ i s, ∃ a : ℚ, pderiv (cell i) (weights s)=C a) :
    (∑ gs : Fin T → Gate, if SlotCompletion.tests (List.ofFn gs) ws then
      ∏ j, weights (name (slot (gs j))) else 0)≠target := by
  classical
  rw [group]
  choose a ha using constant
  apply window_obstruction cell large target indep _ _ _ (fun i j => ∑ s, if gap s=j then a i s else 0)
  intro i j
  simp only [aggregate,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  split <;> simp [ha]

/-- Deleting tapes over a small slot alphabet adds only those slot weights
    to the five linear forms on which the surviving polynomial depends. -/
theorem truncated {I : Type} [Fintype I] (cell : I ↪ Cell n) (K : Finset Name)
    (large : 5+K.card < Fintype.card I) (target : Poly n)
    (indep : LinearIndependent ℚ (fun i => pderiv (cell i) target))
    (T : ℕ) (ws : List Window) (weights : Name → Poly n) (keep : (Fin T → Gate) → Prop)
    (outside : ∀ gs, ¬keep gs → ∀ j, name (slot (gs j))∈K)
    (constant : ∀ i s, ∃ a : ℚ, pderiv (cell i) (weights s)=C a) :
    (∑ gs : Fin T → Gate, if keep gs ∧ SlotCompletion.tests (List.ofFn gs) ws then
      ∏ j, weights (name (slot (gs j))) else 0)≠target := by
  classical
  let forms : Fin 5 ⊕ ↥K → Poly n := Sum.elim (aggregate weights) (fun s => weights s.val)
  have linear (i : I) (j) : ∃ a : ℚ, pderiv (cell i) (forms j)=C a := by
    cases j with
    | inr s => exact constant i s
    | inl j =>
      choose a ha using constant i
      refine ⟨∑ s, if gap s=j then a s else 0,?_⟩
      change pderiv _ (aggregate weights j)=_
      simp only [aggregate,map_sum]
      apply Finset.sum_congr rfl
      intro s _
      split <;> simp [ha]
  obtain ⟨D,kill,nonzero⟩ := annihilator cell (by simpa using large : Fintype.card (Fin 5 ⊕ ↥K)<_)
    target indep forms linear
  have full := window_zero D T ws (aggregate weights) (fun j => kill (.inl j))
  rw [←group] at full
  intro eq
  apply nonzero
  rw [←eq,map_sum]
  rw [map_sum] at full
  refine Eq.trans (Finset.sum_congr rfl fun gs _ => ?_) full
  by_cases use : keep gs
  · simp [use]
  · by_cases pass : SlotCompletion.tests (List.ofFn gs) ws
    · simp only [use,false_and,ite_false,pass,ite_true,map_zero]
      exact (product_zero D _ _ (fun j _ => kill (.inr ⟨_,outside gs use j⟩))).symm
    · simp [pass]

end D5.S3.Geometry.AngularReadouts.FullBoxGradient
