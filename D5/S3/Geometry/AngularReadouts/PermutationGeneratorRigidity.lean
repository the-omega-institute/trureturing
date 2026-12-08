/- GID: D5/S3/Geometry/AngularReadouts/PermutationGeneratorRigidity
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PermutationGeneratorRigidity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: At equality in the quadratic permanent generator bound each generator is exactly one matrix coordinate of exponent one, in a bijection with all cells. -/
import D5.S3.Geometry.AngularReadouts.SlotPaletteProjection

namespace D5.S3.Geometry.AngularReadouts.PermutationGeneratorRigidity
open PermutationGeneratorCount SharedSlotPermanentBarrier SlotPaletteProjection
open MvPolynomial IntervalSlotReader FreeSlotPolynomial RunCoefficientWitness
set_option autoImplicit false
open scoped Classical
variable {n v t : ℕ} {I : Type} [Fintype I]

private theorem strict (g : (Fin n × Fin n) →₀ ℕ) (large : 4≤n) (many : (cols g).card≠1) :
    score g < (n-1).factorial := by
  let k := (cols g).card
  have le : k≤n := by simpa [k] using Finset.card_le_univ (cols g)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left k (completions g))
  change k*(n-k).factorial < (n-1).factorial
  have step : (n-1).factorial=(n-1)*(n-2).factorial := by
    conv_lhs => rw [show n-1=n-2+1 by omega,Nat.factorial_succ]
    rw [show n-2+1=n-1 by omega]
  have two : 2≤(n-2).factorial := Nat.one_lt_factorial.mpr (by omega)
  have product := Nat.mul_le_mul_left (n-1) two
  by_cases full : k=n
  · simp only [full,Nat.sub_self,Nat.factorial_zero,mul_one,step]; omega
  by_cases almost : k=n-1
  · rw [almost,show n-(n-1)=1 by omega,Nat.factorial_one,mul_one,step]
    omega
  by_cases zero : k=0
  · simp [zero,Nat.factorial_pos]
  have small : 2≤k := by change k≠1 at many; omega
  rw [step]
  exact (Nat.mul_lt_mul_of_pos_right (show k < n-1 by omega) (Nat.factorial_pos _)).trans_le
    (Nat.mul_le_mul_left _ (Nat.factorial_le (by omega)))

private theorem unit_cols (g : I → (Fin n × Fin n) →₀ ℕ) (large : 4≤n)
    (gen : Generates g) (size : Fintype.card I=n*n) (s : I) : (cols (g s)).card=1 := by
  classical
  by_contra bad
  have loss := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => capacity (g i) large)
    ⟨s,Finset.mem_univ _,strict _ large bad⟩
  have impossible := (coverage g gen).trans_lt loss
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,size] at impossible
  have fac : n.factorial=n*(n-1).factorial := by
    conv_lhs => rw [show n=n-1+1 by omega,Nat.factorial_succ]
    rw [Nat.sub_add_cancel (by omega : 1≤n)]
  rw [fac] at impossible
  nlinarith only [impossible]

private theorem all_cells (g : I → (Fin n × Fin n) →₀ ℕ) (large : 4≤n)
    (gen : Generates g) (size : Fintype.card I=n*n) (u : Fin n × Fin n) :
    ∃ s, g s=Finsupp.single u 1 := by
  classical
  obtain ⟨i,j⟩ := u
  let π := Equiv.swap j i
  have atCell : π j=i := Equiv.swap_apply_left ..
  obtain ⟨h,eq⟩ := gen π
  have one := eq (i,j)
  rw [entry,ite_eq_left atCell] at one
  obtain ⟨s,_,nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [← one]; decide)
  have used : 0<h s := Nat.pos_of_ne_zero fun z => nz (by simp [z])
  have hit : 0<g s (i,j) := Nat.pos_of_ne_zero fun z => nz (by simp [z])
  have small (a b : Fin n) : g s (a,b) ≤ matching π (a,b) := by
    rw [eq]
    exact (Nat.le_mul_of_pos_left _ used).trans
      (Finset.single_le_sum (f := fun x => h x*g x (a,b)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s))
  obtain ⟨col,unique⟩ := Finset.card_eq_one.mp (unit_cols g large gen size s)
  have colEq : j=col := by
    have hj : j ∈ cols (g s) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hit⟩
    simpa [unique] using hj
  refine ⟨s,?_⟩
  ext ⟨a,b⟩
  by_cases same : (i,j)=(a,b)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    have bound := small i j
    simpa only [Finsupp.single_eq_same] using (show g s (i,j)=1 by rw [entry,ite_eq_left atCell] at bound; omega)
  · rw [Finsupp.single_apply,ite_eq_right same]
    by_contra nonzero
    have hb : b ∈ cols (g s) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,Nat.pos_of_ne_zero nonzero⟩
    have bj : b=j := (show b=col by simpa [unique] using hb).trans colEq.symm
    subst b
    have ai : i≠a := fun e => same (Prod.ext e rfl)
    have bound := small a j
    simp [entry,atCell,ai,nonzero] at bound

theorem bijection (g : I → (Fin n × Fin n) →₀ ℕ) (large : 4≤n)
    (gen : Generates g) (size : Fintype.card I=n*n) :
    ∃ f : I ≃ (Fin n × Fin n), ∀ s, g s=Finsupp.single (f s) 1 := by
  classical
  choose pick hp using all_cells g large gen size
  have inj : Function.Injective pick := by
    intro x y eq
    by_contra ne
    have same := (hp x).symm.trans ((congrArg g eq).trans (hp y))
    have atX := DFunLike.congr_fun same x
    simp [Ne.symm ne] at atX
  let f := Equiv.ofBijective pick ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj,by simp [size]⟩)
  exact ⟨f.symm,fun s => (congrArg g (f.apply_symm_apply s)).symm.trans (hp (f.symm s))⟩

/-- For a projected slot table attaining 36t=n², every table/slot pair yields
    the exponent of its own single target variable. -/
theorem saturated_tables (p : MvPolynomial (Fin v) ℚ) (rows : Fin t → Slot → Entry v)
    (uses : generated p (fun s : Fin t × Name => (rows s.1 (readName s.2)).2))
    (e : Fin v → (Fin n × Fin n) →₀ ℕ) (q : Fin v → ℚ) (large : 4≤n) (sat : 36*t=n*n)
    (eq : aeval (fun i => monomial (e i) (q i)) p=Statement.perm ℚ n) :
    ∃ f : (Fin t × Name) ≃ (Fin n × Fin n), ∀ s,
      projected (fun u : Fin t × Name => (rows u.1 (readName u.2)).2) e s=Finsupp.single (f s) 1 := by
  exact bijection _ large (projection_generates p _ uses e q eq)
    (by simpa only [Fintype.card_prod,Fintype.card_fin,names,Nat.mul_comm t] using sat)

end D5.S3.Geometry.AngularReadouts.PermutationGeneratorRigidity
