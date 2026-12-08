/- GID: D5/S3/Geometry/AngularReadouts/PermutationGeneratorCount
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PermutationGeneratorCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Generating the exponent matrices of every permutation by nonnegative integer combinations requires at least n squared generators for n at least four. -/
import D5.S3.Geometry.AngularReadouts.SharedSlotPermanentBarrier

namespace D5.S3.Geometry.AngularReadouts.PermutationGeneratorCount
open SharedSlotPermanentBarrier
set_option autoImplicit false
open scoped Classical
variable {n : ℕ} {I : Type} [Fintype I]

/-- Columns touched by an exponent generator. -/
noncomputable def cols (g : (Fin n × Fin n) →₀ ℕ) :=
  Finset.univ.filter (fun j => ∃ i, 0<g (i,j))

def fits (g : (Fin n × Fin n) →₀ ℕ) (π : Equiv.Perm (Fin n)) :=
  ∀ i j, 0<g (i,j) → π j=i

/-- Fixing a partial matching on k columns leaves at most (n-k)! permutations. -/
theorem completions (g : (Fin n × Fin n) →₀ ℕ) :
    (Finset.univ.filter (fits g)).card≤(n-(cols g).card).factorial := by
  classical
  let S := cols g
  let T := Finset.univ.filter (fits g)
  by_cases empty : T=∅
  · simp [T] at empty; simp [empty]
  obtain ⟨base,mem⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have baseOk : fits g base := (Finset.mem_filter.mp mem).2
  have agrees (π : T) (j : Fin n) (hj : j∈S) : π.val j=base j := by
    obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hj).2
    exact ((Finset.mem_filter.mp π.property).2 i j hi).trans (baseOk i j hi).symm
  let rel (π : T) := π.val.trans base.symm
  have fixed (π : T) (j : Fin n) (hj : j∈S) : rel π j=j := by simp [rel,agrees π j hj]
  have stable (π : T) (j : Fin n) : rel π j ∉ S ↔ j ∉ S := by
    constructor
    · intro h hj; exact h (by simpa only [fixed π j hj] using hj)
    · intro h hj
      have eq := (rel π).injective (fixed π (rel π j) hj)
      exact h (eq ▸ hj)
  let restrict (π : T) : Equiv.Perm {j : Fin n // j∉S} :=
    (rel π).subtypeEquiv (fun j => (stable π j).symm)
  have inj : Function.Injective restrict := by
    intro a b hab
    apply Subtype.ext
    apply Equiv.ext
    intro j
    by_cases hj : j∈S
    · exact (agrees a j hj).trans (agrees b j hj).symm
    · have eq := congrArg (fun e : Equiv.Perm {j : Fin n // j∉S} => (e ⟨j,hj⟩).val) hab
      exact base.symm.injective eq
  have bound := Fintype.card_le_of_injective restrict inj
  simpa only [Fintype.card_coe,Fintype.card_perm,Fintype.card_subtype_compl,Fintype.card_fin] using bound

theorem capacity (g : (Fin n × Fin n) →₀ ℕ) (large : 4≤n) :
    (cols g).card*(Finset.univ.filter (fits g)).card≤(n-1).factorial := by
  let k := (cols g).card
  have le : k≤n := by simpa [k] using Finset.card_le_univ (cols g)
  apply (Nat.mul_le_mul_left k (completions g)).trans
  change k*(n-k).factorial≤(n-1).factorial
  by_cases zero : k=0
  · simp [zero]
  by_cases unit : k=1
  · simp [unit]
  by_cases full : k=n
  · simp only [full,Nat.sub_self,Nat.factorial_zero,mul_one]
    have h := Nat.lt_factorial_self (n := n-1) (by omega)
    omega
  have up := Nat.mul_le_mul (show k≤n-1 by omega)
    (Nat.factorial_le (show n-k≤n-2 by omega))
  simpa only [show n-1=(n-2)+1 by omega,Nat.factorial_succ] using up

noncomputable def score (g : (Fin n × Fin n) →₀ ℕ) :=
  (cols g).card*(Finset.univ.filter (fits g)).card

def Generates (g : I → (Fin n × Fin n) →₀ ℕ) :=
  ∀ π : Equiv.Perm (Fin n), ∃ h : I → ℕ, ∀ u, matching π u=∑ s, h s*g s u

theorem coverage (g : I → (Fin n × Fin n) →₀ ℕ) (generate : Generates g) :
    n.factorial*n≤∑ s, score (g s) := by
  classical
  let served (π : Equiv.Perm (Fin n)) (s : I) := if fits (g s) π then cols (g s) else ∅
  have all (π : Equiv.Perm (Fin n)) : Finset.univ ⊆ Finset.univ.biUnion (served π) := by
    intro j _
    obtain ⟨h,total⟩ := generate π
    have sum := total (π j,j)
    rw [entry,ite_eq_left rfl] at sum
    obtain ⟨s,_,nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [← sum]; decide)
    have used : h s ≠ 0 := fun z => nz (by simp [z])
    have cell : g s (π j,j) ≠ 0 := fun z => nz (by simp [z])
    have valid : fits (g s) π := by
      intro i l hit
      have part := Finset.single_le_sum (f := fun a => h a*g a (i,l)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
      rw [← total,entry] at part
      by_contra ne
      simp only [ite_eq_right ne] at part
      exact (Nat.not_lt_of_ge part) (Nat.mul_pos (Nat.pos_of_ne_zero used) hit)
    refine Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,?_⟩
    simp only [served,ite_eq_left valid,cols,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨π j,Nat.pos_of_ne_zero cell⟩
  have per (π : Equiv.Perm (Fin n)) : n≤∑ s, (served π s).card := by
    simpa only [Finset.card_univ,Fintype.card_fin] using ((Finset.card_le_card (all π)).trans Finset.card_biUnion_le)
  have bank (s : I) : (∑ π, (served π s).card)=score (g s) := by
    have eq : (∑ π, (served π s).card)=(Finset.univ.filter (fits (g s))).card*(cols (g s)).card := by
      rw [← Finset.sum_const_nat (m := (cols (g s)).card) (s := Finset.univ.filter (fits (g s))) (f := fun _ => (cols (g s)).card) (by simp),Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro π _
      by_cases ok : fits (g s) π <;> simp [served,ok]
    rw [eq,Nat.mul_comm,score]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun π _ => per π)
  rw [Finset.sum_comm] at total
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin,bank] at total
  exact total

/-- Every positive entry of a matching must be covered by a compatible
    generator. One generator covers at most (n-1)! incidences. -/
theorem lower (g : I → (Fin n × Fin n) →₀ ℕ) (large : 4≤n) (generate : Generates g) :
    n*n≤Fintype.card I := by
  classical
  have bound := (coverage g generate).trans (Finset.sum_le_sum (fun s _ => capacity (g s) large))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at bound
  have fac : n.factorial=n*(n-1).factorial := by
    conv_lhs => rw [show n=n-1+1 by omega,Nat.factorial_succ]
    rw [Nat.sub_add_cancel (by omega : 1≤n)]
  change n.factorial*n≤Fintype.card I*(n-1).factorial at bound
  rw [fac,show n*(n-1).factorial*n=n*n*(n-1).factorial by ring] at bound
  exact Nat.le_of_mul_le_mul_right bound (Nat.factorial_pos _)

end D5.S3.Geometry.AngularReadouts.PermutationGeneratorCount
