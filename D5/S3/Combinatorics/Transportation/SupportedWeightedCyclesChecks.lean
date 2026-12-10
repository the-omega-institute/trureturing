import D5.S3.Combinatorics.Transportation.SupportedWeightedCycles
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.PUnit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open D5.S3.Combinatorics.Transportation.SupportedWeightedCycles
open scoped BigOperators
noncomputable section
universe u v w
variable {U : Type u} {V : Type v} {G : Type w}
variable [Fintype U] [Fintype V]
variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
open Classical in
private def Result (E : U → V → Prop) (M N : Table U V G) : Prop :=
    ∃ (n : ℕ) (X : Fin (n+1) → Table U V G),
      n ≤ (disagreements M N).card ∧ X 0 = M ∧ X (Fin.last n) = N ∧
      (∀ i, Feasible E N (X i)) ∧
      (∀ i : Fin n, CycleMove E (X i.castSucc) (X i.succ) ∧
        Toward N (X i.castSucc) (X i.succ)) ∧
      (∀ u v, (M u v ≤ N u v → Monotone (fun i => X i u v)) ∧
        (N u v ≤ M u v → Antitone (fun i => X i u v))) ∧
      (M = N → n = 0)

example (E : U → V → Prop) (M N : Table U V G)
    (hM : Feasible E N M) (hN : Feasible E N N) : Result E M N :=
  bounded_conformal_chain E M N hM hN

example {A : Type u} {B : Type v} {H : Type w} [Finite A] [Finite B]
    [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H] :
    letI := Fintype.ofFinite A
    letI := Fintype.ofFinite B
    ∀ (E : A → B → Prop) (M N : A → B → H),
      Feasible E N M → Feasible E N N → Result E M N := by
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite B
  exact fun E M N hM hN => bounded_conformal_chain E M N hM hN

private def IM : Fin 2 → Fin 2 → ℤ := ![![3,0],![0,3]]
private def IN : Fin 2 → Fin 2 → ℤ := ![![0,3],![3,0]]
example : Result (fun _ _ => True) IM IN := by
  apply bounded_conformal_chain
  · refine ⟨?_,fun _ _ h => False.elim (h trivial),?_,?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [IM]
    · intro i; fin_cases i <;> norm_num [IM,IN,Fin.sum_univ_two]
    · intro j; fin_cases j <;> norm_num [IM,IN,Fin.sum_univ_two]
  · refine ⟨?_,fun _ _ h => False.elim (h trivial),fun _ => rfl,fun _ => rfl⟩
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [IN]

private def QE (u : Fin 2) (v : Fin 3) : Prop := u = 1 ∨ v ≠ 2
private def QM : Fin 2 → Fin 3 → ℚ := ![![2,0,0],![0,2,3/2]]
private def QN : Fin 2 → Fin 3 → ℚ := ![![1/2,3/2,0],![3/2,1/2,3/2]]
example : Result QE QM QN := by
  apply bounded_conformal_chain
  · refine ⟨?_,?_,?_,?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [QM]
    · intro i j; fin_cases i <;> fin_cases j <;> simp [QE,QM]
    · intro i; fin_cases i <;> norm_num [QM,QN,Fin.sum_univ_three]
    · intro j; fin_cases j <;> norm_num [QM,QN,Fin.sum_univ_two]
  · refine ⟨?_,?_,fun _ => rfl,fun _ => rfl⟩
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [QN]
    · intro i j; fin_cases i <;> fin_cases j <;> simp [QE,QN]

example (E : U → V → Prop) (M N : U → V → ℝ)
    (hM : Feasible E N M) (hN : Feasible E N N) : Result E M N :=
  bounded_conformal_chain E M N hM hN

example (E : U → V → Prop) (M N : U → V → (ℤ ×ₗ ℤ))
    (hM : Feasible E N M) (hN : Feasible E N N) : Result E M N :=
  bounded_conformal_chain E M N hM hN

example (E : U → V → Prop) (M N : U → V → PUnit)
    (hM : Feasible E N M) (hN : Feasible E N N) : Result E M N :=
  bounded_conformal_chain E M N hM hN

example (E : U → V → Prop) (M : U → V → G) (hM : Feasible E M M) :
    ∃ X : Fin 1 → (U → V → G), X 0 = M ∧ ∀ i, Feasible E M (X i) := by
  obtain ⟨n,X,_,h₀,_,hF,_,_,hz⟩ := bounded_conformal_chain E M M hM hM
  have hn := hz rfl
  subst n
  exact ⟨X,h₀,hF⟩

example (E : PEmpty → V → Prop) (M N : PEmpty → V → G) : Result E M N := by
  apply bounded_conformal_chain
  · exact ⟨fun u => u.elim,fun u => u.elim,fun u => u.elim,by simp⟩
  · exact ⟨fun u => u.elim,fun u => u.elim,fun u => u.elim,fun _ => rfl⟩

example (E : U → PEmpty → Prop) (M N : U → PEmpty → G) : Result E M N := by
  apply bounded_conformal_chain
  · exact ⟨fun _ v => v.elim,fun _ v => v.elim,by simp,fun v => v.elim⟩
  · exact ⟨fun _ v => v.elim,fun _ v => v.elim,fun _ => rfl,fun v => v.elim⟩

example : Result (fun _ _ : Fin 2 => False) (fun _ _ => (0 : ℤ)) (fun _ _ => 0) := by
  apply bounded_conformal_chain <;> simp [Feasible]

#print axioms D5.S3.Combinatorics.Transportation.SupportedWeightedCycles.correcting_step
#print axioms D5.S3.Combinatorics.Transportation.SupportedWeightedCycles.bounded_conformal_chain

example : IM ≠ IN := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [IM,IN] at h00

example : QM ≠ QN := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [QM,QN] at h00

private def LM : Fin 2 → Fin 2 → (ℤ ×ₗ ℤ) :=
  ![![toLex (1,1),toLex (1,0)],![toLex (1,0),toLex (1,1)]]
private def LN : Fin 2 → Fin 2 → (ℤ ×ₗ ℤ) :=
  ![![toLex (1,0),toLex (1,1)],![toLex (1,1),toLex (1,0)]]
example : Result (fun _ _ => True) LM LN := by
  apply bounded_conformal_chain <;> unfold Feasible <;> decide
example : LM ≠ LN := by decide

example (E : U → V → Prop) (M N : U → V → G)
    (hM : ∀ u v, 0 ≤ M u v) (hN : ∀ u v, 0 ≤ N u v)
    (hM0 : ∀ u, ∑ v, M u v = 0) (hN0 : ∀ u, ∑ v, N u v = 0) :
    Result E M N ∧ M = N := by
  have hm (u : U) (v : V) : M u v = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hM u v)).mp (hM0 u) v (Finset.mem_univ v)
  have hn (u : U) (v : V) : N u v = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hN u v)).mp (hN0 u) v (Finset.mem_univ v)
  have he : M = N := by funext u v; rw [hm,hn]
  refine ⟨bounded_conformal_chain E M N ?_ ?_,he⟩
  · exact ⟨hM,fun u v _ => hm u v,by simp [hm,hn],by simp [hm,hn]⟩
  · exact ⟨hN,fun u v _ => hn u v,fun _ => rfl,fun _ => rfl⟩
