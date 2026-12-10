/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFairBranchPadding
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFairBranchPadding
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Count physical fixed-length coin words. Each two-bit digit corresponds to one raw axis code, and each unused padding bit doubles the multiplicity of every vote. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedBranchBallot

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFairBranchPadding
open Complexity Finset
open KleinOctantSATAxisTableWords (emit)
open KleinOctantSATSignedBranchScan (bits)
set_option autoImplicit false

/-- Sum over every binary word of exactly the prescribed length, in order of its bits. -/
def total (n : ℕ) (f : Word → ℕ) := ∑ r : Fin n → Bool,f (List.ofFn r)

theorem leading (n : ℕ) (f : Word → ℕ) :
    total (n+1) f=∑ b : Bool,total n (fun w => f (b::w)) := by
  unfold total
  rw [←(Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp (fun r => f (List.ofFn r)),
    Fintype.sum_prod_type]
  simp [Fin.consEquiv_apply,List.ofFn_succ]

private theorem leading_pair (n : ℕ) (f : Word → ℕ) :
    total (n+2) f=∑ j : Fin 4,total n (fun w => f (bits j++w)) := by
  rw [leading]
  simp_rw [leading n]
  simp only [Fintype.sum_bool,Fin.sum_univ_four]
  change _=total n (fun w => f (false::false::w))+total n (fun w => f (false::true::w))+
    total n (fun w => f (true::false::w))+total n (fun w => f (true::true::w))
  ac_rfl

theorem split (v k : ℕ) (f : Word → ℕ) :
    total (2*v+k) f=∑ a : Fin v → Fin 4,total k (fun w => f (emit bits a++w)) := by
  induction v generalizing f with
  | zero => simp [emit]
  | succ v ih =>
    rw [show 2*(v+1)+k=2*v+k+2 by omega,leading_pair]
    simp_rw [ih]
    rw [←(Fin.consEquiv (fun _ : Fin (v+1) => Fin 4)).sum_comp
      (fun a => total k (fun w => f (emit bits a++w))),Fintype.sum_prod_type]
    simp [emit,Fin.consEquiv_apply,List.ofFn_succ,List.append_assoc]

theorem padded (v k : ℕ) (f : Word → ℕ) (g : (Fin v → Fin 4) → ℕ)
    (flat : ∀ a tail,f (emit bits a++tail)=g a) :
    total (2*v+k) f=(∑ a,g a)*2^k := by
  rw [split]
  simp only [total,flat,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,nsmul_eq_mul]
  rw [←Finset.mul_sum,Nat.mul_comm]
  simp

theorem accepted_card (n : ℕ) (p : Word → Bool) :
    total n (fun w => (p w).toNat)=
      (univ.filter fun r : Fin n → Bool => p (List.ofFn r)=true).card := by
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro r _
  change (p (List.ofFn r)).toNat=_
  cases p (List.ofFn r) <;> rfl

theorem code_length {v : ℕ} (a : Fin v → Fin 4) : (emit bits a).length=2*v := by
  have h (j : Fin 4) : (bits j).length=2 := by fin_cases j <;> rfl
  simp [emit,List.length_flatMap,Function.comp_def,h,Nat.mul_comm]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFairBranchPadding
