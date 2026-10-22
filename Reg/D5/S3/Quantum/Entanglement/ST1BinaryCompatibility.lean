import D5.S3.Quantum.Entanglement.PrimeBipartiteReplicaContraction
import D5.S3.Quantum.Entanglement.PrimeBipartitePauli
import D5.S3.Quantum.Entanglement.PrimeReplicaCovariance
import D5.S3.Quantum.Entanglement.StabilizerMultiEntropyCollapse

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open scoped BigOperators Classical
open D5.S3.Quantum.Entanglement.PrimeBipartiteReplica

namespace ST1ExactChecks

private theorem binary_contraction (n k N : ℕ) [NeZero n] (c : Fin N → Fin k)
    (ψ : (Fin N → Fin 2) → ℂ) :
    nativeZ 2 n k c (fun x => ψ (fun i => (ZMod.finEquiv 2).symm (x i))) =
      D5.S3.Quantum.Entanglement.StabilizerMultiEntropyCollapse.Z n k c ψ := by
  run_tac Lean.logInfo "BINARY native body entered"
  have hψ : (fun x : Fin N → ZMod 2 =>
      ψ (fun i => (ZMod.finEquiv 2).symm (x i))) = ψ := rfl
  run_tac Lean.logInfo "BINARY amplitude identity elaborated"
  have hs (r : Replica n k) (j : Fin k) :
      r + delta n k j =
        D5.S3.Quantum.Entanglement.StabilizerMultiEntropyCollapse.shift n k j r := by
    funext i
    by_cases hi : i.val = j.val <;>
      simp [delta, D5.S3.Quantum.Entanglement.StabilizerMultiEntropyCollapse.shift, hi]
  run_tac Lean.logInfo "BINARY shift identity elaborated"
  rw [hψ]
  run_tac Lean.logInfo "BINARY amplitude rewrite completed"
  unfold nativeZ D5.S3.Quantum.Entanglement.StabilizerMultiEntropyCollapse.Z
  run_tac Lean.logInfo "BINARY definitions unfolded"
  refine @Fintype.sum_equiv _ _ ℂ
    (@Pi.instFintype (Replica n k) (fun _ => Fin N → ZMod 2)
      (inferInstance : DecidableEq (Replica n k)) inferInstance
      (fun _ => @Pi.instFintype (Fin N) (fun _ => ZMod 2)
        (fun a b => Classical.propDecidable (a = b))
        (Fin.fintype N) (fun _ => ZMod.fintype 2)))
    (inferInstance : Fintype (Replica n k → Fin N → Fin 2))
    inferInstance (Equiv.refl _) _ _ ?_
  intro x
  run_tac Lean.logInfo "BINARY sum transport applied"
  refine @Fintype.prod_equiv _ _ ℂ
    (inferInstance : Fintype (Replica n k))
    (inferInstance : Fintype (Replica n k))
    inferInstance (Equiv.refl _) _ _ ?_
  intro r
  run_tac Lean.logInfo "BINARY product transport applied"
  have hx : (fun u => x (r + delta n k (c u)) u) =
      (fun u => x (D5.S3.Quantum.Entanglement.StabilizerMultiEntropyCollapse.shift n k (c u) r) u) := by
    funext u
    rw [hs]
  exact congrArg (fun y : Fin N → Fin 2 => star (ψ (x r)) * ψ y) hx

example (n k N : ℕ) [NeZero n] (hk : 2 ≤ k) (c : Fin N → Fin k)
    (ψ : (Fin N → Fin 2) → ℂ) :
    SPrime 2 n k c (fun x => ψ (fun i => (ZMod.finEquiv 2).symm (x i))) =
      D5.S3.Quantum.Entanglement.StabilizerMultiEntropyCollapse.S n k c ψ := by
  simp only [SPrime, if_neg (show k ≠ 1 by omega),
    D5.S3.Quantum.Entanglement.StabilizerMultiEntropyCollapse.S, binary_contraction]
  simp only [one_div, mul_inv_rev]
  ring

end ST1ExactChecks

