/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATVerifierMajorityFile
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATVerifierMajorityFile
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Map each fair-coin verifier input to a calibrated strict-majority CNF and then to a signed face file. Prove threshold correctness for the concrete word map; the uniform time bound for writing the new CNF is a separate obligation. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATCalibratedCount

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATVerifierMajorityFile
open Complexity
open KleinOctantSATClauseFreeVariables (names Var)
open KleinOctantSATFirstTrueBijection (Sat)
open KleinOctantSATParsimoniousVerifier (steps width source)
open KleinOctantSATMajorityWordReduction (language transform)
open KleinOctantSATFirstTruePairReadout (positive)
set_option autoImplicit false

def atomCount (M : Machine) (c e : ℕ) (x : Word) (k : ℕ) :=
  ((steps c e x k+1)*(2*width c e x k+1))*(M.states+3+1)

theorem source_names (M : Machine) (c e : ℕ) (x : Word) (k j : ℕ) :
    j∈names (source M c e x k) ↔ j<atomCount M c e x k :=
  KleinOctantSATOneHotModelCount.name_range _ _

theorem spare (M : Machine) (c e : ℕ) (x : Word) (k : ℕ) : k<atomCount M c e x k := by
  have h₁ : k≤width c e x k := by unfold width; omega
  have h₂ : 2*width c e x k+1≤(steps c e x k+1)*(2*width c e x k+1) := by
    exact Nat.le_mul_of_pos_left _ (by omega)
  have h₃ : (steps c e x k+1)*(2*width c e x k+1)≤atomCount M c e x k :=
    Nat.le_mul_of_pos_right _ (by omega)
  omega

def word (M : Machine) (c e : ℕ) (x : Word) (k : ℕ) := SAT.encode
  (KleinOctantSATMajorityCalibration.formula (source M c e x k) k (atomCount M c e x k-k))

theorem decision (M : Machine) (c e : ℕ)
    (clock : ∀ z,∃ n b tape,n≤powerBound c e z.length ∧ runInput M n z=some (b,tape))
    (x : Word) (k : ℕ) : language (word M c e x k) ↔ 2^k<2*KleinOctantSATSignedFilePP.accepting M x k := by
  let h := atomCount M c e x k-k
  have cap := spare M c e x k
  have range (j : ℕ) : j∈names (source M c e x k) ↔ j<k+h := by
    rw [source_names,show k+h=atomCount M c e x k by dsimp [h]; omega]
  have eq := KleinOctantSATCalibratedCount.majority _ _ _ range
  rw [KleinOctantSATParsimoniousVerifier.count M c e clock] at eq
  simpa [word,language,h] using eq

theorem uncalibrated (M : Machine) (c e : ℕ)
    (clock : ∀ z,∃ n b tape,n≤powerBound c e z.length ∧ runInput M n z=some (b,tape))
    (x : Word) (k : ℕ) : ¬language (SAT.encode (source M c e x k)) := by
  classical
  have cnt := KleinOctantSATParsimoniousVerifier.count M c e clock x k
  have bound : KleinOctantSATSignedFilePP.accepting M x k≤2^k := by
    exact (Finset.card_filter_le ..).trans_eq (by simp)
  have vars : Fintype.card (Var (source M c e x k))=atomCount M c e x k :=
    KleinOctantSATOneHotModelCount.variable_count _
  have powBound := Nat.pow_le_pow_right (by decide : 0<2) (spare M c e x k)
  simp only [language,SAT.decode_encode,Option.some.injEq,exists_eq_left',vars,cnt,not_lt]
  rw [pow_succ] at powBound
  omega

theorem to_positive {L : Language} (hL : KleinOctantSATSignedFilePP.InPP L) :
    ∃ (M : Machine) (p : Polynomial ℕ) (c e : ℕ),∀ x,
      L x ↔ positive (transform (word M c e x (p.eval x.length))) := by
  obtain ⟨p,M,⟨c,e,clock⟩,classify⟩ := hL
  exact ⟨M,p,c,e,fun x => ((classify x).trans (decision M c e clock x _).symm).trans
    (KleinOctantSATMajorityWordReduction.decision _)⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATVerifierMajorityFile
