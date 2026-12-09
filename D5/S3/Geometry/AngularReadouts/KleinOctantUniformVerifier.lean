/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantUniformVerifier
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantUniformVerifier
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single deterministic verifier on a typed binary grid tests all row sums by three-column windows, marked zeros and the terminal word, and the common fixed signed-residue table. Dense permission masks add one test per physical bit. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantNumeratorTape
import D5.S3.Geometry.AngularReadouts.TernaryCarryWindow

namespace D5.S3.Geometry.AngularReadouts.KleinOctantUniformVerifier
set_option autoImplicit false

open KleinOctantResidueAutomaton KleinOctantSynchronousRows KleinOctantSynchronousWeights
open KleinOctantGridReadback KleinOctantResidueReadback KleinOctantThirdsLink KleinOctantFoldedInterval
open TernarySupportTransfer
variable {m b : ℕ}

def rowList (m : ℕ) : List (Row m) :=
  ((List.finRange (m+1)).flatMap fun i => (List.finRange 83).map (fun r => Sum.inl (i,r))) ++
    (List.finRange m).map (fun i => Sum.inr (Sum.inl i)) ++ [.inr (.inr ())]

theorem rowList_mem (r : Row m) : r∈rowList m := by
  rcases r with ⟨i,r⟩|i|⟨⟩ <;> simp [rowList]

theorem rowList_length (m : ℕ) : (rowList m).length=84*(m+1) := by
  simp [rowList,List.length_flatMap]
  omega

def rowDigits (d : Fin b → Digit) (w : Word m b) (r : Row m) (h : Fin b) :
    TernaryCarryWindow.Col := ⟨fun j => w h (lines r j),d h⟩

def checked : {n : ℕ} → (Fin n → TernaryCarryWindow.Col) →
    TernaryCarryWindow.Col → TernaryCarryWindow.Col → Bool
  | 0,_,u,v => decide (TernaryCarryWindow.high v+TernaryCarryWindow.outgoing u v=0)
  | _+1,z,u,v => decide (TernaryCarryWindow.outgoing u v=TernaryCarryWindow.required v (z 0)) &&
      checked (fun i => z i.succ) v (z 0)

theorem checked_iff {n : ℕ} (z : Fin n → TernaryCarryWindow.Col) (u v : TernaryCarryWindow.Col) :
    checked z u v=true ↔ TernaryCarryWindow.windows z u v := by
  induction n generalizing u v with
  | zero => simp [checked,TernaryCarryWindow.windows]
  | succ n ih => simp [checked,TernaryCarryWindow.windows,ih]

def rowCheck (d : Fin b → Digit) (w : Word m b) := (rowList m).all fun r =>
  checked (rowDigits d w r) TernaryCarryWindow.empty TernaryCarryWindow.empty

theorem rows_exact (d : Fin b → Digit) (w : Word m b) :
    rowCheck d w=true ↔ rowsMatch lines d w (fun _ => 0) := by
  simp only [rowCheck,List.all_eq_true,rowList_mem,forall_const,checked_iff,TernaryCarryWindow.exact,
    TernaryCarryWindow.rowSum,TernaryCarryWindow.targetSum,rowDigits,rowsMatch,Fin.val_zero,Nat.zero_add]

def zeroWord (w : Word m b) (j : Cell m) := (List.finRange b).all fun h => decide (w h j=0)

def marked (w : Word m b) := zeroWord w zeroCell && (List.finRange (m+1)).all fun i =>
  (List.finRange 71).all fun e => !decide (e∈marks) || zeroWord w (physical i (slack e))

theorem zero_exact (w : Word m b) (j : Cell m) : zeroWord w j=true ↔ zeroAt w j := by simp [zeroWord,zeroAt]

theorem marked_exact (w : Word m b) : marked w=true ↔ pinned w := by
  simp only [marked,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,forall_const,Bool.or_eq_true,
    Bool.not_eq_true',decide_eq_false_iff_not,zero_exact]
  constructor
  · rintro ⟨z,all⟩ j (rfl|⟨i,e,he,rfl⟩)
    · exact z
    · exact (all i e).resolve_left (not_not_intro he)
  · intro p
    refine ⟨p _ (Or.inl rfl),fun i e => ?_⟩
    by_cases h : e∈marks
    · exact Or.inr (p _ (Or.inr ⟨i,e,h,rfl⟩))
    · exact Or.inl h

def verify (A : Machine) (d : Fin b → Digit) (w : Word m b) :=
  rowCheck d w && marked w && !zeroWord w tipCell && acceptsMasks A (List.ofFn (maskOf w))

theorem correct : ∃ A : Machine, ∀ {m b} (d : Fin b → Digit) (w : Word m b), 0<readWord d →
    (verify A d w=true ↔ admissible d w) := by
  obtain ⟨A,ok⟩ := fixed_machine
  refine ⟨A,?_⟩
  intro m b d w hd
  rw [ok d w hd]
  simp [verify,rows_exact,marked_exact,Bool.eq_false_iff,zero_exact,and_assoc]

abbrev Permit (m b : ℕ) := Fin (m+1) → Fin 107 → Fin b → Digit → Bool

def masked (A : Machine) (d : Fin b → Digit) (P : Permit m b) (w : Word m b) :=
  verify A d w && (List.finRange (m+1)).all fun i => (List.finRange 107).all fun j =>
    (List.finRange b).all fun h => P i j h (w h (physical i j))

theorem mask_check (A : Machine) (d : Fin b → Digit) (P : Permit m b) (w : Word m b) :
    masked A d P w=true ↔ verify A d w=true ∧ ∀ i j h, P i j h (w h (physical i j))=true := by
  simp [masked,List.all_eq_true]

def witnessBits (m b : ℕ) := b*((m+1)*107+2)
def denseInputBits (m b : ℕ) := b+(m+1)*107*b*2

theorem witness_length (m b : ℕ) :
    Fintype.card (Fin b × Cell m)=witnessBits m b ∧ witnessBits m b≤denseInputBits m b := by
  constructor
  · simp [Cell,witnessBits]
  · unfold witnessBits denseInputBits
    ring_nf
    omega


end D5.S3.Geometry.AngularReadouts.KleinOctantUniformVerifier
