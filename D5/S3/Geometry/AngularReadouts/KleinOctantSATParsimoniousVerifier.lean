/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATParsimoniousVerifier
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATParsimoniousVerifier
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compile an arbitrary deterministic bounded fair-coin verifier to a CNF with exactly one occurring-variable model per accepting coin word. Relate the concrete time horizon and tape width to an all-input polynomial clock. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFixedCoinRow
import D5.S3.Geometry.AngularReadouts.KleinOctantSATCountingTableau
import D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedFilePP

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATParsimoniousVerifier
open Complexity CSPSAT
open KleinOctantSATFirstTrueBijection (Sat)
open KleinOctantSATCountingTableau (Good rowsToCNF)
open KleinOctantSATFixedCoinRow (initialProblem initial_iff)
set_option autoImplicit false
section
variable (M : Machine) (W T : ℕ) (hw : 0<W) (pfx : Word) (k : ℕ) (fit : pfx.length+k≤W)

def formula := CSPSAT.encode (Tableau.problem (CookLevin.transitionSystem M W hw) T
  (initialProblem M W pfx k fit) (CookLevin.accepting M W))

abbrev Wins := {r : Fin k → Bool // ∃ tape,runInput M T (pfx++List.ofFn r)=some (true,tape)}

noncomputable def branches (room : pfx.length+k+2*T≤W) : Wins M T pfx k ≃ Sat (formula M W T hw pfx k fit) := by
  let s := CookLevin.transitionSystem M W hw
  let first := initialProblem M W pfx k fit
  let last := CookLevin.accepting M W
  let row (r : Fin k → Bool) := CookLevin.initialRow M W (pfx++List.ofFn r)
  have finalOK (r : Fin k → Bool) : Satisfied (Tableau.iterate s T (row r)) last ↔
      ∃ tape,runInput M T (pfx++List.ofFn r)=some (true,tape) := by
    apply CookLevin.iterate_initialRow_accepted_iff
    simpa only [List.length_append,List.length_ofFn] using room
  let introRow (a : Wins M T pfx k) : Good s T first last :=
    ⟨row a.val,(initial_iff ..).mpr ⟨a.val,rfl⟩,(finalOK a.val).mpr a.property⟩
  apply Equiv.trans _ (rowsToCNF s T first last)
  apply Equiv.ofBijective introRow
  constructor
  · intro a b eq
    apply Subtype.ext
    exact KleinOctantSATFixedCoinRow.injective M W pfx k fit (congrArg Subtype.val eq)
  · intro r
    obtain ⟨a,ha⟩ := (initial_iff ..).mp r.property.1
    have f := r.property.2
    change r.val=row a at ha
    rw [ha] at f
    exact ⟨⟨a,(finalOK a).mp f⟩,Subtype.ext ha.symm⟩

end

variable (M : Machine)

def steps (c e : ℕ) (x : Word) (k : ℕ) := powerBound c e (2*x.length+1+k)
def width (c e : ℕ) (x : Word) (k : ℕ) := (CookLevin.verifierPrefix x).length+k+2*steps c e x k+1
def source (c e : ℕ) (x : Word) (k : ℕ) :=
  formula M (width c e x k) (steps c e x k) (by unfold width; omega) (CookLevin.verifierPrefix x) k
    (by unfold width; omega)

theorem count (c e : ℕ) (clock : ∀ z,∃ n b tape,n≤powerBound c e z.length ∧ runInput M n z=some (b,tape))
    (x : Word) (k : ℕ) :
    Fintype.card (Sat (source M c e x k))=KleinOctantSATSignedFilePP.accepting M x k := by
  classical
  let T := steps c e x k
  let pre := CookLevin.verifierPrefix x
  have matchTime (r : Fin k → Bool) : (∃ tape,runInput M T (pre++List.ofFn r)=some (true,tape)) ↔
      Accepts M (pairWords x (List.ofFn r)) := by
    rw [show pre++List.ofFn r=pairWords x (List.ofFn r) from CookLevin.verifierPrefix_append ..]
    constructor
    · rintro ⟨tape,h⟩; exact ⟨T,tape,h⟩
    · rintro ⟨n,tape,yes⟩
      obtain ⟨u,b,out,hu,run⟩ := clock (pairWords x (List.ofFn r))
      have decision := congrArg Prod.fst (run_deterministic M _ run yes)
      change b=true at decision
      subst b
      simp only [pairWords_length,List.length_ofFn] at hu
      exact ⟨out,run_mono M hu _ _ run⟩
  have iso := branches M (width c e x k) T (by unfold width; omega) pre k
    (by dsimp [width,pre]; omega) (by dsimp [width,pre,T]; omega)
  change Fintype.card (Sat (formula M _ _ _ _ _ _))=_
  rw [←Fintype.card_congr iso]
  change Fintype.card {r : Fin k → Bool // ∃ tape,runInput M T (pre++List.ofFn r)=some (true,tape)}=_
  simp only [Fintype.card_subtype,matchTime,KleinOctantSATSignedFilePP.accepting]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATParsimoniousVerifier
