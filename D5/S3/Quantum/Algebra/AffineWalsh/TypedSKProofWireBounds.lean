/- GID: D5/S3/Quantum/Algebra/AffineWalsh/TypedSKProofWireBounds
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/TypedSKProofWireBounds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Nat.Find]
   utility: none
   digest: The original typed SK positive certificate decoder induces least common N3 verification budgets and explicit tape peaks for fixed wire widths. -/

import D5.S0.Rewriting.TypedSKProofWire
import D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateEquivalence
import D5.S0.Computability.WordNetwork.ResourceBounds
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace D5.S3.Quantum.Algebra.AffineWalsh.TypedSKProofWireBounds

open D5.S0.Computability.WordNetwork
open D5.S0.Rewriting
open TypedSK (Ty Term)
open TypedSKProofAcceptance (Evidence)
open TypedSKExecutableAcceptance (accept)
open D5.S3.Quantum.Algebra.AffineWalsh.CircuitTick (circuitRun)
open D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateAcceptance
  (Request table observation run_correct)
open D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateEquivalence (firstBudget first_budget_spec)
open D5.S3.Quantum.Algebra.AffineWalsh.BiTagSixStateUniversal (initialConfig)
open private fixedProgram from D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateAcceptance

private abbrev start := D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateAcceptance.initial

def request (Γ : List Ty) (a : Ty) (result : Term × Evidence) : Request :=
  ⟨Γ, result.1, a, result.2⟩

private def resultSize (result : Option (Fault ⊕ (Bool × Tape))) : Nat :=
  match result with
  | some (.inr (_,out)) => out.size
  | _ => 0

def measures (r : Request) : Nat × Nat :=
  (firstBudget r, resultSize (run table (firstBudget r) (start r)))

private theorem measured_from_run (r : Request) (out : Tape)
    (returned : run table (firstBudget r) (start r) = some (.inr (true,out))) :
    (measures r).2 = out.size := congrArg resultSize returned
def rows (Γ : List Ty) (a : Ty) (width : Nat) : List (Nat × Nat) :=
  (List.range (2^width)).filterMap fun code =>
    (TypedSKProofWire.decode Γ a code).map fun decoded => measures (request Γ a decoded)

def maximum : List (Nat × Nat) → Nat × Nat
  | [] => (0, 0)
  | row :: rest =>
      let tail := maximum rest
      (max row.1 tail.1, max row.2 tail.2)

def wireBounds (Γ : List Ty) (a : Ty) (width : Nat) : Nat × Nat :=
  maximum (rows Γ a width)

private theorem maximum_iff (items : List (Nat × Nat)) (fuel cells : Nat) :
    (maximum items).1 ≤ fuel ∧ (maximum items).2 ≤ cells ↔
    ∀ item ∈ items, item.1 ≤ fuel ∧ item.2 ≤ cells := by
  induction items with
  | nil => simp [maximum]
  | cons row rest ih =>
    simp only [maximum, max_le_iff, List.mem_cons]
    constructor
    · rintro ⟨⟨first, oldFirst⟩, ⟨second, oldSecond⟩⟩ item (equal | member)
      · subst item
        exact ⟨first, second⟩
      · exact ih.mp ⟨oldFirst, oldSecond⟩ item member
    · intro all
      obtain ⟨first, second⟩ := all row (Or.inl rfl)
      obtain ⟨oldFirst, oldSecond⟩ := ih.mpr (fun item member => all item (Or.inr member))
      exact ⟨⟨first, oldFirst⟩, ⟨second, oldSecond⟩⟩

theorem wire_bounds_iff (Γ : List Ty) (a : Ty) (width fuel cells : Nat) :
    (wireBounds Γ a width).1 ≤ fuel ∧ (wireBounds Γ a width).2 ≤ cells ↔
    ∀ code < 2^width, ∀ t e, TypedSKProofWire.decode Γ a code = some (t,e) →
      (measures (request Γ a (t,e))).1 ≤ fuel ∧ (measures (request Γ a (t,e))).2 ≤ cells := by
  rw [wireBounds, maximum_iff]
  constructor
  · intro all code fit t e decoded
    apply all
    unfold rows
    apply List.mem_filterMap.mpr
    exact ⟨code, List.mem_range.mpr fit, by rw [decoded]; rfl⟩
  · intro all measure included
    unfold rows at included
    obtain ⟨code, fit, given⟩ := List.mem_filterMap.mp included
    obtain ⟨⟨t,e⟩, decoded, rfl⟩ := Option.map_eq_some_iff.mp given
    exact all code (List.mem_range.mp fit) t e decoded

theorem wire_width_mono (Γ : List Ty) (a : Ty) {lo hi : Nat} (ordered : lo ≤ hi) :
    (wireBounds Γ a lo).1 ≤ (wireBounds Γ a hi).1 ∧
      (wireBounds Γ a lo).2 ≤ (wireBounds Γ a hi).2 := by
  apply (wire_bounds_iff Γ a lo _ _).mpr
  intro code fit t e exactWire
  have also : code < 2^hi := fit.trans_le (Nat.pow_le_pow_right (by decide) ordered)
  exact (wire_bounds_iff Γ a hi _ _).mp ⟨Nat.le_refl _, Nat.le_refl _⟩ code also t e exactWire

structure MachinePeak {states : Nat} (p : Program states) (input : Config)
    (first fuel cells : Nat) (out : Tape) where
  writes : Nat
  before : Config
  exact_first : first = writes+1
  walked : Advances p writes input before
  complete : before.tape = out
  bounded_run : run p fuel input = some (.inr (true,out))
  space : out.size ≤ cells
  peak : ∀ k mid, Advances p k input mid → k ≤ writes ∧ mid.tape.size ≤ out.size

private theorem run_peak {states : Nat} (p : Program states) (input : Config) (valid : input.Valid states)
    (first fuel cells : Nat) (out : Tape)
    (early : ∀ k < first, run p k input = none)
    (returned : run p first input = some (.inr (true,out)))
    (enough : first ≤ fuel) (room : out.size ≤ cells) :
    Nonempty (MachinePeak p input first fuel cells out) := by
  obtain ⟨n,last,path,halt,profile,_,peak⟩ := ResourceBounds.halt_cost p first input valid true out returned
  have lower : n < first := by
    by_contra short
    have test := profile first
    rw [ite_eq_right short, returned] at test
    cases test
  have upper : first ≤ n+1 := by
    by_contra longer
    have test := profile (n+1)
    rw [ite_eq_left (Nat.lt_succ_self n), early _ (Nat.lt_of_not_ge longer)] at test
    cases test
  have current := (profile fuel).trans (ite_eq_left (Nat.lt_of_lt_of_le lower enough))
  have complete := tick_valid p last (advances_valid path valid).1
  rw [halt] at complete
  exact ⟨⟨n,last, Nat.le_antisymm upper lower, path, complete.symm, current, room, peak⟩⟩

private theorem n3_valid (r : Request) : (start r).Valid 6 := by
  unfold start D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateAcceptance.initial initialConfig
  exact encode_config_valid _ _ _

attribute [local irreducible] firstBudget run

private theorem complete_at (r : Request) (fuel cells : Nat)
    (budget : (measures r).1 ≤ fuel) (room : (measures r).2 ≤ cells) :
    ∃ out, Nonempty (MachinePeak table (start r) (firstBudget r) fuel cells out) ∧
      circuitRun fuel (start r) = some (.inr (true,out)) ∧
      observation out = some (accept r.context r.subject r.declared r.evidence) := by
  obtain ⟨early,out,returned,_,read⟩ := first_budget_spec r
  have capCells := (measured_from_run r out returned) ▸ room
  have capFuel : firstBudget r ≤ fuel := budget
  obtain ⟨physical⟩ := run_peak table (start r) (n3_valid r) (firstBudget r) fuel cells out
    early returned capFuel capCells
  exact ⟨out, ⟨physical⟩, ((run_correct r).1 fuel).trans physical.bounded_run, read⟩

theorem decoded_terminal (Γ : List Ty) (a : Ty) (width code : Nat) (t : Term) (e : Evidence)
    (fit : code < 2^width) (decoded : TypedSKProofWire.decode Γ a code = some (t,e)) :
    let r := request Γ a (t,e)
    let bounds := wireBounds Γ a width
    ∃ out, Nonempty (MachinePeak table (start r) (firstBudget r) bounds.1 bounds.2 out) ∧
      circuitRun bounds.1 (start r) = some (.inr (true,out)) ∧
      observation out = some (accept Γ t a e) := by
  intro r bounds
  obtain ⟨budget, space⟩ :=
    (wire_bounds_iff Γ a width bounds.1 bounds.2).mp ⟨Nat.le_refl _, Nat.le_refl _⟩ code fit t e decoded
  exact complete_at r bounds.1 bounds.2 budget space


end D5.S3.Quantum.Algebra.AffineWalsh.TypedSKProofWireBounds
