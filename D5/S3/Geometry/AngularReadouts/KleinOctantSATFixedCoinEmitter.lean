/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFixedCoinEmitter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFixedCoinEmitter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compile the forbidden blank in the last fair-coin slot into a fixed clause program. Its emitted clauses together with the Cook–Levin emitter are pointwise equivalent to the exact-length tableau on every assignment. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATVerifierEmitterBounds

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFixedCoinEmitter
open Complexity StackTableauEmitter FiniteRows
open KleinOctantSATVerifierEmitterBounds (Expr prefixSize time window)
open KleinOctantSATParsimoniousVerifier (source steps width)
open KleinOctantSATFixedCoinRow (marker initialProblem)
set_option autoImplicit false

/-- At time zero the last coin is at right-slot address W + prefix length + k. -/
def lastCoin (M : Machine) (W z : Expr) : ClauseProgram 1 :=
  .ifLe z (.const 0) .skip (.clause [ConstraintEmitter.negative (M.states+3)
    (.add (.add W prefixSize) z) (symbolValue M .blank).val])

private def markerCNF (M : Machine) (W T : ℕ) (pfx : Word) (k : ℕ) (fit : pfx.length+k≤W) :=
  (Tableau.mapInstance (Tableau.cell (0 : Fin (T+1))) (marker M W pfx k fit)).map CSPSAT.forbiddenClause

theorem emit_lastCoin (M : Machine) (W z : Expr) (x : Word) (T : ℕ)
    (fit : (CookLevin.verifierPrefix x).length+z.eval (fun _ => x.length)≤W.eval (fun _ => x.length)) :
    (lastCoin M W z).emit x (fun _ => x.length)=markerCNF M (W.eval fun _ => x.length) T
      (CookLevin.verifierPrefix x) (z.eval fun _ => x.length) fit := by
  revert fit
  generalize hk : z.eval (fun _ => x.length)=k
  intro fit
  cases k with
  | zero => simp [lastCoin,ClauseProgram.emit,NumExpr.eval,hk,markerCNF,marker,Tableau.mapInstance]
  | succ k =>
    simp [lastCoin,ClauseProgram.emit,NumExpr.eval,hk,markerCNF,marker,Tableau.mapInstance,
      Tableau.mapTuple,CSPSAT.forbiddenClause,CSPSAT.atomIndex,Tableau.cell,rightSlot,
      ConstraintEmitter.negative,LiteralExpr.eval,prefixSize,Nat.add_assoc]

private theorem rearrange (M : Machine) (W T : ℕ) (hw : 0<W) (pfx : Word) (k : ℕ) (fit : pfx.length+k≤W) :
    Equivalent (CookLevin.formula M W T hw pfx k fit ++ markerCNF M W T pfx k fit)
      (KleinOctantSATParsimoniousVerifier.formula M W T hw pfx k fit) := by
  intro a
  simp only [CookLevin.formula,KleinOctantSATParsimoniousVerifier.formula,initialProblem,CSPSAT.encode,
    Tableau.problem,markerCNF,Tableau.mapInstance,List.map_append,SAT.evalCNF_append,Bool.and_eq_true]
  tauto

def program (M : Machine) (c e : ℕ) (z : Expr) : ClauseProgram 1 :=
  .seq (CookLevinEmitter.program M (window c e z) (.var 0) z (time c e z))
    (lastCoin M (window c e z) z)

theorem correct (M : Machine) (c e : ℕ) (z : Expr) (x : Word) :
    Equivalent ((program M c e z).emit x (fun _ => x.length)) (source M c e x (z.eval fun _ => x.length)) := by
  let env : Env 1 := fun _ => x.length
  let k := z.eval env
  let T := steps c e x k
  let pfx := CookLevin.verifierPrefix x
  have hw : 0<(window c e z).eval env := by dsimp [env]; rw [KleinOctantSATVerifierEmitterBounds.eval_window]; unfold width; omega
  have fit : pfx.length+k≤(window c e z).eval env := by
    dsimp [env]; rw [KleinOctantSATVerifierEmitterBounds.eval_window]; dsimp [width,pfx,k,env]; omega
  have body := CookLevinEmitter.program_correct M (window c e z) (.var 0) z (time c e z) x env rfl hw fit
  have fixed := emit_lastCoin M (window c e z) z x T fit
  simp only [program,ClauseProgram.emit_seq]
  refine (body.append (Equivalent.refl _)).trans ?_
  rw [fixed]
  dsimp only [env] at body fit hw
  convert rearrange M (width c e x k) T (by unfold width; omega) pfx k (by dsimp [width,pfx]; omega) using 1 <;>
    simp only [env,KleinOctantSATVerifierEmitterBounds.eval_window,KleinOctantSATVerifierEmitterBounds.eval_time,
      T,pfx,k,source]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFixedCoinEmitter
