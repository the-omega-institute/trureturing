import D5.S3.Weil.Mertens.IntegratedExplicit.RobinWindowMass
import Lean
open Lean Elab Command
partial def occurrencePaths (target : Name) (expr : Expr) (path : List String := []) : List (List String) :=
  let hit := if expr.getAppFn.isConstOf target then [path] else []
  hit ++ match expr with
  | .app f a => occurrencePaths target f (path ++ ["fn"]) ++ occurrencePaths target a (path ++ ["arg"])
  | .forallE _ d b _ | .lam _ d b _ =>
    occurrencePaths target d (path ++ ["domain"]) ++ occurrencePaths target b (path ++ ["body"])
  | .mdata _ b => occurrencePaths target b path
  | _ => []
elab "#paths " thm:ident " for " target:ident : command => do
  let env ← getEnv
  let some decl := env.find? thm.getId | throwError "Unknown declaration"
  for path in occurrencePaths target.getId decl.type do
    logInfo m!"{path.toArray}"
#paths D5.S3.Weil.Mertens.WeightedTailWindowMass.negative_mass_le_of_majorant for D5.S3.Weil.Mertens.WeightedTailTransport.tail
#paths D5.S3.Weil.Mertens.WeightedTailWindowMass.negative_mass_le for D5.S3.Weil.Mertens.WeightedTailTransport.tail
#paths D5.S3.Weil.Mertens.IntegratedExplicit.RobinWindowMass.prime_mass_le for D5.S3.Weil.Mertens.IntegratedExplicit.PrimeOnlyTailCorrection.primeTail
#paths D5.S3.Weil.Mertens.IntegratedExplicit.RobinWindowMass.prime_mass_le_power for D5.S3.Weil.Mertens.IntegratedExplicit.PrimeOnlyTailCorrection.primeTail
