import D5.S3.Arith.Robin.PriceRecord.FixedPriceTangentLogGap
open Lean Elab Command

private def logSelected (e : Expr) (path : Array String) : CommandElabM Unit :=
  logInfo m!"{path.toList} — {repr e}"

private partial def inspect (e : Expr) (path : Array String := #[]) : CommandElabM Unit := do
  match e with
  | .app f a =>
    if a.getAppFn.constName? == some
        `D5.S3.Arith.Robin.PriceRecord.OwnClockFixedSupport.tangentRemainder then
      logSelected a (path.push "arg")
    inspect f (path.push "fn")
    inspect a (path.push "arg")
  | .forallE _ d b _ | .lam _ d b _ =>
    inspect d (path.push "domain")
    inspect b (path.push "body")
  | .letE name _ value body _ =>
    if name == `U || name == `gap then
      logSelected value (path.push "value")
    inspect body (path.push "body")
  | .mdata _ b => inspect b path
  | _ => pure ()

run_cmd
  for name in [
    `D5.S3.Arith.Robin.PriceRecord.FixedPriceTangentLogGap.fixed_price_tangent_correction_log_power_tendsto,
    `D5.S3.Arith.Robin.PriceRecord.FixedPriceTangentCorrection.prefix_minimizers_tangent_bounds,
    `D5.S3.Arith.Robin.PriceRecord.FixedPriceTangentCorrection.tangent_remainder_quadratic] do
    logInfo m!"{name}"
    inspect (← getConstInfo name).type

run_cmd
  let env ← getEnv
  for name in [
    `D5.S3.Arith.Robin.PriceRecord.FixedPriceTangentLogGap.fixed_price_tangent_correction_log_power_tendsto,
    `D5.S3.Arith.Robin.PriceRecord.FixedPriceTangentCorrection.prefix_minimizers_tangent_bounds,
    `D5.S3.Arith.Robin.PriceRecord.FixedPriceTangentCorrection.tangent_remainder_quadratic] do
    let info ← getConstInfo name
    let names := (info.type.getUsedConstants ++
      (info.value? (allowOpaque := true)).get!.getUsedConstants).toList.eraseDups
    for dep in names do
      if (`D5).isPrefixOf dep && dep != name then
        let some idx := env.getModuleIdxFor? dep
          | throwError "Missing owner of {dep}"
        logInfo m!"DIRECT {name} {env.header.moduleNames[idx.toNat]!} {dep}"
