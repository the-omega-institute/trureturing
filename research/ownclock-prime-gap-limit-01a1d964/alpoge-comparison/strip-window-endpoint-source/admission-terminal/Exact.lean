import D5.S3.Arith.Robin.Analytic.ZeroFreeStripRobinWindow
import Lean

set_option pp.fullNames true

#check D5.S3.Arith.Robin.Analytic.ZeroFreeStripMertensEnvelope.actual_terminal_defect_exp_bound
#print axioms D5.S3.Arith.Robin.Analytic.ZeroFreeStripMertensEnvelope.actual_terminal_defect_exp_bound

#check D5.S3.Arith.Robin.Analytic.ZeroFreeStripRobinWindow.tendsto_sqrt_mul_negative_endpoint_of_actual_strip
#print axioms D5.S3.Arith.Robin.Analytic.ZeroFreeStripRobinWindow.tendsto_sqrt_mul_negative_endpoint_of_actual_strip

#check D5.S3.Arith.Robin.Analytic.ZeroFreeStripRobinWindow.actual_strip_improvement_of_frequently_small_weighted_negative_mass
#print axioms D5.S3.Arith.Robin.Analytic.ZeroFreeStripRobinWindow.actual_strip_improvement_of_frequently_small_weighted_negative_mass

#check D5.S3.Arith.Robin.Analytic.ZeroFreeStripRobinWindow.rh_of_frequently_small_weighted_negative_mass_of_actual_strip
#print axioms D5.S3.Arith.Robin.Analytic.ZeroFreeStripRobinWindow.rh_of_frequently_small_weighted_negative_mass_of_actual_strip

open Lean Elab Command in
elab "#proof_uses " theoremName:ident " reaching " dependency:ident : command => do
  let env ← getEnv
  let source := (env.find? theoremName.getId).orElse fun _ =>
    env.constants.toList.findSome? fun (name, info) =>
      if (privateToUserName? name) == some theoremName.getId then some info else none
  let some decl := source | throwError "Missing declaration {theoremName.getId}"
  let some value := decl.value? (allowOpaque := true) | throwError "Missing proof {theoremName.getId}"
  let hits := value.getUsedConstants.filter fun name =>
    (privateToUserName? name).getD name == dependency.getId
  if hits.isEmpty then
    throwError "Proof {theoremName.getId} lacks {dependency.getId}"
  logInfo m!"PROOF_USES {theoremName.getId} -> {hits}"

#proof_uses D5.S3.Arith.Robin.Analytic.ZeroFreeStripMertensEnvelope.actual_terminal_defect_exp_bound reaching D5.S3.Arith.Robin.Analytic.ZeroFreeStripMertensEnvelope.Q_exp_bound
#proof_uses D5.S3.Arith.Robin.Analytic.ZeroFreeStripMertensEnvelope.actual_terminal_defect_exp_bound reaching D5.S3.Arith.Robin.Analytic.ZeroFreeStripMertensEnvelope.Jpsi_exp_sub_Q_div_bound
#proof_uses D5.S3.Arith.Robin.Analytic.ZeroFreeStripRobinWindow.sqrt_mul_negative_endpoint_le_of_actual_strip reaching D5.S3.Arith.Robin.Analytic.ZeroFreeStripMertensEnvelope.actual_terminal_defect_exp_bound
#proof_uses D5.S3.Arith.Robin.Analytic.ZeroFreeStripRobinWindow.tendsto_sqrt_mul_negative_endpoint_of_actual_strip reaching D5.S3.Arith.Robin.Analytic.ZeroFreeStripRobinWindow.sqrt_mul_negative_endpoint_le_of_actual_strip
#proof_uses D5.S3.Arith.Robin.Analytic.ZeroFreeStripRobinWindow.actual_strip_improvement_of_frequently_small_weighted_negative_mass reaching D5.S3.Arith.Robin.Analytic.ZeroFreeStripRobinWindow.sqrt_mul_negative_endpoint_le_of_actual_strip
#proof_uses D5.S3.Arith.Robin.Analytic.ZeroFreeStripRobinWindow.actual_strip_improvement_of_frequently_small_weighted_negative_mass reaching D5.S3.Weil.Mertens.IntegratedExplicit.RobinWindowMass.off_line_zero_forces_robin_budget
#proof_uses D5.S3.Arith.Robin.Analytic.ZeroFreeStripRobinWindow.rh_of_frequently_small_weighted_negative_mass_of_actual_strip reaching D5.S3.Arith.Robin.Analytic.ZeroFreeStripRobinWindow.actual_strip_improvement_of_frequently_small_weighted_negative_mass
#proof_uses D5.S3.Arith.Robin.Analytic.ZeroFreeStripRobinWindow.rh_of_frequently_small_weighted_negative_mass_of_actual_strip reaching D5.S3.Weil.ZetaBridge.RightHalfStripRiemannReduction.golden_right_half_strip_implies_rh
