/- GID: D5/S3/Combinatorics/Graph/Walks/Q61Native/Returns
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61Native/Returns
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Actual zero-entry reachable rows for every native return iterate. -/
import D5.S3.Combinatorics.Graph.Walks.Q61Native.Guards
import Batteries.Tactic.OpenPrivate

/-!
The positive-embedding sqrt(2) fixture of Lemma 213.1 at Theory revision
f7793740bb84fe42c7b0242c5f57b55d00445f38. The literal matrices, legal physical
walks and attained one-edge guard certificates are defined in `Q61Native.Guards`.
Here they compose into endpoint identities and then into closed real intervals
using the full min-plus product and two-endpoint reconstruction. All raw Bob
coordinates and true scalar gains are retained. The common legal suffix gives
an exact residual for every actually reached chart row. The general chamber,
density, scorer cardinality and unrestricted Q6.1/Q6.2 are outside this
module. The all-natural `clockPrefix_row` proves actual zero-entry reachability
by induction, carrying true gains and the branch-consistent phase. The fixed
entry and return facts below are its consumed proof support; they carry no
independent positive-certificate admission claim.
-/

open private
  root_bounds scores_cons i_left_step_1 i_left_step_2
  i_right_step_1 i_right_step_2 p_left_step_1 p_left_step_2
  p_left_step_3 p_left_step_4 p_left_step_5 p_left_step_6
  p_left_step_7 p_left_step_8 p_left_step_9 p_left_step_10
  p_right_step_1 p_right_step_2 p_right_step_3 p_right_step_4
  p_right_step_5 p_right_step_6 p_right_step_7 p_right_step_8
  p_right_step_9 p_right_step_10 m_left_step_1 m_left_step_2
  m_left_step_3 m_left_step_4 m_left_step_5 m_left_step_6
  m_left_step_7 m_left_step_8 m_left_step_9 m_left_step_10
  m_right_step_1 m_right_step_2 m_right_step_3 m_right_step_4
  m_right_step_5 m_right_step_6 m_right_step_7 m_right_step_8
  m_right_step_9 m_right_step_10 s_left_step_1 s_left_step_2
  s_right_step_1 s_right_step_2 entry_output_step_1 entry_output_step_2
  entry_output_step_3 entry_output_step_4 entry_output_step_5 entry_output_step_6
  entry_output_step_7 entry_output_step_8 entry_output_step_9 entry_output_step_10
  entry_output_step_11 entry_output_step_12 from
  D5.S3.Combinatorics.Graph.Walks.Q61Native.Guards

namespace Q61TwoBelowNativeReturns

open Maths MeyerovitchYoungQ61Complete Q61AssignmentGuards
open Q61QuadraticReturnBound Q61OriginalReturnAxes

noncomputable section

private theorem i_left :
    endpointScores matrix (chart ell) I.edges = raw gI ell := by
  change endpointScores matrix (chart ell) [.xp, .ret] = _
  have hin : (chart ell : Score) = ![0, ((23 / 60) + (2 / 15) * s), (1 / 3)] := by
    funext j
    fin_cases j <;>
      simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', chart, d, t, r, ell] <;> ring
  calc
    _ = endpointScores matrix ![0, ((23 / 60) + (2 / 15) * s), (1 / 3)] [.xp, .ret] :=
      congrArg (fun q => endpointScores matrix q [.xp, .ret]) hin
    _ = endpointScores matrix ![((-1 / 12) + (-2 / 45) * s), ((3 / 10) + (4 / 45) * s),
        ((1 / 4) + (-2 / 45) * s)] [.ret] := by
      exact scores_cons [.ret] i_left_step_1
    _ = endpointScores matrix ![((-1 / 12) + (-2 / 45) * s), ((3 / 10) + (4 / 45) * s),
        ((1 / 4) + (-2 / 45) * s)] [] := by
      exact scores_cons [] i_left_step_2
    _ = raw gI ell := by
      funext j
      fin_cases j <;>
        simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', endpointScores,
          List.foldl_nil, raw, chart, gI, d, t, r, ell] <;> ring

private theorem i_right :
    endpointScores matrix (chart top) I.edges = raw gI top := by
  change endpointScores matrix (chart top) [.xp, .ret] = _
  have hin : (chart top : Score) = ![0, ((28 / 75) + (2 / 5) * s),
      ((97 / 300) + (4 / 15) * s)] := by
    funext j
    fin_cases j <;>
      simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', chart, d, t, r, ell,
        top, width, c, h, e, b, v] <;> ring
  calc
    _ = endpointScores matrix ![0, ((28 / 75) + (2 / 5) * s),
      ((97 / 300) + (4 / 15) * s)] [.xp, .ret] :=
      congrArg (fun q => endpointScores matrix q [.xp, .ret]) hin
    _ = endpointScores matrix ![((-1 / 12) + (-2 / 45) * s), ((29 / 100) + (16 / 45) * s),
        ((6 / 25) + (2 / 9) * s)] [.ret] := by
      exact scores_cons [.ret] i_right_step_1
    _ = endpointScores matrix ![((-1 / 12) + (-2 / 45) * s), ((29 / 100) + (16 / 45) * s),
        ((6 / 25) + (2 / 9) * s)] [] := by
      exact scores_cons [] i_right_step_2
    _ = raw gI top := by
      funext j
      fin_cases j <;>
        simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', endpointScores,
          List.foldl_nil, raw, chart, gI, d, t, r, ell, top, width, c, h, e, b, v] <;> ring

private theorem p_left :
    endpointScores matrix (chart ell) P.edges = raw gP (ell + c) := by
  change endpointScores matrix (chart ell) [.ym, .ret, .yp, .ret, .xp, .ret, .ym, .ret, .xp,
      .ret] = _
  have hin : (chart ell : Score) = ![0, ((23 / 60) + (2 / 15) * s), (1 / 3)] := by
    funext j
    fin_cases j <;>
      simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', chart, d, t, r, ell] <;> ring
  calc
    _ = endpointScores matrix ![0, ((23 / 60) + (2 / 15) * s), (1 / 3)] [.ym, .ret, .yp, .ret,
        .xp, .ret, .ym, .ret, .xp,
      .ret] :=
      congrArg (fun q => endpointScores matrix q [.ym, .ret, .yp, .ret, .xp, .ret, .ym, .ret, .xp,
      .ret]) hin
    _ = endpointScores matrix ![((1 / 6) + (-1 / 15) * s), ((11 / 20) + (1 / 15) * s),
        ((2 / 15) * s)] [.ret, .yp, .ret, .xp, .ret, .ym, .ret, .xp, .ret] := by
      exact scores_cons [.ret, .yp, .ret, .xp, .ret, .ym, .ret,
          .xp, .ret] p_left_step_1
    _ = endpointScores matrix ![((1 / 6) + (-1 / 15) * s), ((11 / 20) + (1 / 15) * s),
        ((2 / 15) * s)] [.yp, .ret, .xp, .ret, .ym, .ret, .xp, .ret] := by
      exact scores_cons [.yp, .ret, .xp, .ret, .ym, .ret, .xp,
          .ret] p_left_step_2
    _ = endpointScores matrix ![((-2 / 15) * s), (23 / 60), ((1 / 3) + (4 / 15) * s)] [.ret, .xp,
        .ret, .ym, .ret, .xp, .ret] := by
      exact scores_cons [.ret, .xp, .ret, .ym, .ret, .xp,
          .ret] p_left_step_3
    _ = endpointScores matrix ![((-2 / 15) * s), (23 / 60), ((1 / 3) + (4 / 15) * s)] [.xp, .ret,
        .ym, .ret, .xp, .ret] := by
      exact scores_cons [.xp, .ret, .ym, .ret, .xp,
          .ret] p_left_step_4
    _ = endpointScores matrix ![((-1 / 12) + (-8 / 45) * s), ((11 / 12) + (-8 / 45) * s),
        ((1 / 4) + (2 / 9) * s)] [.ret, .ym, .ret, .xp, .ret] := by
      exact scores_cons [.ret, .ym, .ret, .xp, .ret] p_left_step_5
    _ = endpointScores matrix ![((-1 / 12) + (-8 / 45) * s), ((11 / 12) + (-8 / 45) * s),
        ((1 / 4) + (2 / 9) * s)] [.ym, .ret, .xp, .ret] := by
      exact scores_cons [.ym, .ret, .xp, .ret] p_left_step_6
    _ = endpointScores matrix ![((1 / 12) + (-11 / 45) * s), ((13 / 12) + (-11 / 45) * s),
        ((-1 / 12) + (16 / 45) * s)] [.ret, .xp, .ret] := by
      exact scores_cons [.ret, .xp, .ret] p_left_step_7
    _ = endpointScores matrix ![((1 / 12) + (-11 / 45) * s), ((13 / 12) + (-11 / 45) * s),
        ((-1 / 12) + (16 / 45) * s)] [.xp, .ret] := by
      exact scores_cons [.xp, .ret] p_left_step_8
    _ = endpointScores matrix ![((-13 / 45) * s), ((-7 / 60) + (4 / 9) * s),
        ((-1 / 6) + (14 / 45) * s)] [.ret] := by
      exact scores_cons [.ret] p_left_step_9
    _ = endpointScores matrix ![((-13 / 45) * s), ((-7 / 60) + (4 / 9) * s),
        ((-1 / 6) + (14 / 45) * s)] [] := by
      exact scores_cons [] p_left_step_10
    _ = raw gP (ell + c) := by
      funext j
      fin_cases j <;>
        simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', endpointScores,
          List.foldl_nil, raw, chart, gP, d, t, r, ell, c, b] <;> ring

private theorem p_right :
    endpointScores matrix (chart cut) P.edges = raw gP (cut + c) := by
  change endpointScores matrix (chart cut) [.ym, .ret, .yp, .ret, .xp, .ret, .ym, .ret, .xp,
      .ret] = _
  have hin : (chart cut : Score) = ![0, ((131 / 150) + (-1 / 5) * s),
      ((247 / 300) + (-1 / 3) * s)] := by
    funext j
    fin_cases j <;>
      simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', chart, d, t, r, ell,
        cut, h, e, b, v] <;> ring
  calc
    _ = endpointScores matrix ![0, ((131 / 150) + (-1 / 5) * s),
      ((247 / 300) + (-1 / 3) * s)] [.ym, .ret, .yp, .ret, .xp, .ret, .ym, .ret, .xp,
      .ret] :=
      congrArg (fun q => endpointScores matrix q [.ym, .ret, .yp, .ret, .xp, .ret, .ym, .ret, .xp,
      .ret]) hin
    _ = endpointScores matrix ![((1 / 6) + (-1 / 15) * s), ((26 / 25) + (-4 / 15) * s),
        ((49 / 100) + (-1 / 5) * s)] [.ret, .yp, .ret, .xp, .ret, .ym, .ret, .xp, .ret] := by
      exact scores_cons [.ret, .yp, .ret, .xp, .ret, .ym, .ret,
          .xp, .ret] p_right_step_1
    _ = endpointScores matrix ![((1 / 6) + (-1 / 15) * s), ((26 / 25) + (-4 / 15) * s),
        ((49 / 100) + (-1 / 5) * s)] [.yp, .ret, .xp, .ret, .ym, .ret, .xp, .ret] := by
      exact scores_cons [.yp, .ret, .xp, .ret, .ym, .ret, .xp,
          .ret] p_right_step_2
    _ = endpointScores matrix ![((-2 / 15) * s), ((131 / 150) + (-1 / 3) * s),
        ((247 / 300) + (-1 / 15) * s)] [.ret, .xp, .ret, .ym, .ret, .xp, .ret] := by
      exact scores_cons [.ret, .xp, .ret, .ym, .ret, .xp,
          .ret] p_right_step_3
    _ = endpointScores matrix ![((-2 / 15) * s), ((131 / 150) + (-1 / 3) * s),
        ((247 / 300) + (-1 / 15) * s)] [.xp, .ret, .ym, .ret, .xp, .ret] := by
      exact scores_cons [.xp, .ret, .ym, .ret, .xp,
          .ret] p_right_step_4
    _ = endpointScores matrix ![((-1 / 12) + (-8 / 45) * s), ((11 / 12) + (-8 / 45) * s),
        ((37 / 50) + (-1 / 9) * s)] [.ret, .ym, .ret, .xp, .ret] := by
      exact scores_cons [.ret, .ym, .ret, .xp, .ret] p_right_step_5
    _ = endpointScores matrix ![((-1 / 12) + (-8 / 45) * s), ((11 / 12) + (-8 / 45) * s),
        ((37 / 50) + (-1 / 9) * s)] [.ym, .ret, .xp, .ret] := by
      exact scores_cons [.ym, .ret, .xp, .ret] p_right_step_6
    _ = endpointScores matrix ![((1 / 12) + (-11 / 45) * s), ((13 / 12) + (-11 / 45) * s),
        ((61 / 150) + (1 / 45) * s)] [.ret, .xp, .ret] := by
      exact scores_cons [.ret, .xp, .ret] p_right_step_7
    _ = endpointScores matrix ![((1 / 12) + (-11 / 45) * s), ((13 / 12) + (-11 / 45) * s),
        ((61 / 150) + (1 / 45) * s)] [.xp, .ret] := by
      exact scores_cons [.xp, .ret] p_right_step_8
    _ = endpointScores matrix ![((-13 / 45) * s), ((28 / 75) + (1 / 9) * s),
        ((97 / 300) + (-1 / 45) * s)] [.ret] := by
      exact scores_cons [.ret] p_right_step_9
    _ = endpointScores matrix ![((-13 / 45) * s), ((28 / 75) + (1 / 9) * s),
        ((97 / 300) + (-1 / 45) * s)] [] := by
      exact scores_cons [] p_right_step_10
    _ = raw gP (cut + c) := by
      funext j
      fin_cases j <;>
        simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', endpointScores,
          List.foldl_nil, raw, chart, gP, d, t, r, ell, cut, c, h, e, b, v] <;> ring

private theorem m_left :
    endpointScores matrix (chart cut) M.edges = raw gM (cut - h) := by
  change endpointScores matrix (chart cut) [.yp, .ret, .ym, .ret, .xp, .ret, .xp, .ret, .xp,
      .ret] = _
  have hin : (chart cut : Score) = ![0, ((131 / 150) + (-1 / 5) * s),
      ((247 / 300) + (-1 / 3) * s)] := by
    funext j
    fin_cases j <;>
      simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', chart, d, t, r, ell,
        cut, h, e, b, v] <;> ring
  calc
    _ = endpointScores matrix ![0, ((131 / 150) + (-1 / 5) * s),
      ((247 / 300) + (-1 / 3) * s)] [.yp, .ret, .ym, .ret, .xp, .ret, .xp, .ret, .xp,
      .ret] :=
      congrArg (fun q => endpointScores matrix q [.yp, .ret, .ym, .ret, .xp, .ret, .xp, .ret, .xp,
      .ret]) hin
    _ = endpointScores matrix ![((-1 / 6) + (-1 / 15) * s), ((53 / 75) + (-4 / 15) * s),
        ((5 / 6) + (-1 / 15) * s)] [.ret, .ym, .ret, .xp, .ret, .xp, .ret, .xp, .ret] := by
      exact scores_cons [.ret, .ym, .ret, .xp, .ret, .xp, .ret,
          .xp, .ret] m_left_step_1
    _ = endpointScores matrix ![((-1 / 6) + (-1 / 15) * s), ((53 / 75) + (-4 / 15) * s),
        ((5 / 6) + (-1 / 15) * s)] [.ym, .ret, .xp, .ret, .xp, .ret, .xp, .ret] := by
      exact scores_cons [.ym, .ret, .xp, .ret, .xp, .ret, .xp,
          .ret] m_left_step_2
    _ = endpointScores matrix ![((-2 / 15) * s), ((131 / 150) + (-1 / 3) * s),
        ((1 / 3) + (-2 / 15) * s)] [.ret, .xp, .ret, .xp, .ret, .xp, .ret] := by
      exact scores_cons [.ret, .xp, .ret, .xp, .ret, .xp,
          .ret] m_left_step_3
    _ = endpointScores matrix ![((-2 / 15) * s), ((131 / 150) + (-1 / 3) * s),
        ((1 / 3) + (-2 / 15) * s)] [.xp, .ret, .xp, .ret, .xp, .ret] := by
      exact scores_cons [.xp, .ret, .xp, .ret, .xp,
          .ret] m_left_step_4
    _ = endpointScores matrix ![((-1 / 12) + (-8 / 45) * s), ((3 / 10) + (-2 / 45) * s),
        ((1 / 4) + (-8 / 45) * s)] [.ret, .xp, .ret, .xp, .ret] := by
      exact scores_cons [.ret, .xp, .ret, .xp, .ret] m_left_step_5
    _ = endpointScores matrix ![((-1 / 12) + (-8 / 45) * s), ((3 / 10) + (-2 / 45) * s),
        ((1 / 4) + (-8 / 45) * s)] [.xp, .ret, .xp, .ret] := by
      exact scores_cons [.xp, .ret, .xp, .ret] m_left_step_6
    _ = endpointScores matrix ![((-1 / 6) + (-2 / 9) * s), ((13 / 60) + (-4 / 45) * s),
        ((1 / 6) + (-2 / 9) * s)] [.ret, .xp, .ret] := by
      exact scores_cons [.ret, .xp, .ret] m_left_step_7
    _ = endpointScores matrix ![((-1 / 6) + (-2 / 9) * s), ((13 / 60) + (-4 / 45) * s),
        ((1 / 6) + (-2 / 9) * s)] [.xp, .ret] := by
      exact scores_cons [.xp, .ret] m_left_step_8
    _ = endpointScores matrix ![((-1 / 4) + (-4 / 15) * s), ((2 / 15) + (-2 / 15) * s),
        ((1 / 12) + (-4 / 15) * s)] [.ret] := by
      exact scores_cons [.ret] m_left_step_9
    _ = endpointScores matrix ![((-1 / 4) + (-4 / 15) * s), ((2 / 15) + (-2 / 15) * s),
        ((1 / 12) + (-4 / 15) * s)] [] := by
      exact scores_cons [] m_left_step_10
    _ = raw gM (cut - h) := by
      funext j
      fin_cases j <;>
        simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', endpointScores,
          List.foldl_nil, raw, chart, gM, d, t, r, ell, cut, h, e, b, v] <;> ring

private theorem m_right :
    endpointScores matrix (chart top) M.edges = raw gM (top - h) := by
  change endpointScores matrix (chart top) [.yp, .ret, .ym, .ret, .xp, .ret, .xp, .ret, .xp,
      .ret] = _
  have hin : (chart top : Score) = ![0, ((28 / 75) + (2 / 5) * s),
      ((97 / 300) + (4 / 15) * s)] := by
    funext j
    fin_cases j <;>
      simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', chart, d, t, r, ell,
        top, width, c, h, e, b, v] <;> ring
  calc
    _ = endpointScores matrix ![0, ((28 / 75) + (2 / 5) * s),
      ((97 / 300) + (4 / 15) * s)] [.yp, .ret, .ym, .ret, .xp, .ret, .xp, .ret, .xp,
      .ret] :=
      congrArg (fun q => endpointScores matrix q [.yp, .ret, .ym, .ret, .xp, .ret, .xp, .ret, .xp,
      .ret]) hin
    _ = endpointScores matrix ![((-1 / 6) + (-1 / 15) * s), ((31 / 150) + (1 / 3) * s),
        ((5 / 6) + (-1 / 15) * s)] [.ret, .ym, .ret, .xp, .ret, .xp, .ret, .xp, .ret] := by
      exact scores_cons [.ret, .ym, .ret, .xp, .ret, .xp, .ret,
          .xp, .ret] m_right_step_1
    _ = endpointScores matrix ![((-1 / 6) + (-1 / 15) * s), ((31 / 150) + (1 / 3) * s),
        ((5 / 6) + (-1 / 15) * s)] [.ym, .ret, .xp, .ret, .xp, .ret, .xp, .ret] := by
      exact scores_cons [.ym, .ret, .xp, .ret, .xp, .ret, .xp,
          .ret] m_right_step_2
    _ = endpointScores matrix ![((-2 / 15) * s), ((28 / 75) + (4 / 15) * s),
        ((-1 / 6) + (7 / 15) * s)] [.ret, .xp, .ret, .xp, .ret, .xp, .ret] := by
      exact scores_cons [.ret, .xp, .ret, .xp, .ret, .xp,
          .ret] m_right_step_3
    _ = endpointScores matrix ![((-2 / 15) * s), ((28 / 75) + (4 / 15) * s),
        ((-1 / 6) + (7 / 15) * s)] [.xp, .ret, .xp, .ret, .xp, .ret] := by
      exact scores_cons [.xp, .ret, .xp, .ret, .xp,
          .ret] m_right_step_4
    _ = endpointScores matrix ![((-1 / 12) + (-8 / 45) * s), ((-1 / 5) + (5 / 9) * s),
        ((-1 / 4) + (19 / 45) * s)] [.ret, .xp, .ret, .xp, .ret] := by
      exact scores_cons [.ret, .xp, .ret, .xp, .ret] m_right_step_5
    _ = endpointScores matrix ![((-1 / 12) + (-8 / 45) * s), ((-1 / 5) + (5 / 9) * s),
        ((-1 / 4) + (19 / 45) * s)] [.xp, .ret, .xp, .ret] := by
      exact scores_cons [.xp, .ret, .xp, .ret] m_right_step_6
    _ = endpointScores matrix ![((-1 / 6) + (-2 / 9) * s), ((-17 / 60) + (23 / 45) * s),
        ((-1 / 3) + (17 / 45) * s)] [.ret, .xp, .ret] := by
      exact scores_cons [.ret, .xp, .ret] m_right_step_7
    _ = endpointScores matrix ![((-1 / 6) + (-2 / 9) * s), ((-17 / 60) + (23 / 45) * s),
        ((-1 / 3) + (17 / 45) * s)] [.xp, .ret] := by
      exact scores_cons [.xp, .ret] m_right_step_8
    _ = endpointScores matrix ![((-1 / 4) + (-4 / 15) * s), ((-11 / 30) + (7 / 15) * s),
        ((-5 / 12) + (1 / 3) * s)] [.ret] := by
      exact scores_cons [.ret] m_right_step_9
    _ = endpointScores matrix ![((-1 / 4) + (-4 / 15) * s), ((-11 / 30) + (7 / 15) * s),
        ((-5 / 12) + (1 / 3) * s)] [] := by
      exact scores_cons [] m_right_step_10
    _ = raw gM (top - h) := by
      funext j
      fin_cases j <;>
        simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', endpointScores,
          List.foldl_nil, raw, chart, gM, d, t, r, ell, top, width, c, h, e, b, v] <;> ring

private theorem s_left :
    endpointScores matrix (chart ell) S.edges = suffixRow ell := by
  change endpointScores matrix (chart ell) [.xm, .ret] = _
  have hin : (chart ell : Score) = ![0, ((23 / 60) + (2 / 15) * s), (1 / 3)] := by
    funext j
    fin_cases j <;>
      simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', chart, d, t, r, ell] <;> ring
  calc
    _ = endpointScores matrix ![0, ((23 / 60) + (2 / 15) * s), (1 / 3)] [.xm, .ret] :=
      congrArg (fun q => endpointScores matrix q [.xm, .ret]) hin
    _ = endpointScores matrix ![((1 / 4) + (-2 / 45) * s), ((-11 / 30) + (4 / 45) * s),
        ((7 / 12) + (-2 / 45) * s)] [.ret] := by
      exact scores_cons [.ret] s_left_step_1
    _ = endpointScores matrix ![((-11 / 30) + (4 / 45) * s), ((-11 / 30) + (4 / 45) * s),
        ((7 / 12) + (-2 / 45) * s)] [] := by
      exact scores_cons [] s_left_step_2
    _ = suffixRow ell := by
      funext j
      fin_cases j <;>
        simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', endpointScores,
          List.foldl_nil, suffixRow, d, t, r, ell] <;> ring

private theorem s_right :
    endpointScores matrix (chart top) S.edges = suffixRow top := by
  change endpointScores matrix (chart top) [.xm, .ret] = _
  have hin : (chart top : Score) = ![0, ((28 / 75) + (2 / 5) * s),
      ((97 / 300) + (4 / 15) * s)] := by
    funext j
    fin_cases j <;>
      simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', chart, d, t, r, ell,
        top, width, c, h, e, b, v] <;> ring
  calc
    _ = endpointScores matrix ![0, ((28 / 75) + (2 / 5) * s),
      ((97 / 300) + (4 / 15) * s)] [.xm, .ret] :=
      congrArg (fun q => endpointScores matrix q [.xm, .ret]) hin
    _ = endpointScores matrix ![((1 / 4) + (-2 / 45) * s), ((-113 / 300) + (16 / 45) * s),
        ((43 / 75) + (2 / 9) * s)] [.ret] := by
      exact scores_cons [.ret] s_right_step_1
    _ = endpointScores matrix ![((-113 / 300) + (16 / 45) * s), ((-113 / 300) + (16 / 45) * s),
        ((43 / 75) + (2 / 9) * s)] [] := by
      exact scores_cons [] s_right_step_2
    _ = suffixRow top := by
      funext j
      fin_cases j <;>
        simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', endpointScores,
          List.foldl_nil, suffixRow, d, t, r, ell, top, width, c, h, e, b, v] <;> ring

/-- The twelve-edge physical entry from the free-start zero row. -/
theorem entry_output :
    endpointScores matrix ((fun _ => 0)) E.edges = raw gE z₀ := by
  change endpointScores matrix ((fun _ => 0)) [.xp, .ret, .ym, .ret, .yp, .ret, .xp, .ret, .ym,
      .ret, .xp, .ret] = _
  have hin : ((fun _ => 0) : Score) = ![0, 0, 0] := by
    funext j
    fin_cases j <;> rfl
  calc
    _ = endpointScores matrix ![0, 0, 0] [.xp, .ret, .ym, .ret, .yp, .ret, .xp, .ret, .ym,
      .ret, .xp, .ret] :=
      congrArg (fun q => endpointScores matrix q [.xp, .ret, .ym, .ret, .yp, .ret, .xp, .ret, .ym,
      .ret, .xp, .ret]) hin
    _ = endpointScores matrix ![((-1 / 12) + (-2 / 45) * s), ((-1 / 30) + (4 / 45) * s),
        ((-1 / 12) + (-2 / 45) * s)] [.ret, .ym, .ret, .yp, .ret, .xp, .ret, .ym, .ret, .xp,
        .ret] := by
      exact scores_cons [.ret, .ym, .ret, .yp, .ret, .xp, .ret,
          .ym, .ret, .xp, .ret] entry_output_step_1
    _ = endpointScores matrix ![((-1 / 12) + (-2 / 45) * s), ((-1 / 30) + (4 / 45) * s),
        ((-1 / 12) + (-2 / 45) * s)] [.ym, .ret, .yp, .ret, .xp, .ret, .ym, .ret, .xp, .ret] := by
      exact scores_cons [.ym, .ret, .yp, .ret, .xp, .ret, .ym,
          .ret, .xp, .ret] entry_output_step_2
    _ = endpointScores matrix ![((-5 / 12) + (4 / 45) * s), ((2 / 15) + (1 / 45) * s),
        ((-5 / 12) + (4 / 45) * s)] [.ret, .yp, .ret, .xp, .ret, .ym, .ret, .xp, .ret] := by
      exact scores_cons [.ret, .yp, .ret, .xp, .ret, .ym, .ret,
          .xp, .ret] entry_output_step_3
    _ = endpointScores matrix ![((-5 / 12) + (4 / 45) * s), ((2 / 15) + (1 / 45) * s),
        ((-5 / 12) + (4 / 45) * s)] [.yp, .ret, .xp, .ret, .ym, .ret, .xp, .ret] := by
      exact scores_cons [.yp, .ret, .xp, .ret, .ym, .ret, .xp,
          .ret] entry_output_step_4
    _ = endpointScores matrix ![((-7 / 12) + (1 / 45) * s), ((-1 / 30) + (-2 / 45) * s),
        ((-1 / 12) + (2 / 9) * s)] [.ret, .xp, .ret, .ym, .ret, .xp, .ret] := by
      exact scores_cons [.ret, .xp, .ret, .ym, .ret, .xp,
          .ret] entry_output_step_5
    _ = endpointScores matrix ![((-7 / 12) + (1 / 45) * s), ((-1 / 30) + (-2 / 45) * s),
        ((-1 / 12) + (2 / 9) * s)] [.xp, .ret, .ym, .ret, .xp, .ret] := by
      exact scores_cons [.xp, .ret, .ym, .ret, .xp,
          .ret] entry_output_step_6
    _ = endpointScores matrix ![((-2 / 3) + (-1 / 45) * s), ((2 / 15) + (2 / 45) * s),
        ((-1 / 6) + (8 / 45) * s)] [.ret, .ym, .ret, .xp, .ret] := by
      exact scores_cons [.ret, .ym, .ret, .xp,
          .ret] entry_output_step_7
    _ = endpointScores matrix ![((-2 / 3) + (-1 / 45) * s), ((2 / 15) + (2 / 45) * s),
        ((-1 / 6) + (8 / 45) * s)] [.ym, .ret, .xp, .ret] := by
      exact scores_cons [.ym, .ret, .xp, .ret] entry_output_step_8
    _ = endpointScores matrix ![((-1 / 2) + (-4 / 45) * s), ((3 / 10) + (-1 / 45) * s),
        ((-1 / 2) + (14 / 45) * s)] [.ret, .xp, .ret] := by
      exact scores_cons [.ret, .xp, .ret] entry_output_step_9
    _ = endpointScores matrix ![((-1 / 2) + (-4 / 45) * s), ((3 / 10) + (-1 / 45) * s),
        ((-1 / 2) + (14 / 45) * s)] [.xp, .ret] := by
      exact scores_cons [.xp, .ret] entry_output_step_10
    _ = endpointScores matrix ![((-7 / 12) + (-2 / 15) * s), ((-8 / 15) + (2 / 5) * s),
        ((-7 / 12) + (4 / 15) * s)] [.ret] := by
      exact scores_cons [.ret] entry_output_step_11
    _ = endpointScores matrix ![((-7 / 12) + (-2 / 15) * s), ((-8 / 15) + (2 / 5) * s),
        ((-7 / 12) + (4 / 15) * s)] [] := by
      exact scores_cons [] entry_output_step_12
    _ = raw gE z₀ := by
      funext j
      fin_cases j <;>
        simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', endpointScores,
          List.foldl_nil, raw, chart, gE, z₀, d, t, r, b] <;> ring

private theorem update_three (A : Payoff) (x : Score) (j : Fin 3) :
    endpointUpdate A x j = min (x 0 + A 0 j) (min (x 1 + A 1 j) (x 2 + A 2 j)) := by
  apply le_antisymm
  · exact le_min (endpointUpdate_le A x 0 j)
      (le_min (endpointUpdate_le A x 1 j) (endpointUpdate_le A x 2 j))
  · unfold endpointUpdate
    apply Finset.le_inf' Finset.univ_nonempty _
    intro i _
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)

/-- A complete physical matrix on this chart has exactly two affine
competitors per column, including the true raw common coordinate. -/
private theorem chart_update (A : Payoff) (z : ℝ) (j : Fin 3) :
    endpointUpdate A (chart z) j =
      min (z + min (d + A 1 j) (A 2 j)) (A 0 j) := by
  rw [update_three]
  change min (0 + A 0 j) (min (z + d + A 1 j) (z + A 2 j)) = _
  have hm : min (z + d + A 1 j) (z + A 2 j) =
      z + min (d + A 1 j) (A 2 j) := by
    rcases le_total (d + A 1 j) (A 2 j) with hh | hh
    · rw [min_eq_left hh, min_eq_left (by linarith only [hh])]
      ring
    · rw [min_eq_right hh, min_eq_right (by linarith only [hh])]
  rw [zero_add, hm, min_comm]

/-- This uses the original full three-by-three product, not a chart map
supplied as an axiom. It also permits singleton closed intervals. -/
private theorem chart_envelope (f : Edge) (tail : List Edge) (lo hi z : ℝ)
    (hz : z ∈ Set.Icc lo hi) (j : Fin 3) :
    endpointScores matrix (chart z) (f :: tail) j =
      min (z - lo + endpointScores matrix (chart lo) (f :: tail) j)
        (endpointScores matrix (chart hi) (f :: tail) j) := by
  let A := wordProduct matrix f tail
  have hf (q : ℝ) : endpointScores matrix (chart q) (f :: tail) j =
      min (q + min (d + A 1 j) (A 2 j)) (A 0 j) := by
    rw [endpointScores_eq_wordProduct]
    exact chart_update A q j
  rw [hf z, hf lo, hf hi]
  exact Q61EndpointEnvelope.min_translate_reconstruct _ _ hz.1 hz.2

private theorem return_of_endpoints (f : Edge) (tail : List Edge)
    (gain shift lo hi : ℝ)
    (hlo : endpointScores matrix (chart lo) (f :: tail) = raw gain (lo + shift))
    (hhi : endpointScores matrix (chart hi) (f :: tail) = raw gain (hi + shift))
    {z : ℝ} (hz : z ∈ Set.Icc lo hi) :
    endpointScores matrix (chart z) (f :: tail) = raw gain (z + shift) := by
  funext j
  rw [chart_envelope f tail lo hi z hz j, congrFun hlo j, congrFun hhi j]
  fin_cases j
  · change min (z - lo + (gain + 0)) (gain + 0) = gain + 0
    rw [min_eq_right (by linarith only [hz.1])]
  · change min (z - lo + (gain + (lo + shift + d)))
        (gain + (hi + shift + d)) = gain + (z + shift + d)
    rw [min_eq_left (by linarith only [hz.2])]
    ring
  · change min (z - lo + (gain + (lo + shift)))
        (gain + (hi + shift)) = gain + (z + shift)
    rw [min_eq_left (by linarith only [hz.2])]
    ring

private theorem affine_of_endpoints (f : Edge) (tail : List Edge)
    (lo hi : ℝ) (offset : Score)
    (hlo : endpointScores matrix (chart lo) (f :: tail) = fun j => lo + offset j)
    (hhi : endpointScores matrix (chart hi) (f :: tail) = fun j => hi + offset j)
    {z : ℝ} (hz : z ∈ Set.Icc lo hi) :
    endpointScores matrix (chart z) (f :: tail) = fun j => z + offset j := by
  funext j
  rw [chart_envelope f tail lo hi z hz j, congrFun hlo j, congrFun hhi j]
  rw [min_eq_left (by linarith only [hz.2])]
  ring

/-- Equation (213.5), first line, at the exact fixture. -/
theorem I_return {z : ℝ} (hz : z ∈ Set.Icc ell top) :
    endpointScores matrix (chart z) I.edges = raw gI z := by
  have hlo : endpointScores matrix (chart ell) [.xp, .ret] = raw gI ell := i_left
  have hhi : endpointScores matrix (chart top) [.xp, .ret] = raw gI top := i_right
  change endpointScores matrix (chart z) [.xp, .ret] = _
  simpa only [add_zero] using
    return_of_endpoints .xp [.ret] gI 0 ell top
      (by simpa only [add_zero] using hlo)
      (by simpa only [add_zero] using hhi) hz

/-- The below-cut return, including its right contact. No endpoint
comparison is a hypothesis: both were checked on the literal edges above. -/
theorem P_return {z : ℝ} (hz : z ∈ Set.Icc ell cut) :
    endpointScores matrix (chart z) P.edges = raw gP (z + c) := by
  exact return_of_endpoints .ym [.ret, .yp, .ret, .xp, .ret, .ym, .ret, .xp, .ret]
    gP c ell cut p_left p_right hz

/-- The above-cut return, including its left contact. -/
theorem M_return {z : ℝ} (hz : z ∈ Set.Icc cut top) :
    endpointScores matrix (chart z) M.edges = raw gM (z - h) := by
  have hlo : endpointScores matrix (chart cut)
      [.yp, .ret, .ym, .ret, .xp, .ret, .xp, .ret, .xp, .ret] = raw gM (cut - h) := m_left
  have hhi : endpointScores matrix (chart top)
      [.yp, .ret, .ym, .ret, .xp, .ret, .xp, .ret, .xp, .ret] = raw gM (top - h) := m_right
  change endpointScores matrix (chart z)
    [.yp, .ret, .ym, .ret, .xp, .ret, .xp, .ret, .xp, .ret] = _
  simpa only [sub_eq_add_neg] using
    return_of_endpoints .yp [.ret, .ym, .ret, .xp, .ret, .xp, .ret, .xp, .ret]
      gM (-h) cut top (by simpa only [sub_eq_add_neg] using hlo)
      (by simpa only [sub_eq_add_neg] using hhi) hz

/-- Equation (213.6), with the full raw third coordinate retained. -/
theorem suffix_return {z : ℝ} (hz : z ∈ Set.Icc ell top) :
    endpointScores matrix (chart z) S.edges = suffixRow z := by
  let offset : Score := ![d - 1 + (1 - t) / 3, d - 1 + (1 - t) / 3, (1 - t) / 3]
  have hh (q : ℝ) : suffixRow q = fun j => q + offset j := by
    funext j
    fin_cases j <;> dsimp [suffixRow, offset] <;> ring
  have hlo : endpointScores matrix (chart ell) [.xm, .ret] =
      fun j => ell + offset j := s_left.trans (hh ell)
  have hhi : endpointScores matrix (chart top) [.xm, .ret] =
      fun j => top + offset j := s_right.trans (hh top)
  exact (affine_of_endpoints .xm [.ret] ell top offset hlo hhi hz).trans (hh z).symm

private theorem d_nonneg : 0 ≤ d := by
  dsimp [d, t, r]
  linarith only [root_bounds.1]

/-- `gain` is the actual least raw coordinate when the chart phase is
nonnegative, not just a formal shift in a projective row. -/
private theorem raw_minimum (gain z : ℝ) (hz : 0 ≤ z) :
    Finset.univ.inf' Finset.univ_nonempty (raw gain z) = gain := by
  apply le_antisymm
  · have hh := Finset.inf'_le (raw gain z) (Finset.mem_univ (0 : Fin 3))
    simpa only [raw, chart, Matrix.cons_val_zero, add_zero] using hh
  · apply Finset.le_inf' Finset.univ_nonempty _
    intro j _
    fin_cases j <;> norm_num [raw, chart] <;> linarith only [hz, d_nonneg]

/-- A downstream physical residual formula. For any actually reached raw
chart row at A, the SAME legal two-edge suffix reads out its phase with
slope one, after subtracting the prefix's actual offline Bob payoff. -/
theorem physical_suffix_residual (pre : graph.Walk .a .a) (gain z : ℝ)
    (hz : z ∈ Set.Icc ell top)
    (hpre : endpointScores matrix (fun _ => 0) pre.edges = raw gain z) :
    matrixMinimum matrix (pre.append S).edges - matrixMinimum matrix pre.edges =
      z + d - 1 + (1 - t) / 3 := by
  have hz0 : 0 ≤ z := by dsimp [ell] at hz; linarith only [hz.1]
  have hpmin : matrixMinimum matrix pre.edges = gain := by
    rw [matrixMinimum_eq_inf, hpre]
    exact raw_minimum gain z hz0
  have hraw : raw gain z = fun i => chart z i + gain := by
    funext i
    dsimp [raw]
    ring
  have hout : endpointScores matrix (fun _ => 0) (pre.append S).edges =
      fun j => suffixRow z j + gain := by
    rw [EdgeGraph.Walk.edges_append]
    simp only [endpointScores, List.foldl_append]
    change endpointScores matrix (endpointScores matrix (fun _ => 0) pre.edges) S.edges = _
    rw [hpre, hraw, Q61TightWalkPayoff.endpointScores_add_const, suffix_return hz]
  have hd1 : d < 1 := by
    dsimp [d, t, r]
    linarith only [root_bounds.2]
  have houtmin : matrixMinimum matrix (pre.append S).edges =
      z + d - 1 + (1 - t) / 3 + gain := by
    rw [matrixMinimum_eq_inf, hout]
    apply le_antisymm
    · have hh := Finset.inf'_le (fun j => suffixRow z j + gain)
        (Finset.mem_univ (0 : Fin 3))
      simpa only [suffixRow, Matrix.cons_val_zero] using hh
    · apply Finset.le_inf' Finset.univ_nonempty _
      intro j _
      fin_cases j <;>
        simp only [suffixRow, Matrix.cons_val_zero', Matrix.cons_val_succ'] <;>
        linarith only [hd1]
  rw [houtmin, hpmin]
  ring

def clockGain : ℕ → ℝ
  | 0 => gE
  | n + 1 => if clockPhase n < cut then clockGain n + gP else clockGain n + gM

def clockPrefix : ℕ → graph.Walk .a .a
  | 0 => E
  | n + 1 => if clockPhase n < cut then (clockPrefix n).append P
      else (clockPrefix n).append M

theorem clockPrefix_row (n : ℕ) :
    endpointScores matrix (fun _ => 0) (clockPrefix n).edges =
      raw (clockGain n) (clockPhase n) := by
  induction n with
  | zero => simpa only [clockPrefix, clockGain, clockPhase] using entry_output
  | succ n ih =>
      by_cases hn : clockPhase n < cut
      · rw [clockPrefix, ite_eq_left hn, EdgeGraph.Walk.edges_append]
        simp only [endpointScores, List.foldl_append]
        change endpointScores matrix (endpointScores matrix (fun _ => 0) (clockPrefix n).edges) P.edges = _
        rw [ih]
        have hraw : raw (clockGain n) (clockPhase n) =
            fun i => chart (clockPhase n) i + clockGain n := by
          funext i; dsimp [raw]; ring
        rw [hraw, Q61TightWalkPayoff.endpointScores_add_const, P_return
          (by exact ⟨(clockPhase_mem n).1, hn.le⟩)]
        funext i
        simp only [clockGain, clockPhase, ite_eq_left hn, raw]
        ring
      · rw [clockPrefix, ite_eq_right hn, EdgeGraph.Walk.edges_append]
        simp only [endpointScores, List.foldl_append]
        change endpointScores matrix (endpointScores matrix (fun _ => 0) (clockPrefix n).edges) M.edges = _
        rw [ih]
        have hraw : raw (clockGain n) (clockPhase n) =
            fun i => chart (clockPhase n) i + clockGain n := by
          funext i; dsimp [raw]; ring
        rw [hraw, Q61TightWalkPayoff.endpointScores_add_const, M_return
          (by
            constructor
            · exact le_of_not_gt hn
            · exact (clockPhase_mem n).2)]
        funext i
        simp only [clockGain, clockPhase, ite_eq_right hn, raw]
        ring

end

end Q61TwoBelowNativeReturns
