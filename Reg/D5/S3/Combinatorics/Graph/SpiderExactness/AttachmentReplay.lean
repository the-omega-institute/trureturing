import D5.S3.Combinatorics.Graph.SpiderExactness.AttachmentReplay
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FinCases

namespace Reg.D5.S3.Combinatorics.Graph.SpiderExactness.AttachmentReplay
open _root_.D5.S3.Combinatorics.Graph.SpiderExactness.AttachmentReplay
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open SimpleGraph LeanInformationAudit
noncomputable section

private theorem smallExact {n : Nat} (hn : n < 6) (G : SimpleGraph (Fin n)) : Exact G := by
  intro e
  have h := Fintype.card_le_of_injective e e.injective
  simp at h
  omega

namespace One

private theorem emptyFails : ¬ RepCover 1 [] := by
  intro h
  obtain ⟨m, hm, _⟩ := h ⊤ connected_top (smallExact (by decide) _)
  simp at hm

private theorem consCovers (mask : Nat) (rest : List Nat) : RepCover 1 (mask :: rest) := by
  intro G hconn hExact
  obtain ⟨_, _, ⟨iso⟩⟩ := rep_cover_one G hconn hExact
  have graphSubsingleton : Subsingleton (SimpleGraph (Fin 1)) :=
    SimpleGraph.subsingleton_iff.mpr inferInstance
  refine ⟨mask, List.Mem.head _, ⟨?_⟩⟩
  exact cast (congrArg (SimpleGraph.Iso G) (graphSubsingleton.elim _ _)) iso

private def coverDecision : (xs : List Nat) → Decidable (RepCover 1 xs)
  | [] => .isFalse emptyFails
  | mask :: rest => .isTrue (consCovers mask rest)

abbrev sig : Signature := signature Unit (fun _ => List Nat) (fun _ => Bool)
def actual : Realization sig := realize sig
  (fun _ _ xs => @decide (RepCover 1 xs) (coverDecision xs)) (fun e => nomatch e)
def bad : Realization sig := realize sig (fun _ _ _ => false) (fun e => nomatch e)
abbrev arena : Arena where
  signature := sig
  Law R := R.readout () () [0] = true
private theorem rejected : ¬ arena.Law bad := by decide

def evidence : Registration arena (type_of% (@rep_cover_one)) where
  actual := actual
  bridge := by simp [actual, realize]
  variation := ⟨by simpa [actual, realize] using rep_cover_one, bad, rejected⟩
  sensitivity := sensitivity arena.Law actual bad rejected
  dependence := by
    intro role
    refine ⟨(), [0], [], ?_⟩
    change @decide (RepCover 1 [0]) (coverDecision [0]) ≠
      @decide (RepCover 1 []) (coverDecision [])
    decide

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rep_cover_one) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.SpiderExactness.AttachmentReplay.One.unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.SpiderExactness.AttachmentReplay.One.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ xs => @decide (RepCover 1 xs) (coverDecision xs)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.SpiderExactness.AttachmentReplay
    definition := none
    coordinates := #[]
    readouts := #[{path := #[], stateBinder := 0, functionOperand := false, stateOperand := some #["arg"], booleanPredicate := true}]}
  continuation := .unknown
  familyRecord := none
  options := #[]
end One

namespace Step
abbrev Params := Sigma fun _ : Nat => Sigma fun _ : List Nat => Nat
abbrev sig : Signature := signature Params (fun _ => List Nat) (fun _ => Bool)
def actual : Realization sig := realize sig (fun _ p block => checkAttachment (p.1 + 1) p.2.1 p.2.2 block) (fun e => nomatch e)
def bad : Realization sig := realize sig (fun _ _ _ => true) (fun e => nomatch e)
abbrev arena : Arena where
  signature := sig
  Law R := ∀ {n : Nat} {prev next : List Nat} {codes : List (List Nat)},
    0 < n → RepCover n prev →
    prev.all (fun m => decide (m < 2 ^ (n * (n - 1) / 2))) = true →
    List.Forall₂ (fun parent block => R.readout () ⟨n, next, parent⟩ block = true) prev codes →
    RepCover (n + 1) next
private theorem rejected : ¬ arena.Law bad := by
  intro h
  have c : RepCover 2 [] := @h 1 [0] [] [[]] (by decide) rep_cover_one (by decide) (List.Forall₂.cons rfl .nil)
  obtain ⟨m, hm, _⟩ := c ⊤ connected_top (smallExact (by decide) _)
  simp at hm

def evidence : Registration arena (type_of% (@rep_cover_step)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rep_cover_step, bad, rejected⟩
  sensitivity := sensitivity arena.Law actual bad rejected
  dependence := by
    intro role
    cases role
    exact ⟨⟨1, [1], 0⟩, [], [17], by decide⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rep_cover_step) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.SpiderExactness.AttachmentReplay.Step.unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.SpiderExactness.AttachmentReplay.Step.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p block => checkAttachment (p.1 + 1) p.2.1 p.2.2 block) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.SpiderExactness.AttachmentReplay
    definition := none
    coordinates := #[0,2,7]
    readouts := #[{path := #["body","body","body","body","body","body","body","domain","fn","fn","arg","body","body","fn","arg"], stateBinder := 8, functionOperand := false, stateOperand := none, booleanPredicate := false}]}
  continuation := .unknown
  familyRecord := none
  options := #[]
end Step

namespace Path

section CoverCertificate

-- The order-six cover and checked paths supply inhabited premises for the intervention.
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

-- Source certificate.json SHA-256 20905c83344afafcaaa1dd49a4f27c660610b59a5ef14666cd0e12a90f03b108
-- Every row is one code for AttachmentReplay.checkAttachment.
-- Within each block, rows are ordered by the nonzero neighbor mask, starting at one.

private def reps1 : List Nat := [0]
private def reps2 : List Nat := [1]
private def reps3 : List Nat := [3, 7]
private def reps4 : List Nat := [11, 19, 27, 51, 59, 63]
private def reps5 : List Nat := [
  75, 139, 203, 395, 459, 907, 971, 211, 275,
  339, 467, 787, 851, 979, 347, 731, 923, 987,
  1011, 1019, 1023
]
private def reps6 : List Nat := [
  1099, 2123, 3147, 6219, 7243, 14411, 15435, 30795, 31819,
  2187, 3211, 4235, 16523, 18571, 19595, 19659, 16779, 16843,
  8467, 10515, 24851, 10579
]

private def paths6 : List (List Nat) := [
  [1, 2, 3, 4],
  [1, 2, 3, 4],
  [1, 2, 3, 4],
  [1, 2, 3, 4],
  [1, 2, 3, 4],
  [1, 2, 3, 4],
  [1, 2, 3, 4],
  [1, 2, 3, 4],
  [1, 2, 3, 4],
  [0, 2, 4, 5],
  [1, 4, 2, 3],
  [0, 1, 4, 5],
  [0, 1, 4, 5],
  [0, 2, 4, 5],
  [1, 4, 2, 3],
  [1, 4, 2, 3],
  [0, 1, 4, 5],
  [1, 0, 2, 5],
  [0, 1, 3, 4],
  [0, 1, 3, 4],
  [0, 1, 3, 4],
  [0, 2, 3, 5]
]

/- Order 2 attachments in the order of `reps1`. -/

private def rows2_0 : List Nat := [17]

private def blocks2 : List (List Nat) := [rows2_0]

private theorem checked2 :
    List.Forall₂ (fun parent block => checkAttachment 2 reps2 parent block = true)
      reps1 blocks2 :=
  .cons (by rfl) <|
  .nil

private theorem cover2 : RepCover 2 reps2 :=
  rep_cover_step (by decide) rep_cover_one (by rfl) checked2

/- Order 3 attachments in the order of `reps2`. -/

private def rows3_0 : List Nat := [273, 259, 1297]

private def blocks3 : List (List Nat) := [rows3_0]

private theorem checked3 :
    List.Forall₂ (fun parent block => checkAttachment 3 reps3 parent block = true)
      reps2 blocks3 :=
  .cons (by rfl) <|
  .nil

private theorem cover3 : RepCover 3 reps3 :=
  rep_cover_step (by decide) cover2 (by rfl) checked3

/- Order 4 attachments in the order of `reps3`. -/

private def rows4_0 : List Nat := [3345, 11537, 19729, 11425, 19617, 27921, 36113]

private def rows4_1 : List Nat := [18833, 18819, 34993, 18483, 35217, 35203, 44305]

private def blocks4 : List (List Nat) := [rows4_0, rows4_1]

private theorem checked4 :
    List.Forall₂ (fun parent block => checkAttachment 4 reps4 parent block = true)
      reps3 blocks4 :=
  .cons (by rfl) <|
  .cons (by rfl) <|
  .nil

private theorem cover4 : RepCover 4 reps4 :=
  rep_cover_step (by decide) cover3 (by rfl) checked4

/- Order 5 attachments in the order of `reps4`. -/

private def rows5_0 : List Nat := [
  36113, 101649, 167185, 101537, 167073, 232721, 298257, 99745,
  165281, 231825, 297361, 231601, 297137, 363793, 429329
]

private def rows5_1 : List Nat := [
  94481, 92675, 494865, 560401, 625937, 216579, 691473, 559491,
  217489, 625027, 690563, 757009, 822545, 821635, 888081
]

private def rows5_2 : List Nat := [
  160017, 487697, 280001, 618657, 953617, 813249, 855321, 484673,
  283025, 676227, 1019153, 815265, 860585, 1084689, 1150225
]

private def rows5_3 : List Nat := [
  225553, 223747, 806081, 223299, 806417, 354819, 1075715, 221465,
  356625, 807299, 1077521, 806963, 1077409, 1074693, 1215761
]

private def rows5_4 : List Nat := [
  291089, 684305, 876825, 684193, 876713, 1068547, 1197449, 287001,
  422161, 880913, 1143057, 880801, 1142945, 1208593, 1281297
]

private def rows5_5 : List Nat := [
  1003921, 1003907, 1133761, 1003571, 1134097, 1134083, 1263153, 999987,
  1134993, 1134979, 1265841, 1134643, 1266065, 1266051, 1346833
]

private def blocks5 : List (List Nat) := [rows5_0, rows5_1, rows5_2, rows5_3, rows5_4, rows5_5]

private theorem checked5 :
    List.Forall₂ (fun parent block => checkAttachment 5 reps5 parent block = true)
      reps4 blocks5 :=
  .cons (by rfl) <|
  .cons (by rfl) <|
  .cons (by rfl) <|
  .cons (by rfl) <|
  .cons (by rfl) <|
  .cons (by rfl) <|
  .nil

private theorem cover5 : RepCover 5 reps5 :=
  rep_cover_step (by decide) cover4 (by rfl) checked5

/- Order 6 attachments in the order of `reps5`. -/

private def rows6_0 : List Nat := [
  363793, 888081, 1412369, 887969, 1412257, 1936657, 2460945, 886177, 1410465, 1935761, 2460049,
  1935537, 2459825, 2985233, 3509521, 864673, 1388961, 1921425, 2445713, 1921201, 2445489,
  2978065, 3502353, 1918513, 2442801, 2976273, 3500561, 2975937, 3500225, 4033809, 4558097
]

private def rows6_1 : List Nat := [
  830737, 5082385, 5606673, 6130961, 240144, 240144, 240144, 6130065, 175632, 175632, 175632,
  240144, 240144, 240144, 240144, 6655249, 1749393, 7179537, 7703825, 240144, 240144,
  240144, 240144, 175632, 175632, 175632, 175632, 240144, 240144, 240144, 240144
]

private def rows6_2 : List Nat := [
  1355025, 5549329, 2240977, 240144, 240144, 240144, 240144, 175632, 175632, 175632, 175632,
  240144, 240144, 240144, 240144, 5516625, 2273681, 7646481, 8228113, 240144, 240144,
  240144, 240144, 175632, 175632, 175632, 175632, 240144, 240144, 240144, 240144
]

private def rows6_3 : List Nat := [
  1879313, 232080, 232080, 240144, 240144, 240144, 240144, 175632, 175632, 175632, 175632,
  240144, 240144, 240144, 240144, 8752401, 2863377, 232080, 232080, 240144, 240144,
  240144, 240144, 175632, 175632, 175632, 175632, 240144, 240144, 240144, 240144
]

private def rows6_4 : List Nat := [
  2403601, 232080, 232080, 240144, 240144, 240144, 240144, 175632, 175632, 175632, 175632,
  240144, 240144, 240144, 240144, 9276689, 3387665, 232080, 232080, 240144, 240144,
  240144, 240144, 175632, 175632, 175632, 175632, 240144, 240144, 240144, 240144
]

private def rows6_5 : List Nat := [
  2927889, 232080, 232080, 240144, 240144, 240144, 240144, 175632, 175632, 175632, 175632,
  240144, 240144, 240144, 240144, 2886939, 3976465, 232080, 232080, 240144, 240144,
  240144, 240144, 175632, 175632, 175632, 175632, 240144, 240144, 240144, 240144
]

private def rows6_6 : List Nat := [
  3452177, 232080, 232080, 240144, 240144, 240144, 240144, 175632, 175632, 175632, 175632,
  240144, 240144, 240144, 240144, 3411227, 4500753, 232080, 232080, 240144, 240144,
  240144, 240144, 175632, 175632, 175632, 175632, 240144, 240144, 240144, 240144
]

private def rows6_7 : List Nat := [
  5484817, 5483011, 9057729, 305552, 305552, 305552, 305552, 306434, 161296, 306434, 161296,
  305552, 305552, 305552, 305552, 176528, 176528, 176528, 176528, 305552, 305552,
  305552, 305552, 176528, 176528, 176528, 176528, 305552, 305552, 305552, 305552
]

private def rows6_8 : List Nat := [
  6009105, 6531587, 362896, 6509635, 362896, 8564227, 362896, 9800977, 362896, 10325265, 362896,
  291972, 362896, 291972, 362896, 9793697, 362896, 234754, 362896, 10317985, 362896,
  234754, 362896, 10849553, 362896, 234754, 362896, 291972, 362896, 234754, 362896
]

private def rows6_9 : List Nat := [
  362896, 7055875, 362896, 305552, 362896, 305552, 362896, 10267011, 362896, 11373841, 362896,
  305552, 362896, 305552, 362896, 176528, 362896, 176528, 362896, 305552, 362896,
  305552, 362896, 176528, 362896, 176528, 362896, 305552, 362896, 305552, 362896
]

private def rows6_10 : List Nat := [
  362896, 7580163, 362896, 305552, 362896, 305552, 362896, 306434, 362896, 306434, 362896,
  305552, 362896, 305552, 362896, 176528, 362896, 176528, 362896, 305552, 362896,
  305552, 362896, 176528, 362896, 176528, 362896, 305552, 362896, 305552, 362896
]

private def rows6_11 : List Nat := [
  362896, 363778, 362896, 356484, 362896, 363778, 362896, 348182, 362896, 363778, 362896,
  356484, 362896, 363778, 362896, 338984, 362896, 363778, 362896, 356484, 362896,
  363778, 362896, 348182, 362896, 363778, 362896, 356484, 362896, 363778, 362896
]

private def rows6_12 : List Nat := [
  362896, 160400, 362896, 305552, 362896, 305552, 362896, 348182, 362896, 160400, 362896,
  305552, 362896, 305552, 362896, 176528, 362896, 176528, 362896, 305552, 362896,
  305552, 362896, 176528, 362896, 176528, 362896, 305552, 362896, 305552, 362896
]

private def rows6_13 : List Nat := [
  362896, 160400, 362896, 305552, 362896, 305552, 362896, 306434, 362896, 160400, 362896,
  305552, 362896, 305552, 362896, 176528, 362896, 176528, 362896, 305552, 362896,
  305552, 362896, 176528, 362896, 176528, 362896, 305552, 362896, 305552, 362896
]

private def rows6_14 : List Nat := [
  362896, 232080, 362896, 305552, 362896, 305552, 362896, 110112, 362896, 232080, 362896,
  305552, 362896, 305552, 362896, 176528, 362896, 176528, 362896, 305552, 362896,
  305552, 362896, 176528, 362896, 176528, 362896, 305552, 362896, 305552, 362896
]

private def rows6_15 : List Nat := [
  8106257, 167568, 167568, 305552, 305552, 305552, 305552, 175632, 175632, 175632, 175632,
  305552, 305552, 305552, 305552, 176528, 176528, 176528, 176528, 305552, 305552,
  305552, 305552, 176528, 176528, 176528, 176528, 305552, 305552, 305552, 305552
]

private def rows6_16 : List Nat := [
  362896, 232080, 362896, 240144, 362896, 240144, 362896, 175632, 362896, 175632, 362896,
  240144, 362896, 240144, 362896, 241922, 362896, 232080, 362896, 240144, 362896,
  240144, 362896, 175632, 362896, 175632, 362896, 240144, 362896, 240144, 362896
]

private def rows6_17 : List Nat := [
  362896, 232080, 362896, 305552, 362896, 305552, 362896, 175632, 362896, 175632, 362896,
  305552, 362896, 305552, 362896, 176528, 362896, 176528, 362896, 305552, 362896,
  305552, 362896, 176528, 362896, 176528, 362896, 305552, 362896, 305552, 362896
]

private def rows6_18 : List Nat := [
  362896, 289424, 362896, 305552, 362896, 305552, 362896, 306434, 362896, 289424, 362896,
  305552, 362896, 305552, 362896, 176528, 362896, 176528, 362896, 305552, 362896,
  305552, 362896, 176528, 362896, 176528, 362896, 305552, 362896, 305552, 362896
]

private def rows6_19 : List Nat := [
  362896, 289424, 362896, 305552, 362896, 305552, 362896, 175632, 362896, 175632, 362896,
  305552, 362896, 305552, 362896, 176528, 362896, 176528, 362896, 305552, 362896,
  305552, 362896, 176528, 362896, 176528, 362896, 305552, 362896, 305552, 362896
]

private def rows6_20 : List Nat := [
  363792, 289424, 363792, 305552, 363792, 305552, 363792, 306448, 363792, 306448, 363792,
  306448, 363792, 306448, 363792, 241936, 363792, 241936, 363792, 241936, 363792,
  241936, 363792, 306448, 363792, 306448, 363792, 306448, 363792, 306448, 363792
]

private def blocks6 : List (List Nat) := [
  rows6_0, rows6_1, rows6_2, rows6_3, rows6_4, rows6_5, rows6_6, rows6_7,
  rows6_8, rows6_9, rows6_10, rows6_11, rows6_12, rows6_13, rows6_14, rows6_15,
  rows6_16, rows6_17, rows6_18, rows6_19, rows6_20
]

private theorem checked6 :
    List.Forall₂ (fun parent block => checkAttachment 6 reps6 parent block = true)
      reps5 blocks6 :=
  .cons (by rfl) <|
  .cons (by rfl) <|
  .cons (by rfl) <|
  .cons (by rfl) <|
  .cons (by rfl) <|
  .cons (by rfl) <|
  .cons (by rfl) <|
  .cons (by rfl) <|
  .cons (by rfl) <|
  .cons (by rfl) <|
  .cons (by rfl) <|
  .cons (by rfl) <|
  .cons (by rfl) <|
  .cons (by rfl) <|
  .cons (by rfl) <|
  .cons (by rfl) <|
  .cons (by rfl) <|
  .cons (by rfl) <|
  .cons (by rfl) <|
  .cons (by rfl) <|
  .cons (by rfl) <|
  .nil

private theorem cover6 : RepCover 6 reps6 :=
  rep_cover_step (by decide) cover5 (by rfl) checked6


private theorem coverAndPaths :
    ∃ reps paths, RepCover 6 reps ∧ reps.length = paths.length ∧
      (reps.zip paths).all (fun (mask, vertices) => checkPath mask vertices) = true :=
  ⟨reps6, paths6, cover6, by rfl, by rfl⟩

end CoverCertificate

abbrev sig : Signature := signature (SimpleGraph (Fin 6)) (fun _ => Fin 4 ↪ Fin 6) (fun _ => SimpleGraph (Fin 4))
def actual : Realization sig := realize sig (fun _ H e => H.comap e) (fun e => nomatch e)
def bad : Realization sig := realize sig (fun _ _ _ => ⊤) (fun e => nomatch e)
abbrev arena : Arena where
  signature := sig
  Law R := ∀ {reps : List Nat} {paths : List (List Nat)} (_cover : RepCover 6 reps)
    (_hlen : reps.length = paths.length)
    (_hpaths : (reps.zip paths).all (fun (mask, vertices) => checkPath mask vertices) = true)
    (H : SimpleGraph (Fin 6)) (_hconn : H.Connected) (_hExact : Exact H),
    ∃ e : Fin 4 ↪ Fin 6, R.readout () H e ≤ SimpleGraph.pathGraph 4

private theorem spiderConnected : spiderGraph.Connected := by
  have edge01 : spiderGraph.Adj 0 1 := by unfold spiderGraph; decide
  have edge12 : spiderGraph.Adj 1 2 := by unfold spiderGraph; decide
  have edge03 : spiderGraph.Adj 0 3 := by unfold spiderGraph; decide
  have edge34 : spiderGraph.Adj 3 4 := by unfold spiderGraph; decide
  have edge05 : spiderGraph.Adj 0 5 := by unfold spiderGraph; decide
  refine spiderGraph.connected_iff_exists_forall_reachable.mpr ⟨0, ?_⟩
  intro v
  fin_cases v
  · exact SimpleGraph.Reachable.refl 0
  · exact edge01.reachable
  · exact edge01.reachable.trans edge12.reachable
  · exact edge03.reachable
  · exact edge03.reachable.trans edge34.reachable
  · exact edge05.reachable

private theorem spiderExact : Exact spiderGraph := by
  classical
  intro e
  let iso := SimpleGraph.Iso.comap e.equivOfFiniteSelfEmbedding spiderGraph
  have hc : (spiderGraph.comap e).edgeFinset.card = spiderGraph.edgeFinset.card := iso.card_edgeFinset_eq
  constructor
  · intro h
    exact (Nat.lt_irrefl _) (hc ▸ Finset.card_lt_card (edgeFinset_strict_mono h))
  · intro h
    exact (Nat.lt_irrefl _) (hc ▸ Finset.card_lt_card (edgeFinset_strict_mono h))

private theorem rejected : ¬ arena.Law bad := by
  intro h
  obtain ⟨reps, paths, cover, hlen, hpaths⟩ := coverAndPaths
  obtain ⟨e, he⟩ := @h reps paths cover hlen hpaths spiderGraph spiderConnected spiderExact
  have edge : (⊤ : SimpleGraph (Fin 4)).Adj 0 2 := by decide
  have wrong := he edge
  simp [SimpleGraph.pathGraph_adj] at wrong

private def sample : SimpleGraph (Fin 6) := SimpleGraph.fromRel (fun a b => a = 0 ∧ b = 1)
private def embed (j : Fin 6) : Fin 4 ↪ Fin 6 :=
  (Fin.castLEEmb (by decide : 4 ≤ 6)).trans (Equiv.addRight j).toEmbedding
private theorem dependence : ObservationalDependence sig actual := by
  intro role
  cases role
  refine ⟨sample, embed 0, embed 1, ?_⟩
  intro heq
  change sample.comap (embed 0) = sample.comap (embed 1) at heq
  have h : (sample.comap (embed 0)).Adj 0 1 := by simp [sample, embed, SimpleGraph.fromRel, SimpleGraph.comap]
  have h' : ¬ (sample.comap (embed 1)).Adj 0 1 := by simp [sample, embed, SimpleGraph.fromRel, SimpleGraph.comap]
  exact h' (heq ▸ h)

def evidence : Registration arena (type_of% (@exists_comap_le_pathGraph_of_cover)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_comap_le_pathGraph_of_cover, bad, rejected⟩
  sensitivity := sensitivity arena.Law actual bad rejected
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_comap_le_pathGraph_of_cover) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.SpiderExactness.AttachmentReplay.Path.unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.SpiderExactness.AttachmentReplay.Path.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ H e => H.comap e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.SpiderExactness.AttachmentReplay
    definition := none
    coordinates := #[5]
    readouts := #[{path := #["body","body","body","body","body","body","body","body","arg","body","fn","arg"], stateBinder := 8, functionOperand := false, stateOperand := none, booleanPredicate := false}]}
  continuation := .unknown
  familyRecord := none
  options := #[]
end Path
end
end Reg.D5.S3.Combinatorics.Graph.SpiderExactness.AttachmentReplay
