/- GID: D5/S3/Quantum/Dynamics/FiniteCausalPortGraph/MatchedRecordedHistory
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/FiniteCausalPortGraph/MatchedRecordedHistory
   mirror-E: none(waiver:content-registration-pending)
   anchors: []
   utility: none
   digest: Common logical terminal matrices across schedules of a matched finite history. -/

import D5.S3.Quantum.Dynamics.FiniteCausalPortGraph.MatchedFiniteInstrument
import D5.S3.Quantum.Dynamics.FiniteCausalScheduleProtocol

/-!
# Matched finite recorded histories

Compose the matched instrument criterion in cut-local frames restricted to the
selected record. The typed disjoint-event squares identify the same logical
terminal matrix across all legal schedules.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open scoped Matrix BigOperators
open D5.S3.ConceptDynamics.PartialIdentification.EnabledPathSwapConnectivity
open D5.S3.ConceptDynamics.Fibers.ConfigurationPathTransport
open D5.S3.Quantum.Dynamics.FiniteCausalPortGraph
open D5.S3.Quantum.Dynamics.FiniteCausalScheduleProtocol
  (Interface CutState LocalRecords extendRecord)
open D5.S3.Quantum.Dynamics.FiniteCausalScheduleProtocol.RecordExtension (extend_restrict)
open D5.S3.Quantum.Dynamics.FiniteCausalPortGraph.MatchedFiniteInstrument
open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf (MatrixMap)

namespace D5.S3.Quantum.Dynamics.FiniteCausalPortGraph.MatchedRecordedHistory

variable {E : Type} [PartialOrder E]

abbrev Frames (A : Set E → Interface) (G : QuantumPortGraph E) :=
  ∀ K, LocalRecords G K → Matrix (G.cut K) ((A K).carrier) ℂ

def encode (A : Set E → Interface) (G : QuantumPortGraph E) (V : Frames A G)
    (h : Records G.outcomes) (K : Set E) (X : State ((A K).carrier)) : State (G.cut K) :=
  let W := V K (fun d => h d)
  W * X * Wᴴ

private abbrev edgeInstrument (G : QuantumPortGraph E) {K : Set E} {e : E}
    (hen : Enabled K e) (h : LocalRecords G K) :
    letI := G.finiteCut K
    letI := G.decidableCut K
    letI := G.finiteCut (insert e K)
    Instrument (G.cut K) (G.cut (insert e K)) :=
  @Instrument.mk _ _ (G.finiteCut K) (G.decidableCut K) (G.finiteCut (insert e K))
    (G.outcomes e) (G.hidden e) (G.kraus hen h) (G.normalized hen h)

def compressedChoi (A : Set E → Interface) (G : QuantumPortGraph E) (V : Frames A G)
    (h : Records G.outcomes) {K : Set E} {e : E} (hen : Enabled K e)
    (a : Fin (G.outcomes e)) : State ((A (insert e K)).carrier × (A K).carrier) :=
  letI := G.finiteCut K
  letI := G.finiteCut (insert e K)
  let C := fun m =>
    (V (insert e K) (extendRecord G (fun d : K => h d) a))ᴴ *
      G.kraus hen (fun d : K => h d) a m * V K (fun d => h d)
  (MatrixMap.of_kraus C C).choi_matrix

/-- The Choi test includes every possible visible outcome at the given prefix. -/
structure EdgeTests (A : Set E → Interface) (L R : QuantumPortGraph E)
    (VL : Frames A L) (VR : Frames A R)
    (label : ∀ e, Fin (L.outcomes e) ≃ Fin (R.outcomes e))
    (h : Records L.outcomes) (I J : Set E) : Prop where
  left_terminal_isometry :
    letI := L.finiteCut J
    (VL J (fun d => h d))ᴴ * VL J (fun d => h d) = 1
  tests : ∀ {K : Set E} {e : E} (hen : Enabled K e),
    IsLowerSet K → I ⊆ K → insert e K ⊆ J →
    letI := L.finiteCut K
    letI := L.finiteCut (insert e K)
    letI := R.finiteCut K
    letI := R.finiteCut (insert e K)
    let hR : Records R.outcomes := fun d => label d (h d)
    let UL := VL K (fun d => h d)
    let UR := VR K (fun d => hR d)
    let WL := fun a => VL (insert e K) (extendRecord L (fun d : K => h d) a)
    let WR := fun b => VR (insert e K) (extendRecord R (fun d : K => hR d) b)
    ULᴴ * UL = 1 ∧ (∀ a, (WL a)ᴴ * WL a = 1) ∧
    URᴴ * UR = 1 ∧ (∀ b, (WR b)ᴴ * WR b = 1) ∧
    (∀ a, compressedChoi A L VL h hen a =
      compressedChoi A R VR hR hen (label e a)) ∧
    (∑ a, (compressedChoi A L VL h hen a).trace) = (Fintype.card (A K).carrier : ℂ)

private theorem common_edge_output (A : Set E → Interface) (L R : QuantumPortGraph E)
    (VL : Frames A L) (VR : Frames A R)
    (label : ∀ e, Fin (L.outcomes e) ≃ Fin (R.outcomes e))
    (h : Records L.outcomes) {I J K : Set E} {e : E}
    (H : EdgeTests A L R VL VR label h I J) (hen : Enabled K e)
    (hK : IsLowerSet K) (lo : I ⊆ K) (hi : insert e K ⊆ J) (X : State ((A K).carrier)) :
    let hR : Records R.outcomes := fun d => label d (h d)
    ∃ Y : State ((A (insert e K)).carrier),
      (L.readout h).edge hen (encode A L VL h K X) = encode A L VL h (insert e K) Y ∧
      (R.readout hR).edge hen (encode A R VR hR K X) = encode A R VR hR (insert e K) Y := by
  let hR : Records R.outcomes := fun d => label d (h d)
  let _ := L.finiteCut K
  let _ := L.decidableCut K
  let _ := L.finiteCut (insert e K)
  let _ := R.finiteCut K
  let _ := R.decidableCut K
  let _ := R.finiteCut (insert e K)
  obtain ⟨leftInput, leftOutputs, rightInput, rightOutputs, matchTests⟩ := H.tests hen hK lo hi
  obtain ⟨G, matchG, actual, _⟩ :=
    (common_normalized_compression_iff
      (edgeInstrument L hen (fun d => h d))
      (VL K (fun d => h d))
      (fun a => VL (insert e K) (extendRecord L (fun d => h d) a))
      (edgeInstrument R hen (fun d => hR d))
      (VR K (fun d => hR d))
      (fun b => VR (insert e K) (extendRecord R (fun d => hR d) b))
      (label e) leftInput leftOutputs rightInput rightOutputs).mp matchTests
  have selected := actual (h e) X
  rw [extend_restrict L h] at selected
  -- The right branch label is definitionally the selected right record.
  change _ = _ ∧
    _ = VR (insert e K) (extendRecord R (fun d : K => hR d) (hR e)) *
      branch (G.kraus (matchG (h e))) X *
      (VR (insert e K) (extendRecord R (fun d : K => hR d) (hR e)))ᴴ at selected
  rw [extend_restrict R hR] at selected
  exact ⟨branch (G.kraus (matchG (h e))) X, selected⟩

/-- Both ambient outputs admit the same logical matrix on a shared execution. -/
private theorem common_path_output (A : Set E → Interface) (L R : QuantumPortGraph E)
    (VL : Frames A L) (VR : Frames A R)
    (label : ∀ e, Fin (L.outcomes e) ≃ Fin (R.outcomes e))
    (h : Records L.outcomes) {I J : Set E} (H : EdgeTests A L R VL VR label h I J)
    (hI : IsLowerSet I) (l : List E) (hl : Exec I l J) (X : State ((A I).carrier)) :
    let hR : Records R.outcomes := fun d => label d (h d)
    ∃ Y : State ((A J).carrier),
      pathMap (L.readout h) l hl (encode A L VL h I X) = encode A L VL h J Y ∧
      pathMap (R.readout hR) l hl (encode A R VR hR I X) = encode A R VR hR J Y := by
  let hR : Records R.outcomes := fun d => label d (h d)
  have run (l : List E) {K : Set E} (hK : IsLowerSet K) (lo : I ⊆ K) (hl : Exec K l J)
      (X : State ((A K).carrier)) :
      ∃ Y : State ((A J).carrier),
        pathMap (L.readout h) l hl (encode A L VL h K X) = encode A L VL h J Y ∧
        pathMap (R.readout hR) l hl (encode A R VR hR K X) = encode A R VR hR J Y := by
    induction l generalizing K with
    | nil =>
      cases hl
      exact ⟨X, rfl, rfl⟩
    | cons e tail ih =>
      have next : I ⊆ insert e K := fun _ hx => Or.inr (lo hx)
      obtain ⟨Z, hL, hRZ⟩ := common_edge_output A L R VL VR label h H hl.1 hK lo
        (exec_data hl.2).1 X
      change (R.readout hR).edge hl.1 (encode A R VR hR K X) =
        encode A R VR hR (insert e K) Z at hRZ
      have nextLower : IsLowerSet (insert e K) := by
        intro y x hxy hy
        rcases hy with (rfl | hy)
        · by_cases hx : x = y
          · exact Or.inl hx
          · exact Or.inr (hl.1.2 x (lt_of_le_of_ne hxy hx))
        · exact Or.inr (hK hxy hy)
      obtain ⟨Y, hLY, hRY⟩ := ih nextLower next hl.2 Z
      refine ⟨Y, ?_, ?_⟩
      · change pathMap (L.readout h) tail hl.2 ((L.readout h).edge hl.1 (encode A L VL h K X)) = _
        rw [hL, hLY]
      · change pathMap (R.readout hR) tail hl.2
          ((R.readout hR).edge hl.1 (encode A R VR hR K X)) = _
        rw [hRZ, hRY]
  exact run l hI Set.Subset.rfl hl X

/-- Every legal execution of the selected matched record yields the same logical terminal matrix. -/
theorem common_output_all_schedules (A : Set E → Interface) (L R : QuantumPortGraph E)
    (VL : Frames A L) (VR : Frames A R)
    (label : ∀ e, Fin (L.outcomes e) ≃ Fin (R.outcomes e))
    (h : Records L.outcomes) {I J : Set E} (H : EdgeTests A L R VL VR label h I J)
    (hI : IsLowerSet I) (hJ : IsLowerSet J) (finJ : J.Finite)
    (hIJ : I ⊆ J) (X : CutState (A I)) :
    let hR : Records R.outcomes := fun d => label d (h d)
    ∃! Y : CutState (A J), ∀ (l : List E) (hl : Exec I l J),
      pathMap (L.readout h) l hl (encode A L VL h I X) = encode A L VL h J Y ∧
      pathMap (R.readout hR) l hl (encode A R VR hR I X) = encode A R VR hR J Y := by
  let _ := L.finiteCut J
  let hR : Records R.outcomes := fun d => label d (h d)
  let W := VL J (fun d => h d)
  have iso : Wᴴ * W = 1 := H.left_terminal_isometry
  have cancel (T : CutState (A J)) : Wᴴ * (W * T * Wᴴ) * W = T := by
    calc
      _ = (Wᴴ * W) * T * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
      _ = T := by rw [iso, Matrix.one_mul, Matrix.mul_one]
  have injective : Function.Injective (encode A L VL h J) := by
    intro Y Z equal
    change W * Y * Wᴴ = W * Z * Wᴴ at equal
    simpa only [cancel] using congrArg (fun t => Wᴴ * t * W) equal
  obtain ⟨anchor, hAnchor⟩ := (exec_exists_iff_subset hI hJ finJ).mpr hIJ
  obtain ⟨Y, leftAnchor, _⟩ := common_path_output A L R VL VR label h H hI anchor hAnchor X
  refine ⟨Y, ?_, ?_⟩
  · intro l hl
    have left := (quantum_schedule_independence L h hI hJ finJ l anchor hl hAnchor
      (encode A L VL h I X)).trans leftAnchor
    obtain ⟨Z, leftZ, rightZ⟩ := common_path_output A L R VL VR label h H hI l hl X
    have agree := injective (leftZ.symm.trans left)
    exact ⟨left, agree ▸ rightZ⟩
  · intro Z outputs
    exact injective ((outputs anchor hAnchor).1.symm.trans leftAnchor)

end D5.S3.Quantum.Dynamics.FiniteCausalPortGraph.MatchedRecordedHistory
