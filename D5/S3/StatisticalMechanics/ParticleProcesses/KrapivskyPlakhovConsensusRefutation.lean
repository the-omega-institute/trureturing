/- GID: D5/S3/StatisticalMechanics/ParticleProcesses/KrapivskyPlakhovConsensusRefutation
   generality: I
   mirror-B: D5/B/S3/StatisticalMechanics/ParticleProcesses/KrapivskyPlakhovConsensusRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/StatisticalMechanics/ParticleProcesses/KrapivskyPlakhovConsensusRefutation.claim; result=D5/S3/StatisticalMechanics/ParticleProcesses/KrapivskyPlakhovConsensusRefutation.result; claim=D5/S3/StatisticalMechanics/ParticleProcesses/KrapivskyPlakhovConsensusRefutation.claim
   digest: A relabelled Wagner graph excludes a spanning cube and reaches finite consensus almost surely. -/

import D5.S3.Combinatorics.Graph.Hypercube.EdgeExpansion
import D5.S3.Quantum.Contextuality.EightVertexQutritBound
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.UniformOn
import Mathlib.Probability.Independence.InfinitePi

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace D5.S3.StatisticalMechanics.ParticleProcesses.KrapivskyPlakhovConsensusRefutation

private abbrev Vertex := Fin 8
private abbrev State := Vertex → ℝ
private abbrev Edge (G : SimpleGraph Vertex) := G.edgeSet
private abbrev Tape (G : SimpleGraph Vertex) := ℕ → Fin 12 → Edge G

private instance (G : SimpleGraph Vertex) : MeasurableSpace (Edge G) := ⊤
private instance (G : SimpleGraph Vertex) : MeasurableSingletonClass (Edge G) :=
  ⟨fun _ => trivial⟩

/-- Equation (3) of Krapivsky–Plakhov in the eight-vertex case. -/
private def GeneralPosition (x : State) : Prop :=
  ∀ z : Vertex → ℤ, (∑ i, z i) = 0 → (∑ i, (z i : ℝ) * x i) = 0 → ∀ i, z i = 0

open D5.S3.Combinatorics.Graph.Hypercube

/-- A bijection carrying every edge of the three-dimensional Boolean cube to an edge of G. -/
private def HasSpanningCube (G : SimpleGraph Vertex) : Prop :=
  ∃ f : EdgeExpansion.Vertex 3 ≃ Vertex,
    ∀ u v, (EdgeExpansion.cubeGraph 3).Adj u v → G.Adj (f u) (f v)

private noncomputable def updatePair (a b : Vertex) (x : State) (v : Vertex) : ℝ :=
  if v = a ∨ v = b then (x a + x b) / 2 else x v

/-- The update on an unordered edge uses both pre-update values. -/
private noncomputable def average (e : Sym2 Vertex) : State → State :=
  Sym2.lift ⟨updatePair, fun a b => by
    funext x v
    simp only [updatePair, or_comm, add_comm]⟩ e

/-- Draw number n in chronological order on the blocked tape. -/
private def draw {G : SimpleGraph Vertex} (ω : Tape G) (n : ℕ) : Edge G :=
  ω (Nat.divModEquiv 12 n).1 (Nat.divModEquiv 12 n).2

/-- The state after n compromises. -/
private noncomputable def run {G : SimpleGraph Vertex} (ω : Tape G) (x : State) : ℕ → State
  | 0 => x
  | n + 1 => average (draw ω n).val (run ω x n)

private def ReachesConsensus {G : SimpleGraph Vertex} (x : State) (ω : Tape G) : Prop :=
  ∃ n : ℕ, ∀ v : Vertex, run ω x n v = run ω x n 0

noncomputable section

open scoped Classical

/-- The uniform law on the finite set of unordered edges. -/
private def edgeLaw (G : SimpleGraph Vertex) : Measure (Edge G) :=
  uniformOn Set.univ

/-- The canonical product law, in consecutive blocks of twelve iid edge draws. -/
private def tapeLaw (G : SimpleGraph Vertex) : Measure (Tape G) :=
  Measure.infinitePi (fun _ : ℕ => Measure.infinitePi (fun _ : Fin 12 => edgeLaw G))

/-- The impossibility clause of the arXiv v3 conjecture at k = 3. -/
def claim : Prop :=
  ∀ (G : SimpleGraph Vertex), G.Connected → ¬ HasSpanningCube G →
    ∀ x : State, GeneralPosition x → tapeLaw G {ω | ReachesConsensus x ω} = 0

end

private def relabel : Vertex → Vertex := ![0, 4, 5, 1, 7, 3, 2, 6]

/-- The Wagner graph with labels in the order of the two averaging squares. -/
private def witness : SimpleGraph Vertex :=
  SimpleGraph.comap relabel D5.S3.Quantum.Contextuality.EightVertexQutritBound.W

private instance : DecidableRel witness.Adj := by
  intro a b
  exact inferInstanceAs (Decidable ((SimpleGraph.fromRel (fun i j : Vertex =>
    (i, j) ∈ ({(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 0),
      (0, 4), (1, 5), (2, 6), (3, 7)} : Finset (Vertex × Vertex)))).Adj (relabel a) (relabel b)))

/-- The twelve unordered edges in chronological order. -/
private def word : Fin 12 → Sym2 Vertex :=
  ![s(0, 1), s(2, 3), s(1, 2), s(3, 0), s(4, 5), s(6, 7),
    s(5, 6), s(7, 4), s(0, 4), s(1, 5), s(2, 7), s(3, 6)]

private theorem witness_edges :
    witness.edgeFinset = Finset.univ.image word := by decide

private theorem witness_card : witness.edgeFinset.card = 12 := by decide

private def witnessWord (j : Fin 12) : Edge witness :=
  ⟨word j, SimpleGraph.mem_edgeFinset.mp (by
    rw [witness_edges]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩

private theorem witness_connected : witness.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun v => ?_⟩
  have step (a b : Vertex) (h : witness.Adj a b) : witness.Reachable a b := h.reachable
  fin_cases v
  · exact SimpleGraph.Reachable.refl _
  · exact step 0 1 (by decide)
  · exact (step 0 1 (by decide)).trans (step 1 2 (by decide))
  · exact step 0 3 (by decide)
  · exact step 0 4 (by decide)
  · exact (step 0 1 (by decide)).trans (step 1 5 (by decide))
  · exact (step 0 3 (by decide)).trans (step 3 6 (by decide))
  · exact (step 0 4 (by decide)).trans (step 4 7 (by decide))

private abbrev Cube := EdgeExpansion.Vertex 3
private abbrev cube := EdgeExpansion.cubeGraph 3

private instance : DecidableRel cube.Adj := by
  rintro ⟨a, b, c, ⟨⟩⟩ ⟨a', b', c', ⟨⟩⟩
  exact inferInstanceAs (Decidable ((a = a' ∧ ((b = b' ∧ ((c = c' ∧ False) ∨
    (c ≠ c' ∧ () = ()))) ∨ (b ≠ b' ∧ (c, ()) = (c', ())))) ∨
    (a ≠ a' ∧ (b, c, ()) = (b', c', ()))))

private def parity : Cube → Bool := fun (a, b, c, ()) => a ^^ b ^^ c

private theorem cube_card : cube.edgeFinset.card = 12 := by decide

private theorem cube_parity : ∀ a b : Cube, cube.Adj a b → parity a ≠ parity b := by decide

private theorem witness_no_cube : ¬ HasSpanningCube witness := by
  rintro ⟨f, hf⟩
  have hle : cube.map f.toEmbedding ≤ witness := by
    intro u v huv
    rcases (SimpleGraph.map_adj _ _ _ _).mp huv with ⟨a, b, h, rfl, rfl⟩
    exact hf a b h
  have heq : cube.map f.toEmbedding = witness := by
    apply SimpleGraph.edgeFinset_inj.mp
    apply Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono hle)
    rw [SimpleGraph.card_edgeFinset_map, cube_card, witness_card]
  have color (a b : Vertex) (h : witness.Adj a b) : parity (f.symm a) ≠ parity (f.symm b) := by
    apply cube_parity
    have hm : (cube.map f.toEmbedding).Adj (f (f.symm a)) (f (f.symm b)) := by
      simpa only [heq, f.apply_symm_apply] using h
    exact SimpleGraph.map_adj_apply.mp hm
  have h01 := color 0 1 (by decide)
  have h12 := color 1 2 (by decide)
  have h27 := color 2 7 (by decide)
  have h74 := color 7 4 (by decide)
  have h40 := color 4 0 (by decide)
  have same_of_ne (a b c : Bool) (hab : a ≠ b) (hbc : b ≠ c) : a = c := by
    cases a <;> cases b <;> cases c <;> simp_all
  exact h40 ((same_of_ne _ _ _ h27 h74).symm.trans (same_of_ne _ _ _ h01 h12).symm)

private theorem word_average (x : State) (v : Vertex) :
    (List.ofFn word).foldl (fun y e => average e y) x v = (∑ i, x i) / 8 := by
  rw [show List.ofFn word = [s(0, 1), s(2, 3), s(1, 2), s(3, 0), s(4, 5), s(6, 7),
    s(5, 6), s(7, 4), s(0, 4), s(1, 5), s(2, 7), s(3, 6)] from rfl]
  fin_cases v <;>
    simp [average, Sym2.lift_mk, updatePair, Fin.sum_univ_succ] <;> ring

private theorem general_position_exists : ∃ x : State, GeneralPosition x := by
  let t := liouvilleNumber 2
  refine ⟨fun i => t ^ (i : ℕ), fun z _ hz i => ?_⟩
  let p : Polynomial ℤ := ∑ i : Vertex, Polynomial.monomial (i : ℕ) (z i)
  have ht : Transcendental ℤ t := transcendental_liouvilleNumber (by decide)
  have hp : p = 0 := by
    apply (transcendental_iff_injective.mp ht)
    simpa [p, Polynomial.aeval_monomial] using hz
  have hcoeff := congrArg (fun q : Polynomial ℤ => q.coeff (i : ℕ)) hp
  rw [show p.coeff (i : ℕ) = z i by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [show (j : ℕ) ≠ (i : ℕ) from fun h => hj (Fin.ext h)]
    · simp] at hcoeff
  simpa using hcoeff

private theorem draw_in_block {G : SimpleGraph Vertex} (ω : Tape G) (m : ℕ)
    (j : Fin 12) : draw ω (m * 12 + j) = ω m j := by
  change (fun q : ℕ × Fin 12 => ω q.1 q.2) ((Nat.divModEquiv 12) ((Nat.divModEquiv 12).symm (m, j))) = _
  rw [Equiv.apply_symm_apply]

private theorem run_block_prefix {G : SimpleGraph Vertex} (ω : Tape G) (x : State) (m : ℕ)
    (n : ℕ) (hn : n ≤ 12) :
    run ω x (m * 12 + n) =
      (List.ofFn (fun j : Fin n => (ω m ⟨j, j.isLt.trans_le hn⟩).val)).foldl
        (fun y e => average e y) (run ω x (m * 12)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, run, List.ofFn_succ', List.concat_eq_append, List.foldl_append]
    change average (draw ω (m * 12 + n)).val (run ω x (m * 12 + n)) =
      average (ω m ⟨n, hn⟩).val
        ((List.ofFn (fun j : Fin n => (ω m ⟨j, j.isLt.trans_le (by omega)⟩).val)).foldl
          (fun y e => average e y) (run ω x (m * 12)))
    rw [← ih (Nat.le_of_succ_le hn)]
    exact congrArg (fun e : Edge G => average e.val (run ω x (m * 12 + n)))
      (draw_in_block ω m ⟨n, hn⟩)

noncomputable section

private instance : Nonempty (Edge witness) := ⟨witnessWord 0⟩

private instance : IsProbabilityMeasure (edgeLaw witness) := by
  unfold edgeLaw
  infer_instance

private def blockEvent (m : ℕ) : Set (Tape witness) := (fun ω => ω m) ⁻¹' {witnessWord}

private theorem block_measurable (m : ℕ) : MeasurableSet (blockEvent m) :=
  (measurable_pi_apply m) (measurableSet_singleton _)

private theorem edgeLaw_singleton (e : Edge witness) :
    edgeLaw witness {e} = (12 : ℝ≥0∞)⁻¹ := by
  have hcard : Fintype.card (Edge witness) = 12 :=
    SimpleGraph.edgeFinset_card.symm.trans witness_card
  simp [edgeLaw, uniformOn_univ, hcard]

private theorem block_independent : iIndepSet blockEvent (tapeLaw witness) := by
  have h : iIndepFun (fun m (ω : Tape witness) => ω m) (tapeLaw witness) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => Measure.infinitePi (fun _ : Fin 12 => edgeLaw witness))
      (X := fun _ : ℕ => (id : (Fin 12 → Edge witness) → (Fin 12 → Edge witness)))
      (fun _ => measurable_id)
  apply (iIndepSet_iff_meas_biInter block_measurable).2
  intro s
  simpa only [blockEvent] using
    h.measure_inter_preimage_eq_mul s (fun _ _ => measurableSet_singleton witnessWord)

private theorem witness_iid :
    iIndepFun (fun n (ω : Tape witness) => draw ω n) (tapeLaw witness) ∧
      ∀ n, (tapeLaw witness).map (fun ω => draw ω n) = edgeLaw witness := by
  constructor
  · have h := iIndepFun_uncurry_infinitePi'
      (fun (_ : ℕ) (_ : Fin 12) => edgeLaw witness)
      (X := fun _ _ => (id : Edge witness → Edge witness)) (fun _ _ => measurable_id)
    exact h.precomp (Nat.divModEquiv 12).injective
  · intro n
    change (Measure.infinitePi (fun _ : ℕ => Measure.infinitePi (fun _ : Fin 12 => edgeLaw witness))).map
      ((fun b => b (Nat.divModEquiv 12 n).2) ∘ (fun ω => ω (Nat.divModEquiv 12 n).1)) = _
    rw [← Measure.map_map (measurable_pi_apply _) (measurable_pi_apply _),
      Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

private theorem block_mass (m : ℕ) :
    tapeLaw witness (blockEvent m) = ((12 : ℝ≥0∞)⁻¹) ^ 12 := by
  have hinj : Function.Injective (fun j : Fin 12 => m * 12 + (j : ℕ)) := by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel h)
  have hind := witness_iid.1.precomp hinj
  have hprod := hind.measure_inter_preimage_eq_mul Finset.univ
    (sets := fun j : Fin 12 => {witnessWord j})
    (fun _ _ => measurableSet_singleton _)
  have hevent : blockEvent m =
      ⋂ j ∈ (Finset.univ : Finset (Fin 12)), (fun ω : Tape witness => draw ω (m * 12 + j)) ⁻¹' {witnessWord j} := by
    ext ω
    simp [blockEvent, draw_in_block, funext_iff]
  rw [hevent, hprod]
  have hmass (j : Fin 12) :
      tapeLaw witness ((fun ω : Tape witness => draw ω (m * 12 + j)) ⁻¹' {witnessWord j}) =
        (12 : ℝ≥0∞)⁻¹ := by
    have hm : Measurable (fun ω : Tape witness => draw ω (m * 12 + j)) := by
      simp only [draw_in_block]
      exact (measurable_pi_apply j).comp (measurable_pi_apply m)
    rw [← Measure.map_apply hm (measurableSet_singleton _), witness_iid.2, edgeLaw_singleton]
  simp [hmass]

private theorem probability_one_for_all_states :
    ∀ᵐ ω ∂(tapeLaw witness), ∃ n : ℕ, ∀ (x : State) (v : Vertex), run ω x n v = run ω x n 0 := by
  let : IsProbabilityMeasure (tapeLaw witness) := by unfold tapeLaw; infer_instance
  have hsum : (∑' m, tapeLaw witness (blockEvent m)) = ∞ := by
    simp_rw [block_mass]
    apply ENNReal.tsum_const_eq_top_of_ne_zero
    simp
  have hmass := measure_limsup_eq_one block_measurable block_independent hsum
  have hae : ∀ᵐ ω ∂(tapeLaw witness), ω ∈ limsup blockEvent atTop :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup block_measurable)).2 hmass
  filter_upwards [hae] with ω hω
  obtain ⟨m, hm⟩ : ∃ m, ω ∈ blockEvent m := (mem_limsup_iff_frequently_mem.mp hω).exists
  refine ⟨m * 12 + 12, fun x v => ?_⟩
  rw [run_block_prefix ω x m 12 le_rfl, show ω m = witnessWord from hm]
  exact (word_average _ v).trans (word_average _ 0).symm

private theorem probability_one (x : State) :
    tapeLaw witness {ω | ReachesConsensus x ω} = 1 := by
  let : IsProbabilityMeasure (tapeLaw witness) := by unfold tapeLaw; infer_instance
  have h : ∀ᵐ ω ∂(tapeLaw witness), ReachesConsensus x ω :=
    probability_one_for_all_states.mono (fun _ ⟨n, hn⟩ => ⟨n, hn x⟩)
  have hnull : tapeLaw witness {ω | ReachesConsensus x ω}ᶜ = 0 := mem_ae_iff.mp h
  have hm : NullMeasurableSet {ω | ReachesConsensus x ω} (tapeLaw witness) := by
    simpa only [compl_compl] using (NullMeasurableSet.of_null hnull).compl
  exact (prob_compl_eq_zero_iff₀ hm).mp hnull

theorem result : ¬ claim := by
  intro h
  obtain ⟨x, hx⟩ := general_position_exists
  have hz := h witness witness_connected witness_no_cube x hx
  rw [probability_one] at hz
  exact one_ne_zero hz

end

#print axioms witness_edges
#print axioms witness_no_cube
#print axioms word_average
#print axioms general_position_exists
#print axioms witness_iid
#print axioms probability_one_for_all_states
#print axioms result

end D5.S3.StatisticalMechanics.ParticleProcesses.KrapivskyPlakhovConsensusRefutation
