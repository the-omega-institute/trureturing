/- GID: D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/HypercubeRendezvousClassicalOptimum
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/HypercubeRendezvousClassicalOptimum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Result.result; premises=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Result.fiberBound
   digest: Exact bridge from parity-class win bounds to all classical shared-random strategy values. -/
import D5.S3.Quantum.Entanglement.HypercubeRendezvousQuantumGap
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalFiber

open scoped BigOperators symmDiff

namespace D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.HypercubeRendezvousClassicalOptimum

open RendezvousVectorSystemGap (Vertex Output Wins)
open HypercubeRendezvousQuantumGap (Correlation Inputs Promised value)
open RendezvousClassicalFiber (V adjacent legal winPairs)
open Finset

abbrev Strategy := Vertex 5 → Output 5 2

noncomputable def winCount (f g : Strategy) : ℕ := by
  classical
  exact ((Inputs 5 2).filter fun p => Wins p.1 p.2 (f p.1) (g p.2)).card

private def point (p : Bool × V) : Vertex 5 :=
  univ.filter fun i =>
    if i.val < 4 then p.2.val.testBit i.val
    else p.1 ^^ (p.2.val.testBit 0 ^^ p.2.val.testBit 1 ^^
      p.2.val.testBit 2 ^^ p.2.val.testBit 3)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem point_inj : Function.Injective point := by
  change ∀ p q, point p = point q → p = q
  decide

private noncomputable def vertex : (Bool × V) ≃ Vertex 5 :=
  Equiv.ofBijective point ((Fintype.bijective_iff_injective_and_card point).mpr
    ⟨point_inj, by simp [V, Fintype.card_finset]⟩)

private theorem vertex_apply (p : Bool × V) : vertex p = point p := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem point_distance_four : ∀ p q : Bool × V,
    (point p ∆ point q).card = 4 ↔ p.1 = q.1 ∧ adjacent p.2 q.2 = true := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem point_distance_two : ∀ p q : Bool × V,
    (point p ∆ point q).card = 2 ↔ p.1 = q.1 ∧ legal p.2 q.2 = true := by
  decide

/-- On the published promise, the partition rule is precisely equality of final vertices. -/
private theorem wins_iff_same_destination (x y : Vertex 5) (a b : Output 5 2)
    (hp : Promised 5 2 x y) : Wins x y a b ↔ x ∆ a.val = y ∆ b.val := by
  have hdiff : (x ∆ a.val) ∆ (y ∆ b.val) = (x ∆ y) ∆ (a.val ∆ b.val) :=
    symmDiff_symmDiff_symmDiff_comm _ _ _ _
  rw [← Finset.symmDiff_eq_empty, hdiff, Finset.symmDiff_eq_empty]
  constructor
  · intro h
    exact h.2.symm.trans (Finset.symmDiff_eq_union h.1).symm
  · intro h
    have hs : (a.val \ b.val).card + (b.val \ a.val).card = 4 := by
      change (x ∆ y).card = 4 at hp
      rw [h, Finset.symmDiff_def, Finset.card_union_of_disjoint] at hp
      · exact hp
      · exact Finset.disjoint_left.mpr (fun w hw hw' =>
          (Finset.mem_sdiff.mp hw).2 (Finset.mem_sdiff.mp hw').1)
    have hca := Finset.card_sdiff_add_card_inter a.val b.val
    have hcb := Finset.card_sdiff_add_card_inter b.val a.val
    rw [a.property] at hca
    rw [Finset.inter_comm, b.property] at hcb
    have h0 : (a.val ∩ b.val).card = 0 := by omega
    have hd : Disjoint a.val b.val := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
    exact ⟨hd, (Finset.symmDiff_eq_union hd).symm.trans h.symm⟩

private noncomputable def destination (f : Strategy) (p : Bool × V) : Bool × V :=
  vertex.symm (point p ∆ (f (point p)).val)

private theorem destination_point (f : Strategy) (p : Bool × V) :
    point (destination f p) = point p ∆ (f (point p)).val := by
  rw [← vertex_apply]
  exact vertex.apply_symm_apply _

private theorem destination_legal (f : Strategy) (p : Bool × V) :
    p.1 = (destination f p).1 ∧ legal p.2 (destination f p).2 = true := by
  apply (point_distance_two p (destination f p)).mp
  rw [destination_point, symmDiff_symmDiff_cancel_left]
  exact (f (point p)).property

private theorem destination_win (f g : Strategy) (b : Bool) (x y : V)
    (h : adjacent x y = true) :
    Wins (point (b,x)) (point (b,y)) (f (point (b,x))) (g (point (b,y))) ↔
      (destination f (b,x)).2 = (destination g (b,y)).2 := by
  have hp : Promised 5 2 (point (b,x)) (point (b,y)) :=
    (point_distance_four (b,x) (b,y)).mpr ⟨rfl, h⟩
  rw [wins_iff_same_destination _ _ _ _ hp, ← destination_point, ← destination_point,
    point_inj.eq_iff, Prod.ext_iff]
  rw [← (destination_legal f (b,x)).1, ← (destination_legal g (b,y)).1]
  simp

private theorem mem_inputs (x y : Vertex 5) : (x,y) ∈ Inputs 5 2 ↔ Promised 5 2 x y := by
  classical
  unfold Inputs
  exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩

private theorem winCount_fibers (f g : Strategy) :
    winCount f g = ∑ b : Bool,
      (winPairs (fun x => (destination f (b,x)).2) (fun y => (destination g (b,y)).2)).card := by
  classical
  let fibers := (univ : Finset Bool).sigma (fun b =>
    winPairs (fun x => (destination f (b,x)).2) (fun y => (destination g (b,y)).2))
  rw [← Finset.card_sigma]
  unfold winCount
  refine Eq.symm ?_
  change fibers.card = _
  apply Finset.card_bij'
    (fun p _ => (point (p.1, p.2.1), point (p.1, p.2.2)))
    (fun p _ => ⟨(vertex.symm p.1).1, ((vertex.symm p.1).2, (vertex.symm p.2).2)⟩)
  · rintro ⟨b, x, y⟩ _
    have hi : vertex.symm (point (b,x)) = (b,x) := vertex.symm_apply_apply _
    have hj : vertex.symm (point (b,y)) = (b,y) := vertex.symm_apply_apply _
    simp only [hi, hj]
  · rintro ⟨x, y⟩ hp
    have hx : point (vertex.symm x) = x := vertex.apply_symm_apply _
    have hy : point (vertex.symm y) = y := vertex.apply_symm_apply _
    have hp' : (x ∆ y).card = 4 := (mem_inputs _ _).mp (mem_filter.mp hp).1
    have he : (vertex.symm x).1 = (vertex.symm y).1 :=
      ((point_distance_four _ _).mp (by rw [hx, hy]; exact hp')).1
    change (point ((vertex.symm x).1, (vertex.symm x).2),
      point ((vertex.symm x).1, (vertex.symm y).2)) = (x,y)
    apply Prod.ext
    · exact hx
    · change point ((vertex.symm x).1, (vertex.symm y).2) = y
      rw [he]
      exact hy

  · rintro ⟨b, x, y⟩ h
    simp only [fibers, mem_sigma, mem_univ, true_and, winPairs, mem_filter] at h
    have hp : Promised 5 2 (point (b,x)) (point (b,y)) :=
      (point_distance_four (b,x) (b,y)).mpr ⟨rfl, h.1⟩
    apply Finset.mem_filter.mpr
    exact ⟨(mem_inputs _ _).mpr hp, (destination_win f g b x y h.1).mpr h.2⟩
  · rintro ⟨x, y⟩ hp
    obtain ⟨⟨b, i⟩, rfl⟩ := vertex.surjective x
    obtain ⟨⟨c, j⟩, rfl⟩ := vertex.surjective y
    have hpr := (mem_inputs _ _).mp (mem_filter.mp hp).1
    obtain ⟨rfl, ha⟩ := (point_distance_four (b,i) (c,j)).mp hpr
    have hi : vertex.symm (point (b,i)) = (b,i) := vertex.symm_apply_apply _
    have hj : vertex.symm (point (b,j)) = (b,j) := vertex.symm_apply_apply _
    change (⟨(vertex.symm (point (b,i))).1,
      ((vertex.symm (point (b,i))).2, (vertex.symm (point (b,j))).2)⟩ : Sigma fun _ : Bool => V × V) ∈ fibers
    rw [hi, hj]
    simp only [fibers, mem_sigma, mem_univ, true_and, winPairs, mem_filter]
    exact ⟨ha, (destination_win f g b i j ha).mp (mem_filter.mp hp).2⟩
private def witnessDest (x : V) : V :=
  if legal x 0 then 0
  else if adjacent x 0 && x.val.testBit 0 && x.val.testBit 1 then 3
  else Fin.ofNat 16 (x.val ^^^ 3)


private noncomputable def witness : Strategy := fun x =>
  let p := vertex.symm x
  ⟨x ∆ point (p.1, witnessDest p.2), by
    rw [← show point p = x from vertex.apply_symm_apply _]
    exact (point_distance_two p (p.1, witnessDest p.2)).mpr ⟨rfl, (by decide : ∀ v : V, legal v (witnessDest v) = true) p.2⟩⟩

private theorem witness_destination (p : Bool × V) :
    destination witness p = (p.1, witnessDest p.2) := by
  simp [destination, witness, symmDiff_symmDiff_cancel_left,
    ← vertex_apply, vertex.symm_apply_apply]

theorem witness_attains : ∃ f g : Strategy, winCount f g = 72 := by
  refine ⟨witness, witness, ?_⟩
  rw [winCount_fibers]
  have fiber_count : (winPairs witnessDest witnessDest).card = 36 := by decide
  simp [witness_destination, fiber_count]

theorem deterministic_upper_of_fiberBound
    (bound : ∀ f g : V → V, (∀ x, legal x (f x) = true) →
      (∀ x, legal x (g x) = true) → (winPairs f g).card ≤ 36)
    (f g : Strategy) : winCount f g ≤ 72 := by
  rw [winCount_fibers]
  calc
    _ ≤ ∑ _ : Bool, 36 := Finset.sum_le_sum fun b _ =>
      bound _ _ (fun x => (destination_legal f (b,x)).2) (fun x => (destination_legal g (b,x)).2)
    _ = _ := by simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem inputs_card : (Inputs 5 2).card = 160 := by
  classical
  let finiteInputs : Finset (Vertex 5 × Vertex 5) :=
    univ.filter (fun p => (p.1 ∆ p.2).card = 4)
  have h : finiteInputs.card = 160 := by decide
  rw [show Inputs 5 2 = finiteInputs by
    ext p
    rcases p with ⟨x,y⟩
    rw [mem_inputs]
    exact ⟨fun h => mem_filter.mpr ⟨mem_univ _, h⟩, fun h => (mem_filter.mp h).2⟩]
  exact h

noncomputable def deterministicBox (f g : Strategy) : Correlation 5 2 := by
  classical
  exact fun x y a b => if a = f x ∧ b = g y then 1 else 0

private theorem deterministic_value (f g : Strategy) :
    value (deterministicBox f g) = (winCount f g : ℝ) / 160 := by
  classical
  unfold value
  rw [inputs_card]
  push_cast
  congr 1
  have perInput (p : Vertex 5 × Vertex 5) :
      (∑ a, ∑ b, if Wins p.1 p.2 a b then deterministicBox f g p.1 p.2 a b else 0) =
        if Wins p.1 p.2 (f p.1) (g p.2) then (1 : ℝ) else 0 := by
    have hr (a : Output 5 2) :
        (∑ b, if Wins p.1 p.2 a b then deterministicBox f g p.1 p.2 a b else 0) =
          if a = f p.1 then (if Wins p.1 p.2 a (g p.2) then 1 else 0) else 0 := by
      by_cases ha : a = f p.1
      · rw [ite_eq_left ha, Finset.sum_eq_single (g p.2)]
        · simp [deterministicBox, ha]
        · intro b _ hb
          simp [deterministicBox, hb]
        · simp
      · simp [deterministicBox, ha]
    simp_rw [hr]
    simp
  simp_rw [perInput]
  simp [winCount, Finset.sum_boole]

abbrev StrategyPair := Strategy × Strategy

/-- An input-independent distribution over the finite set of deterministic pairs.
Sampling local randomness up front yields a distribution of this form as well. -/
def IsClassical (P : Correlation 5 2) : Prop :=
  ∃ w : StrategyPair → ℝ, (∀ s, 0 ≤ w s) ∧ (∑ s, w s) = 1 ∧
    ∀ x y a b, P x y a b = ∑ s, w s * deterministicBox s.1 s.2 x y a b

def classicalValues : Set ℝ := {v | ∃ P, IsClassical P ∧ value P = v}

private theorem mixture_value (P : Correlation 5 2) (w : StrategyPair → ℝ)
    (h : ∀ x y a b, P x y a b = ∑ s, w s * deterministicBox s.1 s.2 x y a b) :
    value P = ∑ s, w s * value (deterministicBox s.1 s.2) := by
  classical
  let payoff := fun (p : Vertex 5 × Vertex 5) (a b : Output 5 2) (s : StrategyPair) =>
    if Wins p.1 p.2 a b then deterministicBox s.1 s.2 p.1 p.2 a b else 0
  have term (p : Vertex 5 × Vertex 5) (a b : Output 5 2) :
      (if Wins p.1 p.2 a b then P p.1 p.2 a b else 0) =
        ∑ s, w s * payoff p a b s := by
    by_cases hw : Wins p.1 p.2 a b
    · simpa [payoff, hw] using h p.1 p.2 a b
    · simp [payoff, hw]
  have swapInputs :
      (∑ p ∈ Inputs 5 2, ∑ a, ∑ b, ∑ s, w s * payoff p a b s) =
        ∑ s, ∑ p ∈ Inputs 5 2, ∑ a, ∑ b, w s * payoff p a b s := by
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Output 5 2)))
      (t := (Finset.univ : Finset StrategyPair))]
    exact Finset.sum_comm
  unfold value
  simp_rw [term]
  rw [swapInputs, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  simp_rw [← Finset.mul_sum]
  rw [mul_div_assoc]

private theorem pointMass_classical (f g : Strategy) : IsClassical (deterministicBox f g) := by
  classical
  use fun s => if s = (f,g) then 1 else 0
  refine ⟨fun s => by dsimp only; split_ifs <;> norm_num, by simp, ?_⟩
  intro x y a b
  simp [ite_mul]

theorem maximum_of_fiberBound
    (bound : ∀ f g : V → V, (∀ x, legal x (f x) = true) →
      (∀ x, legal x (g x) = true) → (winPairs f g).card ≤ 36) :
    IsGreatest classicalValues (9 / 20 : ℝ) := by
  constructor
  · obtain ⟨f, g, hw⟩ := witness_attains
    refine ⟨deterministicBox f g, pointMass_classical f g, ?_⟩
    rw [deterministic_value, hw]
    norm_num
  · rintro v ⟨P, ⟨w, hw, hsum, hP⟩, rfl⟩
    rw [mixture_value P w hP]
    calc
      _ ≤ ∑ s, w s * (9/20 : ℝ) := by
        apply Finset.sum_le_sum
        intro s _
        apply mul_le_mul_of_nonneg_left _ (hw s)
        rw [deterministic_value]
        have hs : (winCount s.1 s.2 : ℝ) ≤ 72 := by exact_mod_cast deterministic_upper_of_fiberBound bound s.1 s.2
        linarith
      _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]


end D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.HypercubeRendezvousClassicalOptimum
