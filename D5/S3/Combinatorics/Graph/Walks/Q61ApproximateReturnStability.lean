/- GID: D5/S3/Combinatorics/Graph/Walks/Q61ApproximateReturnStability
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61ApproximateReturnStability
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Fin, mathlib/module/Mathlib.Analysis.Normed.Group.AddCircle, mathlib/module/Mathlib.Topology.Algebra.Group.SubmonoidClosure, mathlib/module/Mathlib.Topology.Instances.AddCircle.DenseSubgroup]
   utility: none
   digest: Raw-score stability, rewarded-loop value bounds, and approximate closed-circle transfers. -/
import D5.S3.Combinatorics.Graph.Walks.Q61TightWalkPayoff
import D5.S3.Combinatorics.Graph.Walks.Q61ClosedCircleTransfer
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! Error accumulation on raw min-plus scores, a periodic payoff bound,
and approximate completion of a compiled closed-circle transfer. -/

namespace Q61ApproximateReturnStability

open Maths MeyerovitchYoungQ61Complete Q61AssignmentGuards Q61TightWalkPayoff
open Filter Set
open scoped BigOperators Topology

noncomputable section

variable {V E W : Type*} [Fintype W] [Nonempty W]

private theorem endpointScores_append (M : E → Matrix W W ℝ) (x : W → ℝ)
    (a b : List E) :
    endpointScores M x (a ++ b) = endpointScores M (endpointScores M x a) b := by
  simp only [endpointScores, List.foldl_append]

/-- A common coordinatewise error bound survives an exact min-plus word. -/
theorem endpointScores_abs_sub_le (M : E → Matrix W W ℝ) (a : List E)
    {x y : W → ℝ} {err : ℝ} (h : ∀ j, |x j - y j| ≤ err) (j : W) :
    |endpointScores M x a j - endpointScores M y a j| ≤ err := by
  have hxy : x ≤ fun i => y i + err := fun i => by
    linarith only [(abs_le.mp (h i)).2]
  have hyx : y ≤ fun i => x i + err := fun i => by
    linarith only [(abs_le.mp (h i)).1]
  have h₁ : endpointScores M x a j ≤ endpointScores M (fun i => y i + err) a j :=
    endpointScores_mono M a hxy j
  have h₂ : endpointScores M y a j ≤ endpointScores M (fun i => x i + err) a j :=
    endpointScores_mono M a hyx j
  rw [endpointScores_add_const M a y err] at h₁
  rw [endpointScores_add_const M a x err] at h₂
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

/-- Exact word blocks interspersed with arbitrary changes to the raw scores.
The final index is the sum of the coordinatewise error bounds. -/
inductive PseudoOrbit (M : E → Matrix W W ℝ) :
    (W → ℝ) → List E → (W → ℝ) → ℝ → Prop where
  | nil (x : W → ℝ) : PseudoOrbit M x [] x 0
  | run (a : List E) {x y : W → ℝ} {b : List E} {cost : ℝ}
      (tail : PseudoOrbit M (endpointScores M x a) b y cost) :
      PseudoOrbit M x (a ++ b) y cost
  | correct {x x' y : W → ℝ} {a : List E} {err cost : ℝ}
      (h : ∀ j, |x j - x' j| ≤ err)
      (tail : PseudoOrbit M x' a y cost) :
      PseudoOrbit M x a y (err + cost)

theorem PseudoOrbit.append {M : E → Matrix W W ℝ} {x y z : W → ℝ}
    {a b : List E} {cost cost' : ℝ}
    (h₁ : PseudoOrbit M x a y cost) (h₂ : PseudoOrbit M y b z cost') :
    PseudoOrbit M x (a ++ b) z (cost + cost') := by
  revert h₂
  induction h₁ with
  | nil x =>
      intro h₂
      simpa only [List.nil_append, zero_add] using h₂
  | run a _ ih =>
      intro h₂
      simpa only [List.append_assoc] using PseudoOrbit.run a (ih h₂)
  | correct h _ ih =>
      intro h₂
      simpa only [add_assoc] using PseudoOrbit.correct h (ih h₂)

theorem PseudoOrbit.error_bound {M : E → Matrix W W ℝ} {x y : W → ℝ}
    {a : List E} {cost : ℝ} (h : PseudoOrbit M x a y cost) (j : W) :
    |endpointScores M x a j - y j| ≤ cost := by
  induction h with
  | nil x => simp [endpointScores]
  | run a _ ih => simpa only [endpointScores_append] using ih
  | @correct x x' y a err cost hc _ ih =>
      have he := endpointScores_abs_sub_le M a hc j
      calc
        |endpointScores M x a j - y j| =
            |(endpointScores M x a j - endpointScores M x' a j) +
              (endpointScores M x' a j - y j)| := by
            congr 1 <;> ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add he ih)

private theorem le_matrixMinimum (M : E → Matrix W W ℝ) (a : List E) {d : ℝ}
    (h : ∀ j, d ≤ endpointScores M (fun _ => 0) a j) :
    d ≤ matrixMinimum M a := by
  rw [matrixMinimum_eq_inf]
  exact Finset.le_inf' Finset.univ_nonempty _ (fun j _ => h j)

private theorem matrixMinimum_le_score (M : E → Matrix W W ℝ) (a : List E) (j : W) :
    matrixMinimum M a ≤ endpointScores M (fun _ => 0) a j := by
  rw [matrixMinimum_eq_inf]
  exact Finset.inf'_le _ (Finset.mem_univ j)

/-- The least terminal coordinate is the physical payoff from zero. -/
theorem PseudoOrbit.payoff_ge_neg_error {M : E → Matrix W W ℝ}
    {a : List E} {cost : ℝ} (h : PseudoOrbit M (fun _ => 0) a (fun _ => 0) cost) :
    -cost ≤ matrixMinimum M a := by
  apply le_matrixMinimum
  intro j
  simpa only [sub_zero] using (abs_le.mp (h.error_bound j)).1

/-- Both ends of Bob's walk are free. Alice supplies the legal concatenation
when applying this inequality to graph walks. -/
theorem matrixMinimum_add_le_append (M : E → Matrix W W ℝ) (a b : List E) :
    matrixMinimum M a + matrixMinimum M b ≤ matrixMinimum M (a ++ b) := by
  apply le_matrixMinimum
  intro j
  have hstart : (fun _ : W => (0 : ℝ) + matrixMinimum M a) ≤
      endpointScores M (fun _ => 0) a := fun i => by
    simpa only [zero_add] using matrixMinimum_le_score M a i
  have h : endpointScores M (fun _ : W => (0 : ℝ) + matrixMinimum M a) b j ≤
      endpointScores M (endpointScores M (fun _ => 0) a) b j :=
    endpointScores_mono M b hstart j
  rw [endpointScores_add_const M b (fun _ => 0) (matrixMinimum M a)] at h
  rw [endpointScores_append]
  linarith only [h, matrixMinimum_le_score M b j]

private theorem inf'_add_const (f : W → ℝ) (d : ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (fun i => f i + d) =
      Finset.univ.inf' Finset.univ_nonempty f + d := by
  symm
  exact Finset.apply_inf'_eq_inf'_comp Finset.univ_nonempty
    (fun x : ℝ => x + d) (fun x y => (show Monotone (fun x : ℝ => x + d) from
      fun _ _ h => add_le_add h (le_refl d)).map_inf x y)

/-- An entrywise bonus depending only on the Alice letter accumulates in
the common score shift. -/
theorem endpointScores_edge_bonus (M : E → Matrix W W ℝ) (bonus : E → ℝ)
    (x : W → ℝ) (a : List E) :
    endpointScores (fun e i j => M e i j + bonus e) x a =
      fun j => endpointScores M x a j + (a.map bonus).sum := by
  induction a using List.reverseRecOn with
  | nil => simp [endpointScores]
  | append_singleton a e ih =>
      let A : E → Matrix W W ℝ := fun e i j => M e i j + bonus e
      change endpointScores A x (a ++ [e]) = _
      have ha : endpointScores A x a =
          fun j => endpointScores M x a j + (a.map bonus).sum := ih
      rw [endpointScores_snoc A x a e, endpointScores_snoc M x a e, ha]
      simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, add_zero]
      funext j
      have hsum :
          (fun i => (endpointScores M x a i + (a.map bonus).sum) + (M e i j + bonus e)) =
          (fun i => (endpointScores M x a i + M e i j) + ((a.map bonus).sum + bonus e)) := by
        funext i
        ring
      change Finset.univ.inf' Finset.univ_nonempty
          (fun i => (endpointScores M x a i + (a.map bonus).sum) + (M e i j + bonus e)) = _
      rw [hsum]
      exact inf'_add_const (fun i => endpointScores M x a i + M e i j)
        ((a.map bonus).sum + bonus e)

/-- The free-endpoint form of the common-shift identity. -/
theorem matrixMinimum_edge_bonus (M : E → Matrix W W ℝ) (bonus : E → ℝ) (a : List E) :
    matrixMinimum (fun e i j => M e i j + bonus e) a =
      matrixMinimum M a + (a.map bonus).sum := by
  let A : E → Matrix W W ℝ := fun e i j => M e i j + bonus e
  change matrixMinimum A a = _
  have hscore : endpointScores A (fun _ => 0) a =
      fun j => endpointScores M (fun _ => 0) a j + (a.map bonus).sum :=
    endpointScores_edge_bonus M bonus (fun _ => 0) a
  rw [matrixMinimum_eq_inf A a, matrixMinimum_eq_inf M a, hscore]
  exact inf'_add_const (endpointScores M (fun _ => 0) a) (a.map bonus).sum

private def repeatWalk {G : EdgeGraph V E} {s : V} (p : G.Walk s s) :
    ℕ → G.Walk s s
  | 0 => .nil
  | n + 1 => (repeatWalk p n).append p

/-- A positive-length legal loop gives a lower bound on any finite-horizon
value limit. The hypothesis on `best` only needs the upper-bound part of
its maximum property. -/
theorem loop_rate_le_value {G : EdgeGraph V E} (A : E → Matrix W W ℝ)
    {s : V} (p : G.Walk s s) (hp : 0 < p.length) {best : ℕ → ℝ} {value : ℝ}
    (hbest : ∀ {u v : V} (q : G.Walk u v), matrixMinimum A q.edges ≤ best q.length)
    (hlim : Tendsto (fun n : ℕ => best n / (n : ℝ)) atTop (𝓝 value)) :
    matrixMinimum A p.edges / (p.length : ℝ) ≤ value := by
  have hlen (n : ℕ) : (repeatWalk p n).length = n * p.length := by
    induction n with
    | zero => simp [repeatWalk]
    | succ n ih => simp only [repeatWalk, EdgeGraph.Walk.length_append, ih, Nat.succ_mul]
  have hpay (n : ℕ) :
      (n : ℝ) * matrixMinimum A p.edges ≤ matrixMinimum A (repeatWalk p n).edges := by
    induction n with
    | zero =>
        rw [Nat.cast_zero, zero_mul]
        apply le_matrixMinimum
        intro j
        rfl
    | succ n ih =>
        rw [Nat.cast_succ, add_mul, one_mul, repeatWalk, EdgeGraph.Walk.edges_append]
        exact (add_le_add ih (le_refl (matrixMinimum A p.edges))).trans
          (matrixMinimum_add_le_append A (repeatWalk p n).edges p.edges)
  have htop : Tendsto (fun n : ℕ => n * p.length) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => n) ?_ tendsto_id
    intro n
    have h : n * 1 ≤ n * p.length := Nat.mul_le_mul_left n hp
    simpa only [Nat.mul_one] using h
  have hperiod : 0 < (p.length : ℝ) := by exact_mod_cast hp
  have hlim' := hlim.comp htop
  apply ge_of_tendsto hlim'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hb := (hpay n).trans (hbest (repeatWalk p n))
  rw [hlen] at hb
  change matrixMinimum A p.edges / (p.length : ℝ) ≤
    best (n * p.length) / ((n * p.length : ℕ) : ℝ)
  rw [Nat.cast_mul, div_le_div_iff₀ hperiod (mul_pos hn' hperiod)]
  calc
    matrixMinimum A p.edges * ((n : ℝ) * (p.length : ℝ)) =
        ((n : ℝ) * matrixMinimum A p.edges) * (p.length : ℝ) := by ring
    _ ≤ best (n * p.length) * (p.length : ℝ) := mul_le_mul_of_nonneg_right hb hperiod.le

/-- The value bound accepts an exact or lower-bounded payoff gain. The marked
return identity in `Q61MarkedReturnPayoff.matrixMinimum_reward` supplies
`hgain` directly when that module is available. -/
theorem value_ge_of_rewarded_pseudoOrbit {G : EdgeGraph V E}
    (M A : E → Matrix W W ℝ) {s : V} (p : G.Walk s s) (hp : 0 < p.length)
    {cost reward : ℝ}
    (hrun : PseudoOrbit M (fun _ => 0) p.edges (fun _ => 0) cost)
    (hgain : matrixMinimum M p.edges + reward ≤ matrixMinimum A p.edges)
    {best : ℕ → ℝ} {value : ℝ}
    (hbest : ∀ {u v : V} (q : G.Walk u v), matrixMinimum A q.edges ≤ best q.length)
    (hlim : Tendsto (fun n : ℕ => best n / (n : ℝ)) atTop (𝓝 value)) :
    (reward - cost) / (p.length : ℝ) ≤ value := by
  have hlen : 0 < (p.length : ℝ) := by exact_mod_cast hp
  have hpay : -cost + reward ≤ matrixMinimum A p.edges :=
    (add_le_add hrun.payoff_ge_neg_error (le_refl reward)).trans hgain
  have h : reward - cost ≤ matrixMinimum A p.edges := by linarith only [hpay]
  exact (div_le_div_of_nonneg_right h hlen.le).trans (loop_rate_le_value A p hp hbest hlim)

theorem value_pos_of_pseudoOrbit_with_bonus {G : EdgeGraph V E}
    (M : E → Matrix W W ℝ) (bonus : E → ℝ) {s : V} (p : G.Walk s s)
    (hp : 0 < p.length) {cost : ℝ}
    (hrun : PseudoOrbit M (fun _ => 0) p.edges (fun _ => 0) cost)
    (hreward : cost < (p.edges.map bonus).sum)
    {best : ℕ → ℝ} {value : ℝ}
    (hbest : ∀ {u v : V} (q : G.Walk u v),
      matrixMinimum (fun e i j => M e i j + bonus e) q.edges ≤ best q.length)
    (hlim : Tendsto (fun n : ℕ => best n / (n : ℝ)) atTop (𝓝 value)) :
    0 < value := by
  have hlen : 0 < (p.length : ℝ) := by exact_mod_cast hp
  have hv := value_ge_of_rewarded_pseudoOrbit M _ p hp hrun
    (matrixMinimum_edge_bonus M bonus p.edges).ge hbest hlim
  exact (div_pos (sub_pos.mpr hreward) hlen).trans_le hv

section ClosedCircle

open Q61ClosedCircleTransfer

/-- Irrational forward rotations approach the zero cut from any circle point. -/
theorem exists_rotation_near_zero {α : ℝ} (hα : Irrational α) (z : UnitAddCircle)
    {δ : ℝ} (hδ : 0 < δ) : ∃ k : ℕ, ‖z + k • (α : UnitAddCircle)‖ < δ := by
  letI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  have hdZ : DenseRange (fun k : ℤ => k • (α : UnitAddCircle)) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa only [div_one] using hα)
  have hd : DenseRange (fun k : ℕ => k • (α : UnitAddCircle)) :=
    denseRange_zsmul_iff_nsmul.mp hdZ
  obtain ⟨k, hk⟩ := hd.mem_nhds (Metric.ball_mem_nhds (-z) hδ)
  exact ⟨k, by simpa only [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, add_comm] using hk⟩

theorem exists_nearby_cut {t δ : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hδ : 0 < δ) (hnear : ‖(t : UnitAddCircle)‖ < δ) :
    ∃ u : ℝ, (u = 0 ∨ u = 1) ∧ |t - u| < δ := by
  by_cases h₁ : t = 1
  · exact ⟨1, Or.inr rfl, by simpa [h₁] using hδ⟩
  rw [UnitAddCircle.norm_eq, abs_sub_round_eq_min,
    Int.fract_eq_self.mpr ⟨ht.1, lt_of_le_of_ne ht.2 h₁⟩] at hnear
  rcases le_total t (1 - t) with h | h
  · rw [min_eq_left h] at hnear
    exact ⟨0, Or.inl rfl, by simpa [abs_of_nonneg ht.1] using hnear⟩
  · rw [min_eq_right h] at hnear
    exact ⟨1, Or.inr rfl, by
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
      exact hnear⟩

/-- Give a score the stated lift in the phase square while keeping its mean. -/
private def withLift (c : ℝ) (x : Score) (t : Lift) : Score :=
  let x₀ := (x 0 + x 1 + x 2 - (c + t 0) - (c + t 1)) / 3
  ![x₀, x₀ + (c + t 0), x₀ + (c + t 1)]

private theorem scoreLift_withLift (c : ℝ) (x : Score) (t : Lift) :
    scoreLift c (withLift c x t) = t := by
  funext i
  fin_cases i <;> simp [scoreLift, withLift] <;> ring

private theorem sum_withLift (c : ℝ) (x : Score) (t : Lift) :
    (∑ j, withLift c x t j) = ∑ j, x j := by
  simp [Fin.sum_univ_three, withLift] <;> ring

/-- Moving one lifted difference by at most `δ` at fixed mean moves each
raw score by at most `δ`. -/
private theorem withLift_update_abs_sub_le (c : ℝ) (x : Score) (i : Fin 2)
    {u δ : ℝ} (h : |scoreLift c x i - u| ≤ δ) (j : Fin 3) :
    |x j - withLift c x (Function.update (scoreLift c x) i u) j| ≤ δ := by
  have hnonneg : 0 ≤ δ := (abs_nonneg _).trans h
  have hdiff := abs_le.mp h
  apply abs_le.mpr
  fin_cases i <;> fin_cases j <;>
    simp [withLift, scoreLift, Function.update] at hdiff ⊢ <;>
    constructor <;> linarith only [hdiff.1, hdiff.2, hnonneg]

/-- The matrices are actual branches of the indicated same-offset operations. -/
def CompiledPseudoOrbit (c : ℝ) (ops : List Operation)
    (x y : Score) (cost : ℝ) : Prop :=
  ∃ ms, Compiles c ops ms ∧ PseudoOrbit id x ms y cost

private theorem compiles_append {c : ℝ} {ops ops' : List Operation} {ms ms' : List Payoff}
    (h : Compiles c ops ms) (h' : Compiles c ops' ms') :
    Compiles c (ops ++ ops') (ms ++ ms') := by
  induction ops generalizing ms with
  | nil =>
      change ms = [] at h
      subst ms
      exact h'
  | cons op ops ih =>
      obtain ⟨b, tl, rfl, ht⟩ := h
      exact ⟨b, tl ++ ms', rfl, ih ht⟩

theorem CompiledPseudoOrbit.append {c : ℝ} {ops ops' : List Operation}
    {x y z : Score} {d d' : ℝ}
    (h : CompiledPseudoOrbit c ops x y d)
    (h' : CompiledPseudoOrbit c ops' y z d') :
    CompiledPseudoOrbit c (ops ++ ops') x z (d + d') := by
  obtain ⟨ms, hc, hp⟩ := h
  obtain ⟨ms', hc', hp'⟩ := h'
  exact ⟨ms ++ ms', compiles_append hc hc', hp.append hp'⟩

/-- Every permitted pair of source and target lifts is realized by an exact
branch with zero mean increment. -/
theorem compiled_tight_lift_step (c : ℝ) (op : Operation) (x : Score) (t : Lift)
    (hx : OnSquare (scoreLift c x)) (ht : OnSquare t)
    (ha : op.Allows (scoreState c x))
    (he : reduce t = shift (scoreState c x) op.delta) :
    ∃ y, CompiledPseudoOrbit c [op] x y 0 ∧
      (∑ j, y j) = (∑ j, x j) ∧ scoreLift c y = t := by
  obtain ⟨b, hg, hu⟩ := exists_branch hx ht ha he
  let y := endpointUpdate (branchMatrix c b) x
  have hstep := (branchMatrix_spec c b).2 x
  have hsum : (∑ j, y j) = ∑ j, x j :=
    sub_eq_zero.mp (hstep.2.1.mpr hg)
  have hrun : PseudoOrbit id x [branchMatrix c b] y 0 :=
    PseudoOrbit.run [branchMatrix c b] (PseudoOrbit.nil y)
  exact ⟨y, ⟨[branchMatrix c b], ⟨b, [], rfl, rfl⟩, hrun⟩, hsum,
    (hstep.2.2 hg).trans hu⟩

private theorem compiled_tight_step (c : ℝ) (op : Operation) (x : Score)
    (hx : OnSquare (scoreLift c x)) (ha : op.Allows (scoreState c x)) :
    ∃ y, CompiledPseudoOrbit c [op] x y 0 ∧
      (∑ j, y j) = (∑ j, x j) ∧ OnSquare (scoreLift c y) ∧
      scoreState c y = shift (scoreState c x) op.delta := by
  obtain ⟨t, ht, he⟩ := exists_closed_lift (shift (scoreState c x) op.delta)
  obtain ⟨y, hp, hs, hy⟩ := compiled_tight_lift_step c op x t hx ht ha he
  refine ⟨y, hp, hs, hy.symm ▸ ht, ?_⟩
  simpa only [scoreState, hy] using he

private theorem compiled_tight_loop (c : ℝ) (op : Operation)
    (ha : ∀ z, op.Allows z) (k : ℕ) (x : Score) (hx : OnSquare (scoreLift c x)) :
    ∃ y, CompiledPseudoOrbit c (List.replicate k op) x y 0 ∧
      (∑ j, y j) = (∑ j, x j) ∧ OnSquare (scoreLift c y) ∧
      ∀ i, scoreState c y i = scoreState c x i + k • orbit (op.delta i) := by
  induction k generalizing x with
  | zero =>
      exact ⟨x, ⟨[], rfl, PseudoOrbit.nil x⟩, rfl, hx, fun i => by simp⟩
  | succ k ih =>
      obtain ⟨x', hp, hs, hx', hstate⟩ := compiled_tight_step c op x hx (ha _)
      obtain ⟨y, hq, hys, hy, hcoords⟩ := ih x' hx'
      refine ⟨y, ?_, hys.trans hs, hy, ?_⟩
      · simpa only [List.replicate_succ, List.singleton_append, zero_add] using hp.append hq
      · intro i
        rw [hcoords i, congrFun hstate i]
        simp only [shift, succ_nsmul]
        abel

private theorem compiled_snap (c : ℝ) (x : Score) (i : Fin 2)
    (hx : OnSquare (scoreLift c x)) {δ : ℝ} (hδ : 0 < δ)
    (hnear : ‖scoreState c x i‖ < δ) :
    ∃ y, CompiledPseudoOrbit c [] x y δ ∧
      (∑ j, y j) = (∑ j, x j) ∧ OnSquare (scoreLift c y) ∧ scoreState c y i = 0 := by
  obtain ⟨u, hu, hd⟩ := exists_nearby_cut (hx i) hδ hnear
  let t := Function.update (scoreLift c x) i u
  let y := withLift c x t
  have hu' : u ∈ Icc (0 : ℝ) 1 := by
    rcases hu with rfl | rfl <;> simp
  have ht : OnSquare t := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa [t] using hu'
    · simpa [t, Function.update_of_ne hj] using hx j
  have hy : scoreLift c y = t := scoreLift_withLift c x t
  have hbound (j : Fin 3) : |x j - y j| ≤ δ :=
    withLift_update_abs_sub_le c x i hd.le j
  have hp : PseudoOrbit id x [] y δ := by
    simpa only [add_zero] using PseudoOrbit.correct (M := (id : Payoff → Payoff))
      hbound (PseudoOrbit.nil y)
  refine ⟨y, ⟨[], rfl, hp⟩, sum_withLift c x t, hy.symm ▸ ht, ?_⟩
  have hz := (closed_zero_iff hu').2 hu
  simpa only [scoreState, hy, reduce, t, Function.update_self] using hz

/-- A syntactically chosen transfer can be completed with two arbitrarily
small fixed-mean corrections. The incoming and outgoing virtual scores have
second circle coordinate zero. The same offset serves all four phases. -/
theorem compiled_approximate_passage (row : Transfer) (hb : 0 < row.b)
    (c : ℝ) (x : Score) (hx : OnSquare (scoreLift c x)) (hx₂ : scoreState c x 1 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k j y cost, CompiledPseudoOrbit c (row.word k j) x y cost ∧ cost < ε ∧
      (∑ i, y i) = (∑ i, x i) ∧ OnSquare (scoreLift c y) ∧ scoreState c y 1 = 0 := by
  let δ := ε / 3
  have hδ : 0 < δ := div_pos hε (by norm_num)
  have henter : row.enter.Allows (scoreState c x) := by
    intro i hi
    fin_cases i
    · simp [Transfer.enter] at hi
    · exact hx₂
  obtain ⟨xL, hEnter, hSumEnter, hSquareL, _⟩ := compiled_tight_step c row.enter x hx henter
  have hb' : -(row.b : ℤ) ≠ 0 := by
    apply neg_ne_zero.mpr
    exact_mod_cast (Nat.ne_of_gt hb)
  obtain ⟨k, hk⟩ := exists_rotation_near_zero (theta_irrational.mul_intCast hb')
    (scoreState c xL 0) hδ
  have hleft : ∀ z, row.left.Allows z := by
    intro z i hi
    fin_cases i <;> simp [Transfer.left] at hi
  obtain ⟨xL', hLeft, hSumLeft, hSquareL', hLcoords⟩ :=
    compiled_tight_loop c row.left hleft k xL hSquareL
  have hnearL : ‖scoreState c xL' 0‖ < δ := by
    rw [hLcoords 0]
    simpa [Transfer.left, orbit] using hk
  obtain ⟨xCutL, hSnapL, hSumSnapL, hSquareCutL, hCutL⟩ :=
    compiled_snap c xL' 0 hSquareL' hδ hnearL
  have hcross : row.cross.Allows (scoreState c xCutL) := by
    intro i hi
    fin_cases i
    · exact hCutL
    · simp [Transfer.cross] at hi
  obtain ⟨xR, hCross, hSumCross, hSquareR, _⟩ :=
    compiled_tight_step c row.cross xCutL hSquareCutL hcross
  obtain ⟨j, hj⟩ := exists_rotation_near_zero
    (theta_irrational.mul_intCast (show (-1 : ℤ) ≠ 0 by norm_num)) (scoreState c xR 1) hδ
  have hright : ∀ z, Transfer.right.Allows z := by
    intro z i hi
    fin_cases i <;> simp [Transfer.right] at hi
  obtain ⟨xR', hRight, hSumRight, hSquareR', hRcoords⟩ :=
    compiled_tight_loop c Transfer.right hright j xR hSquareR
  have hnearR : ‖scoreState c xR' 1‖ < δ := by
    rw [hRcoords 1]
    simpa [Transfer.right, orbit] using hj
  obtain ⟨xCutR, hSnapR, hSumSnapR, hSquareCutR, hCutR⟩ :=
    compiled_snap c xR' 1 hSquareR' hδ hnearR
  have hleave : Transfer.leave.Allows (scoreState c xCutR) := by
    intro i hi
    fin_cases i
    · simp [Transfer.leave] at hi
    · exact hCutR
  obtain ⟨y, hLeave, hSumLeave, hSquareY, hY⟩ :=
    compiled_tight_step c Transfer.leave xCutR hSquareCutR hleave
  refine ⟨k, j, y, δ + δ, ?_, ?_, ?_, hSquareY, ?_⟩
  · simpa [Transfer.word, List.singleton_append] using hEnter.append (hLeft.append
      (hSnapL.append (hCross.append (hRight.append (hSnapR.append hLeave)))))
  · dsimp [δ]
    linarith only [hε]
  · exact hSumLeave.trans (hSumSnapR.trans (hSumRight.trans (hSumCross.trans
      (hSumSnapL.trans (hSumLeft.trans hSumEnter)))))
  · rw [congrFun hY 1]
    simpa [shift, Transfer.leave] using hCutR

end ClosedCircle

end

end Q61ApproximateReturnStability
