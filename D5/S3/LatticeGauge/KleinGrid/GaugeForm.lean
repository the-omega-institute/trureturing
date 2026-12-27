/- GID: D5/S3/LatticeGauge/KleinGrid/GaugeForm
   generality: G
   mirror-B: D5/B/S3/LatticeGauge/KleinGrid/GaugeForm
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Gauge equivalence of flux-pi hopping operators to one operator on twisted functions. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.LatticeGauge.KleinGrid.HoppingOperator

/-!
# The gauge form of flux-`π` hopping operators

Two weights with flux `π` have a flat quotient on `ℤ²`, so they differ by a unimodular function `μ`
with `μ(0,0) = 1`. This holds with values in any group of phases that contains `-1`. The function
`μ` need not be invariant under the identifications of the grid. Its twists under the two gluing
maps are the quotients of the holonomies. So multiplication by `μ` carries a fixed reference
operator on twisted functions to the operator of the given weight.

* `IsPhaseGroup` is the condition on a set of phases, with the instances `phases` and `signs`.
* `IsGauge` says that a function on the vertices transforms one weight into another.
* `grid_gauge_form` is the resulting normal form on the Klein-bottle grid and on the torus.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset ComplexConjugate

namespace D5.S3.LatticeGauge.KleinGrid.GaugeForm

open HoppingOperator
open private isPiFlux_ref from D5.S3.LatticeGauge.KleinGrid.HoppingOperator

/-! ### Gauge transformations and holonomies -/

/-- `s'(p,q) = μ(p) s(p,q) conj μ(q)` on all directed edges. -/
def IsGauge (μ a b a' b' : ℤ → ℤ → ℂ) : Prop :=
  ∀ u v, a' u v = μ u v * a u v * conj (μ (u + 1) v) ∧ b' u v = μ u v * b u v * conj (μ u (v + 1))

/-- A subgroup of the unit circle that contains `-1`. -/
class IsPhaseGroup (S : Set ℂ) : Prop where
  neg_one : (-1 : ℂ) ∈ S
  mul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S
  inv : ∀ x ∈ S, x⁻¹ ∈ S
  norm : ∀ x ∈ S, ‖x‖ = 1

/-- The unit circle. -/
def phases : Set ℂ := {z | ‖z‖ = 1}

/-- The two signs `1` and `-1`. -/
def signs : Set ℂ := {z | z = 1 ∨ z = -1}

instance : IsPhaseGroup phases := by
  constructor
  · simp [phases]
  · intro x hx y hy; simp_all [phases]
  · intro x hx; simp_all [phases]
  · intro x hx; exact hx

instance : IsPhaseGroup signs := by
  constructor
  · simp [signs]
  · rintro x (rfl | rfl) y (rfl | rfl) <;> simp [signs]
  · rintro x (rfl | rfl) <;> simp [signs, inv_neg]
  · rintro x (rfl | rfl) <;> simp

private lemma IsPhaseGroup.one {S : Set ℂ} (hS : IsPhaseGroup S) : (1 : ℂ) ∈ S := by
  simpa using hS.mul _ hS.neg_one _ hS.neg_one

private lemma mul_conj_one {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num

private lemma conj_mul_one {z : ℂ} (hz : ‖z‖ = 1) : conj z * z = 1 := by
  rw [mul_comm, mul_conj_one hz]

private lemma conj_eq_inv' {z : ℂ} (hz : ‖z‖ = 1) : conj z = z⁻¹ :=
  eq_inv_of_mul_eq_one_left (conj_mul_one hz)

private lemma ne_zero_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := by
  rintro rfl; simp at hz

private lemma int_periodic_induction {P : ℤ → Prop} {N : ℕ} (hN : 0 < N)
    (h0 : ∀ x : ℤ, 0 ≤ x → x < N → P x) (hs : ∀ x, P x ↔ P (x + N)) (x : ℤ) : P x := by
  have key : ∀ q r : ℤ, 0 ≤ r → r < N → P (r + N * q) := by
    intro q
    induction q using Int.induction_on with
    | zero => intro r h1 h2; simpa using h0 r h1 h2
    | succ i ih =>
      intro r h1 h2
      have := (hs _).mp (ih r h1 h2)
      rwa [show r + (N : ℤ) * i + N = r + N * (i + 1) by ring] at this
    | pred i ih =>
      intro r h1 h2
      rw [hs, show r + (N : ℤ) * (-i - 1) + N = r + N * (-i) by ring]
      exact ih r h1 h2
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have := key (x / N) (x % N) (Int.emod_nonneg _ hN'.ne') (Int.emod_lt_of_pos _ hN')
  rwa [Int.emod_add_mul_ediv] at this

private lemma exists_potential_line {S : Set ℂ} (hS : IsPhaseGroup S) (F : ℤ → ℂ)
    (hF : ∀ x, F x ∈ S) :
    ∃ L : ℤ → ℂ, L 0 = 1 ∧ (∀ x, L x ∈ S) ∧ ∀ x, L (x + 1) = L x * F x := by
  have hP : ∀ (G : ℕ → ℂ), (∀ i, G i ∈ S) → ∀ N, ∏ i ∈ range N, G i ∈ S := by
    intro G hG N
    induction N with
    | zero => simpa using hS.one
    | succ N ih => rw [prod_range_succ]; exact hS.mul _ ih _ (hG N)
  refine ⟨fun x => match x with
    | Int.ofNat N => ∏ i ∈ range N, F i
    | Int.negSucc N => (∏ i ∈ range (N + 1), F (-i - 1))⁻¹, by simp, ?_, ?_⟩
  · rintro (N | N)
    · exact hP _ (fun i => hF i) N
    · exact hS.inv _ (hP _ (fun i => hF _) (N + 1))
  · rintro (N | N)
    · exact prod_range_succ (fun i : ℕ => F i) N
    · have hne : F (-(N : ℤ) - 1) ≠ 0 := ne_zero_of_norm_one (hS.norm _ (hF _))
      have e : (Int.negSucc N) = -(N : ℤ) - 1 := by omega
      cases N with
      | zero =>
        change ∏ i ∈ range 0, F i = (∏ i ∈ range 1, F (-(i : ℤ) - 1))⁻¹ * F (Int.negSucc 0)
        rw [e]
        simp only [range_zero, prod_empty, range_one, prod_singleton]
        exact (inv_mul_cancel₀ hne).symm
      | succ N =>
        change (∏ i ∈ range (N + 1), F (-(i : ℤ) - 1))⁻¹ =
          (∏ i ∈ range (N + 1 + 1), F (-(i : ℤ) - 1))⁻¹ * F (Int.negSucc (N + 1))
        rw [prod_range_succ _ (N + 1), e, mul_inv, mul_assoc, inv_mul_cancel₀ hne, mul_one]

private lemma exists_potential {S : Set ℂ} (hS : IsPhaseGroup S) (A B : ℤ → ℤ → ℂ)
    (hA : ∀ u v, A u v ∈ S) (hB : ∀ u v, B u v ∈ S)
    (hflat : ∀ u v, A u v * B (u + 1) v = B u v * A u (v + 1)) :
    ∃ L : ℤ → ℤ → ℂ, L 0 0 = 1 ∧ (∀ u v, L u v ∈ S) ∧ (∀ u v, L (u + 1) v = L u v * A u v) ∧
      ∀ u v, L u (v + 1) = L u v * B u v := by
  obtain ⟨L1, h10, h1S, h1⟩ := exists_potential_line hS (fun u => A u 0) (fun u => hA u 0)
  choose L2 h20 h2S h2 using fun u => exists_potential_line hS (fun v => B u v) (hB u)
  refine ⟨fun u v => L1 u * L2 u v, by simp [h10, h20], fun u v => hS.mul _ (h1S u) _ (h2S u v), ?_,
    fun u v => by simp only [h2]; ring⟩
  intro u v
  revert u
  refine int_periodic_induction (N := 1)
    (P := fun v => ∀ u, L1 (u + 1) * L2 (u + 1) v = L1 u * L2 u v * A u v) one_pos ?_ ?_ v
  · intro v h0 h1' u
    obtain rfl : v = 0 := by push_cast at h1'; omega
    rw [h20, h20, h1]; ring
  · intro v
    push_cast
    refine forall_congr' fun u => ?_
    have hne : B (u + 1) v ≠ 0 := ne_zero_of_norm_one (hS.norm _ (hB _ _))
    rw [h2, h2, ← mul_left_inj' hne]
    have e : L1 u * (L2 u v * B u v) * A u (v + 1) =
        L1 u * L2 u v * A u v * B (u + 1) v := by
      linear_combination -(L1 u * L2 u v) * hflat u v
    rw [e, mul_assoc]

/-- Two potentials of the same flat field differ by a constant. -/
private lemma potential_unique {A B L L' : ℤ → ℤ → ℂ} (hA : ∀ u v, A u v ≠ 0)
    (hB : ∀ u v, B u v ≠ 0)
    (h1 : ∀ u v, L (u + 1) v = L u v * A u v) (h2 : ∀ u v, L u (v + 1) = L u v * B u v)
    (h1' : ∀ u v, L' (u + 1) v = L' u v * A u v) (h2' : ∀ u v, L' u (v + 1) = L' u v * B u v)
    (h0 : L 0 0 = 1) (u v : ℤ) : L' u v = L' 0 0 * L u v := by
  have row : ∀ u, L' u 0 = L' 0 0 * L u 0 := by
    refine int_periodic_induction (N := 1) one_pos ?_ ?_
    · intro x hx hx'
      obtain rfl : x = 0 := by push_cast at hx'; omega
      rw [h0, mul_one]
    · intro x
      push_cast
      rw [h1, h1', ← mul_assoc, mul_left_inj' (hA _ _)]
  refine int_periodic_induction (N := 1) (P := fun v => L' u v = L' 0 0 * L u v) one_pos ?_ ?_ v
  · intro x hx hx'
    obtain rfl : x = 0 := by push_cast at hx'; omega
    exact row u
  · intro x
    push_cast
    rw [h2, h2', ← mul_assoc, mul_left_inj' (hB _ _)]

private lemma norm_conj' (z : ℂ) : ‖conj z‖ = ‖z‖ := RCLike.norm_conj z

/-- Any two π-flux weights on `ℤ²` are gauge equivalent on `ℤ²`. -/
private lemma exists_gauge {S : Set ℂ} (hS : IsPhaseGroup S) {a b a' b' : ℤ → ℤ → ℂ}
    (hs : IsPiFlux a b) (hs' : IsPiFlux a' b') (ha : ∀ u v, a u v ∈ S) (hb : ∀ u v, b u v ∈ S)
    (ha' : ∀ u v, a' u v ∈ S) (hb' : ∀ u v, b' u v ∈ S) :
    ∃ μ : ℤ → ℤ → ℂ, μ 0 0 = 1 ∧ (∀ u v, μ u v ∈ S) ∧ IsGauge μ a b a' b' := by
  obtain ⟨L, h0, hLS, h1, h2⟩ := exists_potential hS (fun u v => a u v * conj (a' u v))
    (fun u v => b u v * conj (b' u v))
    (fun u v => by
      rw [conj_eq_inv' (hs'.norm_hor u v)]; exact hS.mul _ (ha u v) _ (hS.inv _ (ha' u v)))
    (fun u v => by
      rw [conj_eq_inv' (hs'.norm_ver u v)]; exact hS.mul _ (hb u v) _ (hS.inv _ (hb' u v)))
    (by
      intro u v
      have f1 := hs.flux u v
      have f2 := congrArg conj (hs'.flux u v)
      simp only [map_mul, Complex.conj_conj, map_neg, map_one] at f2
      have n1 := conj_mul_one (hs.norm_hor u (v + 1))
      have n2 := conj_mul_one (hs.norm_ver u v)
      have n3 := mul_conj_one (hs'.norm_hor u (v + 1))
      have n4 := mul_conj_one (hs'.norm_ver u v)
      have g1 : a u v * b (u + 1) v = -(a u (v + 1) * b u v) := by
        linear_combination (a u (v + 1) * b u v) * f1 -
          a u v * b (u + 1) v * (conj (b u v) * b u v) * n1 - a u v * b (u + 1) v * n2
      have g2 : conj (a' u v) * conj (b' (u + 1) v) = -(conj (a' u (v + 1)) * conj (b' u v)) := by
        linear_combination (conj (a' u (v + 1)) * conj (b' u v)) * f2 -
          conj (a' u v) * conj (b' (u + 1) v) * (b' u v * conj (b' u v)) * n3 -
          conj (a' u v) * conj (b' (u + 1) v) * n4
      linear_combination conj (a' u v) * conj (b' (u + 1) v) * g1 - a u (v + 1) * b u v * g2)
  refine ⟨L, h0, hLS, fun u v => ⟨?_, ?_⟩⟩
  · rw [h1]
    simp only [map_mul, Complex.conj_conj]
    have n1 := mul_conj_one (hS.norm _ (hLS u v))
    have n2 := mul_conj_one (hs.norm_hor u v)
    linear_combination (-(a u v) * conj (a u v) * a' u v) * n1 - a' u v * n2
  · rw [h2]
    simp only [map_mul, Complex.conj_conj]
    have n1 := mul_conj_one (hS.norm _ (hLS u v))
    have n2 := mul_conj_one (hs.norm_ver u v)
    linear_combination (-(b u v) * conj (b u v) * b' u v) * n1 - b' u v * n2

section Steps

variable {μ a b a' b' : ℤ → ℤ → ℂ}

private lemma IsGauge.step_hor (hg : IsGauge μ a b a' b') (ha' : IsPiFlux a' b')
    (hμ : ∀ u v, ‖μ u v‖ = 1) (u v : ℤ) : μ (u + 1) v = μ u v * (a u v * conj (a' u v)) := by
  have h := congrArg conj (hg u v).1
  simp only [map_mul, Complex.conj_conj] at h
  have n1 := mul_conj_one (ha'.norm_hor u v)
  have n2 := mul_conj_one (hμ (u + 1) v)
  have h' := (hg u v).1
  linear_combination (-μ (u + 1) v) * n1 + (μ (u + 1) v * conj (a' u v)) * h' +
    (μ u v * a u v * conj (a' u v)) * n2

private lemma IsGauge.step_ver (hg : IsGauge μ a b a' b') (ha' : IsPiFlux a' b')
    (hμ : ∀ u v, ‖μ u v‖ = 1) (u v : ℤ) : μ u (v + 1) = μ u v * (b u v * conj (b' u v)) := by
  have n1 := mul_conj_one (ha'.norm_ver u v)
  have n2 := mul_conj_one (hμ u (v + 1))
  have h' := (hg u v).2
  linear_combination (-μ u (v + 1)) * n1 + (μ u (v + 1) * conj (b' u v)) * h' +
    (μ u v * b u v * conj (b' u v)) * n2

private lemma IsGauge.row_end (hg : IsGauge μ a b a' b') (ha' : IsPiFlux a' b')
    (hμ : ∀ u v, ‖μ u v‖ = 1) (h0 : μ 0 0 = 1) (n : ℕ) :
    μ n 0 = rowHol n a 0 * conj (rowHol n a' 0) := by
  induction n with
  | zero => simp [rowHol, h0]
  | succ n ih =>
    push_cast
    rw [hg.step_hor ha' hμ, ih]
    simp only [rowHol, prod_range_succ, map_mul]
    ring

private lemma IsGauge.col_end (hg : IsGauge μ a b a' b') (ha' : IsPiFlux a' b')
    (hμ : ∀ u v, ‖μ u v‖ = 1) (h0 : μ 0 0 = 1) (m : ℕ) :
    μ 0 m = colHol m b * conj (colHol m b') := by
  induction m with
  | zero => simp [colHol, h0]
  | succ n ih =>
    push_cast
    rw [hg.step_ver ha' hμ, ih]
    simp only [colHol, prod_range_succ, map_mul]
    ring

private lemma IsGauge.twist (hg : IsGauge μ a b a' b') (ha : IsPiFlux a b) (ha' : IsPiFlux a' b')
    (hμ : ∀ u v, ‖μ u v‖ = 1) (h0 : μ 0 0 = 1) (L' : ℤ → ℤ → ℂ)
    (h1' : ∀ u v, L' (u + 1) v = L' u v * (a u v * conj (a' u v)))
    (h2' : ∀ u v, L' u (v + 1) = L' u v * (b u v * conj (b' u v))) (u v : ℤ) :
    L' u v = L' 0 0 * μ u v := by
  refine potential_unique (fun u v => ?_) (fun u v => ?_) (hg.step_hor ha' hμ) (hg.step_ver ha' hμ)
    h1' h2' h0 u v
  · exact mul_ne_zero (ne_zero_of_norm_one (ha.norm_hor u v))
      (ne_zero_of_norm_one ((norm_conj' _).trans (ha'.norm_hor u v)))
  · exact mul_ne_zero (ne_zero_of_norm_one (ha.norm_ver u v))
      (ne_zero_of_norm_one ((norm_conj' _).trans (ha'.norm_ver u v)))

end Steps

section Holonomy

variable {n m : ℕ}

private lemma rowHol_ref : rowHol n (refHor n) 0 = 1 := by
  unfold rowHol refHor; split_ifs <;> simp

private lemma colHol_ref : colHol m (refVer n) = 1 := by
  unfold colHol refVer; split_ifs <;> simp

private lemma rowHol_norm {a b : ℤ → ℤ → ℂ} (hs : IsPiFlux a b) (v : ℤ) : ‖rowHol n a v‖ = 1 := by
  unfold rowHol; rw [norm_prod]; exact prod_eq_one fun u _ => hs.norm_hor u v

private lemma colHol_norm {a b : ℤ → ℤ → ℂ} (hs : IsPiFlux a b) : ‖colHol m b‖ = 1 := by
  unfold colHol; rw [norm_prod]; exact prod_eq_one fun v _ => hs.norm_ver 0 v

private lemma klein_twist (s s' : KleinFluxWeight n m) {μ : ℤ → ℤ → ℂ}
    (hg : IsGauge μ s.hor s.ver s'.hor s'.ver) (hμ : ∀ u v, ‖μ u v‖ = 1) (h0 : μ 0 0 = 1) :
    (∀ u v, μ (u + n) v = rowHol n s.hor 0 * conj (rowHol n s'.hor 0) * μ u v) ∧
    ∀ u v, μ (-u) (v + m) = colHol m s.ver * conj (colHol m s'.ver) * μ u v := by
  constructor
  · intro u v
    have := hg.twist s.isPiFlux s'.isPiFlux hμ h0 (fun u v => μ (u + n) v)
      (fun u v => by
        rw [show u + 1 + (n : ℤ) = u + n + 1 by ring, hg.step_hor s'.isPiFlux hμ, s.hor_t,
          s'.hor_t])
      (fun u v => by rw [hg.step_ver s'.isPiFlux hμ, s.ver_t, s'.ver_t]) u v
    simp only [zero_add] at this
    rw [this, hg.row_end s'.isPiFlux hμ h0]
  · intro u v
    have := hg.twist s.isPiFlux s'.isPiFlux hμ h0 (fun u v => μ (-u) (v + m))
      (fun u v => by
        have h := hg.step_hor s'.isPiFlux hμ (-u - 1) (v + m)
        rw [s.hor_g, s'.hor_g, Complex.conj_conj, sub_add_cancel] at h
        rw [h, show -(u + 1) = -u - 1 by ring]
        have n1 := mul_conj_one (s.isPiFlux.norm_hor u v)
        have n2 := mul_conj_one (s'.isPiFlux.norm_hor u v)
        linear_combination (-μ (-u - 1) (v + m)) * n1 -
          μ (-u - 1) (v + m) * (s.hor u v * conj (s.hor u v)) * n2)
      (fun u v => by
        rw [show v + 1 + (m : ℤ) = v + m + 1 by ring, hg.step_ver s'.isPiFlux hμ, s.ver_g,
          s'.ver_g])
      u v
    simp only [zero_add, neg_zero] at this
    rw [this, hg.col_end s'.isPiFlux hμ h0]

private lemma torus_twist (s s' : TorusFluxWeight n m) {μ : ℤ → ℤ → ℂ}
    (hg : IsGauge μ s.hor s.ver s'.hor s'.ver) (hμ : ∀ u v, ‖μ u v‖ = 1) (h0 : μ 0 0 = 1) :
    (∀ u v, μ (u + n) v = rowHol n s.hor 0 * conj (rowHol n s'.hor 0) * μ u v) ∧
    ∀ u v, μ u (v + m) = colHol m s.ver * conj (colHol m s'.ver) * μ u v := by
  constructor
  · intro u v
    have := hg.twist s.isPiFlux s'.isPiFlux hμ h0 (fun u v => μ (u + n) v)
      (fun u v => by
        rw [show u + 1 + (n : ℤ) = u + n + 1 by ring, hg.step_hor s'.isPiFlux hμ, s.hor_t,
          s'.hor_t])
      (fun u v => by rw [hg.step_ver s'.isPiFlux hμ, s.ver_t, s'.ver_t]) u v
    simp only [zero_add] at this
    rw [this, hg.row_end s'.isPiFlux hμ h0]
  · intro u v
    have := hg.twist s.isPiFlux s'.isPiFlux hμ h0 (fun u v => μ u (v + m))
      (fun u v => by rw [hg.step_hor s'.isPiFlux hμ, s.hor_t', s'.hor_t'])
      (fun u v => by
        rw [show v + 1 + (m : ℤ) = v + m + 1 by ring, hg.step_ver s'.isPiFlux hμ, s.ver_t',
          s'.ver_t'])
      u v
    simp only [zero_add] at this
    rw [this, hg.col_end s'.isPiFlux hμ h0]

private lemma hop_gauge {μ a b a' b' : ℤ → ℤ → ℂ} (hg : IsGauge μ a b a' b')
    (hμ : ∀ u v, ‖μ u v‖ = 1) (f : ℤ → ℤ → ℂ) :
    hop a' b' (fun u v => μ u v * f u v) = fun u v => μ u v * hop a b f u v := by
  ext u v
  have h1 := (hg u v).1
  have h2 := congrArg conj (hg (u - 1) v).1
  have h3 := (hg u v).2
  have h4 := congrArg conj (hg u (v - 1)).2
  simp only [map_mul, Complex.conj_conj, sub_add_cancel] at h2 h4
  have n1 := conj_mul_one (hμ (u + 1) v)
  have n2 := conj_mul_one (hμ (u - 1) v)
  have n3 := conj_mul_one (hμ u (v + 1))
  have n4 := conj_mul_one (hμ u (v - 1))
  simp only [hop, LinearMap.coe_mk, AddHom.coe_mk]
  rw [h1, h2, h3, h4]
  linear_combination (μ u v * a u v * f (u + 1) v) * n1 +
    (μ u v * conj (a (u - 1) v) * f (u - 1) v) * n2 + (μ u v * b u v * f u (v + 1)) * n3 +
    (μ u v * conj (b u (v - 1)) * f u (v - 1)) * n4

/-- Multiplication by a unimodular function `μ`, as a map between twisted spaces. -/
private lemma exists_mulEquiv {W W' : Submodule ℂ (ℤ → ℤ → ℂ)} (μ : ℤ → ℤ → ℂ)
    (hμ : ∀ u v, ‖μ u v‖ = 1)
    (h : ∀ f, f ∈ W ↔ (fun u v => μ u v * f u v) ∈ W') :
    ∃ Φ : W ≃ₗ[ℂ] W', ∀ (f : W) u v, (Φ f : ℤ → ℤ → ℂ) u v = μ u v * (f : ℤ → ℤ → ℂ) u v := by
  refine ⟨LinearEquiv.ofBijective
    { toFun := fun f => ⟨fun u v => μ u v * (f : ℤ → ℤ → ℂ) u v, (h f).mp f.2⟩
      map_add' := fun f g => by
        ext u v; simp only [Submodule.coe_add, Pi.add_apply]; ring
      map_smul' := fun c f => by
        ext u v; simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring }
    ⟨?_, ?_⟩, fun f u v => rfl⟩
  · intro f g hfg
    ext u v
    have := congrFun (congrFun (congrArg Subtype.val hfg) u) v
    exact mul_left_cancel₀ (ne_zero_of_norm_one (hμ u v)) this
  · rintro ⟨g, hg⟩
    have e : (fun u v => μ u v * (conj (μ u v) * g u v)) = g := by
      ext u v; rw [← mul_assoc, mul_conj_one (hμ u v), one_mul]
    exact ⟨⟨fun u v => conj (μ u v) * g u v, (h _).mpr (by rw [e]; exact hg)⟩, Subtype.ext e⟩

/-- Multiplying by `μ` removes the twist `c` if `μ` itself is twisted by `conj c`. -/
private lemma twist_iff {c x x' y y' : ℂ} (hc : ‖c‖ = 1) (hx : ‖x‖ = 1) (h : x' = conj c * x) :
    y' = c * y ↔ x' * y' = 1 * (x * y) := by
  have n1 := conj_mul_one hc
  have n2 := ne_zero_of_norm_one ((norm_conj' _).trans hc)
  rw [h, ← mul_right_inj' (mul_ne_zero n2 (ne_zero_of_norm_one hx))]
  exact ⟨fun h => by linear_combination h + x * y * n1,
    fun h => by linear_combination h - x * y * n1⟩

private lemma intertwine {W W' : Submodule ℂ (ℤ → ℤ → ℂ)} {μ a b a' b' : ℤ → ℤ → ℂ}
    (hg : IsGauge μ a b a' b') (hμ : ∀ u v, ‖μ u v‖ = 1) (Φ : W ≃ₗ[ℂ] W')
    (hΦ : ∀ f u v, (Φ f : ℤ → ℤ → ℂ) u v = μ u v * (f : ℤ → ℤ → ℂ) u v)
    (hW : ∀ f ∈ W, hop a b f ∈ W) (hW' : ∀ f ∈ W', hop a' b' f ∈ W') (f : W) :
    (hop a' b').restrict hW' (Φ f) = Φ ((hop a b).restrict hW f) := by
  ext u v
  rw [hΦ]
  have e : (Φ f : ℤ → ℤ → ℂ) = fun u v => μ u v * (f : ℤ → ℤ → ℂ) u v := by ext u v; exact hΦ f u v
  change hop a' b' (Φ f : ℤ → ℤ → ℂ) u v = _
  rw [e]
  exact congrFun (congrFun (hop_gauge hg hμ f) u) v

private lemma klein_exists_gauge (s : KleinFluxWeight n m) (hnm : Even (n * m)) {h κ : ℂ}
    (hh : rowHol n s.hor 0 = h) (hκ : colHol m s.ver = κ) :
    ∃ (μ : ℤ → ℤ → ℂ) (Φ : kleinSpace n m h κ ≃ₗ[ℂ] kleinSpace n m 1 1),
      (∀ u v, ‖μ u v‖ = 1) ∧
      (∀ f u v, (Φ f : ℤ → ℤ → ℂ) u v = μ u v * (f : ℤ → ℤ → ℂ) u v) ∧
      IsGauge μ (refHor n) (refVer n) s.hor s.ver := by
  subst hh hκ
  obtain ⟨μ, h0, hμ, hg⟩ := exists_gauge (S := phases) inferInstance (isPiFlux_ref n) s.isPiFlux
    (isPiFlux_ref n).norm_hor (isPiFlux_ref n).norm_ver s.isPiFlux.norm_hor s.isPiFlux.norm_ver
  obtain ⟨t1, t2⟩ := klein_twist (refWeight n m hnm) s hg hμ h0
  rw [show rowHol n (refWeight n m hnm).hor 0 = 1 from rowHol_ref, one_mul] at t1
  rw [show colHol m (refWeight n m hnm).ver = 1 from colHol_ref, one_mul] at t2
  obtain ⟨Φ, hΦ⟩ := exists_mulEquiv (W := kleinSpace n m (rowHol n s.hor 0) (colHol m s.ver))
    (W' := kleinSpace n m 1 1) μ hμ fun f => and_congr
      (forall_congr' fun u => forall_congr' fun v =>
        twist_iff (rowHol_norm s.isPiFlux 0) (hμ u v) (t1 u v))
      (forall_congr' fun u => forall_congr' fun v =>
        twist_iff (colHol_norm s.isPiFlux) (hμ u v) (t2 u v))
  exact ⟨μ, Φ, hμ, hΦ, hg⟩

/-- **Gauge form on the Klein-bottle grid.** Let `n m` be even and let `s` have flux `π` and
holonomies `(h, κ)`. Multiplication by a unimodular function carries the reference operator on the
functions twisted by `(h, κ)` to the operator `D` of `s`. -/
private lemma klein_exists_unitary (s : KleinFluxWeight n m) (hnm : Even (n * m)) {h κ : ℂ}
    (hh : rowHol n s.hor 0 = h) (hκ : colHol m s.ver = κ) :
    ∃ (μ : ℤ → ℤ → ℂ) (Φ : kleinSpace n m h κ ≃ₗ[ℂ] kleinSpace n m 1 1),
      (∀ u v, ‖μ u v‖ = 1) ∧
      (∀ f u v, (Φ f : ℤ → ℤ → ℂ) u v = μ u v * (f : ℤ → ℤ → ℂ) u v) ∧
      ∀ f, s.D (Φ f) = Φ ((refWeight n m hnm).op h κ f) := by
  obtain ⟨μ, Φ, hμ, hΦ, hg⟩ := klein_exists_gauge s hnm hh hκ
  exact ⟨μ, Φ, hμ, hΦ, intertwine hg hμ Φ hΦ _ _⟩

/-- **Gauge form on the torus.** The same statement for the `n × m` torus. -/
private lemma torus_exists_unitary (s : TorusFluxWeight n m) (hnm : Even (n * m)) {h h' : ℂ}
    (hh : rowHol n s.hor 0 = h) (hh' : colHol m s.ver = h') :
    ∃ (μ : ℤ → ℤ → ℂ) (Φ : torusSpace n m h h' ≃ₗ[ℂ] torusSpace n m 1 1),
      (∀ u v, ‖μ u v‖ = 1) ∧
      (∀ f u v, (Φ f : ℤ → ℤ → ℂ) u v = μ u v * (f : ℤ → ℤ → ℂ) u v) ∧
      ∀ f, s.D (Φ f) = Φ ((refTorusWeight n m hnm).op h h' f) := by
  subst hh hh'
  obtain ⟨μ, h0, hμ, hg⟩ := exists_gauge (S := phases) inferInstance (isPiFlux_ref n) s.isPiFlux
    (isPiFlux_ref n).norm_hor (isPiFlux_ref n).norm_ver s.isPiFlux.norm_hor s.isPiFlux.norm_ver
  obtain ⟨t1, t2⟩ := torus_twist (refTorusWeight n m hnm) s hg hμ h0
  rw [show rowHol n (refTorusWeight n m hnm).hor 0 = 1 from rowHol_ref, one_mul] at t1
  rw [show colHol m (refTorusWeight n m hnm).ver = 1 from colHol_ref, one_mul] at t2
  obtain ⟨Φ, hΦ⟩ := exists_mulEquiv (W := torusSpace n m (rowHol n s.hor 0) (colHol m s.ver))
    (W' := torusSpace n m 1 1) μ hμ fun f => and_congr
      (forall_congr' fun u => forall_congr' fun v =>
        twist_iff (rowHol_norm s.isPiFlux 0) (hμ u v) (t1 u v))
      (forall_congr' fun u => forall_congr' fun v =>
        twist_iff (colHol_norm s.isPiFlux) (hμ u v) (t2 u v))
  exact ⟨μ, Φ, hμ, hΦ, intertwine hg hμ Φ hΦ _ _⟩

/-- **Gauge form.** Let `n m` be even and let `s` be a flux-`π` weight. Put `h` for its product
along row `0` and `κ` for its product along column `0`. Multiplication by a unimodular function `μ`
carries the reference operator on the functions twisted by `(h, κ)` to the operator `D` of `s`. This
holds on the Klein-bottle grid and on the torus. -/
theorem grid_gauge_form (hnm : Even (n * m)) :
    (∀ s : KleinFluxWeight n m, ∃ (μ : ℤ → ℤ → ℂ)
      (Φ : kleinSpace n m (rowHol n s.hor 0) (colHol m s.ver) ≃ₗ[ℂ] kleinSpace n m 1 1),
      (∀ u v, ‖μ u v‖ = 1) ∧
      (∀ f u v, (Φ f : ℤ → ℤ → ℂ) u v = μ u v * (f : ℤ → ℤ → ℂ) u v) ∧
      ∀ f, s.D (Φ f) = Φ ((refWeight n m hnm).op _ _ f)) ∧
    ∀ s : TorusFluxWeight n m, ∃ (μ : ℤ → ℤ → ℂ)
      (Φ : torusSpace n m (rowHol n s.hor 0) (colHol m s.ver) ≃ₗ[ℂ] torusSpace n m 1 1),
      (∀ u v, ‖μ u v‖ = 1) ∧
      (∀ f u v, (Φ f : ℤ → ℤ → ℂ) u v = μ u v * (f : ℤ → ℤ → ℂ) u v) ∧
      ∀ f, s.D (Φ f) = Φ ((refTorusWeight n m hnm).op _ _ f) :=
  ⟨fun s => klein_exists_unitary s hnm rfl rfl, fun s => torus_exists_unitary s hnm rfl rfl⟩

end Holonomy

end D5.S3.LatticeGauge.KleinGrid.GaugeForm
