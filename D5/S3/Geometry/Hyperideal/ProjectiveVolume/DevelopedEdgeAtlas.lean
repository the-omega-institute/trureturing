/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/DevelopedEdgeAtlas
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/DevelopedEdgeAtlas
   mirror-E: none(waiver:scoped-research-bridge)
   anchors: []
   utility: none
   digest: Single winding and exact local seam fibers certify an embedded developed chart. -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Order.Filter.Finite
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.DevelopedEdgeAtlas
open Filter Set Real
open scoped Topology

/-- Nearby, all inactive faces remain strict at once. The neighborhood may
be relative to the developing halfspace. -/
theorem inactive_faces_drop {X I : Type*} [TopologicalSpace X] [Finite I]
    (faces : I → X → ℝ) (active : I → Prop) (p : X) (S : Set X)
    (hc : ∀ i, ContinuousWithinAt (faces i) S p)
    (hs : ∀ i, ¬ active i → 0 < faces i p) :
    ∀ᶠ z in 𝓝[S] p, (∀ i, 0 ≤ faces i z) ↔ (∀ i, active i → 0 ≤ faces i z) := by
  have h : ∀ᶠ z in 𝓝[S] p, ∀ i, ¬ active i → 0 < faces i z := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : active i
    · exact Filter.Eventually.of_forall (fun _ hn => False.elim (hn hi))
    · exact ((hc i).eventually (lt_mem_nhds (hs i hi))).mono fun _ hz _ => hz
  filter_upwards [h] with z hz
  exact ⟨fun a i _ => a i, fun a i => by
    by_cases hi : active i
    · exact a i hi
    · exact (hz i hi).le⟩

theorem angular_equal_or_wrap (θ φ : ℝ)
    (hθ : θ ∈ Icc 0 (2*π)) (hφ : φ ∈ Icc 0 (2*π))
    (hc : cos θ = cos φ) (hs : sin θ = sin φ) :
    θ = φ ∨ (θ = 0 ∧ φ = 2*π) ∨ (φ = 0 ∧ θ = 2*π) := by
  have hc' : cos (θ-φ) = 1 := by
    rw [cos_sub, hc, hs]
    nlinarith only [sin_sq_add_cos_sq φ]
  have hlo : -(2*π) ≤ θ-φ := by linarith [hθ.1,hφ.2]
  have hhi : θ-φ ≤ 2*π := by linarith [hθ.2,hφ.1]
  rcases eq_or_lt_of_le hlo with h | hlo'
  · exact Or.inr (Or.inl ⟨by linarith [hθ.1,hφ.2], by linarith [hθ.1,hφ.2]⟩)
  rcases eq_or_lt_of_le hhi with h | hhi'
  · exact Or.inr (Or.inr ⟨by linarith [hθ.2,hφ.1], by linarith [hθ.2,hφ.1]⟩)
  · exact Or.inl (sub_eq_zero.mp ((cos_eq_one_iff_of_lt_of_lt hlo' hhi').mp hc'))

/-- For a genuinely positive sector subdivision, distinct ordered sectors
can collide only at their shared boundary or at the first-last seam. -/
theorem ordered_sector_collision {n i j : ℕ} (b : ℕ → ℝ)
    (hmono : StrictMonoOn b (Icc 0 n)) (hb0 : b 0 = 0) (hbn : b n = 2*π)
    (hij : i < j) (hjn : j < n)
    (θ φ : ℝ) (hθ : θ ∈ Icc (b i) (b (i+1))) (hφ : φ ∈ Icc (b j) (b (j+1)))
    (hc : cos θ = cos φ) (hs : sin θ = sin φ) :
    (j = i+1 ∧ θ = b j ∧ φ = b j) ∨
      (i = 0 ∧ j+1 = n ∧ θ = 0 ∧ φ = 2*π) := by
  have hm {s t : ℕ} (hst : s ≤ t) (htn : t ≤ n) : b s ≤ b t :=
    hmono.monotoneOn ⟨Nat.zero_le _, hst.trans htn⟩ ⟨Nat.zero_le _, htn⟩ hst
  have ht {s t : ℕ} (hst : s < t) (htn : t ≤ n) : b s < b t :=
    hmono ⟨Nat.zero_le _, hst.le.trans htn⟩ ⟨Nat.zero_le _, htn⟩ hst
  have hir : i+1 ≤ j := hij
  have hjs : j+1 ≤ n := hjn
  have h1 : θ ∈ Icc 0 (2*π) := ⟨by linarith [hm (Nat.zero_le i) (hij.le.trans hjn.le),hθ.1],
    by linarith [hm (hir.trans hjn.le) le_rfl,hθ.2]⟩
  have h2 : φ ∈ Icc 0 (2*π) := ⟨by linarith [hm (Nat.zero_le j) hjn.le,hφ.1],
    by linarith [hm hjs le_rfl,hφ.2]⟩
  have hmj := hm hir hjn.le
  rcases angular_equal_or_wrap θ φ h1 h2 hc hs with h | h | h
  · left
    have hsame : i+1 = j := by
      rcases eq_or_lt_of_le hir with h' | h'
      · exact h'
      · exfalso
        linarith [ht h' hjn.le,hθ.2,hφ.1]
    exact ⟨hsame.symm, by linarith [hθ.2,hφ.1], by linarith [hθ.2,hφ.1]⟩
  · right
    refine ⟨?_, ?_, h.1,h.2⟩
    · by_contra hi
      have hh := ht (Nat.pos_of_ne_zero hi) (hij.le.trans hjn.le)
      linarith [hθ.1,h.1]
    · rcases eq_or_lt_of_le hjs with heq | hlt
      · exact heq
      · exfalso
        linarith [ht hlt le_rfl,hφ.2,h.2]
  · exfalso
    linarith [hθ.2,hφ.1,h.1,h.2,Real.pi_pos]

variable {I Y : Type*} {U : I → Type*} [Finite I] [TopologicalSpace Y] [T2Space Y]
  [∀ i, TopologicalSpace (U i)] [∀ i, CompactSpace (U i)]

/-- Once an exact developed carrier is onto and pairwise collisions are exactly
the literal seam equivalence, the compact patch quotient is a genuine chart. -/
noncomputable def compact_developed_chart (r : Setoid (Σ i, U i))
    (d : (Σ i, U i) → Y) (hd : Continuous d) (onto : Function.Surjective d)
    (fibers : ∀ x y, r.r x y ↔ d x = d y) :
    Quotient r ≃ₜ Y := by
  let f : Quotient r → Y := Quotient.lift d (fun x y h => (fibers x y).mp h)
  have hf : Continuous f := continuous_quot_lift _ hd
  have hs : Function.Surjective f := by
    intro y
    rcases onto y with ⟨x,hx⟩
    exact ⟨Quotient.mk r x,hx⟩
  have hi : Function.Injective f := by
    intro x y h
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    exact Quotient.sound ((fibers _ _).mpr h)
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f ⟨hi,hs⟩) hf

#print axioms inactive_faces_drop
#print axioms ordered_sector_collision
#print axioms compact_developed_chart

/-- Positive total angle and a monotone partition supply every developed
direction; a separate coverage assumption on angular sectors is unnecessary. -/
theorem angular_partition_covers (n : ℕ) (b : ℕ → ℝ)
    (hmono : MonotoneOn b (Icc 0 n)) (hpos : 0 < n)
    (θ : ℝ) (hθ : θ ∈ Icc (b 0) (b n)) :
    ∃ i, i < n ∧ θ ∈ Icc (b i) (b (i+1)) := by
  induction n with
  | zero => exact (Nat.lt_irrefl _ hpos).elim
  | succ n ih =>
    rcases le_or_gt θ (b n) with hn | hn
    · cases n with
      | zero => exact ⟨0, by omega, hθ⟩
      | succ n =>
        obtain ⟨i, hi, his⟩ := ih (fun a ha c hc hac =>
          hmono ⟨ha.1, ha.2.trans (Nat.le_succ _)⟩
            ⟨hc.1,hc.2.trans (Nat.le_succ _)⟩ hac)
          (Nat.zero_lt_succ _) ⟨hθ.1,hn⟩
        exact ⟨i,hi.trans (Nat.lt_succ_self _),his⟩
    · exact ⟨n, Nat.lt_succ_self _, ⟨hn.le,hθ.2⟩⟩

#print axioms angular_partition_covers

/-- Cumulative boundaries of positive sectors cover one full turn and
have exactly the internal or closing boundary collisions of the
ordered sectors. The strict monotonicity follows from the actual
positive angles. -/
theorem positive_angle_development (n : ℕ) (angle : ℕ → ℝ)
    (hn : 0 < n) (hpos : ∀ i < n, 0 < angle i)
    (hturn : (∑ i ∈ Finset.range n, angle i) = 2 * π) :
    let b := fun j : ℕ => ∑ i ∈ Finset.range j, angle i
    (∀ θ ∈ Icc 0 (2 * π), ∃ i, i < n ∧ θ ∈ Icc (b i) (b (i+1))) ∧
    (∀ i j, i < j → j < n → ∀ θ φ,
      θ ∈ Icc (b i) (b (i+1)) → φ ∈ Icc (b j) (b (j+1)) →
      cos θ = cos φ → sin θ = sin φ →
      (j = i+1 ∧ θ = b j ∧ φ = b j) ∨
        (i = 0 ∧ j+1 = n ∧ θ = 0 ∧ φ = 2*π)) := by
  let b := fun j : ℕ => ∑ i ∈ Finset.range j, angle i
  have hmono : StrictMonoOn b (Icc 0 n) := by
    apply strictMonoOn_of_lt_succ Set.ordConnected_Icc
    intro a _ _ ha
    have hai : a < n := by simpa [Order.succ, Nat.succ_eq_add_one] using ha.2
    change b a < b (a+1)
    simpa [b, Finset.sum_range_succ] using hpos a hai
  have hb0 : b 0 = 0 := by simp [b]
  have hbn : b n = 2*π := hturn
  dsimp only
  constructor
  · intro θ hθ
    apply angular_partition_covers n b hmono.monotoneOn hn
    simpa [hb0,hbn] using hθ
  · intro i j hij hj θ φ hθ hφ hc hs
    exact ordered_sector_collision b hmono hb0 hbn hij hj θ φ hθ hφ hc hs

/-- In the hyperboloid cylindrical frame, the common truncation plane is
the axial plane z=z₀ independently of the meridian angle or radius. -/
theorem truncation_cap_sign (rho z z₀ : ℝ) :
    (0 ≤ -(cosh rho*cosh z)*sinh z₀ + (cosh rho*sinh z)*cosh z₀) ↔ z₀ ≤ z := by
  have h : -(cosh rho*cosh z)*sinh z₀ + (cosh rho*sinh z)*cosh z₀ =
      cosh rho * sinh (z-z₀) := by rw [sinh_sub]; ring
  rw [h, mul_nonneg_iff_of_pos_left (cosh_pos rho), Real.sinh_nonneg_iff, sub_nonneg]

#print axioms truncation_cap_sign

/-- Saturation, not global Hausdorffness, ensures a chart interior is open
in the original tetrahedral quotient. -/
theorem saturated_chart_open {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (q : X → Z) (hq : Topology.IsQuotientMap q) (W : Set X)
    (hopen : IsOpen W) (sat : ∀ x y, q x = q y → y ∈ W → x ∈ W) :
    IsOpen (q '' W) := by
  have he : q ⁻¹' (q '' W) = W := by
    ext x
    constructor
    · rintro ⟨y,hy,hxy⟩
      exact sat x y hxy.symm hy
    · intro hx
      exact ⟨x,hx,rfl⟩
  exact hq.isCoinducing.isOpen_preimage.mp (he.symm ▸ hopen)

#print axioms saturated_chart_open
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.DevelopedEdgeAtlas
