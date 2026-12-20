/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/DevelopedEdgeAtlas
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/DevelopedEdgeAtlas
   mirror-E: none(waiver:scoped-research-bridge)
   anchors: []
   utility: none
   digest: Single winding and exact local seam fibers certify an embedded developed chart. -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Order.Filter.Finite
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.DevelopedEdgeAtlas
open Filter Set Real
open scoped Topology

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
private noncomputable def compact_developed_chart (r : Setoid (Σ i, U i))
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

#print axioms ordered_sector_collision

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

/-- A full-turn sector patch is the closed interval of its actual
cumulative boundary angles. -/
abbrev AnglePatch (b : ℕ → ℝ) {n : ℕ} (i : Fin n) :=
  Set.Icc (b i.val) (b (i.val+1))

noncomputable def direction (θ : ℝ) : ℝ × ℝ := (cos θ, sin θ)

def angularCircle : Set (ℝ × ℝ) := direction '' Icc 0 (2*π)

/-- Gluing the finite closed sectors by equality of their developed
directions gives a homeomorphism to the angular circle. The fibers are
exact angle equality or the closing identification of 0 with 2π. -/
noncomputable def angular_developed_chart (n : ℕ) (angle : ℕ → ℝ)
    (hn : 0 < n) (hpos : ∀ i < n, 0 < angle i)
    (hturn : (∑ i ∈ Finset.range n, angle i)=2*π) :
    let b := fun j : ℕ => ∑ i ∈ Finset.range j, angle i
    Quotient (Setoid.ker (fun x : Σ i : Fin n, AnglePatch b i => direction x.2.val)) ≃ₜ
      angularCircle := by
  let b := fun j : ℕ => ∑ i ∈ Finset.range j, angle i
  have hmono : StrictMonoOn b (Icc 0 n) := by
    apply strictMonoOn_of_lt_succ Set.ordConnected_Icc
    intro a _ _ ha
    have hai : a < n := by simpa [Order.succ, Nat.succ_eq_add_one] using ha.2
    change b a < b (a+1)
    simpa [b, Finset.sum_range_succ] using hpos a hai
  have hb0 : b 0 = 0 := by simp [b]
  have hbn : b n = 2*π := hturn
  have hb (i : Fin n) (θ : AnglePatch b i) : θ.val ∈ Icc 0 (2*π) := by
    have hi : b 0 ≤ b i.val :=
      hmono.monotoneOn ⟨le_rfl,Nat.zero_le _⟩ ⟨Nat.zero_le _,i.isLt.le⟩ (Nat.zero_le _)
    have hj : b (i.val+1) ≤ b n :=
      hmono.monotoneOn ⟨Nat.zero_le _,by omega⟩ ⟨Nat.zero_le _,le_rfl⟩ (by omega)
    exact ⟨by linarith [hi,θ.property.1],by linarith [hj,θ.property.2]⟩
  let d : (Σ i : Fin n, AnglePatch b i) → angularCircle :=
    fun z => ⟨direction z.2.val,⟨z.2.val,hb z.1 z.2,rfl⟩⟩
  have hd : Continuous d := by
    apply continuous_sigma
    intro i
    apply Continuous.subtype_mk
    exact (Real.continuous_cos.comp continuous_subtype_val).prodMk
      (Real.continuous_sin.comp continuous_subtype_val)
  have hs : Function.Surjective d := by
    rintro ⟨z,θ,hθ,rfl⟩
    obtain ⟨i,hi,hiθ⟩ := (positive_angle_development n angle hn hpos hturn).1 θ hθ
    refine ⟨⟨⟨i,hi⟩,⟨θ,hiθ⟩⟩,rfl⟩
  exact compact_developed_chart (Setoid.ker (fun z : Σ i : Fin n, AnglePatch b i =>
    direction z.2.val)) d hd hs (fun x y => by
      change direction x.2.val = direction y.2.val ↔ d x = d y
      constructor
      · intro h
        apply Subtype.ext
        exact h
      · intro h
        exact congrArg Subtype.val h)

/-- Native exact angular fibers, including the one-sector closing seam. -/
theorem angular_fibers (n : ℕ) (b : ℕ → ℝ)
    (hmono : StrictMonoOn b (Icc 0 n)) (hb0 : b 0 = 0) (hbn : b n=2*π)
    (x y : Σ i : Fin n, AnglePatch b i) :
    direction x.2.val = direction y.2.val ↔
      x.2.val = y.2.val ∨ (x.2.val=0 ∧ y.2.val=2*π) ∨
        (y.2.val=0 ∧ x.2.val=2*π) := by
  have hb (i : Fin n) (θ : AnglePatch b i) : θ.val ∈ Icc 0 (2*π) := by
    have hi : b 0 ≤ b i.val :=
      hmono.monotoneOn ⟨le_rfl,Nat.zero_le _⟩ ⟨Nat.zero_le _,i.isLt.le⟩ (Nat.zero_le _)
    have hj : b (i.val+1) ≤ b n :=
      hmono.monotoneOn ⟨Nat.zero_le _,by omega⟩ ⟨Nat.zero_le _,le_rfl⟩ (by omega)
    exact ⟨by linarith [hi,θ.property.1],by linarith [hj,θ.property.2]⟩
  constructor
  · intro h
    exact angular_equal_or_wrap _ _ (hb x.1 x.2) (hb y.1 y.2)
      (congrArg Prod.fst h) (congrArg Prod.snd h)
  · rintro (h | ⟨h1,h2⟩ | ⟨h1,h2⟩)
    · rw [h]
    · rw [h1,h2]
      simp [direction]
    · rw [h1,h2]
      simp [direction]

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.DevelopedEdgeAtlas
