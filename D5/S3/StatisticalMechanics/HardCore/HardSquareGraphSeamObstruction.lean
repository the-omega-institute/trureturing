/- GID: D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An ordered face identity forces global entry vanishing for three analytic graph-height families. -/

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.Powerset

/-! The graph-height obstruction associated with equation (2.2) of
Ortega–Peña-Ancavil, arXiv:2611.06780v1. -/

namespace D5.S3.StatisticalMechanics.HardCore.HardSquareGraphSeamObstruction

open scoped BigOperators

variable {V : Type*} {G : SimpleGraph V}

/-- Heights are the independent vertex sets of the graph. -/
abbrev Height (G : SimpleGraph V) := {s : Set V // G.IsIndepSet s}

noncomputable instance [Finite V] : Fintype (Height G) := Fintype.ofFinite _

/-- The empty height. -/
def empty (G : SimpleGraph V) : Height G :=
  ⟨∅, by simp [SimpleGraph.IsIndepSet, Set.Pairwise]⟩

/-- The height consisting of one occupied vertex. -/
def singleton (G : SimpleGraph V) (x : V) : Height G :=
  ⟨{x}, by simp [SimpleGraph.IsIndepSet, Set.Pairwise]⟩

/-- Face weights in top-left, top-right, bottom-left, bottom-right order. -/
abbrev Weight (G : SimpleGraph V) := Height G → Height G → Height G → Height G → ℂ

/-- A face family in two ordered complex parameters. -/
abbrev Family (G : SimpleGraph V) := ℂ → ℂ → Weight G

/-- Both vertical columns must consist of disjoint heights for a nonzero value. -/
def ColumnSupported (T : Weight G) : Prop :=
  ∀ a b c d, ¬ (Disjoint a.val c.val ∧ Disjoint b.val d.val) → T a b c d = 0

/-- The ordered face identity (2.2), at a specified six-height boundary. -/
def EqAt [Finite V] (P Q R : Weight G) (ρ : ℂˣ) (a b c d e f : Height G) : Prop :=
  (∑ g : Height G, P f g a b * Q e d f g * R d c g b) =
    (ρ : ℂ) * (∑ g : Height G, R e g f a * Q g c a b * P e d g c)

/-- Each face entry is holomorphic separately in both parameters on Ω. -/
def SeparatelyHolomorphic (T : Family G) (Ω : Set ℂ) : Prop :=
  (∀ p ∈ Ω, ∀ a b c d : Height G, DifferentiableOn ℂ (fun q => T p q a b c d) Ω) ∧
  (∀ q ∈ Ω, ∀ a b c d : Height G, DifferentiableOn ℂ (fun p => T p q a b c d) Ω)

/-- The parameter function of a single face. -/
def entry (T : Family G) (a b c d : Height G) : ℂ → ℂ → ℂ :=
  fun p q => T p q a b c d

/-- Vanishing on the whole ordered parameter-pair domain. -/
def VanishesOn (Ω : Set ℂ) (F : ℂ → ℂ → ℂ) : Prop :=
  ∀ p ∈ Ω, ∀ q ∈ Ω, F p q = 0

private theorem eq_empty_of_vertical {L M g : Height G}
    (hcover : L.val ∪ M.val = Set.univ)
    (hgM : Disjoint g.val M.val) (hLg : Disjoint L.val g.val) :
    g = empty G := by
  apply Subtype.ext
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  have hmem : y ∈ L.val ∪ M.val := by rw [hcover]; exact Set.mem_univ _
  rcases hmem with hL | hM
  · exact Set.disjoint_left.mp hLg hL hy
  · exact Set.disjoint_left.mp hgM hy hM

private theorem boundary_product_zero [Finite V] (L M U : Height G)
    (hcover : L.val ∪ M.val = Set.univ) (hHit : ¬ Disjoint L.val U.val)
    (P Q R : Weight G) (ρ : ℂˣ) (hP : ColumnSupported P) (hQ : ColumnSupported Q)
    (heq : EqAt P Q R ρ (empty G) M U L (empty G) L) :
    P L (empty G) (empty G) M * Q (empty G) L L (empty G) *
      R L U (empty G) M = 0 := by
  classical
  have hleft :
      (∑ g : Height G, P L g (empty G) M * Q (empty G) L L g * R L U g M) =
        P L (empty G) (empty G) M * Q (empty G) L L (empty G) *
          R L U (empty G) M := by
    refine Finset.sum_eq_single_of_mem (empty G) (Finset.mem_univ _) ?_
    intro g _ hg
    by_cases hp : Disjoint L.val (empty G).val ∧ Disjoint g.val M.val
    · have hq : ¬ (Disjoint (empty G).val L.val ∧ Disjoint L.val g.val) :=
        fun h => hg (eq_empty_of_vertical hcover hp.2 h.2)
      simp [hQ _ _ _ _ hq]
    · simp [hP _ _ _ _ hp]
  have hright :
      (∑ g : Height G, R (empty G) g L (empty G) *
        Q g U (empty G) M * P (empty G) L g U) = 0 := by
    refine Finset.sum_eq_zero fun g _ => ?_
    have hp : ¬ (Disjoint (empty G).val g.val ∧ Disjoint L.val U.val) :=
      fun h => hHit h.2
    simp [hP _ _ _ _ hp]
  unfold EqAt at heq
  simpa only [hleft, hright, mul_zero] using heq

/-- Two nonzero holomorphic slices on a connected open domain are simultaneously nonzero
at some point of that domain. -/
private theorem simultaneous_nonzero {Ω : Set ℂ} (hopen : IsOpen Ω)
    (hconn : IsPreconnected Ω) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Ω) (hg : DifferentiableOn ℂ g Ω)
    (hfne : ∃ z ∈ Ω, f z ≠ 0) (hgne : ∃ z ∈ Ω, g z ≠ 0) :
    ∃ z ∈ Ω, f z ≠ 0 ∧ g z ≠ 0 := by
  by_contra! h
  have hprod : ∀ z ∈ Ω, f z * g z = 0 := by
    intro z hz
    by_cases hfz : f z = 0
    · simp [hfz]
    · simp [h z hz hfz]
  rcases (hf.analyticOnNhd hopen).eq_zero_or_eq_zero_of_mul_eq_zero
      (hg.analyticOnNhd hopen) hprod hconn with hzero | hzero
  · obtain ⟨z, hz, hn⟩ := hfne
    exact hn (hzero z hz)
  · obtain ⟨z, hz, hn⟩ := hgne
    exact hn (hzero z hz)

private theorem common_triple {Ω : Set ℂ} (hopen : IsOpen Ω)
    (hconn : IsPreconnected Ω) (A B C : ℂ → ℂ → ℂ)
    (hAfirst : ∀ q ∈ Ω, DifferentiableOn ℂ (fun p => A p q) Ω)
    (hAsecond : ∀ p ∈ Ω, DifferentiableOn ℂ (A p) Ω)
    (hBfirst : ∀ r ∈ Ω, DifferentiableOn ℂ (fun p => B p r) Ω)
    (hBsecond : ∀ p ∈ Ω, DifferentiableOn ℂ (B p) Ω)
    (hCfirst : ∀ r ∈ Ω, DifferentiableOn ℂ (fun q => C q r) Ω)
    (hCsecond : ∀ q ∈ Ω, DifferentiableOn ℂ (C q) Ω)
    (hA : ¬ VanishesOn Ω A) (hB : ¬ VanishesOn Ω B) (hC : ¬ VanishesOn Ω C) :
    ∃ p ∈ Ω, ∃ q ∈ Ω, ∃ r ∈ Ω, A p q * B p r * C q r ≠ 0 := by
  unfold VanishesOn at hA hB hC
  push_neg at hA hB hC
  obtain ⟨p₀, hp₀, q₀, hq₀, hA₀⟩ := hA
  obtain ⟨p₁, hp₁, r₁, hr₁, hB₁⟩ := hB
  obtain ⟨q₂, hq₂, r₂, hr₂, hC₂⟩ := hC
  obtain ⟨p, hp, hAp, hBp⟩ := simultaneous_nonzero hopen hconn
    (hAfirst q₀ hq₀) (hBfirst r₁ hr₁) ⟨p₀, hp₀, hA₀⟩ ⟨p₁, hp₁, hB₁⟩
  obtain ⟨r, hr, hBr, hCr⟩ := simultaneous_nonzero hopen hconn
    (hBsecond p hp) (hCsecond q₂ hq₂) ⟨r₁, hr₁, hBp⟩ ⟨r₂, hr₂, hC₂⟩
  obtain ⟨q, hq, hAq, hCq⟩ := simultaneous_nonzero hopen hconn
    (hAsecond p hp) (hCfirst r hr) ⟨q₀, hq₀, hAp⟩ ⟨q₂, hq₂, hCr⟩
  exact ⟨p, hp, q, hq, r, hr, mul_ne_zero (mul_ne_zero hAq hBr) hCq⟩

/-- Three separately holomorphic families satisfying the ordered face identity have
an identically vanishing selected entry when P and Q obey column exclusion.
The ordered horizontal seam is unrestricted by this implication. -/
theorem result [Finite V] (L M : Height G) (x : V)
    (hcover : L.val ∪ M.val = Set.univ) (hx : x ∈ L.val)
    (Ω : Set ℂ) (hopen : IsOpen Ω) (hconn : IsConnected Ω)
    (P Q R : Family G)
    (hP : ∀ p ∈ Ω, ∀ q ∈ Ω, ColumnSupported (P p q))
    (hQ : ∀ p ∈ Ω, ∀ q ∈ Ω, ColumnSupported (Q p q))
    (hPa : SeparatelyHolomorphic P Ω) (hQa : SeparatelyHolomorphic Q Ω)
    (hRa : SeparatelyHolomorphic R Ω)
    (heq : ∀ p ∈ Ω, ∀ q ∈ Ω, ∀ r ∈ Ω,
      ∃ ρ : ℂˣ, ∀ a b c d e f : Height G, EqAt (P p q) (Q p r) (R q r) ρ a b c d e f) :
    VanishesOn Ω (entry P L (empty G) (empty G) M) ∨
      VanishesOn Ω (entry Q (empty G) L L (empty G)) ∨
      VanishesOn Ω (entry R L (singleton G x) (empty G) M) := by
  by_contra! h
  have hHit : ¬ Disjoint L.val (singleton G x).val := by
    intro hd
    exact Set.disjoint_left.mp hd hx (by simp [singleton])
  obtain ⟨p, hp, q, hq, r, hr, hn⟩ := common_triple hopen hconn.isPreconnected
    (entry P L (empty G) (empty G) M)
    (entry Q (empty G) L L (empty G))
    (entry R L (singleton G x) (empty G) M)
    (fun q hq => hPa.2 q hq _ _ _ _) (fun p hp => hPa.1 p hp _ _ _ _)
    (fun r hr => hQa.2 r hr _ _ _ _) (fun p hp => hQa.1 p hp _ _ _ _)
    (fun r hr => hRa.2 r hr _ _ _ _) (fun q hq => hRa.1 q hq _ _ _ _)
    h.1 h.2.1 h.2.2
  obtain ⟨ρ, hρ⟩ := heq p hp q hq r hr
  exact hn (boundary_product_zero L M (singleton G x) hcover hHit
    (P p q) (Q p r) (R q r) ρ (hP p hp q hq) (hQ p hp r hr) (hρ _ _ _ _ _ _))

end D5.S3.StatisticalMechanics.HardCore.HardSquareGraphSeamObstruction
