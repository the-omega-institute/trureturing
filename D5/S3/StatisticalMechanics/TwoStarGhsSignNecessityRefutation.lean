/- GID: D5/S3/StatisticalMechanics/TwoStarGhsSignNecessityRefutation
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/TwoStarGhsSignNecessityRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/StatisticalMechanics/TwoStarGhsSignNecessityRefutation.claim; result=D5/S3/StatisticalMechanics/TwoStarGhsSignNecessityRefutation.result; claim=D5/S3/StatisticalMechanics/TwoStarGhsSignNecessityRefutation.claim
   digest: An antiferromagnetic two-star Gibbs law has zero third edge cumulants. -/

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! The two-star GHS necessity question is Remark 3.11 of Bianchi, Collet
and Magnanini, arXiv:2107.08889v2. The counterexample uses the general
field balance criterion for invariance under complementing every edge. -/

set_option autoImplicit false
set_option linter.style.longLine false

namespace D5.S3.StatisticalMechanics.TwoStarGhsSignNecessityRefutation

/-- The necessity question in Bianchi, Collet and Magnanini, Remark 3.11.
The ordered wedge sum includes each unordered wedge twice. -/
def claim : Prop := by
  classical
  exact
    ∀ n : ℕ, 0 < n →
      let Edge := { endpoints : Fin n × Fin n // endpoints.1 < endpoints.2 }
      let Config := Edge → Bool
      let isWedge (i j : Edge) : Prop :=
        i ≠ j ∧
          (i.val.1 = j.val.1 ∨ i.val.1 = j.val.2 ∨
           i.val.2 = j.val.1 ∨ i.val.2 = j.val.2)
      ∀ (interaction : Edge → Edge → ℝ) (field : Edge → ℝ),
        (∀ i j : Edge, isWedge i j → interaction i j = interaction j i) →
        let indicator (i : Edge) (x : Config) : ℝ := if x i then 1 else 0
        let hamiltonian (x : Config) : ℝ :=
          (Finset.univ.sum fun i : Edge =>
            Finset.univ.sum fun j : Edge =>
              if isWedge i j then interaction i j * indicator i x * indicator j x else 0) /
            (2 * (n : ℝ)) +
          (Finset.univ.sum fun i : Edge => field i * indicator i x)
        let weight (x : Config) : ℝ := Real.exp (hamiltonian x)
        let partitionFunction : ℝ := Finset.univ.sum weight
        let expect (f : Config → ℝ) : ℝ :=
          (Finset.univ.sum fun x : Config => weight x * f x) / partitionFunction
        let marginal (i : Edge) : ℝ := expect (indicator i)
        let pairMoment (i j : Edge) : ℝ :=
          expect (fun x => indicator i x * indicator j x)
        let ursell (i j k : Edge) : ℝ :=
          expect (fun x => indicator i x * indicator j x * indicator k x) -
            marginal i * pairMoment j k -
            marginal j * pairMoment i k -
            marginal k * pairMoment i j +
            2 * marginal i * marginal j * marginal k
        (∀ i j k : Edge, ursell i j k ≤ 0) →
          (∀ i j : Edge, 0 ≤ interaction i j) ∧ (∀ i : Edge, 0 ≤ field i)

private def bit {ι : Type} (i : ι) (x : ι → Bool) : ℝ :=
  if x i then 1 else 0

private def configFlip {ι : Type} : (ι → Bool) ≃ (ι → Bool) where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

private theorem bit_flip {ι : Type} (i : ι) (x : ι → Bool) :
    bit i (configFlip x) = 1 - bit i x := by
  cases h : x i <;> simp [bit, configFlip, h]

private noncomputable def pairEnergy {ι : Type} [Fintype ι]
    (interaction : ι → ι → ℝ) (field : ι → ℝ) (x : ι → Bool) : ℝ :=
  (∑ i, ∑ j, interaction i j * bit i x * bit j x) / 2 +
    ∑ i, field i * bit i x

private theorem pairEnergy_flip_sub {ι : Type} [Fintype ι]
    (interaction : ι → ι → ℝ) (field : ι → ℝ)
    (hsym : ∀ i j, interaction i j = interaction j i) (x : ι → Bool) :
    pairEnergy interaction field (configFlip x) - pairEnergy interaction field x =
      ∑ i, (field i + (∑ j, interaction i j) / 2) * (1 - 2 * bit i x) := by
  have hpair (i j : ι) :
      interaction i j * (1 - bit i x) * (1 - bit j x) -
        interaction i j * bit i x * bit j x =
      (interaction i j * (1 - 2 * bit i x) + interaction i j * (1 - 2 * bit j x)) / 2 := by
    ring
  have htranspose :
      (∑ i, ∑ j, interaction i j * (1 - 2 * bit j x)) =
        ∑ i, ∑ j, interaction i j * (1 - 2 * bit i x) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hsym j i]
  have hsum :
      (∑ i, ∑ j, interaction i j * (1 - bit i x) * (1 - bit j x)) -
        (∑ i, ∑ j, interaction i j * bit i x * bit j x) =
      ∑ i, (∑ j, interaction i j) * (1 - 2 * bit i x) := by
    rw [← Finset.sum_sub_distrib]
    calc
      (∑ i, ((∑ j, interaction i j * (1 - bit i x) * (1 - bit j x)) -
          (∑ j, interaction i j * bit i x * bit j x))) =
        ((∑ i, ∑ j, interaction i j * (1 - 2 * bit i x)) +
          (∑ i, ∑ j, interaction i j * (1 - 2 * bit j x))) / 2 := by
        simp only [← Finset.sum_sub_distrib, hpair]
        simp only [← Finset.sum_div, Finset.sum_add_distrib]
      _ = ∑ i, (∑ j, interaction i j) * (1 - 2 * bit i x) := by
        rw [htranspose]
        simp only [Finset.sum_mul]
        ring
  have hfield :
      (∑ i, field i * (1 - bit i x)) - (∑ i, field i * bit i x) =
        ∑ i, field i * (1 - 2 * bit i x) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [pairEnergy, bit_flip, add_mul, Finset.sum_add_distrib, div_mul_eq_mul_div,
    ← Finset.sum_div]
  linarith only [hsum, hfield]

private theorem pairEnergy_flip_iff {ι : Type} [Fintype ι]
    (interaction : ι → ι → ℝ) (field : ι → ℝ)
    (hsym : ∀ i j, interaction i j = interaction j i) :
    (∀ x, pairEnergy interaction field (configFlip x) = pairEnergy interaction field x) ↔
      ∀ i, 2 * field i + ∑ j, interaction i j = 0 := by
  classical
  let balanced := fun i => field i + (∑ j, interaction i j) / 2
  constructor
  · intro hinvariant i
    have hzero : ∀ x : ι → Bool, ∑ j, balanced j * (1 - 2 * bit j x) = 0 := by
      intro x
      rw [← pairEnergy_flip_sub interaction field hsym, hinvariant x, sub_self]
    have hblank : ∑ j, balanced j = 0 := by simpa [bit] using hzero (fun _ => false)
    have hselected := hzero (fun j => decide (j = i))
    have hsingleton (j : ι) :
        balanced j * (1 - 2 * bit j (fun k => decide (k = i))) =
          balanced j - (if j = i then 2 * balanced i else 0) := by
      by_cases h : j = i
      · subst j
        simp [bit]
        ring
      · simp [bit, h]
    simp only [hsingleton, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, hblank] at hselected
    dsimp [balanced] at hselected
    linarith
  · intro hb x
    have hbal (i : ι) : balanced i = 0 := by
      dsimp [balanced]
      linarith [hb i]
    apply sub_eq_zero.mp
    rw [pairEnergy_flip_sub interaction field hsym]
    simp only [show ∀ i, field i + (∑ j, interaction i j) / 2 = 0 from hbal,
      zero_mul, Finset.sum_const_zero]

private theorem cumulant_of_flip {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : (ι → Bool) → ℝ) (hw : ∀ x, w (configFlip x) = w x)
    (i j k : ι) :
    let expect (f : (ι → Bool) → ℝ) :=
      (∑ x, w x * f x) / (∑ x, w x)
    let m (a : ι) := expect (bit a)
    let p (a b : ι) := expect (fun x => bit a x * bit b x)
    expect (fun x => bit i x * bit j x * bit k x) -
      m i * p j k - m j * p i k - m k * p i j + 2 * m i * m j * m k = 0 := by
  classical
  dsimp only
  let Z := ∑ x, w x
  let M (a : ι) := ∑ x, w x * bit a x
  let P (a b : ι) := ∑ x, w x * (bit a x * bit b x)
  let T := ∑ x, w x * (bit i x * bit j x * bit k x)
  change T / Z - M i / Z * (P j k / Z) - M j / Z * (P i k / Z) -
    M k / Z * (P i j / Z) + 2 * (M i / Z) * (M j / Z) * (M k / Z) = 0
  have reindex (f : (ι → Bool) → ℝ) :
      (∑ x, w x * f (configFlip x)) = ∑ x, w x * f x := by
    simpa only [hw] using (configFlip.sum_comp (fun x => w x * f x))
  have hM (a : ι) : M a = Z - M a := by
    have h := reindex (bit a)
    simp only [bit_flip, mul_sub, mul_one, Finset.sum_sub_distrib] at h
    exact h.symm
  have hT : T = Z - M i - M j - M k + P i j + P i k + P j k - T := by
    have h := reindex (fun x => bit i x * bit j x * bit k x)
    simp only [bit_flip] at h
    have expand (x : ι → Bool) : w x * ((1 - bit i x) * (1 - bit j x) * (1 - bit k x)) =
        w x - w x * bit i x - w x * bit j x - w x * bit k x +
          w x * (bit i x * bit j x) + w x * (bit i x * bit k x) +
          w x * (bit j x * bit k x) - w x * (bit i x * bit j x * bit k x) := by ring
    simp only [expand, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h
    exact h.symm
  by_cases hz : Z = 0
  · simp [hz]
  have half (a : ι) : M a / Z = 1 / 2 := by
    apply (div_eq_iff hz).mpr
    linarith [hM a]
  rw [half, half, half]
  field_simp
  linarith [hT, hM i, hM j, hM k]

private abbrev TriangleEdge := {e : Fin 3 × Fin 3 // e.1 < e.2}

private abbrev wedge (i j : TriangleEdge) : Prop :=
  i ≠ j ∧ (i.val.1 = j.val.1 ∨ i.val.1 = j.val.2 ∨
    i.val.2 = j.val.1 ∨ i.val.2 = j.val.2)

private noncomputable def triangleEnergy (x : TriangleEdge → Bool) : ℝ := by
  classical
  exact (∑ i : TriangleEdge, ∑ j : TriangleEdge,
    if wedge i j then (-1 : ℝ) * bit i x * bit j x else 0) / (2 * ((3 : ℕ) : ℝ)) +
    ∑ i : TriangleEdge, (1 / 3 : ℝ) * bit i x

private def e01 : TriangleEdge := ⟨(0, 1), by decide⟩
private def e02 : TriangleEdge := ⟨(0, 2), by decide⟩
private def e12 : TriangleEdge := ⟨(1, 2), by decide⟩

private theorem sum_triangle (f : TriangleEdge → ℝ) :
    (∑ i, f i) = f e01 + f e02 + f e12 := by
  classical
  have huniv : (Finset.univ : Finset TriangleEdge) = {e01, e02, e12} := by
    decide +kernel
  rw [huniv]
  have h01 : e01 ∉ ({e02, e12} : Finset TriangleEdge) := by decide
  have h02 : e02 ∉ ({e12} : Finset TriangleEdge) := by decide
  rw [Finset.sum_insert h01, Finset.sum_insert h02, Finset.sum_singleton]
  ring

private noncomputable def triangleInteraction (i j : TriangleEdge) : ℝ := by
  classical
  exact if wedge i j then -1 / 3 else 0

private theorem triangleEnergy_eq_pairEnergy (x : TriangleEdge → Bool) :
    triangleEnergy x = pairEnergy triangleInteraction (fun _ => 1 / 3) x := by
  classical
  have hscale (i j : TriangleEdge) :
      triangleInteraction i j * bit i x * bit j x =
        (if wedge i j then (-1 : ℝ) * bit i x * bit j x else 0) / 3 := by
    unfold triangleInteraction
    split_ifs <;> ring
  simp only [triangleEnergy, pairEnergy, hscale, ← Finset.sum_div, Nat.cast_ofNat]
  ring

private theorem triangleInteraction_symmetric (i j : TriangleEdge) :
    triangleInteraction i j = triangleInteraction j i := by
  classical
  have h : wedge i j ↔ wedge j i := by constructor <;> simp only [wedge] <;> aesop
  simp only [triangleInteraction, h]

private theorem triangleField_balanced (i : TriangleEdge) :
    2 * (1 / 3 : ℝ) + ∑ j, triangleInteraction i j = 0 := by
  classical
  have hall : ∀ i : TriangleEdge, i = e01 ∨ i = e02 ∨ i = e12 := by decide +kernel
  have h00 : ¬ wedge e01 e01 := by decide
  have h11 : ¬ wedge e02 e02 := by decide
  have h22 : ¬ wedge e12 e12 := by decide
  have h01 : wedge e01 e02 := by decide
  have h02 : wedge e01 e12 := by decide
  have h10 : wedge e02 e01 := by decide
  have h12 : wedge e02 e12 := by decide
  have h20 : wedge e12 e01 := by decide
  have h21 : wedge e12 e02 := by decide
  rcases hall i with rfl | rfl | rfl <;>
    simp only [sum_triangle, triangleInteraction, ite_eq_right h00, ite_eq_right h11, ite_eq_right h22,
      ite_eq_left h01, ite_eq_left h02, ite_eq_left h10, ite_eq_left h12, ite_eq_left h20, ite_eq_left h21] <;>
    norm_num

private theorem triangleEnergy_flip (x : TriangleEdge → Bool) :
    triangleEnergy (configFlip x) = triangleEnergy x := by
  simp only [triangleEnergy_eq_pairEnergy]
  exact (pairEnergy_flip_iff triangleInteraction (fun _ => 1 / 3)
    triangleInteraction_symmetric).mpr triangleField_balanced x

/-- Negative interactions and a balanced field give a complement-symmetric law
on the three edges of the complete graph on three vertices. -/
theorem result : ¬ claim := by
  intro h
  classical
  have hs := h 3 (by decide) (fun _ _ => -1) (fun _ => 1 / 3) (by intros; rfl)
  have hthird := fun i j k : TriangleEdge =>
    cumulant_of_flip (fun x => Real.exp (triangleEnergy x))
      (fun x => congrArg Real.exp (triangleEnergy_flip x)) i j k
  have hnot : 0 ≤ (-1 : ℝ) := (hs (fun i j k => (hthird i j k).le)).1 e01 e02
  norm_num at hnot

end D5.S3.StatisticalMechanics.TwoStarGhsSignNecessityRefutation
