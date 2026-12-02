/- GID: D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/AffineBudgetOrbit
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/AffineBudgetOrbit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One affine orbit partition attains the residual eight-label recorder bound in all branches. -/

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.RecordProfile.AnalyticEightWalsh

namespace DAG.AnalyticWalsh
local notation "K" => ZMod 2
abbrev Vfive := Fin 5 → K

private def e2 : Fin 2 ≃ K := (ZMod.finEquiv 2).toEquiv
private def e4 : Fin 4 ≃ K × K :=
  (finProdFinEquiv (m := 2) (n := 2)).symm.trans (Equiv.prodCongr e2 e2)
private def e8 : Fin 8 ≃ K × K × K :=
  (finProdFinEquiv (m := 2) (n := 4)).symm.trans (Equiv.prodCongr e2 e4)

private theorem add_twice (x y : K) : (x+y)+y=x := by
  rw [add_assoc,D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure.add_self_char2,add_zero]

private def uvEquiv (U V : K) : (K × K) ≃ (K × K) where
  toFun z := (z.1+U, z.2+z.1*U+V)
  invFun z := (z.1+U, z.2+V+(z.1+U)*U)
  left_inv := by
    rintro ⟨u,v⟩
    simp only [add_twice]
  right_inv := by
    rintro ⟨u,v⟩
    simp only [add_twice]

private def uv0 (z : K × K × K) : K :=
  z.1*z.2.1 + (1+z.1)*(1+z.2.1)*(1+z.2.2)

private def vv0 (z : K × K × K) : K :=
  (1+z.2.1)*(1+z.1+z.2.2)

private def fibreEquiv : ((K×K) × (K×K×K)) ≃ ((K×K) × (K×K×K)) where
  toFun z := (uvEquiv (uv0 z.2) (vv0 z.2) z.1,z.2)
  invFun z := ((uvEquiv (uv0 z.2) (vv0 z.2)).symm z.1,z.2)
  left_inv z := by simp
  right_inv z := by simp

private def shearEquiv : ((K×K) × (K×K×K)) ≃ ((K×K) × (K×K×K)) where
  toFun z := (z.1,z.2.1+z.1.1*z.2.2.1,z.2.2)
  invFun z := (z.1,z.2.1+z.1.1*z.2.2.1,z.2.2)
  left_inv z := by simp only [add_twice]
  right_inv z := by simp only [add_twice]

private def coordEquiv : ((K×K) × (K×K×K)) ≃ Vfive where
  toFun z := ![z.1.1,z.1.2,z.2.1,z.2.2.1,z.2.2.2]
  invFun f := ((f 0,f 1),f 2,f 3,f 4)
  left_inv := by rintro ⟨⟨u,v⟩,r,s,t⟩; rfl
  right_inv f := by funext i; fin_cases i <;> rfl

/-- Explicit inverse partition from orbit invariants; no exhaustive bijectivity test. -/
private def structuralOrbit : (Fin 4 × Fin 8) ≃ Vfive :=
  ((Equiv.prodCongr e4 e8).trans fibreEquiv).trans (shearEquiv.trans coordEquiv)

open scoped BigOperators
private theorem orbit_rows (j : Fin 4) (i : Fin 8) :
    structuralOrbit (j,i) =
      ![structuralOrbit (0,i) 0 + (e4 j).1,
        structuralOrbit (0,i) 1 + (e4 j).1 * structuralOrbit (0,i) 0 + (e4 j).2,
        structuralOrbit (0,i) 2 + (e4 j).1 * structuralOrbit (0,i) 3,
        structuralOrbit (0,i) 3, structuralOrbit (0,i) 4] := by
  have ez : e4 0 = (0,0) := rfl
  funext k
  fin_cases k <;>
    simp [structuralOrbit,fibreEquiv,shearEquiv,coordEquiv,uvEquiv,ez] <;> ring

/-- An affine translation contributes only the total coefficient; the
remaining triangular coordinate map is invertible. -/
private theorem orbit_relation_transport (j : Fin 4) (a : Fin 8 → K)
    (ha : ∑ i,a i=0) :
    (∀ k : Fin 5,(∑ i,a i*structuralOrbit (j,i) k)=0) ↔
    (∀ k : Fin 5,(∑ i,a i*structuralOrbit (0,i) k)=0) := by
  let S (k : Fin 5) := ∑ i,a i*structuralOrbit (0,i) k
  let u := (e4 j).1
  let v := (e4 j).2
  have rows (k : Fin 5) :
      (∑ i,a i*structuralOrbit (j,i) k) =
        ![S 0,S 1+u*S 0,S 2+u*S 3,S 3,S 4] k := by
    fin_cases k <;> simp_rw [orbit_rows j] <;>
      simp [S,u,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,ha] <;>
      rw [Finset.mul_sum] <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring
  simp_rw [rows]
  constructor
  · intro h k
    have h0 : S 0=0 := h 0
    have h3 : S 3=0 := h 3
    fin_cases k
    · exact h0
    · have hh : S 1+u*S 0=0 := h 1
      simpa [h0] using hh
    · have hh : S 2+u*S 3=0 := h 2
      simpa [h3] using hh
    · exact h3
    · exact h 4
  · intro h k
    fin_cases k <;> simp [S,h]


end DAG.AnalyticWalsh

open scoped BigOperators
namespace DAG.AnalyticWalsh
local notation "K" => ZMod 2

private def seedTable : Fin 8 → Vfive :=
  ![![1,1,0,0,0],![0,0,0,0,1],![0,0,0,1,0],![0,0,0,1,1],
    ![0,0,1,0,0],![0,1,1,0,1],![1,0,0,1,0],![1,0,0,1,1]]

private theorem seed_coordinates (i : Fin 8) : structuralOrbit (0,i) = seedTable i := by
  funext k
  fin_cases i <;> fin_cases k <;> decide

private theorem coefficient_rows (a : Fin 8 → K) :
    (∑ i, a i)=0 ∧ (∀ k : Fin 5, (∑ i, a i*structuralOrbit (0,i) k)=0) ↔
      a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7=0 ∧
      a 0+a 6+a 7=0 ∧ a 0+a 5=0 ∧ a 4+a 5=0 ∧
      a 2+a 3+a 6+a 7=0 ∧ a 1+a 3+a 5+a 7=0 := by
  simp_rw [seed_coordinates]
  constructor
  · rintro ⟨h₀,h⟩
    have h₁ := h 0
    have h₂ := h 1
    have h₃ := h 2
    have h₄ := h 3
    have h₅ := h 4
    simp [Fin.sum_univ_succ, seedTable, add_assoc] at h₀ h₁ h₂ h₃ h₄ h₅ ⊢
    exact ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩
  · rintro ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩
    constructor
    · simpa [Fin.sum_univ_succ, add_assoc] using h₀
    intro k
    fin_cases k <;> simp [Fin.sum_univ_succ, seedTable, add_assoc] at h₀ h₁ h₂ h₃ h₄ h₅ ⊢
    exacts [h₁,h₂,h₃,h₄,h₅]

/-- The full even affine dependency code of the orbit transversal is
two-dimensional, and its generators and all coordinate constraints are explicit. -/
private theorem seed_relation_code (a : Fin 8 → K) :
    (∑ i,a i)=0 ∧ (∀ k : Fin 5,(∑ i,a i*structuralOrbit (0,i) k)=0) ↔
      a = ![a 0,a 0,a 0+a 7,a 7,a 0,a 0,a 0+a 7,a 7] := by
  have twoK : (2 : K)=0 := by decide
  have fourK : (4 : K)=0 := by decide
  have sixK : (6 : K)=0 := by decide
  rw [coefficient_rows]
  constructor
  · rintro ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩
    have e1 : a 1 = a 0 := by linear_combination (norm := ring_nf <;> simp [twoK, fourK]) h₀-h₃-h₄
    have e3 : a 3 = a 7 := by linear_combination (norm := ring_nf <;> simp [twoK, fourK]) h₅-e1-h₂
    have e5 : a 5 = a 0 := by linear_combination (norm := ring_nf <;> simp [twoK, fourK]) h₂
    have e4 : a 4 = a 0 := by linear_combination (norm := ring_nf <;> simp [twoK, fourK]) h₃-e5
    have e6 : a 6 = a 0+a 7 := by linear_combination (norm := ring_nf <;> simp [twoK, fourK]) h₁
    have e2 : a 2 = a 0+a 7 := by linear_combination (norm := ring_nf <;> simp [twoK, fourK]) h₄-e3-e6
    funext i
    fin_cases i <;> simp [e1,e2,e3,e4,e5,e6]
  · intro h
    have H (i : Fin 8) := congrFun h i
    have e1 := H 1
    have e2 := H 2
    have e3 := H 3
    have e4 := H 4
    have e5 := H 5
    have e6 := H 6
    simp at e1 e2 e3 e4 e5 e6
    rw [e1,e2,e3,e4,e5,e6]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring_nf <;> simp [twoK, fourK, sixK]

end DAG.AnalyticWalsh

open scoped BigOperators
namespace DAG.AnalyticWalsh
local notation "K" => ZMod 2

private def codeword (z : K×K) : Fin 8 → K :=
  ![z.1,z.1,z.1+z.2,z.2,z.1,z.1,z.1+z.2,z.2]

private def supportWord (z : K×K) : Finset (Fin 8) :=
  Finset.univ.filter (fun i => codeword z i = 1)

private def indicator (s : Finset (Fin 8)) (i : Fin 8) : K :=
  if i ∈ s then 1 else 0

private theorem char2_cover (x : K) : x=0 ∨ x=1 :=
  (by decide : ∀ x : K, x=0 ∨ x=1) x

private theorem indicator_support (z : K×K) : indicator (supportWord z) = codeword z := by
  funext i
  rcases char2_cover (codeword z i) with h|h
  · simp [indicator,supportWord,h,show (0:K) ≠ 1 by decide]
  · simp [indicator,supportWord,h]

private theorem indicator_inj : Function.Injective indicator := by
  intro s t h
  ext i
  have hi := congrFun h i
  by_cases hs : i∈s <;> by_cases ht : i∈t <;> simp_all [indicator,show (0:K)≠1 by decide,show (1:K)≠0 by decide]

private theorem support_inj : Function.Injective supportWord := by
  intro z z' h
  have hw := congrArg indicator h
  simp only [indicator_support] at hw
  have h0 := congrFun hw 0
  have h7 := congrFun hw 7
  exact Prod.ext h0 h7

private theorem sum_indicator (s : Finset (Fin 8)) (u : Fin 8 → K) :
    (∑ i, indicator s i * u i) = ∑ i ∈ s, u i := by
  simp only [indicator,ite_mul,one_mul,zero_mul,← Finset.sum_filter]
  congr 1
  ext i
  simp

private theorem support_exact (c : K×K) :
    codeword c = ![codeword c 0, codeword c 0, codeword c 0+codeword c 7,
      codeword c 7, codeword c 0, codeword c 0, codeword c 0+codeword c 7, codeword c 7] := by
  rfl

private theorem relation_iff_mem_code (j : Fin 4) (s : Finset (Fin 8))
    (hs : (s.card : K)=0) :
    (∑ i ∈ s, structuralOrbit (j,i))=0 ↔ ∃ c : K×K, supportWord c = s := by
  let a := indicator s
  have ht : (∑ i, a i) = 0 := by
    have H := sum_indicator s (fun _=>1)
    simpa [a] using H.trans (by simpa using hs)
  have hpoint :
      (∑ i ∈ s, structuralOrbit (j,i))=0 ↔
        ∀ k : Fin 5, (∑ i,a i*structuralOrbit (j,i) k)=0 := by
    constructor
    · intro h k
      rw [sum_indicator]
      simpa only [Finset.sum_apply,Pi.zero_apply] using congrFun h k
    · intro h
      funext k
      simp only [Finset.sum_apply,Pi.zero_apply]
      have hk := h k
      change (∑ i, indicator s i*structuralOrbit (j,i) k)=0 at hk
      rwa [sum_indicator] at hk
  rw [hpoint,orbit_relation_transport j a ht]
  constructor
  · intro h
    have hc := (seed_relation_code a).mp ⟨ht,h⟩
    refine ⟨(a 0,a 7),indicator_inj ?_⟩
    rw [indicator_support]
    exact hc.symm
  · rintro ⟨z,hz⟩
    have hc : a = codeword z := by change indicator s = _; rw [← hz,indicator_support]
    exact ((seed_relation_code a).mpr (by rw [hc]; exact support_exact z)).2

private theorem relation_weight (j : Fin 4) (n : ℕ) (hn : (n:K)=0) :
    relCount (fun i => structuralOrbit (j,i)) n =
       ((Finset.univ : Finset (K×K)).filter (fun c => (supportWord c).card=n)).card := by
  unfold relCount
  let B := (Finset.univ : Finset (K×K)).filter (fun c => (supportWord c).card=n)
  have he :
      ((Finset.univ.powersetCard n : Finset (Finset (Fin 8))).filter
        (fun s => (∑ i ∈ s, structuralOrbit (j,i))=0)) = B.image supportWord := by
    ext s
    simp only [Finset.mem_filter,Finset.mem_powersetCard,Finset.subset_univ,
      true_and,Finset.mem_image,B,Finset.mem_univ]
    constructor
    · rintro ⟨hc,hr⟩
      obtain ⟨z,hz⟩ := (relation_iff_mem_code j s (by rw [hc]; exact hn)).mp hr
      exact ⟨z,hz ▸ hc,hz⟩
    · rintro ⟨z,hc,rfl⟩
      exact ⟨hc,(relation_iff_mem_code j _ (by rw [hc]; exact hn)).mpr ⟨z,rfl⟩⟩
  rw [he,Finset.card_image_of_injective _ support_inj]

/-- Counts read off from the two-bit dependency code, not a search
through the four orbit cells or all their subsets. -/
private theorem structural_affine_counts (j : Fin 4) :
    relCount (fun i => structuralOrbit (j,i)) 2 = 0 ∧
    relCount (fun i => structuralOrbit (j,i)) 4 = 1 ∧
    relCount (fun i => structuralOrbit (j,i)) 6 = 2 ∧
    relCount (fun i => structuralOrbit (j,i)) 8 = 0 := by
  rw [relation_weight j 2 (by decide),relation_weight j 4 (by decide),
      relation_weight j 6 (by decide),relation_weight j 8 (by decide)]
  decide

end DAG.AnalyticWalsh
namespace DAG.AnalyticWalsh
private def affineCell (j : Fin 4) (i : Fin 8) : Vfive := structuralOrbit (j,i)
end DAG.AnalyticWalsh

open scoped BigOperators
open Module
namespace DAG.AnalyticWalsh
open D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure (sign)
local notation "K" => ZMod 2
noncomputable section

private def baseTiling : Fin 4 × Fin 8 ≃ Vfive :=
  structuralOrbit

private def tileEquiv (W : Type*) : ((Fin 4 × W) × Fin 8) ≃ (Vfive × W) where
  toFun p := (baseTiling (p.1.1,p.2), p.1.2)
  invFun v := (((baseTiling.symm v.1).1,v.2),(baseTiling.symm v.1).2)
  left_inv := by rintro ⟨⟨a,w⟩, b⟩; simp
  right_inv := by rintro ⟨v,w⟩; simp

variable {W : Type*} [AddCommGroup W] [Module K W] [Fintype W] [DecidableEq W]
  [Fintype (Dual K W)] [Fintype (Dual K Vfive)] [Fintype (Dual K (Vfive × W))]

def affineLaw (f : Fin 4 × W) (v : Vfive × W) : ℝ :=
  if ((tileEquiv W).symm v).1 = f then 1 else 0

private theorem sum_affineLaw (f : Fin 4 × W) (g : Vfive × W → ℝ) :
    (∑ v, affineLaw f v * g v) = ∑ i : Fin 8, g (affineCell f.1 i,f.2) := by
  rw [← Equiv.sum_comp (tileEquiv W) (fun v => affineLaw f v * g v), Fintype.sum_prod_type]
  simp only [affineLaw, Equiv.symm_apply_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [tileEquiv, baseTiling, affineCell]

private theorem affine_cell_spectral (j : Fin 4) :
    (∑ l : Dual K Vfive, |∑ i, sign (l (affineCell j i))|) =
      (Fintype.card (Dual K Vfive):ℝ)*(9/4) := by
  have H := analytic_eight_formula (affineCell j)
  change (16:ℝ) * (∑ l : Dual K Vfive, |∑ i, sign (l (affineCell j i))|) =
    (Fintype.card (Dual K Vfive):ℝ) *
      (35 + 5 * (relCount (affineCell j) 2 : ℝ) - (relCount (affineCell j) 4 : ℝ) +
        (relCount (affineCell j) 6 : ℝ) - 5 * (relCount (affineCell j) 8 : ℝ)) at H
  obtain ⟨h2,h4,h6,h8⟩ := structural_affine_counts j
  change relCount (affineCell j) 2 = 0 at h2
  change relCount (affineCell j) 4 = 1 at h4
  change relCount (affineCell j) 6 = 2 at h6
  change relCount (affineCell j) 8 = 0 at h8
  rw [h2,h4,h6,h8] at H
  push_cast at H
  linarith

/-- Single affine orbit rule attaining every branch, on every product ambient. -/
theorem affine_budget_attains :
    (∀ f v, affineLaw (W:=W) f v = 0 ∨ affineLaw f v = 1) ∧
    (∀ v, ∑ f, affineLaw (W:=W) f v = 1) ∧
    (∀ f, (∑ v, affineLaw (W:=W) f v)=8 ∧
      (∑ l : Dual K (Vfive × W), |∑ v, sign (l v)*affineLaw f v|) =
        (Fintype.card (Dual K (Vfive × W)):ℝ) * (9/4)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f v
    unfold affineLaw
    split <;> simp
  · intro v
    simp [affineLaw]
  · intro f
    constructor
    · simpa using sum_affineLaw f (fun _=>1)
    · simp_rw [mul_comm (sign _), sum_affineLaw]
      let e := (Module.dualProdDualEquivDual K Vfive W).toEquiv
      rw [← Equiv.sum_comp e (fun l : Dual K (Vfive × W) =>
        |∑ i : Fin 8, sign (l (affineCell f.1 i,f.2))|)]
      have hchar (l : Dual K Vfive × Dual K W) (i : Fin 8) :
          sign ((e l) (affineCell f.1 i,f.2)) =
            sign (l.2 f.2) * sign (l.1 (affineCell f.1 i)) := by
        change sign (l.1 (affineCell f.1 i) + l.2 f.2) = _
        rw [D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure.sign_mul, mul_comm]
      have hmod (x : K) : |sign x|=1 := by
        unfold sign
        split <;> norm_num
      simp_rw [hchar, ← Finset.mul_sum, abs_mul, hmod, one_mul]
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, affine_cell_spectral]
      rw [← Fintype.card_congr e, Fintype.card_prod]
      push_cast
      ring

#print axioms affine_budget_attains
end
end DAG.AnalyticWalsh
