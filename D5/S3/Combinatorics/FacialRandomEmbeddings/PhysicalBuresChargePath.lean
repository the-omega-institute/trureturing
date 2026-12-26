/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalBuresChargePath
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/PhysicalBuresChargePath
   mirror-E: none(waiver:actual-fixed-excess-three-site-charge-path)
   anchors: []
   utility: none
   digest: Exact actual three-site conditional count variance and its charge-path conductance. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.ReversePhysicalMarkShift
import Mathlib.Data.Fin.VecNotation

/-! Literal conditional phase-count energy on the physical charge path. -/
open scoped BigOperators
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.PhysicalBuresChargePath
open PhysicalMarkCountShift ReversePhysicalMarkShift
noncomputable section
set_option autoImplicit false

/-- Actual physical mass of one five-count slice, retaining the full
protected feasible histogram and literal multiplicities. -/
def sliceMass (n δ b : ℕ) : ℚ :=
  ∑ p∈reverseHist n δ, if p.1=b then histMass n δ p else 0

/-- The actual three-site local mass with charge e and five-count b. -/
def localMass (e : Fin 16) (b : Fin 4) : ℚ := sliceMass 3 e.val b.val

def literalTable : Fin 16 → Fin 4 → ℚ :=
  ![![2744,0,0,0],
    ![4704,0,0,0],
    ![12096,0,0,0],
    ![11264,0,0,0],
    ![13824,0,0,0],
    ![6144,4704,0,0],
    ![4096,5376,0,0],
    ![0,12288,0,0],
    ![0,6144,0,0],
    ![0,6144,0,0],
    ![0,0,2688,0],
    ![0,0,1536,0],
    ![0,0,3072,0],
    ![0,0,0,0],
    ![0,0,0,0],
    ![0,0,0,512]]

private def literalHist : Fin 16 → Finset (ℕ×ℕ) :=
  ![{(0,0)},
    {(0,0)},
    {(0,0),(0,1)},
    {(0,0),(0,1)},
    {(0,1),(0,2)},
    {(0,2),(1,0)},
    {(0,3),(1,0)},
    {(1,0),(1,1)},
    {(1,1)},
    {(1,2)},
    {(2,0)},
    {(2,0)},
    {(2,1)},
    ∅,
    ∅,
    {(3,0)}]

private theorem actual_local_hist (e : Fin 16) :
    reverseHist 3 e.val=literalHist e := by
  fin_cases e <;> decide

/-- Exact local charge-by-five-count inventory of the three-site physical
count law. Only charges five and six admit different five-counts. -/
theorem actual_local_mass_table (e : Fin 16) (b : Fin 4) :
    localMass e b = literalTable e b := by
  unfold localMass sliceMass
  rw [actual_local_hist e]
  fin_cases e <;> fin_cases b <;>
    norm_num [literalHist,Finset.sum_insert,Finset.sum_singleton,
      histMass,countMass,ones,zeros,ActualDiamondDecoder.multinomial3,
      literalTable,Nat.choose]

/-- Unnormalized conditional second central moment on the actual local
charge sector (zero on empty sectors). -/
def localVariance (e : Fin 16) (f : Fin 4 → ℝ) : ℝ :=
  (∑ b,(localMass e b:ℝ)*(f b)^2) -
    (∑ b,(localMass e b:ℝ)*f b)^2/(∑ b,(localMass e b:ℝ))

/-- The actual harmonic mass of the two distinct local five-counts. -/
def harmonicPair (e : Fin 16) : ℝ :=
  (localMass e 0:ℝ)*(localMass e 1:ℝ)/
    ((localMass e 0:ℝ)+(localMass e 1:ℝ))

/-- Exact physical harmonic weights of the two ambiguous charge sectors. -/
theorem actual_harmonic_weights :
    harmonicPair 5=301056/113 ∧ harmonicPair 6=86016/37 := by
  norm_num [harmonicPair,actual_local_mass_table,literalTable]

/-- On the actual 3-site charge sectors, weighted phase-count variance
is zero except at the two binary ambiguous local charges. -/
theorem actual_local_variance (e : Fin 16) (f : Fin 4 → ℝ) :
    localVariance e f =
      if e=5 then (301056/113:ℝ)*(f 1-f 0)^2
      else if e=6 then (86016/37:ℝ)*(f 1-f 0)^2
      else 0 := by
  fin_cases e <;>
    norm_num [localVariance,actual_local_mass_table,literalTable,Fin.sum_univ_four] <;> ring

/-- Exact unnormalized conditional phase-count variance for three
observed sites and n complementary sites, resolved by actual local
charge and complementary five-count. -/
def conditionalEnergy (n δ : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ e : Fin 16, ∑ y∈Finset.range (n+1),
    if e.val≤δ then (sliceMass n (δ-e.val) y:ℝ)*
      localVariance e (fun b=>f (y+b.val)) else 0

/-- Each nonzero conductance uses the literal complement inventory and
the actual harmonic local ambiguous mass, never an exogenous erasure
or an assumed graph edge weight. -/
def edgeMass (n δ y : ℕ) : ℝ :=
  (if 5≤δ then (sliceMass n (δ-5) y:ℝ)*harmonicPair 5 else 0)+
  (if 6≤δ then (sliceMass n (δ-6) y:ℝ)*harmonicPair 6 else 0)

/-- Complete actual finite conditional variance is precisely a weighted
nearest-neighbor path in total five-count. This native theorem covers the
finite phase-count energy calculation; its quantum reduced-state attachment
and spectral asymptotics are separate written mathematics. -/
theorem actual_conditional_charge_path (n δ : ℕ) (f : ℕ → ℝ) :
    conditionalEnergy n δ f =
      ∑ y∈Finset.range (n+1),edgeMass n δ y*(f (y+1)-f y)^2 := by
  classical
  unfold conditionalEnergy
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp only [actual_local_variance,Fin.sum_univ_succ]
  by_cases h5 : 5≤δ <;> by_cases h6 : 6≤δ <;>
    norm_num [edgeMass,actual_harmonic_weights,h5,h6] <;> ring

end
end D5.S3.Combinatorics.FacialRandomEmbeddings.PhysicalBuresChargePath
