/- GID: D5/S3/Quantum/Measurement/HigherUnbiased/WeightedModalInvariant
   generality: I
   mirror-B: D5/B/S3/Quantum/Measurement/HigherUnbiased/WeightedModalInvariant
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Weighted midpoint matrix and exact Frobenius, determinant, adjugate and Davenport quartic invariants. -/
import D5.S3.Quantum.Measurement.HigherUnbiased.WeightedDavenportCore

set_option autoImplicit false
open scoped BigOperators
open Matrix
noncomputable section

namespace D5.S3.Quantum.Measurement.HigherUnbiased.WeightedModalInvariant
open D5.S3.Quantum.Measurement.HigherUnbiased.WeightedDavenportCore

/-- Sum of pair products of the three squared axis coordinates. -/
def pairSecond (a b c : ℝ) : ℝ := a^2*b^2+a^2*c^2+b^2*c^2

def traceT (a b c w : ℝ) : ℝ := w^2+(1-w^2)*pairSecond a b c

def traceA (a b c w : ℝ) : ℝ := w^2*pairSecond a b c+(1-w^2)*(a*b*c)^2

def traceB (a b c w : ℝ) : Fin 3 → ℝ :=
  ![w^2*a^2+(1-w^2)*b^2*c^2,w^2*b^2+(1-w^2)*a^2*c^2,w^2*c^2+(1-w^2)*a^2*b^2]

def traceJ (a b c w : ℝ) : Fin 3 → ℝ :=
  ![(1-w^2)*b^2*c^2-w^2*a^2,(1-w^2)*a^2*c^2-w^2*b^2,(1-w^2)*a^2*b^2-w^2*c^2]

/-- Polynomial scaled midpoint matrix S'. -/
def scaledMidpoint (a b c w : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![w*b*c-(1-w)*a^2*b*c, -w*a*c-(1-w)*a*b^2*c, -w*a*b-(1-w)*a*b*c^2;
     -w*b*c-(1-w)*a^2*b*c, w*a*c-(1-w)*a*b^2*c, -w*a*b-(1-w)*a*b*c^2;
     -w*b*c-(1-w)*a^2*b*c, -w*a*c-(1-w)*a*b^2*c, w*a*b-(1-w)*a*b*c^2]

theorem traceB_sum (a b c w : ℝ) (hn : a^2+b^2+c^2=1) :
    ∑ i, traceB a b c w i = traceT a b c w := by
  simp [traceB,traceT,pairSecond,Fin.sum_univ_succ]
  linear_combination w^2*hn

theorem scaledMidpoint_row_sq (a b c w : ℝ) (hn : a^2+b^2+c^2=1) (i : Fin 3) :
    ∑ j, scaledMidpoint a b c w i j ^ 2 = traceA a b c w := by
  fin_cases i <;> simp [scaledMidpoint,traceA,pairSecond,Fin.sum_univ_succ] <;>
    linear_combination a^2*b^2*c^2*(w-1)^2*hn

theorem scaledMidpoint_det (a b c w : ℝ) (hn : a^2+b^2+c^2=1) :
    (scaledMidpoint a b c w).det = -4*w^2*(a*b*c)^2 := by
  simp [scaledMidpoint,Matrix.det_fin_three]
  linear_combination 4*a^2*b^2*c^2*w^2*(w-1)*hn

theorem scaledMidpoint_adj_col_sq (a b c w : ℝ) (hn : a^2+b^2+c^2=1) (i : Fin 3) :
    ∑ j, adj3 (scaledMidpoint a b c w) j i ^ 2 =
      4*w^2*(a*b*c)^2*(traceT a b c w-traceB a b c w i) := by
  fin_cases i
  · simp [adj3,scaledMidpoint,traceT,traceB,pairSecond,Fin.sum_univ_succ]
    linear_combination 4*a^2*b^2*c^2*w^2*(a^2*b^2*(w-1)^2+a^2*c^2*(w-1)^2+w^2)*hn
  · simp [adj3,scaledMidpoint,traceT,traceB,pairSecond,Fin.sum_univ_succ]
    linear_combination 4*a^2*b^2*c^2*w^2*(b^2*a^2*(w-1)^2+b^2*c^2*(w-1)^2+w^2)*hn
  · simp [adj3,scaledMidpoint,traceT,traceB,pairSecond,Fin.sum_univ_succ]
    linear_combination 4*a^2*b^2*c^2*w^2*(c^2*a^2*(w-1)^2+c^2*b^2*(w-1)^2+w^2)*hn

/-- Literal scaling of rows of S' by the paired kernel weights. -/
def weightedMidpoint (a b c w u v z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ![u*v,u*z,v*z] i * scaledMidpoint a b c w i j

def weightSum (u v z : ℝ) : ℝ := u^2+v^2+z^2
def weightPair (u v z : ℝ) : ℝ := u^2*v^2+u^2*z^2+v^2*z^2
def weightProd (u v z : ℝ) : ℝ := u^2*v^2*z^2
def traceK (a b c w u v z : ℝ) : ℝ :=
  z^2*traceB a b c w 0+v^2*traceB a b c w 1+u^2*traceB a b c w 2

theorem weightedMidpoint_frob (a b c w u v z : ℝ) (hn : a^2+b^2+c^2=1) :
    sqFrob (weightedMidpoint a b c w u v z) = traceA a b c w*weightPair u v z := by
  unfold sqFrob
  simp only [weightedMidpoint,mul_pow,← Finset.mul_sum,scaledMidpoint_row_sq _ _ _ _ hn]
  simp [Fin.sum_univ_succ,weightPair]
  ring

theorem weightedMidpoint_det (a b c w u v z : ℝ) (hn : a^2+b^2+c^2=1) :
    (weightedMidpoint a b c w u v z).det = -4*w^2*(a*b*c)^2*weightProd u v z := by
  have hs := scaledMidpoint_det a b c w hn
  rw [Matrix.det_fin_three] at hs ⊢
  simp [weightedMidpoint,weightProd]
  linear_combination u^2*v^2*z^2*hs

theorem weightedMidpoint_adj_frob (a b c w u v z : ℝ) (hn : a^2+b^2+c^2=1) :
    sqFrob (adj3 (weightedMidpoint a b c w u v z)) =
      4*w^2*(a*b*c)^2*weightProd u v z*(traceT a b c w*weightSum u v z-traceK a b c w u v z) := by
  have h0 := scaledMidpoint_adj_col_sq a b c w hn 0
  have h1 := scaledMidpoint_adj_col_sq a b c w hn 1
  have h2 := scaledMidpoint_adj_col_sq a b c w hn 2
  simp [sqFrob,adj3,weightedMidpoint,Fin.sum_univ_succ,weightProd,weightSum,traceK] at h0 h1 h2 ⊢
  linear_combination (u*v*z^2)^2*h0 + (u*v^2*z)^2*h1 + (u^2*v*z)^2*h2

theorem weighted_davenport_quartic (a b c w u v z lam : ℝ) (hn : a^2+b^2+c^2=1) :
    (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ)-davenport (weightedMidpoint a b c w u v z)).det =
      (lam^2-traceA a b c w*weightPair u v z)^2+
        16*w^2*(a*b*c)^2*weightProd u v z*
          (2*lam-traceT a b c w*weightSum u v z+traceK a b c w u v z) := by
  rw [davenport_det,weightedMidpoint_frob _ _ _ _ _ _ _ hn,
    weightedMidpoint_det _ _ _ _ _ _ _ hn,weightedMidpoint_adj_frob _ _ _ _ _ _ _ hn]
  ring

end D5.S3.Quantum.Measurement.HigherUnbiased.WeightedModalInvariant
