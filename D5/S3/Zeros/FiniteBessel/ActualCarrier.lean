/- GID: D5/S3/Zeros/FiniteBessel/ActualCarrier
   generality: G
   mirror-B: D5/B/S3/Zeros/FiniteBessel/ActualCarrier
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The actual Bessel basis in chain and endpoint coordinates. -/
import D5.S3.Zeros.FiniteBessel.StageExchange
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false

noncomputable section

open Classical

namespace FiniteBesselActual

variable (s : Shape)

/-- Actual order: left tail, z, reverse right tail; the kappa block stays separate. -/
def toChain : s.BesselIndex → FiniteBesselSlide.Index s.κ (2 * s.ϱ)
  | .inl a => .inl ⟨a.val, by omega⟩
  | .inr (.inl (.inl w)) => .inr w
  | .inr (.inl (.inr _)) => .inl ⟨s.ϱ, by omega⟩
  | .inr (.inr a) => .inl ⟨2 * s.ϱ - a.val, by omega⟩

def fromChain : FiniteBesselSlide.Index s.κ (2 * s.ϱ) → s.BesselIndex
  | .inr w => s.indexX₀ w
  | .inl a =>
      if hleft : a.val < s.ϱ then .inl ⟨a.val, hleft⟩
      else if hmiddle : a.val = s.ϱ then s.z
      else eStar (⟨2 * s.ϱ - a.val, by omega⟩ : Fin s.ϱ)

theorem from_to (i : s.BesselIndex) : fromChain s (toChain s i) = i := by
  rcases i with a | ((w | u) | a)
  · simp [toChain, fromChain, a.isLt]
  · rfl
  · cases u
    simp [toChain, fromChain]
  · have hleft : ¬2 * s.ϱ - a.val < s.ϱ := by omega
    have hmiddle : ¬2 * s.ϱ - a.val = s.ϱ := by omega
    simp only [toChain, fromChain, dif_neg hleft, dif_neg hmiddle]
    apply congrArg (fun b : Fin s.ϱ ↦ (eStar b : s.BesselIndex))
    apply Fin.ext
    dsimp
    omega

theorem to_from (i : FiniteBesselSlide.Index s.κ (2 * s.ϱ)) :
    toChain s (fromChain s i) = i := by
  rcases i with a | w
  · by_cases hleft : a.val < s.ϱ
    · simp only [fromChain, dif_pos hleft, toChain]
      apply congrArg Sum.inl
      apply Fin.ext
      rfl
    · by_cases hmiddle : a.val = s.ϱ
      · simp only [fromChain, dif_neg hleft, dif_pos hmiddle, toChain]
        apply congrArg Sum.inl
        apply Fin.ext
        exact hmiddle.symm
      · simp only [fromChain, dif_neg hleft, dif_neg hmiddle, toChain]
        apply congrArg Sum.inl
        apply Fin.ext
        dsimp
        omega
  · rfl

def carrierEquiv : s.BesselIndex ≃ FiniteBesselSlide.Index s.κ (2 * s.ϱ) where
  toFun := toChain s
  invFun := fromChain s
  left_inv := from_to s
  right_inv := to_from s

@[simp] theorem carrier_left (a : Fin s.ϱ) :
    carrierEquiv s (.inl a) = .inl ⟨a.val, by omega⟩ := rfl

@[simp] theorem carrier_middle (w : s.κ) :
    carrierEquiv s (s.indexX₀ w) = .inr w := rfl

@[simp] theorem carrier_z :
    carrierEquiv s s.z = .inl ⟨s.ϱ, by omega⟩ := rfl

@[simp] theorem carrier_right (a : Fin s.ϱ) :
    carrierEquiv s (eStar a) = .inl ⟨2 * s.ϱ - a.val, by omega⟩ := rfl

/-- The initial slide level is exactly the source FI.level, including both middle parts. -/
theorem initial_level (i : s.BesselIndex) :
    FiniteBesselSlide.level (K := s.κ) (ell := 2 * s.ϱ) s.ϱ (carrierEquiv s i) =
      FI.level i := by
  rcases i with a | ((w | u) | a)
  all_goals rfl

/-- Flattening leaves the chain prefix first and enumerates only the actual kappa block. -/
def endpointEquiv : FiniteBesselSlide.Index s.κ (2 * s.ϱ) ≃
    Fin (s.k + 1 + 2 * s.ϱ) :=
  (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin s.κ)).trans
    (finSumFinEquiv.trans (finCongr (by dsimp [Shape.k]; omega)))

@[simp] theorem endpoint_left_val (a : Fin (2 * s.ϱ + 1)) :
    (endpointEquiv s (.inl a)).val = a.val := rfl

@[simp] theorem endpoint_middle_val (w : s.κ) :
    (endpointEquiv s (.inr w)).val = 2 * s.ϱ + 1 + (Fintype.equivFin s.κ w).val := rfl

/-- This is endpointLevel (ell=2*rho,m=k+1) without importing the endpoint proof. -/
theorem endpoint_level (i : FiniteBesselSlide.Index s.κ (2 * s.ϱ)) :
    min (endpointEquiv s i).val (2 * s.ϱ) =
      FiniteBesselSlide.level (K := s.κ) (ell := 2 * s.ϱ) (2 * s.ϱ) i := by
  rcases i with a | w
  · rw [endpoint_left_val]
    exact min_eq_left (by omega)
  · rw [endpoint_middle_val]
    exact min_eq_right (by omega)

def actualEndpointEquiv : s.BesselIndex ≃ Fin (s.k + 1 + 2 * s.ϱ) :=
  (carrierEquiv s).trans (endpointEquiv s)

variable {F : Type} [Field F]

/-- The chain has one distinguished coefficient, inherited from the actual lattice Gram form. -/
def chainWeight (N : F) (a : Fin (2 * s.ϱ)) : F :=
  if a.val = s.ϱ then -N else 1

theorem chainWeight_ne_zero {N : F} (hN : N ≠ 0) (a : Fin (2 * s.ϱ)) :
    chainWeight s N a ≠ 0 := by
  unfold chainWeight
  split_ifs
  · exact neg_ne_zero.mpr hN
  · exact one_ne_zero

end FiniteBesselActual
