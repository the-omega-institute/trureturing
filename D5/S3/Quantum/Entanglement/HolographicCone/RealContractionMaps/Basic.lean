/- GID: D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic
   mirror-E: none(waiver:finite-mathematical-argument)
   anchors: []
   utility: none
   digest: Weighted labels, real contractions, and finite cut entropies. -/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring


/-! Weighted labels, real contractions, and finite cut entropies. -/

set_option autoImplicit false

open Finset
attribute [local instance 10] Classical.propDecidable
noncomputable section
namespace D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {P L R : ℕ} {V : Type} [Fintype V]

public abbrev Cube (n : ℕ) := Fin n → Bool
public abbrev SetP (P : ℕ) := Finset (Fin P)
@[expose] public def bit (b : Bool) : K := if b then 1 else 0
@[expose] public def bits {n : ℕ} (u : Cube n) : Fin n → K := fun i => bit (u i)
@[expose] public def occ {n : ℕ} (I : Fin n → SetP P) (a : Fin P) : Cube n :=
  fun i => decide (a ∈ I i)
@[expose] public def dist {n : ℕ} (w : Fin n → K) (x y : Fin n → K) :=
  ∑ i, w i * |x i - y i|

omit [LinearOrder K] [IsStrictOrderedRing K] in
public theorem weighted_sum_exchange {U Z : Type} [Fintype U] [Fintype Z]
    (a : U → K) (w : Z → K) (d : U → Z → K) :
    (∑ i, a i * ∑ e, w e * d i e) = ∑ e, w e * ∑ i, a i * d i e := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

public structure Spec (K : Type) [Field K] [LinearOrder K] (P L R : ℕ) where
  I : Fin L → SetP P
  J : Fin R → SetP P
  α : Fin L → K
  β : Fin R → K
  ha : ∀ i, 0 ≤ α i
  hb : ∀ j, 0 ≤ β j

variable (s : Spec K P L R)
@[expose] public def IsRealContractionMap (f : Cube L → Fin R → K) : Prop :=
  (∀ a, f (occ s.I a) = bits (occ s.J a)) ∧
  ∀ u v, dist s.β (f u) (f v) ≤ dist s.α (bits u) (bits v)

@[expose] public def IsBoxRealContractionMap (f : Cube L → Fin R → K) : Prop :=
  IsRealContractionMap s f ∧ ∀ u j, f u j ∈ Set.Icc (0 : K) 1

@[expose] public def IsBooleanContractionMap (f : Cube L → Cube R) : Prop :=
  (∀ a, f (occ s.I a) = occ s.J a) ∧
  ∀ u v, dist s.β (bits (f u)) (bits (f v)) ≤ dist s.α (bits u) (bits v)

@[expose] public def ExistsBooleanContractionMap := ∃ f, IsBooleanContractionMap s f

@[expose] public def clamp (x : K) := max (min x 1) 0

public theorem clamp01_preserves_rcm {f : Cube L → Fin R → K} (h : IsRealContractionMap s f) :
    IsBoxRealContractionMap s (fun u j => clamp (f u j)) := by
  refine ⟨⟨fun a => ?_, fun u v => le_trans ?_ (h.2 u v)⟩, fun u j => ?_⟩
  · funext j
    simp only [h.1]
    simp only [bits, bit]
    split <;> simp [clamp]
  · refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      ((abs_max_sub_max_le_abs _ _ _).trans ?_) (s.hb j)
    generalize f u j = x
    generalize f v j = y
    rcases le_total x 1 with a | a <;> rcases le_total y 1 with b | b
    · simp [min_eq_left a, min_eq_left b]
    · rw [min_eq_left a, min_eq_right b, abs_sub_comm x, abs_sub_comm x,
        abs_of_nonneg (sub_nonneg.mpr a), abs_of_nonneg (sub_nonneg.mpr (a.trans b))]
      linarith
    · rw [min_eq_right a, min_eq_left b, abs_of_nonneg (sub_nonneg.mpr b),
        abs_of_nonneg (sub_nonneg.mpr (b.trans a))]
      linarith
    · simp [min_eq_right a, min_eq_right b]
  · exact ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩

public structure Graph (K : Type) [LinearOrder K] [Zero K] (P : ℕ) (V : Type) where
  w : V × V → K
  hw : ∀ e, 0 ≤ w e
  b : Fin P → V

variable (g : Graph K P V)
@[expose] public def Matches (A : SetP P) (c : V → Bool) := ∀ a, c (g.b a) = decide (a ∈ A)
@[expose] public def TV (w : V × V → K) (p : V → K) := ∑ e, w e * |p e.1 - p e.2|
@[expose] public def cost (c : V → Bool) := TV g.w (fun v => bit (c v))
@[expose] public def feasible (A : SetP P) := ∃ c, Matches g A c

@[expose] public def optimal (A : SetP P) : V → Bool :=
  if h : feasible g A then
    (exists_min_image (univ.filter (Matches g A)) (cost g)
      (by obtain ⟨c, hc⟩ := h; exact ⟨c, mem_filter.mpr ⟨mem_univ _, hc⟩⟩)).choose
  else fun _ => false

@[expose] public def entropy (A : SetP P) := cost g (optimal g A)

omit [IsStrictOrderedRing K] in
public theorem minimum_cut {A : SetP P} (h : feasible g A) :
    Matches g A (optimal g A) ∧ ∀ c, Matches g A c → entropy g A ≤ cost g c := by
  unfold entropy optimal
  rw [dite_eq_left h]
  generalize_proofs hp
  have q := hp.choose_spec
  exact ⟨(mem_filter.mp q.1).2, fun c hc => q.2 c (mem_filter.mpr ⟨mem_univ _, hc⟩)⟩

omit [IsStrictOrderedRing K] [Fintype V] in
public theorem feasible_inj (hb : Function.Injective g.b) (A : SetP P) : feasible g A := by
  refine ⟨fun v => decide (v ∈ A.image g.b), fun a => ?_⟩
  simp [mem_image, hb.eq_iff]

@[expose] public def Holds := (∑ j, s.β j * entropy g (s.J j)) ≤ ∑ i, s.α i * entropy g (s.I i)
@[expose] public def Valid :=
  ∀ {W : Type} [Fintype W] (G : Graph K P W), Function.Injective G.b → Holds s G

end D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps
