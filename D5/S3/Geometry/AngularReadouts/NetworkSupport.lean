/- GID: D5/S3/Geometry/AngularReadouts/NetworkSupport
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/NetworkSupport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A raw sum over all independent interior addresses is positive exactly when the finite angular network admits a supported assignment respecting its center pins. -/
import D5.S3.Geometry.AngularReadouts.RootSpectrum
import D5.S3.Geometry.AngularReadouts.CenterLeafFilter
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

namespace D5.S3.Geometry.AngularReadouts.NetworkSupport
open D5.S3.Geometry.AngularReadouts.TwoSquareTransfer
open D5.S3.Geometry.AngularReadouts.TwoEdgeSupportFilter
open D5.S3.Geometry.AngularReadouts.RootSpectrum
open D5.S3.Geometry.AngularReadouts.RawFilterContraction
open D5.S3.Geometry.AngularReadouts.SupportExtension (center)
set_option autoImplicit false

def edgeParams (t : ℚ) : List ℚ := if t = 1 then [] else forbiddenRoots (1/(1-t))

private theorem edge_pos (i j : Address) (t : ℚ) :
    0 < filterWeight i j (edgeParams t) ↔ coupling t i j ≠ 0 := by
  by_cases h : t = 1
  · subst t
    simp [edgeParams,filterWeight,coupling]
  · simp only [edgeParams,h,↓reduceIte,realizes_level]
    apply not_congr
    have form : coupling t i j = 1+(t-1)*level i j := by unfold level coupling; ring
    have hn : 1-t ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    rw [form,eq_div_iff hn]
    constructor <;> intro eq <;> linarith

/-- An incidence list retains both endpoints of every original constraint. -/
structure Network (n m : ℕ) where
  left : Fin m → Fin n
  right : Fin m → Fin n
  param : Fin m → ℚ
  centerPin : Fin n → Bool

variable {n m : ℕ}
def Supports (G : Network n m) (a : Fin n → Address) : Prop :=
  (∀ e, coupling (G.param e) (a (G.left e)) (a (G.right e)) ≠ 0) ∧
  ∀ v, G.centerPin v = true → a v = center

/-- An index denotes the original edge or vertex whose gadget owns a set of private sites. -/
private def params (G : Network n m) : Fin m ⊕ Fin n → List ℚ
  | .inl e => edgeParams (G.param e)
  | .inr v => if G.centerPin v then CenterLeafFilter.parameters else []

private def oneCopy (G : Network n m) (a : Fin n → Address) :
    (u : Fin m ⊕ Fin n) → (Fin (params G u).length → Address) → ℚ
  | .inl e, h => edgeProduct (a (G.left e)) (a (G.right e)) _ h
  | .inr v, h => ∏ j, coupling ((params G (.inr v)).get j) (a v) (h j)

/-- The pinned sites also range over all 64 addresses. Pins are implemented by ordinary leaves. -/
def raw (G : Network n m) : ℚ :=
  ∑ a : Fin n → Address,
    ∑ h : (u : Fin m ⊕ Fin n) → Fin (params G u).length → Address,
      ∑ g : (u : Fin m ⊕ Fin n) → Fin (params G u).length → Address,
        (∏ u, oneCopy G a u (h u)) * (∏ u, oneCopy G a u (g u))

private def contracted (G : Network n m) (a : Fin n → Address) (u : Fin m ⊕ Fin n) : ℚ :=
  (∑ s, oneCopy G a u s)^2

theorem contract (G : Network n m) :
    raw G = ∑ a : Fin n → Address, ∏ u, contracted G a u := by
  unfold raw contracted
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul,← Fintype.prod_sum (oneCopy G a),Finset.prod_pow,pow_two]

private theorem edge_factor (G : Network n m) (a : Fin n → Address) (e : Fin m) :
    contracted G a (.inl e) = filterWeight (a (G.left e)) (a (G.right e)) (edgeParams (G.param e)) := by
  rw [← raw_eq_filter]
  unfold contracted rawSum
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul,pow_two]
  rfl

private theorem vertex_factor (G : Network n m) (a : Fin n → Address) (v : Fin n) :
    contracted G a (.inr v) = CenterLeafFilter.effective (a v) (params G (.inr v)) := by
  let ts := params G (.inr v)
  let f (j : Fin ts.length) (x : Address) := coupling (ts.get j) (a v) x
  change (∑ h : Fin ts.length → Address, ∏ j, f j (h j))^2 = _
  rw [← Fintype.prod_sum f]
  change (∏ j : Fin ts.length, CenterLeafFilter.leaf (a v) (ts.get j))^2 =
    ((ts.map (CenterLeafFilter.leaf (a v))).prod)^2
  rw [← List.prod_ofFn]
  change (List.ofFn (CenterLeafFilter.leaf (a v) ∘ ts.get)).prod^2 = _
  rw [← List.map_ofFn]
  simp

private theorem weight_pos (G : Network n m) (a : Fin n → Address) :
    0 < ∏ u, contracted G a u ↔ Supports G a := by
  have hn (u) : 0 ≤ contracted G a u := sq_nonneg _
  have ha : (0 < ∏ u, contracted G a u) ↔ ∀ u, 0 < contracted G a u := by
    rw [(Finset.prod_nonneg (fun u _ => hn u)).lt_iff_ne',Finset.prod_ne_zero_iff]
    simp only [Finset.mem_univ,true_implies]
    exact forall_congr' (fun u => (hn u).lt_iff_ne'.symm)
  rw [ha]
  have hv (v) : 0 < contracted G a (.inr v) ↔ (G.centerPin v = true → a v = center) := by
    rw [vertex_factor]
    cases h : G.centerPin v <;> simp [params,h,CenterLeafFilter.effective,
      ← CenterLeafFilter.positive_iff_center]
  constructor
  · intro all
    exact ⟨fun e => (edge_pos _ _ _).1 (edge_factor G a e ▸ all (.inl e)),
      fun v => (hv v).1 (all (.inr v))⟩
  · rintro ⟨edges,pins⟩ (e|v)
    · rw [edge_factor,edge_pos]
      exact edges e
    · exact (hv v).2 (pins v)

theorem raw_nonneg (G : Network n m) : 0 ≤ raw G := by
  rw [contract]
  exact Finset.sum_nonneg (fun a _ => Finset.prod_nonneg (fun u _ => sq_nonneg _))

/-- Covers arbitrary signed rational inputs, empty graphs, isolated vertices, and center pins. -/
theorem positive_iff_support (G : Network n m) :
    0 < raw G ↔ ∃ a, Supports G a := by
  rw [contract,Finset.sum_pos_iff_of_nonneg (fun a _ => Finset.prod_nonneg (fun u _ => sq_nonneg _))]
  simp only [Finset.mem_univ,true_and,weight_pos]

end D5.S3.Geometry.AngularReadouts.NetworkSupport
