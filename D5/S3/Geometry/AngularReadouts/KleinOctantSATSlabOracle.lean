/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATSlabOracle
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATSlabOracle
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One active tetrahedron and four neutral tetrahedra per edge of the angular network realize the rational permanent using the translating slabs. Normalizing uses a strictly positive computable factor. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATSlabSeparation
import D5.S3.Geometry.AngularReadouts.KleinOctantSATNegativeMetricOracle

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATSlabOracle
set_option autoImplicit false

open TwoSquareTransfer GridIncidence GridPortPartition KleinOctantSATMetricEdgeRigidity
open KleinOctantSATTranslatingSlab KleinOctantSATMetricNeutralBridge KleinOctantSATTetrahedronRational
open KleinOctantSATNegativeEdgeInterpolation KleinOctantSATNegativeMetricOracle
open KleinOctantSATMetricAngleRigidity KleinOctantSATMetricLabelFan KleinOctantSATTetrahedronMetric
open KleinOctantSATRawPortPrecision KleinOctantSATCouplingPrecision SignedPermanentInterpolation
open scoped Classical
variable {q : ℕ}

abbrev Data (q : ℕ) := EdgeId q → Fin 5 → Lengths ℚ
abbrev Auxiliary (q : ℕ) := EdgeId q × Fin 4
def neutral : Fin 4 → Fin 5 := ![0,1,3,4]
def previous {n : ℕ} (i : Fin n) : Fin n := ⟨i.val-1,by omega⟩
def encode (order : Order q) (w : EdgeId q → ℚ) : Data q := fun e =>
  lengths (-w (order (previous (order.symm e)))) (-w e)

private theorem norm_positive {a b : ℚ} (ha : 0<a) (hb : 0<b) (c : Fin 5) : 0<gain (lengths a b c) := by
  have s : scale b=rect b b b := by simp [scale,rect,two_mul]
  have fixed : ∀ l : Fin 2, ∀ i : Address, 0<G (lengths 1 1 (if l=0 then 3 else 4)) i i := by decide +kernel
  have check (j : Fin 2) (l : Fin 5) (eq : l=if j=0 then 3 else 4) :
      0<gain (lengths a b l) := by
    apply gain_pos
    intro i
    have row (k : Fin 6) : lengths a b l k=b*lengths 1 1 l k := by
      subst l; fin_cases j <;> fin_cases k <;> norm_num [lengths] <;> ring
    have h := mul_pos hb (fixed j i)
    rw [←eq] at h
    unfold G KleinOctantSATTetrahedronPolynomial.kernel KleinOctantSATTetrahedronMetric.read at h ⊢
    convert h using 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [row]; ring
  fin_cases c
  · exact rect_gain hb ha ha
  · exact rect_gain hb ha hb
  · change 0<gain (scale b); rw [s]; exact rect_gain hb hb hb
  · exact check 0 _ rfl
  · exact check 1 _ rfl

noncomputable def raw (P : Data q) := ∑ h : Active q → Address,
    (∏ e, cleared (KleinOctantSATMetricLabelFan.left (P e 2)) (P e 2)
      (addressAt h (recordEnds e).1) (addressAt h (recordEnds e).2)) *
    ∑ u : Auxiliary q → Address, ∏ k, cleared 1 (P k.1 (neutral k.2))
      (addressAt h (recordEnds k.1).1) (u k)

noncomputable def multiplier (P : Data q) : ℚ :=
  (∏ e, gain (P e 2))*(64^Fintype.card (Auxiliary q)*∏ k : Auxiliary q, gain (P k.1 (neutral k.2)))

theorem multiplier_pos (order : Order q) (w : EdgeId q → ℚ) (neg : ∀ e,w e<0) :
    0 < multiplier (encode order w) := by
  have p (e : EdgeId q) (c : Fin 5) : 0<gain (encode order w e c) :=
    norm_positive (neg_pos.mpr (neg _)) (neg_pos.mpr (neg _)) c
  exact mul_pos (Finset.prod_pos fun e _ => p e 2)
    (mul_pos (pow_pos (by norm_num) _) (Finset.prod_pos fun k _ => p _ _))

theorem raw_exact (order : Order q) (w : EdgeId q → ℚ) (neg : ∀ e,w e<0) :
    raw (encode order w)=multiplier (encode order w)*partitionAt w := by
  let P := encode order w
  have lab (e) : KleinOctantSATMetricLabelFan.left (P e 2)=w e := by
    simp [P,encode,lengths,KleinOctantSATMetricLabelFan.left,scale]; ring
  have ok (e : EdgeId q) : w e=1 ∨ (KleinOctantSATMetricBisectors.probes (P e 2) ∧ ∀ i, G (P e 2) i i≠0) := by
    refine Or.inr ⟨scale_probes _ (neg_pos.mpr (neg e)).ne',fun i z => ?_⟩
    have pos := norm_positive (neg_pos.mpr (neg (order (previous (order.symm e))))) (neg_pos.mpr (neg e)) 2
    have vanish : (∏ k,G (P e 2) k k)=0 := Finset.prod_eq_zero (Finset.mem_univ i) z
    change 0<gain (P e 2) at pos
    simp [gain,vanish] at pos
  change raw P=multiplier P*partitionAt w
  simp only [raw,lab,unit_edge,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,←Finset.sum_mul]
  change network (fun e => P e 2) w * _=_
  rw [transfer _ _ ok]
  unfold multiplier partitionAt
  ring

def sample (order : Order q) (w : EdgeId q → ℚ) (H : ℚ) (j : Fin (countEdges q+1)) :=
  encode order fun e => shift H (node j) (w e)

noncomputable def recover (oracle : Data q → ℚ) (order : Order q) (w : EdgeId q → ℚ) (H : ℚ) :=
  ∑ j : Fin (countEdges q+1), (InterpolationBinaryWeights.weight j:ℚ)*
    (oracle (sample order w H j)/multiplier (sample order w H j))

theorem recovery (order : Order q) (w : EdgeId q → ℚ) (H : ℚ) (pos : 0<H) (bd : ∀ e,w e<H) :
    recover raw order w H=partitionAt w := by
  rw [interpolate w H,recover]; apply Finset.sum_congr rfl
  intro j _
  have neg e := negative pos (bd e) j
  rw [sample,raw_exact _ _ neg,mul_div_cancel_left₀ _ (multiplier_pos _ _ neg).ne']

theorem permanent (order : Order q) (A : Matrix (Fin q) (Fin q) ℚ) :
    let w := parameter fun c => A c.1 c.2
    recover raw order w (offset w)=A.permanent := by
  dsimp only
  rw [recovery _ _ _ (offset_bounds _).1 (offset_bounds _).2]
  exact (KleinOctantSATRawPortPrecision.exact _).trans (GridEdgePermanent.partition_eq_permanent A)


end D5.S3.Geometry.AngularReadouts.KleinOctantSATSlabOracle
