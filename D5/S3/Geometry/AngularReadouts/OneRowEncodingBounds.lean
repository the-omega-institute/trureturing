/- GID: D5/S3/Geometry/AngularReadouts/OneRowEncodingBounds
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/OneRowEncodingBounds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rational magnitudes in the one-row comparison admit binary numerator and denominator bounds, including diagonal shifts and signed root interpolation weights. -/
import D5.S3.Geometry.AngularReadouts.SignedPermanentOneRow
import D5.S3.Geometry.AngularReadouts.InterpolationBinaryWeights

namespace D5.S3.Geometry.AngularReadouts.OneRowEncodingBounds
open PermanentSuffixChain PermanentRootAssembly SignedPermanentOneRow
open SignedPermanentInterpolation InterpolationBinaryWeights Finset
set_option autoImplicit false

/-- Separate sign, unsigned numerator, positive denominator. Unreduced input
fractions are allowed. Either unsigned component fits in b binary bits. -/
def Fits (b : ℕ) (x : ℚ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ a < 2^b ∧ d < 2^b ∧ |x| = (a : ℚ)/d

theorem Fits.mono {a b : ℕ} {x : ℚ} (hx : Fits a x) (h : a ≤ b) : Fits b x := by
  obtain ⟨p,q,hq,hp,hq',e⟩ := hx
  have lim := Nat.pow_le_pow_right (n := 2) (by decide) h
  exact ⟨p,q,hq,hp.trans_le lim,hq'.trans_le lim,e⟩

theorem fits_neg {b : ℕ} {x : ℚ} : Fits b (-x) ↔ Fits b x := by simp [Fits]
theorem fits_abs {b : ℕ} {x : ℚ} : Fits b |x| ↔ Fits b x := by simp [Fits]

theorem scaled_weight {n b : ℕ} (j : Fin (n+1)) (u : ℚ) (hu : Fits b u) :
    Fits (b+n+1) (u * coefficient j) := by
  obtain ⟨p,q,hq,hp,hq',e⟩ := hu
  let c := (weight j).natAbs
  have hc : c < 2^(n+1) := Nat.size_le.mp (weight_bits j)
  have denom : q < 2^(b+n+1) := hq'.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨p*c,q,hq,?_,denom,?_⟩
  · rw [Nat.add_assoc,pow_add]
    exact (Nat.mul_le_mul_right c hp.le).trans_lt (Nat.mul_lt_mul_of_pos_left hc (by positivity))
  · rw [abs_mul,e,coefficient_eq]
    have hcq : (c : ℚ) = |((weight j : ℤ) : ℚ)| := by simp [c,Nat.cast_natAbs]
    push_cast
    rw [hcq]
    ring

theorem shifted_fits {n b : ℕ} (A : Sq n) (z : Fin (n+1)) (i j : Fin n)
    (h : Fits b (A i j)) : Fits (b+(n+1).size+1) (shifted A (node z) i j) := by
  classical
  obtain ⟨p,q,hq,hp,hq',e⟩ := h
  let f := if A i j < 0 then z.val else 1
  let g := if i = j then z.val+1 else 0
  have hf : f ≤ n+1 := by dsimp [f]; split_ifs <;> omega
  have hg : g ≤ n+1 := by dsimp [g]; split_ifs <;> omega
  have sizeLim : n+1 < 2^(n+1).size := Nat.lt_size_self _
  have bound (a k : ℕ) (ha : a < 2^b) (hk : k ≤ n+1) : a*k < 2^(b+(n+1).size) := by
    rw [pow_add]
    exact (Nat.mul_le_mul_right k ha.le).trans_lt (Nat.mul_lt_mul_of_pos_left (hk.trans_lt sizeLim) (by positivity))
  have numer := Nat.add_lt_add (bound p f hp hf) (bound q g hq' hg)
  have denom : q < 2^(b+(n+1).size+1) := hq'.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨p*f+q*g,q,hq,?_,denom,?_⟩
  · rwa [pow_succ,Nat.mul_two]
  · have val : shifted A (node z) i j = |A i j| * (f : ℚ) + (g : ℚ) := by
      by_cases he : i = j
      · subst j
        by_cases hs : A i i < 0 <;> simp [shifted_eval,sample,entry,node,f,g,hs,abs_of_neg,abs_of_nonneg,le_of_not_gt]
      · by_cases hs : A i j < 0 <;> simp [shifted_eval,sample,entry,node,f,g,hs,he,abs_of_neg,abs_of_nonneg,le_of_not_gt]
    rw [val,abs_of_nonneg (by positivity),e]
    have nz : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
    push_cast
    field_simp

section Propagation
variable (P : ℚ → Prop) (z : P 0) (u : P 1)

private def Entries (G : Block) := ∀ i j, P (G.mat i j)

include z u in
private theorem suffix_entries (n : ℕ) (A : Sq (n+1)) (ha : ∀ i j, P (A i j)) :
    Entries P (suffix n A) := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    rintro (i|i) (j|j)
    · exact ha _ _
    · change P (MatchingBlockComposition.edge _ _ 1 _ _)
      simp only [MatchingBlockComposition.edge,Matrix.of_apply]
      split_ifs <;> assumption
    · exact z
    · exact ih (tail A) (fun x y => ha x.succ y.succ) i j

include z u in
private theorem exchange_entries (G : Block) (hg : Entries P G) : Entries P G.exchange := by
  rintro (_|i) (_|j)
  · exact z
  · change P (MarkedPermanentComparison.single _ _)
    unfold MarkedPermanentComparison.single
    split_ifs <;> assumption
  · change P (if i = G.row then 1 else 0)
    split_ifs <;> assumption
  · exact hg _ _

include z u in
private theorem sample_entries {n : ℕ} (A : Sq n) (j : Fin (n+1)) (c : ℚ)
    (ha : ∀ i k, P (shifted A (node j) i k)) : Entries P (samplePiece A j c).graph := by
  cases n with
  | zero => exact exchange_entries P z u (scalar 1) (fun _ _ => u)
  | succ n => exact exchange_entries P z u _ (suffix_entries P z u n _ ha)

include z u in
private theorem root_entries (ts : List Piece)
    (h : ∀ t ∈ ts, Entries P t.graph ∧ P t.coeff) : Entries P (root ts) := by
  induction ts with
  | nil => exact fun _ _ => z
  | cons t ts ih =>
    have ht := h t (List.mem_cons_self ..)
    rintro (i|i) (j|j)
    · exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) i j
    · change P (MatchingBlockComposition.edge _ _ t.coeff _ _)
      simp only [MatchingBlockComposition.edge,Matrix.of_apply]
      split_ifs
      · exact ht.2
      · exact z
    · change P (MatchingBlockComposition.edge _ _ 1 _ _)
      simp only [MatchingBlockComposition.edge,Matrix.of_apply]
      split_ifs <;> assumption
    · exact ht.1 _ _

end Propagation

private theorem constants {w : ℕ} (h : 1 ≤ w) : Fits w 0 ∧ Fits w 1 := by
  have h0 : Fits 1 0 := ⟨0,1,by decide,by decide,by decide,by norm_num⟩
  have h1 : Fits 1 1 := ⟨1,1,by decide,by decide,by decide,by norm_num⟩
  exact ⟨h0.mono h,h1.mono h⟩

private theorem piece_bounds {n b w : ℕ} (A : Sq n) (a : ℚ) (ha : Fits b a)
    (hA : ∀ i j, Fits b (A i j)) (hw : b+n+2 ≤ w) :
    ∀ t ∈ pieces A a, Entries (Fits w) t.graph ∧ Fits w t.coeff := by
  intro t ht
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
  have const := constants (show 1 ≤ w by omega)
  constructor
  · apply sample_entries (Fits w) const.1 const.2
    intro i k
    apply (shifted_fits A j i k (hA i k)).mono
    have bound : (n+1).size ≤ n+1 := Nat.size_le.mpr (Nat.lt_two_pow_self)
    omega
  · rw [(sample_spec A j _).2.1]
    exact (scaled_weight j a ha).mono (by omega)

/-- Every magnitude in the actual root matrix uses at most b+max(n,k)+2
bits for each fraction component, for b-bit scales and input entries. -/
theorem comparison_width {n k b : ℕ} (A : Sq n) (B : Sq k) (u v : ℚ)
    (hA : ∀ i j, Fits b (A i j)) (hB : ∀ i j, Fits b (B i j))
    (hu : Fits b u) (hv : Fits b v) :
    let ts := pieces A u ++ pieces B (-v)
    ∀ i j, Fits (b+max n k+2) (magnitude ts i j) := by
  let w := b+max n k+2
  let ts := pieces A u ++ pieces B (-v)
  have const := constants (show 1 ≤ w by dsimp [w]; omega)
  have all := root_entries (Fits w) const.1 const.2 ts (by
    intro t ht
    rcases List.mem_append.mp ht with h|h
    · exact piece_bounds A u hu hA (show b+n+2 ≤ w by dsimp [w]; omega) t h
    · exact piece_bounds B (-v) (fits_neg.mpr hv) hB (show b+k+2 ≤ w by dsimp [w]; omega) t h)
  change ∀ i j, Fits w (magnitude ts i j)
  intro i j
  apply fits_abs.mpr
  exact all _ _

end D5.S3.Geometry.AngularReadouts.OneRowEncodingBounds
