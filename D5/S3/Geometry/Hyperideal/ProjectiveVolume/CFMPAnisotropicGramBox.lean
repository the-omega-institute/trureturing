/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPAnisotropicGramBox
   generality: G
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPAnisotropicGramBox
   mirror-E: none(waiver:original-hyperideal-gram-box)
   anchors: []
   utility: none
   digest: Exact anisotropic Gram determinant minimum on all downward opposite-product boxes. -/
import D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open scoped Matrix
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPAnisotropicGramBox
set_option autoImplicit false
set_option maxHeartbeats 1500000

abbrev gram := OriginalCosineDeterminantInterface.gram
def delta (a b c d e f : ℝ) : ℝ := -(gram a b c d e f).det
def pairValue (a d : ℝ) : ℝ := (a+2)*(d+2)*(4-a*d)
def grouped (p q r S T U tri : ℝ) : ℝ :=
  16 + (8-2*p)*S-p^2 + (8-2*q)*T-q^2 + (8-2*r)*U-r^2 +
    4*(S*T+S*U+T*U) + 2*(p*T+q*S+p*q+p*U+r*S+p*r+q*U+r*T+q*r+tri)

theorem delta_grouped (a b c d e f : ℝ) :
    delta (1+a) (1+b) (1+c) (1+d) (1+e) (1+f) =
      grouped (a*d) (b*e) (c*f) (a+d) (b+e) (c+f)
        (a*b*f+a*c*e+b*c*d+d*e*f) := by
  simp [delta, gram, OriginalCosineDeterminantInterface.gram, Matrix.det_succ_row_zero, Matrix.submatrix_apply,
    Fin.sum_univ_succ, Fin.succAbove]
  unfold grouped
  ring

private theorem grouped_max (p q r S T U tri : ℝ)
    (_hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hU : 0 ≤ U)
    (hqp : q ≤ p) (hrp : r ≤ p) (htri : 0 ≤ tri) :
    16+(8-2*p)*S-p^2 ≤ grouped p q r S T U tri := by
  have ht := mul_nonneg (sub_nonneg.mpr hqp) hT
  have hu := mul_nonneg (sub_nonneg.mpr hrp) hU
  have hq' := mul_nonneg (sub_nonneg.mpr hqp) hq
  have hr' := mul_nonneg (sub_nonneg.mpr hrp) hr
  have hs : 0 ≤ 8*T+8*U+q^2+r^2+4*(S*T+S*U+T*U)+
      2*(q*S+r*S+q*U+r*T+q*r+tri) := by positivity
  unfold grouped
  nlinarith only [ht,hu,hq',hr',hs]

private theorem grouped_swap12 (p q r S T U tri : ℝ) :
    grouped q p r T S U tri = grouped p q r S T U tri := by unfold grouped; ring
private theorem grouped_swap13 (p q r S T U tri : ℝ) :
    grouped r q p U T S tri = grouped p q r S T U tri := by unfold grouped; ring

private theorem pairValue_expansion (a d : ℝ) :
    pairValue a d = 16+(8-2*(a*d))*(a+d)-(a*d)^2 := by unfold pairValue; ring

theorem delta_opposite_lower (a b c d e f : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hf : 0 ≤ f) :
    min (pairValue a d) (min (pairValue b e) (pairValue c f)) ≤
      delta (1+a) (1+b) (1+c) (1+d) (1+e) (1+f) := by
  rw [delta_grouped]
  have hA := mul_nonneg ha hd
  have hB := mul_nonneg hb he
  have hC := mul_nonneg hc hf
  have hSA := add_nonneg ha hd
  have hSB := add_nonneg hb he
  have hSC := add_nonneg hc hf
  have htri : 0 ≤ a*b*f+a*c*e+b*c*d+d*e*f := by positivity
  rcases le_total (b*e) (a*d) with hBA|hAB
  · rcases le_total (c*f) (a*d) with hCA|hAC
    · apply (min_le_left _ _).trans
      rw [pairValue_expansion]
      exact grouped_max _ _ _ _ _ _ _ hA hB hC hSA hSB hSC hBA hCA htri
    · apply (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
      rw [pairValue_expansion, ← grouped_swap13]
      exact grouped_max _ _ _ _ _ _ _ hC hB hA hSC hSB hSA (hBA.trans hAC) hAC htri
  · rcases le_total (c*f) (b*e) with hCB|hBC
    · apply (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
      rw [pairValue_expansion, ← grouped_swap12]
      exact grouped_max _ _ _ _ _ _ _ hB hA hC hSB hSA hSC hAB hCB htri
    · apply (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
      rw [pairValue_expansion, ← grouped_swap13]
      exact grouped_max _ _ _ _ _ _ _ hC hB hA hSC hSB hSA hBC (hAB.trans hBC) htri

theorem delta_strict_opposite (a b c d e f : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hf : 0 ≤ f) (h1 : a*d < 4) (h2 : b*e < 4) (h3 : c*f < 4) :
    0 < delta (1+a) (1+b) (1+c) (1+d) (1+e) (1+f) := by
  have lower := delta_opposite_lower a b c d e f ha hb hc hd he hf
  have hA : 0 < pairValue a d := by unfold pairValue; positivity
  have hB : 0 < pairValue b e := by unfold pairValue; positivity
  have hC : 0 < pairValue c f := by unfold pairValue; positivity
  exact (lt_min hA (lt_min hB hC)).trans_le lower


private theorem concave_endpoint (A B C x X : ℝ) (hA : A ≤ 0)
    (hx : 0 ≤ x) (hX : x ≤ X) :
    min C (A*X^2+B*X+C) ≤ A*x^2+B*x+C := by
  by_cases h : 0 ≤ A*x+B
  · apply (min_le_left _ _).trans
    nlinarith only [mul_nonneg hx h]
  · apply (min_le_right _ _).trans
    have hX0 : 0 ≤ X := hx.trans hX
    have ht : A*(x+X)+B ≤ 0 := by
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg hA hX0, le_of_not_ge h]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hX) (neg_nonneg.mpr ht)]

private theorem pair_one_endpoint (a A b : ℝ) (ha : 0 ≤ a) (hA : a ≤ A)
    (hb : 0 ≤ b) : min (pairValue 0 b) (pairValue A b) ≤ pairValue a b := by
  have h := concave_endpoint (-b*(b+2)) ((4-2*b)*(b+2)) (8*(b+2)) a A
    (by nlinarith only [mul_nonneg hb (show 0 ≤ b+2 by linarith)]) ha hA
  have hp (t : ℝ) : pairValue t b = (-b*(b+2))*t^2+((4-2*b)*(b+2))*t+8*(b+2) := by unfold pairValue; ring
  rw [hp a,hp A,hp 0]
  simpa using h

theorem pair_box_bound (a A b B : ℝ) (ha : 0 ≤ a) (hA : a ≤ A)
    (hb : 0 ≤ b) (hB : b ≤ B) : min 16 (pairValue A B) ≤ pairValue a b := by
  have hrev : ∀ x y, pairValue x y = pairValue y x := by intro x y; unfold pairValue; ring
  have h1 := pair_one_endpoint a A b ha hA hb
  have h2 := pair_one_endpoint b B A hb hB (ha.trans hA)
  rw [hrev 0 A, hrev B A, hrev b A] at h2
  have hlo : 16 ≤ pairValue 0 b := by unfold pairValue; nlinarith
  have hhi : 16 ≤ pairValue A 0 := by unfold pairValue; nlinarith [ha.trans hA]
  have h3 : min 16 (pairValue A B) ≤ pairValue A b :=
    (le_min ((min_le_left _ _).trans hhi) (min_le_right _ _)).trans h2
  exact (le_min ((min_le_left _ _).trans hlo) h3).trans h1

def boxFloor (A B C D E F : ℝ) : ℝ :=
  min 16 (min (pairValue A D) (min (pairValue B E) (pairValue C F)))

theorem delta_anisotropic_box_lower (a b c d e f A B C D E F : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hf : 0 ≤ f)
    (hA : a ≤ A) (hB : b ≤ B) (hC : c ≤ C) (hD : d ≤ D)
    (hE : e ≤ E) (hF : f ≤ F) :
    boxFloor A B C D E F ≤ delta (1+a) (1+b) (1+c) (1+d) (1+e) (1+f) := by
  have hl := delta_opposite_lower a b c d e f ha hb hc hd he hf
  have hpa := pair_box_bound a A d D ha hA hd hD
  have hpb := pair_box_bound b B e E hb hB he hE
  have hpc := pair_box_bound c C f F hc hC hf hF
  unfold boxFloor
  apply le_trans _ hl
  apply le_min
  · apply le_trans _ hpa
    exact le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
  · apply le_min
    · apply le_trans _ hpb
      exact le_min (min_le_left _ _) ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    · apply le_trans _ hpc
      exact le_min (min_le_left _ _) ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))

theorem isolated_opposite_values (a b c d e f : ℝ) :
    delta (1+a) 1 1 (1+d) 1 1 = pairValue a d ∧
    delta 1 (1+b) 1 1 (1+e) 1 = pairValue b e ∧
    delta 1 1 (1+c) 1 1 (1+f) = pairValue c f := by
  have h1 := delta_grouped a 0 0 d 0 0
  have h2 := delta_grouped 0 b 0 0 e 0
  have h3 := delta_grouped 0 0 c 0 0 f
  norm_num [grouped] at h1 h2 h3
  constructor
  · rw [h1]; unfold pairValue; ring
  constructor
  · rw [h2]; unfold pairValue; ring
  · rw [h3]; unfold pairValue; ring

theorem anisotropic_box_iff (A B C D E F : ℝ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (he : 0 ≤ E) (hf : 0 ≤ F) :
    (∀ a b c d e f : ℝ, 0 ≤ a → a ≤ A → 0 ≤ b → b ≤ B →
      0 ≤ c → c ≤ C → 0 ≤ d → d ≤ D → 0 ≤ e → e ≤ E →
      0 ≤ f → f ≤ F → 0 < delta (1+a) (1+b) (1+c) (1+d) (1+e) (1+f)) ↔
      A*D < 4 ∧ B*E < 4 ∧ C*F < 4 := by
  constructor
  · intro H
    have hA := H A 0 0 D 0 0 ha le_rfl le_rfl hb le_rfl hc hd le_rfl le_rfl he le_rfl hf
    have hB := H 0 B 0 0 E 0 le_rfl ha hb le_rfl le_rfl hc le_rfl hd he le_rfl le_rfl hf
    have hC := H 0 0 C 0 0 F le_rfl ha le_rfl hb hc le_rfl le_rfl hd le_rfl he hf le_rfl
    have hi := isolated_opposite_values A B C D E F
    norm_num at hA hB hC
    rw [hi.1] at hA
    rw [hi.2.1] at hB
    rw [hi.2.2] at hC
    unfold pairValue at hA hB hC
    exact ⟨sub_pos.mp ((mul_pos_iff_of_pos_left (by positivity : 0 < (A+2)*(D+2))).mp hA),
      sub_pos.mp ((mul_pos_iff_of_pos_left (by positivity : 0 < (B+2)*(E+2))).mp hB),
      sub_pos.mp ((mul_pos_iff_of_pos_left (by positivity : 0 < (C+2)*(F+2))).mp hC)⟩
  · rintro ⟨h1,h2,h3⟩ a b c d e f ha' hA hb' hB hc' hC hd' hD he' hE hf' hF
    exact delta_strict_opposite a b c d e f ha' hb' hc' hd' he' hf'
      ((mul_le_mul hA hD hd' ha).trans_lt h1)
      ((mul_le_mul hB hE he' hb).trans_lt h2)
      ((mul_le_mul hC hF hf' hc).trans_lt h3)


theorem box_floor_attained (A B C D E F : ℝ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (he : 0 ≤ E) (hf : 0 ≤ F) :
    ∃ a b c d e f : ℝ, (0 ≤ a ∧ a ≤ A) ∧ (0 ≤ b ∧ b ≤ B) ∧
      (0 ≤ c ∧ c ≤ C) ∧ (0 ≤ d ∧ d ≤ D) ∧ (0 ≤ e ∧ e ≤ E) ∧
      (0 ≤ f ∧ f ≤ F) ∧
      delta (1+a) (1+b) (1+c) (1+d) (1+e) (1+f) = boxFloor A B C D E F := by
  have hz := delta_grouped 0 0 0 0 0 0
  norm_num [grouped] at hz
  have hi := isolated_opposite_values A B C D E F
  unfold boxFloor
  rcases min_choice (16 : ℝ) (min (pairValue A D) (min (pairValue B E) (pairValue C F))) with h|h
  · refine ⟨0,0,0,0,0,0,⟨le_rfl,ha⟩,⟨le_rfl,hb⟩,⟨le_rfl,hc⟩,⟨le_rfl,hd⟩,⟨le_rfl,he⟩,⟨le_rfl,hf⟩,?_⟩
    simpa [h] using hz
  · rw [h]
    rcases min_choice (pairValue A D) (min (pairValue B E) (pairValue C F)) with h'|h'
    · rw [h']
      refine ⟨A,0,0,D,0,0,⟨ha,le_rfl⟩,⟨le_rfl,hb⟩,⟨le_rfl,hc⟩,⟨hd,le_rfl⟩,⟨le_rfl,he⟩,⟨le_rfl,hf⟩,?_⟩
      simpa using hi.1
    · rw [h']
      rcases min_choice (pairValue B E) (pairValue C F) with h''|h''
      · rw [h'']
        refine ⟨0,B,0,0,E,0,⟨le_rfl,ha⟩,⟨hb,le_rfl⟩,⟨le_rfl,hc⟩,⟨le_rfl,hd⟩,⟨he,le_rfl⟩,⟨le_rfl,hf⟩,?_⟩
        simpa using hi.2.1
      · rw [h'']
        refine ⟨0,0,C,0,0,F,⟨le_rfl,ha⟩,⟨le_rfl,hb⟩,⟨hc,le_rfl⟩,⟨le_rfl,hd⟩,⟨le_rfl,he⟩,⟨hf,le_rfl⟩,?_⟩
        simpa using hi.2.2

#print axioms box_floor_attained

#print axioms pair_box_bound
#print axioms delta_anisotropic_box_lower
#print axioms isolated_opposite_values
#print axioms anisotropic_box_iff

#print axioms delta_grouped
#print axioms delta_opposite_lower
#print axioms delta_strict_opposite
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPAnisotropicGramBox
