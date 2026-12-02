/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/ThreeFace
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive icosahedral contacts bound signed line imbalance of conserved fields. -/
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.ThreeContacts
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenFace

/-! # Signed line balance in the six-line frame -/

namespace KLLChordalGap

open Finset SimpleGraph WeightedCycles
open scoped BigOperators

local notation "φ" => Real.goldenRatio
private abbrev Vec := Fin 3 → ℝ

private theorem dot_smul_l₃ (r : ℝ) (x y : Vec) : dot (r • x) y = r * dot x y := by
  rw [dot_symm₃, dot_smul_right, dot_symm₃ y]

private theorem faceSigned (v : Fin 6 → Vec) (i : Fin 6 × Bool) :
    faceSign i.2 • v i.1 = v i.1 ∨ faceSign i.2 • v i.1 = -v i.1 := by
  cases i.2 <;> simp [faceSign, *]

private theorem line_of_positive_labels (v : Fin 6 → Vec)
    (hv : ∀ i, dot (v i) (v i) = φ + 2)
    (C : Finset (Fin 6 × Bool))
    (hC : ∀ p ∈ C, ∀ q ∈ C, p ≠ q →
      dot (faceSign p.2 • v p.1) (faceSign q.2 • v q.1) = φ) :
    Set.InjOn Prod.fst (↑C : Set (Fin 6 × Bool)) := by
  rintro ⟨i,a⟩ hi ⟨j,b⟩ hj he
  change i = j at he
  subst j
  by_cases hab : a = b
  · simp [hab]
  · have hc := hC (i,a) hi (i,b) hj (by simp [hab])
    change dot (faceSign a • v i) (faceSign b • v i) = φ at hc
    cases a <;> cases b <;> simp [faceSign, dot_neg_l₃, dot_neg_r₃, hv] at hc hab <;>
      linarith [Real.goldenRatio_pos]

private theorem three_support (v : Fin 6 → Vec)
    (hv : ∀ i, dot (v i) (v i) = φ+2) (hoff : ∀ i j, i ≠ j → |dot (v i) (v j)| = φ)
    (C : Finset (Fin 6 × Bool))
    (hC : ∀ i ∈ C, ∀ j ∈ C, i ≠ j →
      dot (faceSign i.2 • v i.1) (faceSign j.2 • v j.1) = φ) :
    ∃ (B : Finset (Fin 6)) (x : Vec) (c : Fin 6 → Vec),
      (∀ i, |dot x (v i)| ≤ 1) ∧
      (∀ i ∈ C, i.1 ∈ B ∧ faceSign i.2 * dot x (v i.1) = 1) ∧
      (∀ i ∈ B, ∀ j ∈ B, dot (c i) (v j) = if i = j then 1 else 0) ∧
      (∀ j ∉ B, 1 + ∑ i ∈ B, |dot (c i) (v j)| ≤ 104 * (1 - |dot x (v j)|)) := by
  classical
  let B := C.image Prod.fst
  have hline := line_of_positive_labels v hv C hC
  have hb (j : Fin 6) : ∃ s : Bool, j ∈ B → (j,s) ∈ C := by
    by_cases hj : j ∈ B
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact ⟨i.2, fun _ => by simpa using hi⟩
    · exact ⟨false, fun h => (hj h).elim⟩
  choose σ hσ using hb
  let p (i : Fin 6) := faceSign (σ i) • v i
  have hsign (i : Fin 6) : p i = v i ∨ p i = -v i := faceSigned v (i,σ i)
  have hself (i : Fin 6) (_ : i ∈ B) : dot (p i) (p i) = φ+2 :=
    signed_self hv (hsign i)
  have hp (i : Fin 6) (hi : i ∈ B) (j : Fin 6) (hj : j ∈ B) (hij : i ≠ j) :
      dot (p i) (p j) = φ :=
    hC (i,σ i) (hσ i hi) (j,σ j) (hσ j hj) (fun h => hij (congrArg Prod.fst h))
  have hother (j : Fin 6) (hj : j ∉ B) (i : Fin 6) (hi : i ∈ B) :
      |dot (p i) (p j)| ≤ φ := by
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    rcases signed_pair hoff (hsign i) (hsign j) hij with h | h <;>
      simp [h, abs_of_pos Real.goldenRatio_pos]
  obtain ⟨x,y,hx,hout,hleft,hcoef⟩ := positive_face_support B p
    Real.goldenRatio_pos.le (by linarith : φ < φ+2) hself hp hother
  have hchange (a : Vec) (j : Fin 6) : dot a (v j) =
      faceSign (σ j) * dot a (p j) := by
    dsimp [p]
    rw [dot_smul_right, ← mul_assoc, faceSign_sq, one_mul]
  have hchangeabs (a : Vec) (j : Fin 6) : |dot a (v j)| = |dot a (p j)| := by
    rw [hchange, abs_mul, faceSign_abs, one_mul]
  have hB : (B.card : ℝ) ≤ 6 := by
    exact_mod_cast B.card_le_univ.trans_eq (Fintype.card_fin 6)
  have habs (j : Fin 6) (hj : j ∉ B) : |dot x (v j)| ≤ 7/8 := by
    rw [hchangeabs]
    apply (hout j hj).trans
    have hm : 0 ≤ (B.card : ℝ) * φ := by positivity
    have hm' := mul_le_mul_of_nonneg_right hB Real.goldenRatio_pos.le
    apply (div_le_iff₀ (by linarith only [hm] : 0 < φ + 2 - φ + (B.card : ℝ) * φ)).mpr
    linarith only [hm', Real.goldenRatio_lt_two]
  let c (j : Fin 6) := faceSign (σ j) • y j
  refine ⟨B,x,c,?_,?_,?_,?_⟩
  · intro j
    by_cases hj : j ∈ B
    · rw [hchangeabs, hx j hj, abs_one]
    · exact (habs j hj).trans (by norm_num)
  · intro i hi
    have hm : i.1 ∈ B := mem_image.mpr ⟨i,hi,rfl⟩
    have he := hline hi (hσ i.1 hm) rfl
    have hs : i.2 = σ i.1 := congrArg Prod.snd he
    refine ⟨hm,?_⟩
    rw [hs, hchange, ← mul_assoc, faceSign_sq, one_mul, hx i.1 hm]
  · intro i hi j hj
    rw [show c i = faceSign (σ i) • y i by rfl, dot_smul_l₃, hchange, hleft i hi j hj]
    by_cases he : i = j
    · subst j
      simpa only [ite_true, mul_one] using faceSign_sq (σ i)
    · simp [he]
  · intro j hj
    have hpt (i : Fin 6) (hi : i ∈ B) : |dot (c i) (v j)| ≤ 2 := by
      rw [show c i = faceSign (σ i) • y i by rfl, dot_smul_l₃, abs_mul,
        faceSign_abs, one_mul, hchangeabs]
      refine (hcoef j hj i hi).trans ?_
      rw [show φ+2-φ = 2 by ring]
      linarith only [Real.goldenRatio_lt_two]
    have hsum := sum_le_sum hpt
    simp only [sum_const, nsmul_eq_mul] at hsum
    linarith only [hsum, hB, habs j hj]

section SignedFlow

variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V}

noncomputable def threeTermLoss (projection : Fin 6 → Fin 6 → ℝ)
    (f : Fin 6 → G.Dart → ℝ) (e : G.Dart) (l : Fin 6) (b : Bool) : ℝ :=
  ∑ j, |faceSign b * projection j l| *
    (1 - f j (foldedDart e (faceSign b * projection j l)))

theorem three_signed_flow_deficit_le (hG : G.IsChordal)
    (v : Fin 6 → Fin 3 → ℝ) (hunit : ∀ i, dot (v i) (v i) = φ + 2)
    (hpair : ∀ i j, i ≠ j → |dot (v i) (v j)| = φ)
    (f : Fin 6 → G.Dart → ℝ) (hf : ∀ j e, |f j e| ≤ 1)
    (hskew : ∀ j e, f j e.symm = -f j e)
    (htri : ∀ j a b c (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c),
      f j ⟨(a,b),hab⟩ + f j ⟨(b,c),hbc⟩ - f j ⟨(a,c),hac⟩ ≤ 1)
    (e : I → G.Dart) (line : I → Fin 6) (sign : I → Bool) (mass : I → ℝ)
    (hm : ∀ i, 0 ≤ mass i)
    (hcons : ∀ x : V, ∀ a : Fin 3, ∑ i,
      mass i * faceSign (sign i) * signedIncidence (e i) x * v (line i) a = 0) :
    let projection := fun j l => dot (v j) (v l) / (2*(φ+2))
    let loss := fun i => threeTermLoss projection f (e i) (line i) (sign i)
    (∀ i k, (e i).fst = (e k).fst → (line i, sign i) ≠ (line k, sign k) →
      loss i < 1 / 36 → loss k < 1 / 36 →
      dot (faceSign (sign i) • v (line i)) (faceSign (sign k) • v (line k)) = φ) →
    (∀ j (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c), G.Adj a c →
      ∀ l, (1 / 3 : ℝ) ≤ foldedProfileLoss projection f j ⟨(a,b),hab⟩ l +
        foldedProfileLoss projection f j ⟨(b,c),hbc⟩ l) →
    (∀ j (assign : G.Dart → Fin 6) (S : StripPiece G), S.colored assign →
      (1 / 3 : ℝ) * (S.boundary.length : ℝ) ≤ (S.chords : ℝ) +
        (S.boundary.map fun d => foldedProfileLoss projection f j d (assign d)).sum) →
    φ * (∑ i, mass i) ≤ 100000 * (∑ i, mass i * loss i) := by
  classical
  let projection (j l : Fin 6) := dot (v j) (v l) / (2*(φ+2))
  let loss (i : I) := threeTermLoss projection f (e i) (line i) (sign i)
  change (∀ i k, (e i).fst = (e k).fst → (line i, sign i) ≠ (line k, sign k) →
    loss i < 1 / 36 → loss k < 1 / 36 →
    dot (faceSign (sign i) • v (line i)) (faceSign (sign k) • v (line k)) = φ) →
    _ → _ → φ * (∑ i, mass i) ≤ 100000 * (∑ i, mass i * loss i)
  intro hgood hear hstrip
  let sgn (i : I) := faceSign (sign i)
  let balance (x : V) (l : Fin 6) : ℝ := ∑ i, if line i = l then
      mass i * sgn i * signedIncidence (e i) x else 0
  let bad (i : I) := decide (¬loss i < 1 / 36)
  let C (x : V) : Finset (Fin 6 × Bool) :=
    (univ.filter fun i => (e i).fst = x ∧ bad i = false).image (fun i => (line i, sign i))
  have hC (x : V) : ∀ p ∈ C x, ∀ q ∈ C x, p ≠ q →
      dot (faceSign p.2 • v p.1) (faceSign q.2 • v q.1) = φ := by
    intro p hp q hq hpq
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hq
    have hi' := (mem_filter.mp hi).2
    have hk' := (mem_filter.mp hk).2
    exact hgood i k (hi'.1.trans hk'.1.symm) hpq
      (by simpa [bad] using hi'.2) (by simpa [bad] using hk'.2)
  choose B x c hcap hface hleft hout using fun y =>
    three_support v hunit hpair (C y) (hC y)
  have hconserve (y : V) (u : Fin 3 → ℝ) : (∑ l, dot u (v l) * balance y l) = 0 := by
    rw [show (∑ l, dot u (v l) * balance y l) =
      ∑ i, dot u (v (line i)) * (mass i * sgn i * signedIncidence (e i) y) from
        sum_line_fibers line _ _]
    simp_rw [dot, sum_mul]
    rw [sum_comm]
    calc
      _ = ∑ a : Fin 3, u a * ∑ i,
          mass i * sgn i * signedIncidence (e i) y * v (line i) a := by
        apply sum_congr rfl
        intro a _
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
      _ = _ := by simp [sgn, hcons]
  have hexpose : (∑ i, mass i * (sgn i * dot (x (e i).snd) (v (line i)))) =
      ∑ i, mass i * (sgn i * dot (x (e i).fst) (v (line i))) := by
    apply sub_eq_zero.mp
    have h0 : (∑ y, ∑ l, dot (x y) (v l) * balance y l) = 0 :=
      sum_eq_zero fun y _ => hconserve y (x y)
    simp_rw [show ∀ y, (∑ l, dot (x y) (v l) * balance y l) =
      ∑ i, dot (x y) (v (line i)) * (mass i * sgn i * signedIncidence (e i) y) from
        fun y => sum_line_fibers line _ _] at h0
    rw [sum_vertex_incidence e (fun i => mass i * sgn i)
      (fun y i => dot (x y) (v (line i)))] at h0
    simpa only [← mul_assoc] using h0
  have hbGood (i : I) (hi : bad i = false) :
      line i ∈ B (e i).fst ∧ sgn i * dot (x (e i).fst) (v (line i)) = 1 := by
    have hmem : (line i, sign i) ∈ C (e i).fst :=
      mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, rfl, hi⟩, rfl⟩
    exact hface _ _ hmem
  have hb := weighted_line_imbalance_le_of_bound (fun i => (e i).fst) (fun i => (e i).snd)
    line sgn mass bad hm (fun i => faceSign_abs (sign i)) B
    (fun y i j => dot (c y i) (v j)) (fun y l => dot (x y) (v l))
    hcap hleft 104 (by norm_num) hout hbGood hexpose (fun y i _ => hconserve y (c y i))
  change (∑ y, ∑ l, |balance y l|) ≤ (2 * (104 : ℝ)) * (∑ i, if bad i then mass i else 0) at hb
  have hnonneg (i : I) : 0 ≤ loss i := by
    apply sum_nonneg
    intro j _
    exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr ((le_abs_self _).trans (hf _ _)))
  have hbad : (∑ i, if bad i then mass i else 0) ≤ 36 * ∑ i, mass i * loss i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    cases hi : bad i
    · simp only [Bool.false_eq_true, ite_false]
      exact mul_nonneg (by norm_num) (mul_nonneg (hm i) (hnonneg i))
    · simp only [ite_true]
      have h := mul_le_mul_of_nonneg_left
        (show (1 / 36 : ℝ) ≤ loss i from by simpa [bad, not_lt] using hi) (hm i)
      linarith only [h]
  have hD : (∑ j, ∑ i, mass i * |sgn i * projection j (line i)| *
      (1 - f j (foldedDart (e i) (sgn i * projection j (line i))))) =
      ∑ i, mass i * loss i := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by
      simp only [loss, threeTermLoss, sgn, mul_sum, mul_assoc]
  have hφ := Real.goldenRatio_pos
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_lt_two
  have hφsq := Real.goldenRatio_sq
  have hden : 0 < 2 * (φ+2) := by positivity
  have hproj (j l : Fin 6) : |projection j l| =
      φ / (2*(φ+2)) + if j = l then 1 / (φ+2) else 0 := by
    rw [show projection j l = dot (v j) (v l) / (2*(φ+2)) by rfl, abs_div, abs_of_pos hden]
    by_cases h : j = l
    · subst l
      rw [hunit, abs_of_pos (by positivity : 0 < φ+2), ite_eq_left rfl]
      field_simp
    · rw [hpair j l h, ite_eq_right h, add_zero]
  have hmin (j l : Fin 6) : (1 / 6 : ℝ) ≤ |projection j l| := by
    rw [hproj]
    have hbase : (1 / 6 : ℝ) ≤ φ / (2*(φ+2)) := (le_div_iff₀ hden).mpr (by linarith)
    exact hbase.trans (le_add_of_nonneg_right (by split_ifs <;> positivity))
  have hR (l : Fin 6) : (∑ j, |projection j l|) = φ := by
    simp_rw [hproj]
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
      Nat.cast_ofNat, sum_ite_eq', mem_univ, ite_true]
    calc
      _ = (3*φ+1)/(φ+2) := by field_simp <;> ring
      _ = φ := (div_eq_iff (show φ+2 ≠ 0 by positivity)).mpr (by nlinarith only [hφsq])
  have hprojcons (j : Fin 6) (y : V) : ∑ l, projection j l * balance y l = 0 := by
    have h := hconserve y (v j)
    calc
      _ = (∑ l, dot (v j) (v l) * balance y l) / (2*(φ+2)) := by
        rw [sum_div]
        exact sum_congr rfl fun l _ => by dsimp [projection]; ring
      _ = _ := by rw [h, zero_div]
  let E := foldedProfileLoss projection f
  have hn := folded_profile_nonneg projection f hf
  have hskew' (j : Fin 6) (a b : V) (hab : G.Adj a b) :
      f j ⟨(a,b),hab⟩ = -f j ⟨(b,a),hab.symm⟩ := hskew j ⟨(b,a),hab.symm⟩
  have h := (folded_columns_mass_le hG E E hn hn (1/3) (1/3) (by norm_num)
    (by norm_num) hear hstrip f hskew' htri e line sgn mass projection hm
    (fun i => faceSign_abs (sign i)) φ hR) hprojcons
  have hErr := folded_profile_loss_le e line sgn mass projection f hm
    (fun i => faceSign_abs (sign i)) hskew (fun j d => (le_abs_self _).trans (hf j d))
    φ (1/6) (by norm_num) hmin hR
  dsimp only at h hErr
  rw [hD] at h hErr
  have hneg (i : I) : 0 ≤ mass i * loss i := mul_nonneg (hm i) (hnonneg i)
  have hD₀ : 0 ≤ ∑ i, mass i * loss i := sum_nonneg fun i _ => hneg i
  have hb' : (∑ y, ∑ l, |balance y l|) ≤ 7488 * ∑ i, mass i * loss i := by
    linarith only [hb,hbad]
  have hb₀ : 0 ≤ ∑ y, ∑ l, |balance y l| :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have hb'' := mul_le_mul_of_nonneg_right hφ2.le hb₀
  have hErr' : (φ / (1/6)) * (∑ i, mass i * loss i) ≤ 12 * ∑ i, mass i * loss i :=
    mul_le_mul_of_nonneg_right (by linarith only [hφ2]) hD₀
  let C := ∑ j, ∑ i, mass i * |sgn i * projection j (line i)| *
    foldedProfileLoss projection f j (foldedDart (e i) (sgn i * projection j (line i))) (line i)
  change (1/3 : ℝ) * (φ * ∑ i, mass i) ≤
    (3/2 : ℝ) * (φ * ∑ y, ∑ l, |balance y l|) + 3 * (C / (1/3)) + C +
      (5/2 : ℝ) * ∑ i, mass i * loss i at h
  change C ≤ _ at hErr
  have hbudget := hErr.trans hErr'
  nlinarith only [h,hbudget,hb',hb'',hD₀]

#print axioms three_signed_flow_deficit_le

private theorem profile_oriented {v : Fin 6 → Vec}
    (hv : ∀ i, dot (v i) (v i) = φ+2)
    (hoff : ∀ i j, i ≠ j → |dot (v i) (v j)| = φ)
    {D : ℝ} (hD : 0 < D) (l k : Fin 6) (s : Bool) :
    signedProfile (faceSign s • v l) (v k) =
      faceSign s * projectionSign (dot (v k) (v l) / D) := by
  have hh : dot (v l) (v k) ≠ 0 := by
    by_cases h : l = k
    · subst k
      rw [hv]
      positivity
    · have he := hoff l k h
      intro hzero
      rw [hzero, abs_zero] at he
      linarith [Real.goldenRatio_pos]
  rw [dot_symm₃ (v k)]
  cases s <;> simp only [faceSign, Bool.false_eq_true, ite_false, ite_true, one_smul, neg_smul,
    one_smul, one_mul, neg_one_mul, signedProfile, dot_neg_l₃, projectionSign,
    le_div_iff₀ hD, zero_mul]
  · by_cases h : 0 < dot (v l) (v k)
    · simp [h,h.le]
    · simp [h, not_le.mpr (lt_of_le_of_ne (le_of_not_gt h) hh)]
  · by_cases h : 0 < dot (v l) (v k)
    · norm_num [h.le, show ¬ 0 < -dot (v l) (v k) by linarith]
    · have hn := lt_of_le_of_ne (le_of_not_gt h) hh
      norm_num [not_le.mpr hn, show 0 < -dot (v l) (v k) by linarith]

private theorem term_loss_profile (v : Fin 6 → Vec)
    (hv : ∀ i, dot (v i) (v i) = φ+2)
    (hoff : ∀ i j, i ≠ j → |dot (v i) (v j)| = φ)
    (f : Fin 6 → G.Dart → ℝ) (hf : ∀ j d, |f j d| ≤ 1)
    (hskew : ∀ j d, f j d.symm = -f j d)
    (e : G.Dart) (l : Fin 6) (b : Bool) :
    let P := fun j k => dot (v j) (v k) / (2*(φ+2))
    (∑ j : Fin 6, (1 - signedProfile (faceSign b • v l) (v j) * f j e)) ≤
      6 * threeTermLoss P f e l b := by
  dsimp only
  let P := fun j k => dot (v j) (v k) / (2*(φ+2))
  have hden : 0 < 2*(φ+2) := by positivity
  have hmin (j : Fin 6) : (1/6 : ℝ) ≤ |P j l| := by
    rw [show |P j l| = |dot (v j) (v l)| / (2*(φ+2)) by
      simp [P, abs_div, abs_of_pos hden]]
    apply (le_div_iff₀ hden).mpr
    by_cases h : j = l
    · subst j
      rw [hv, abs_of_pos (by positivity : 0 < φ+2)]
      linarith [Real.one_lt_goldenRatio]
    · rw [hoff j l h]
      linarith [Real.one_lt_goldenRatio]
  rw [threeTermLoss, mul_sum]
  apply sum_le_sum
  intro j _
  have hP : P j l ≠ 0 := by
    intro hz
    have hh := hmin j
    norm_num [hz] at hh
  have hfold := foldedDart_value (f j) (hskew j) e (faceSign_abs b) hP
  rw [show dot (v j) (v l) / (2*(φ+2)) = P j l by rfl, hfold,
    ← profile_oriented hv hoff hden l j b, abs_mul, faceSign_abs b, one_mul]
  have hm := (abs_le.mp (hf j (foldedDart e (faceSign b * P j l)))).2
  rw [hfold, ← profile_oriented hv hoff hden l j b] at hm
  have hh := mul_le_mul_of_nonneg_right (hmin j) (sub_nonneg.mpr hm)
  linarith only [hh]

private theorem three_incident_loss_contradiction (v : Fin 6 → Vec)
    (hv : ∀ i, dot (v i) (v i) = φ+2)
    (hoff : ∀ i j, i ≠ j → |dot (v i) (v j)| = φ)
    (f : Fin 6 → G.Dart → ℝ) (hf : ∀ j d, |f j d| ≤ 1)
    (hskew : ∀ j d, f j d.symm = -f j d)
    (htri : ∀ x y z (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z),
      ∃ t : Vec, (∀ j, |dot (v j) t| ≤ 1) ∧
        ∀ j, f j ⟨(x,y),hxy⟩ + f j ⟨(y,z),hyz⟩ - f j ⟨(x,z),hxz⟩ = dot (v j) t)
    (e e' : G.Dart) (hends : e.fst = e'.fst) (hclique : e.snd ≠ e'.snd → G.Adj e.snd e'.snd)
    (p q : Vec) {l : Fin 6} (hp : p = v l ∨ p = -v l)
    (c : Fin 6 → ℝ) (a : ℝ) (hc : (∑ j, |c j|) ≤ 1)
    (ha : ∀ t : Vec, (∀ j, |dot (v j) t| ≤ 1) → (∑ j, c j * dot (v j) t) ≤ a)
    (hp' : a+(2-φ) ≤ ∑ j, c j * signedProfile (-p) (v j))
    (hq' : a+(2-φ) ≤ ∑ j, c j * signedProfile q (v j))
    (ha' : a = φ-1)
    (hlim : (∑ j : Fin 6, (1 - signedProfile p (v j)*f j e)) +
      (∑ j : Fin 6, (1 - signedProfile q (v j)*f j e')) < 1/3)
    (hφ : (1/3 : ℝ) < 2-φ) : False := by
  let F (d : G.Dart) := ∑ j, c j * f j d
  have hFlip (j : Fin 6) : signedProfile (-p) (v j) = -signedProfile p (v j) := by
    have hm := signed_profile_col_ne_zero hv hoff hp j
    simp only [signedProfile, dot_neg_l₃]
    by_cases h : 0 < dot p (v j)
    · rw [if_neg (by linarith), if_pos h]
    · rw [if_pos (by linarith [lt_of_le_of_ne (le_of_not_gt h) hm]), if_neg h]
      ring
  have hp₁ := (sub_le_sub_right hp' (∑ j : Fin 6, (1 - signedProfile (-p) (v j) * f j e.symm))).trans
    (profile_linear_deficit (v := v) (-p) (fun j => f j e.symm) c (fun j => hf j _) hc)
  have hq₁ := (sub_le_sub_right hq' (∑ j : Fin 6, (1 - signedProfile q (v j) * f j e'))).trans
    (profile_linear_deficit (v := v) q (fun j => f j e') c (fun j => hf j _) hc)
  simp only [hFlip, hskew, neg_mul_neg] at hp₁
  have hple : a+(2-φ) - (∑ j : Fin 6, (1 - signedProfile p (v j)*f j e)) ≤ F e.symm := by
    simpa only [F,hskew] using hp₁
  clear hp₁
  change a+(2-φ) - (∑ j : Fin 6, (1 - signedProfile q (v j)*f j e')) ≤ F e' at hq₁
  by_cases he : e.snd = e'.snd
  · have hd : e = e' := Dart.ext _ _ (Prod.ext hends he)
    subst e'
    have hh : F e.symm = -F e := by simp [F,hskew,← sum_neg_distrib]
    linarith only [hple,hq₁,hh,hlim,hφ,ha']
  · let d : G.Dart := ⟨(e.snd,e'.snd),hclique he⟩
    have hbound : F d ≤ 1 := by
      apply (le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans _)
      exact (sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hf j d)).trans hc
    obtain ⟨t,ht,ht'⟩ := htri e.snd e.fst e'.snd e.adj.symm (hends ▸ e'.adj) (hclique he)
    have hcurl : F e.symm + F e' - F d ≤ a := by
      have hym (j : Fin 6) : f j e.symm + f j e' - f j d = dot (v j) t := by
        have ha : e.symm = ⟨(e.snd,e.fst),e.adj.symm⟩ :=
          Dart.ext _ _ (Prod.ext rfl rfl)
        have hb : e' = ⟨(e.fst,e'.snd),hends ▸ e'.adj⟩ :=
          Dart.ext _ _ (Prod.ext hends.symm rfl)
        rw [ha, hb]
        exact ht' j
      simp only [F, ← sum_sub_distrib, ← sum_add_distrib, ← mul_sub, ← mul_add, hym]
      exact ha t ht
    linarith only [hple,hq₁,hbound,hcurl,hlim,hφ,ha']

/-- Two outgoing contacts with small scalar losses at one simplicial corner have
positive pairing unless their signed labels coincide. -/
theorem three_outgoing_contact (v : Fin 6 → Vec)
    (hv : ∀ i, dot (v i) (v i) = φ+2)
    (hoff : ∀ i j, i ≠ j → |dot (v i) (v j)| = φ)
    (hframe : ∀ x : Vec, (∑ j, dot x (v j) • v j) = (2*(φ+2)) • x)
    (f : Fin 6 → G.Dart → ℝ) (hf : ∀ j d, |f j d| ≤ 1)
    (hskew : ∀ j d, f j d.symm = -f j d)
    (htri : ∀ x y z (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z),
      ∃ t : Vec, (∀ j, |dot (v j) t| ≤ 1) ∧
        ∀ j, f j ⟨(x,y),hxy⟩ + f j ⟨(y,z),hyz⟩ - f j ⟨(x,z),hxz⟩ = dot (v j) t)
    (e e' : G.Dart) (hends : e.fst = e'.fst) (hclique : e.snd ≠ e'.snd → G.Adj e.snd e'.snd)
    (l k : Fin 6) (b b' : Bool) (hne : (l,b) ≠ (k,b')) :
    let P := fun j k => dot (v j) (v k) / (2*(φ+2))
    threeTermLoss P f e l b < 1/36 → threeTermLoss P f e' k b' < 1/36 →
      dot (faceSign b • v l) (faceSign b' • v k) = φ := by
  classical
  dsimp only
  intro hL hL'
  let p := faceSign b • v l
  let q := faceSign b' • v k
  let E (r : Vec) (d : G.Dart) := ∑ j : Fin 6, (1 - signedProfile r (v j) * f j d)
  have hp : p = v l ∨ p = -v l := faceSigned v (l,b)
  have hq : q = v k ∨ q = -v k := faceSigned v (k,b')
  have hneg : -p = v l ∨ -p = -v l := by
    rcases hp with h | h
    · exact Or.inr (congrArg Neg.neg h)
    · exact Or.inl (by rw [h, neg_neg])
  have hlim : E p e + E q e' < 1/3 := by
    have h := term_loss_profile v hv hoff f hf hskew e l b
    have h' := term_loss_profile v hv hoff f hf hskew e' k b'
    change E p e ≤ _ at h
    change E q e' ≤ _ at h'
    linarith only [h,h',hL,hL']
  have hφ : (1/3 : ℝ) < 2-φ := by
    have h1 := Real.one_lt_goldenRatio
    have h2 := Real.goldenRatio_sq
    by_contra! h
    nlinarith only [h1,h2,h,mul_nonneg (show 0 ≤ φ-5/3 by linarith) (show 0 ≤ φ by linarith)]
  have hcases : p = -q ∨ dot p q = φ ∨ dot p q = -φ := by
    by_cases h : l = k
    · subst k
      left
      have hb : b ≠ b' := fun hh => hne (by simp [hh])
      dsimp [p,q]
      cases b <;> cases b' <;> simp [faceSign] at hb ⊢
    · exact Or.inr (signed_pair hoff hp hq h)
  rcases hcases with hanti | hpos | hnegpair
  · have hcompat : -p = q := by rw [hanti,neg_neg]
    have hcomp : ∃ m, l ≠ m ∧ ∃ w, (w = v m ∨ w = -v m) ∧ dot (-p) w = φ := by
      obtain ⟨m,hm⟩ := exists_ne l
      refine ⟨m,hm.symm,?_⟩
      rcases signed_pair hoff hneg (Or.inl (rfl : v m = v m)) hm.symm with h | h
      · exact ⟨v m,Or.inl rfl,h⟩
      · exact ⟨-v m,Or.inr rfl,by rw [dot_neg_r₃,h,neg_neg]⟩
    obtain ⟨m,hm,w,hw,hmw⟩ := hcomp
    obtain ⟨c,a,hc,ha,hp',_,haeq⟩ := strip_form_coefficients v hv hoff hframe hm hneg hw
    have hq' := hcompat ▸ hp'
    have ha' := haeq hmw
    clear hanti
    have conclusion : False := by
      exact three_incident_loss_contradiction v hv hoff f hf hskew htri e e' hends hclique
        p q hp c a hc ha hp' hq' ha' hlim hφ
    exact conclusion.elim
  · exact hpos
  · have hk' : l ≠ k := by
      intro he
      subst k
      have hb : b ≠ b' := fun hh => hne (by simp [hh])
      dsimp [p,q] at hnegpair
      cases b <;> cases b' <;> simp [faceSign, dot_neg_l₃, dot_neg_r₃, hv] at hb hnegpair
    have hnpq : dot (-p) q = φ := by rw [dot_neg_l₃,hnegpair,neg_neg]
    obtain ⟨c,a,hc,ha,hp',hq',haeq⟩ := strip_form_coefficients v hv hoff hframe hk' hneg hq
    exact (three_incident_loss_contradiction v hv hoff f hf hskew htri e e' hends hclique
        p q hp c a hc ha hp' hq' (haeq hnpq) hlim hφ).elim

end SignedFlow

end KLLChordalGap
