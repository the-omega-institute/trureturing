/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/SevenFace
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positively paired seven-dimensional frame faces control signed line imbalance. -/
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.FrameContacts
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.WeightedCycles

/-! A positive frame face and its coordinate functionals control outside terms. -/

namespace KLLChordalGap

open Finset
open scoped BigOperators

private theorem dot_sub_left_7 (x y w : Fin 7 → ℝ) :
    dot (x - y) w = dot x w - dot y w := by
  simp only [dot, Pi.sub_apply, sub_mul, sum_sub_distrib]

private theorem dot_sum_left_7 {I : Type*} (B : Finset I) (x : I → Fin 7 → ℝ)
    (w : Fin 7 → ℝ) : dot (∑ i ∈ B, x i) w = ∑ i ∈ B, dot (x i) w := by
  rw [dot_symm, dot_sum_right]
  exact sum_congr rfl fun i _ => dot_symm _ _

private theorem dot_smul_left_7 (r : ℝ) (v w : Fin 7 → ℝ) :
    dot (r • v) w = r * dot v w := by
  rw [dot_symm, dot_smul_right, dot_symm w v]

/-- The coordinate functionals of a positively paired face have a weighted
outside bound. An outside unit vector pairs with the face in both signs. -/
theorem seven_positive_face_coordinates {I : Type*} [DecidableEq I]
    (B : Finset I) (p : I → Fin 7 → ℝ)
    (hgram : ∀ i ∈ B, ∀ j ∈ B,
      dot (p i) (p j) = if i = j then 1 else (1 / 3 : ℝ)) :
    ∃ x : Fin 7 → ℝ, ∃ c : I → Fin 7 → ℝ,
      (∀ i ∈ B, dot x (p i) = 1) ∧
      (∀ i ∈ B, ∀ j ∈ B, dot (c i) (p j) = if i = j then 1 else 0) ∧
      ∀ w : Fin 7 → ℝ, dot w w = 1 →
        (∀ i ∈ B, dot (p i) w = 1 / 3 ∨ dot (p i) w = -(1 / 3)) →
        (∃ i ∈ B, dot (p i) w = 1 / 3) →
        (∃ i ∈ B, dot (p i) w = -(1 / 3)) →
        |dot x w| ≤ 1 ∧ 1 + ∑ i ∈ B, |dot (c i) w| ≤ 6 * (1 - |dot x w|) := by
  classical
  let m : ℝ := B.card
  let den : ℝ := m + 2
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hden : 0 < den := by dsimp [den]; linarith only [hm]
  let x : Fin 7 → ℝ := (3 / den) • (∑ i ∈ B, p i)
  let c (i : I) : Fin 7 → ℝ := (3 / 2 : ℝ) • p i - (1 / 2 : ℝ) • x
  have hxs (w : Fin 7 → ℝ) : dot x w = (∑ i ∈ B, 3 * dot (p i) w) / den := by
    rw [show x = (3 / den) • (∑ i ∈ B, p i) from rfl,
      dot_smul_left_7, dot_sum_left_7, ← mul_sum]
    ring
  have hcoord (i : I) (w : Fin 7 → ℝ) : dot (c i) w =
      (3 * dot (p i) w - dot x w) / 2 := by
    dsimp only [c]
    rw [dot_sub_left_7, dot_smul_left_7, dot_smul_left_7]
    ring
  have hxi (i : I) (hi : i ∈ B) : dot x (p i) = 1 := by
    rw [hxs]
    have hcol : (∑ j ∈ B, 3 * dot (p j) (p i)) = den := by
      calc
        _ = ∑ j ∈ B, (1 + if j = i then (2 : ℝ) else 0) := by
          exact sum_congr rfl fun j hj => by rw [hgram j hj i hi]; split_ifs <;> norm_num
        _ = den := by simp [sum_add_distrib, hi, den, m]
    rw [hcol, div_self hden.ne']
  have hci (i : I) (hi : i ∈ B) (j : I) (hj : j ∈ B) :
      dot (c i) (p j) = if i = j then 1 else 0 := by
    rw [hcoord, hxi j hj, hgram i hi j hj]
    split_ifs <;> norm_num
  have hlin : LinearIndependent ℝ (fun i : B => p i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hj := congrArg (dot (c j)) hg
    have hsum (F : B → Fin 7 → ℝ) : dot (c j) (∑ i, F i) = ∑ i, dot (c j) (F i) :=
      dot_sum_right _ _ _
    rw [hsum] at hj
    simp only [dot_smul_right] at hj
    have hsum' : (∑ i : B, g i * dot (c j) (p i)) = g j := by
      calc
        _ = ∑ i : B, if j = i then g i else 0 := by
          apply sum_congr rfl
          intro i _
          rw [hci j j.property i i.property]
          by_cases h : j = i
          · simp [h]
          · have h' : (j : I) ≠ (i : I) := fun h' => h (Subtype.ext h')
            simp [h, h']
        _ = _ := by simp
    rw [hsum'] at hj
    simpa [dot] using hj
  have hcard : B.card ≤ 7 := by
    simpa using hlin.fintype_card_le_finrank
  refine ⟨x, c, hxi, hci, ?_⟩
  intro w hw hsign hpos hneg
  let s (i : I) := 3 * dot (p i) w
  let z := ∑ i ∈ B, s i
  have hs (i : I) (hi : i ∈ B) : s i = 1 ∨ s i = -1 := by
    rcases hsign i hi with h | h <;> simp [s, h]
  have hxs' : dot x w = z / den := hxs w
  have hz : |z| ≤ m - 2 := by
    obtain ⟨i, hi, hpi⟩ := hpos
    obtain ⟨j, hj, hnj⟩ := hneg
    have hup : z ≤ m - 2 := by
      rw [show z = s j + ∑ k ∈ B.erase j, s k from (add_sum_erase B s hj).symm]
      have hsum : (∑ k ∈ B.erase j, s k) ≤ (B.erase j).card := by
        calc
          _ ≤ ∑ k ∈ B.erase j, (1 : ℝ) :=
            sum_le_sum fun k hk => by rcases hs k (mem_of_mem_erase hk) with h | h <;> linarith
          _ = _ := by simp
      have hcard' : ((B.erase j).card : ℝ) = m - 1 := by
        have hB : 1 ≤ B.card := Finset.card_pos.mpr ⟨j, hj⟩
        simp only [card_erase_of_mem hj, Nat.cast_sub hB, Nat.cast_one, m]
      rw [hcard'] at hsum
      have hj' : s j = -1 := by dsimp [s]; rw [hnj]; norm_num
      linarith only [hsum, hj']
    have hlo : -(m - 2) ≤ z := by
      rw [show z = s i + ∑ k ∈ B.erase i, s k from (add_sum_erase B s hi).symm]
      have hsum : -((B.erase i).card : ℝ) ≤ ∑ k ∈ B.erase i, s k := by
        calc
          _ = ∑ _ ∈ B.erase i, (-1 : ℝ) := by simp
          _ ≤ _ := sum_le_sum fun k hk => by
            rcases hs k (mem_of_mem_erase hk) with h | h <;> linarith
      have hcard' : ((B.erase i).card : ℝ) = m - 1 := by
        have hB : 1 ≤ B.card := Finset.card_pos.mpr ⟨i, hi⟩
        simp only [card_erase_of_mem hi, Nat.cast_sub hB, Nat.cast_one, m]
      rw [hcard'] at hsum
      have hi' : s i = 1 := by dsimp [s]; rw [hpi]; norm_num
      linarith only [hsum, hi']
    exact abs_le.mpr ⟨hlo,hup⟩
  have hu : |dot x w| ≤ 1 := by
    rw [hxs', abs_div, abs_of_pos hden, div_le_one₀ hden]
    dsimp only [den]
    linarith only [hz]
  have hcabs (i : I) (hi : i ∈ B) :
      |dot (c i) w| = (1 - s i * dot x w) / 2 := by
    have hx := abs_le.mp hu
    rw [hcoord]
    change |(s i - dot x w) / 2| = _
    rcases hs i hi with h | h
    · rw [h, one_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hx.2) (by norm_num))]
    · rw [h, neg_one_mul, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (by linarith only [hx.1]) (by norm_num))]
      ring
  have hcNorm : (∑ i ∈ B, |dot (c i) w|) = (m - z * (z / den)) / 2 := by
    rw [sum_congr rfl hcabs, ← sum_div, sum_sub_distrib, ← sum_mul, hxs']
    simp [m, z]
  have hSumC : (∑ i ∈ B, dot (c i) w) = dot x w := by
    simp_rw [hcoord]
    change (∑ i ∈ B, (s i - dot x w) / 2) = _
    rw [← sum_div, sum_sub_distrib, hxs']
    simp only [sum_const, nsmul_eq_mul]
    change (z - m * (z / den)) / 2 = z / den
    field_simp
    dsimp [den]
    ring
  let y : Fin 7 → ℝ := ∑ i ∈ B, dot (c i) w • p i
  have hy (j : I) (hj : j ∈ B) : dot y (p j) = dot w (p j) := by
    dsimp only [y]
    rw [dot_sum_left_7]
    calc
      _ = ∑ i ∈ B, ((1 / 3 : ℝ) * dot (c i) w +
          if i = j then (2 / 3 : ℝ) * dot (c i) w else 0) := by
        apply sum_congr rfl
        intro i hi
        rw [dot_smul_left_7, hgram i hi j hj]
        split_ifs <;> ring
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, hSumC, sum_ite_eq', ite_eq_left hj,
          hcoord, dot_symm w (p j)]
        ring
  have hcardEdge : B.card = 7 → z ^ 2 = 9 := by
    intro hseven
    have hfin : Fintype.card B = Module.finrank ℝ (Fin 7 → ℝ) := by simpa using hseven
    let basis := basisOfLinearIndependentOfCardEqFinrank' (fun i : B => p i) hlin hfin
    have hwy : dot w w = dot y w := by
      have hrepr : (∑ i, basis.repr w i • p i) = w := by
        simpa only [basis, coe_basisOfLinearIndependentOfCardEqFinrank'] using basis.sum_repr w
      have hw' (v : Fin 7 → ℝ) :
          dot v w = ∑ i : B, basis.repr w i * dot v (p i) := by
        calc
          _ = dot v (∑ i : B, basis.repr w i • p i) := congrArg (dot v) hrepr.symm
          _ = _ := by
            rw [dot_sum_right]
            exact sum_congr rfl fun i _ => dot_smul_right ..
      rw [hw', hw']
      exact sum_congr rfl fun i _ => by rw [hy i i.property]
    have hnorm : dot y w = (m - z * (z / den)) / 6 := by
      dsimp only [y]
      rw [dot_sum_left_7]
      calc
        _ = ∑ i ∈ B, (1 - s i * dot x w) / 6 := by
          apply sum_congr rfl
          intro i hi
          rw [dot_smul_left_7, hcoord]
          have hsd : dot (p i) w = s i / 3 := by dsimp [s]; ring
          rw [hsd]
          rcases hs i hi with h | h <;> simp [h] <;> ring
        _ = _ := by
          rw [← sum_div, sum_sub_distrib, ← sum_mul, hxs']
          simp [z, m]
    have hmseven : m = 7 := by simp [m, hseven]
    have hdennine : den = 9 := by dsimp [den]; norm_num [hmseven]
    rw [hw, hnorm, hmseven, hdennine] at hwy
    nlinarith only [hwy]
  have htarget : den + |z| ≤ 12 := by
    by_cases hseven : B.card = 7
    · have hzs := hcardEdge hseven
      have hza : |z| = 3 := by
        have hzpos := abs_nonneg z
        nlinarith only [hzs, sq_abs z, hzpos]
      norm_num [den, m, hseven, hza]
    · have hsmall : (B.card : ℝ) ≤ 6 := by exact_mod_cast (show B.card ≤ 6 by omega)
      change m ≤ 6 at hsmall
      dsimp only [den]
      linarith only [hz, hsmall]
  refine ⟨hu, ?_⟩
  rw [hcNorm, hxs', abs_div, abs_of_pos hden]
  have hzden : 0 ≤ den - |z| := by dsimp only [den]; linarith only [hz]
  have hp := mul_le_mul_of_nonneg_left htarget hzden
  have hsq : |z| * |z| = z * z := by simpa only [pow_two] using sq_abs z
  have hp' : (den - |z|) * (den + |z|) ≤ (den - |z|) * 12 := hp
  have hn : den * den - z * z ≤ 12 * (den - |z|) := by nlinarith only [hp', hsq]
  apply (mul_le_mul_iff_right₀ (show 0 < 2 * den by positivity)).mp
  calc
    _ = den * den - z * z := by
      field_simp
      dsimp only [den]
      ring
    _ ≤ 12 * (den - |z|) := hn
    _ = _ := by field_simp; ring

#print axioms seven_positive_face_coordinates

def faceSign (b : Bool) : ℝ := if b then -1 else 1

theorem faceSign_sq (b : Bool) : faceSign b * faceSign b = 1 := by
  cases b <;> norm_num [faceSign]

theorem faceSign_abs (b : Bool) : |faceSign b| = 1 := by
  cases b <;> norm_num [faceSign]

/-- Any positively paired set of signed frame labels extends to a face
whose supporting functional and coordinate rows satisfy the outside bound. -/
theorem seven_enlarge_positive_face {L : Type*} [Fintype L] [DecidableEq L]
    (v : L → Fin 7 → ℝ) (hunit : ∀ l, dot (v l) (v l) = 1)
    (hpair : ∀ i j, i ≠ j → |dot (v i) (v j)| = 1 / 3)
    (C : Finset (L × Bool))
    (hC : ∀ i ∈ C, ∀ j ∈ C, i ≠ j →
      dot (faceSign i.2 • v i.1) (faceSign j.2 • v j.1) = 1 / 3) :
    ∃ (B : Finset L) (x : Fin 7 → ℝ) (c : L → Fin 7 → ℝ),
      (∀ i, |dot x (v i)| ≤ 1) ∧
      (∀ i ∈ C, i.1 ∈ B ∧ faceSign i.2 * dot x (v i.1) = 1) ∧
      (∀ i ∈ B, ∀ j ∈ B, dot (c i) (v j) = if i = j then 1 else 0) ∧
      (∀ j ∉ B, 1 + ∑ i ∈ B, |dot (c i) (v j)| ≤ 6 * (1 - |dot x (v j)|)) := by
  classical
  let p (i : L × Bool) := faceSign i.2 • v i.1
  let positive (S : Finset (L × Bool)) := ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    dot (p i) (p j) = (1 / 3 : ℝ)
  let choices := univ.filter fun S : Finset (L × Bool) => C ⊆ S ∧ positive S
  have hchoices : choices.Nonempty :=
    ⟨C, mem_filter.mpr ⟨mem_univ _, Subset.rfl, hC⟩⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image choices Finset.card hchoices
  obtain ⟨hCS, hSP⟩ := (mem_filter.mp hS).2
  have hmaximal {d : L × Bool} (hd : d ∉ S) (hpos : positive (insert d S)) : False := by
    have hm : insert d S ∈ choices := mem_filter.mpr ⟨mem_univ _, hCS.trans (subset_insert ..), hpos⟩
    have hle := hmax (insert d S) hm
    rw [card_insert_of_notMem hd] at hle
    omega
  have hpunit (i : L × Bool) : dot (p i) (p i) = 1 := by
    unfold p
    rw [dot_smul_left_7, dot_smul_right, hunit i.1, mul_one, faceSign_sq]
  have hline (i : L × Bool) (hi : i ∈ S) (j : L × Bool) (hj : j ∈ S)
      (h : i.1 = j.1) : i = j := by
    obtain ⟨i, bi⟩ := i
    obtain ⟨j, bj⟩ := j
    dsimp only at h
    subst j
    cases bi <;> cases bj
    · rfl
    · have hbad := hSP _ hi _ hj (by simp)
      simp only [p, dot_smul_left_7, dot_smul_right, hunit] at hbad
      norm_num [faceSign] at hbad
    · have hbad := hSP _ hi _ hj (by simp)
      simp only [p, dot_smul_left_7, dot_smul_right, hunit] at hbad
      norm_num [faceSign] at hbad
    · rfl
  let B := S.image Prod.fst
  let orient (i : L) := (i, if (i, false) ∈ S then false else true)
  have horient (i : L) (hi : i ∈ B) : orient i ∈ S := by
    obtain ⟨⟨j,b⟩, hj, he⟩ := mem_image.mp hi
    change j = i at he
    subst j
    unfold orient
    split_ifs with h
    · exact h
    · cases b
      · exact (h hj).elim
      · exact hj
  have horient_key (i : L × Bool) (hi : i ∈ S) : orient i.1 = i :=
    hline _ (horient i.1 (mem_image_of_mem Prod.fst hi)) _ hi rfl
  have hgram (i : L) (hi : i ∈ B) (j : L) (hj : j ∈ B) :
      dot (p (orient i)) (p (orient j)) = if i = j then 1 else 1 / 3 := by
    by_cases h : i = j
    · subst j
      simp [hpunit]
    · rw [ite_eq_right h]
      exact hSP _ (horient i hi) _ (horient j hj) (fun he => h (congrArg Prod.fst he))
  obtain ⟨x, c', hx, hc, hout⟩ := seven_positive_face_coordinates B (fun i => p (orient i)) hgram
  let c (i : L) := faceSign (orient i).2 • c' i
  have hvalue (i : L) (w : Fin 7 → ℝ) : dot w (p (orient i)) =
      faceSign (orient i).2 * dot w (v i) := dot_smul_right _ _ _
  have hcval (i j : L) : dot (c i) (v j) = faceSign (orient i).2 * dot (c' i) (v j) :=
    dot_smul_left_7 _ _ _
  have habs (i j : L) : |dot (c i) (v j)| = |dot (c' i) (v j)| := by
    rw [hcval, abs_mul, faceSign_abs, one_mul]
  have hci (i : L) (hi : i ∈ B) (j : L) (hj : j ∈ B) :
      dot (c i) (v j) = if i = j then 1 else 0 := by
    have h := hc i hi j hj
    rw [hvalue] at h
    rw [hcval]
    by_cases he : i = j
    · subst j
      exact h
    · rw [ite_eq_right he] at h ⊢
      have hj0 : faceSign (orient j).2 ≠ 0 := by
        intro hz
        have hh := faceSign_sq (orient j).2
        rw [hz] at hh
        norm_num at hh
      rw [(mul_eq_zero.mp h).resolve_left hj0, mul_zero]
  have hsigned (j : L) (hj : j ∉ B) (i : L) (hi : i ∈ B) :
      dot (p (orient i)) (v j) = 1 / 3 ∨ dot (p (orient i)) (v j) = -(1 / 3) := by
    have hne : i ≠ j := by intro he; exact hj (he ▸ hi)
    have hab := hpair i j hne
    have hab' : |dot (p (orient i)) (v j)| = 1 / 3 := by
      rw [show p (orient i) = faceSign (orient i).2 • v i from rfl,
        dot_smul_left_7, abs_mul, faceSign_abs, one_mul, hab]
    by_cases hsg : 0 ≤ dot (p (orient i)) (v j)
    · exact Or.inl (by simpa only [abs_of_nonneg hsg] using hab')
    · exact Or.inr (by rw [abs_of_neg (lt_of_not_ge hsg)] at hab'; linarith only [hab'])
  have hno_add (j : L) (hj : j ∉ B) (b : Bool)
      (hp : ∀ i ∈ B, dot (p (orient i)) (p (j,b)) = 1 / 3) : False := by
    have hjb : (j,b) ∉ S := fun h => hj (mem_image_of_mem Prod.fst h)
    apply hmaximal hjb
    intro i hi k hk hik
    rcases mem_insert.mp hi with hi | hi <;> rcases mem_insert.mp hk with hk | hk
    · exact (hik (hi.trans hk.symm)).elim
    · subst i
      rw [dot_symm, ← horient_key k hk]
      exact hp k.1 (mem_image_of_mem Prod.fst hk)
    · subst k
      rw [← horient_key i hi]
      exact hp i.1 (mem_image_of_mem Prod.fst hi)
    · exact hSP i hi k hk hik
  have hout' (j : L) (hj : j ∉ B) :
      |dot x (v j)| ≤ 1 ∧
        1 + ∑ i ∈ B, |dot (c i) (v j)| ≤ 6 * (1 - |dot x (v j)|) := by
    have hp : ∃ i ∈ B, dot (p (orient i)) (v j) = 1 / 3 := by
      by_contra! hn
      apply hno_add j hj true
      intro i hi
      have hh := (hsigned j hj i hi).resolve_left (hn i hi)
      change dot (p (orient i)) (faceSign true • v j) = _
      rw [dot_smul_right, hh]
      norm_num [faceSign]
    have hn : ∃ i ∈ B, dot (p (orient i)) (v j) = -(1 / 3) := by
      by_contra! hp
      apply hno_add j hj false
      intro i hi
      have hh := (hsigned j hj i hi).resolve_right (hp i hi)
      change dot (p (orient i)) (faceSign false • v j) = _
      rw [dot_smul_right, hh]
      norm_num [faceSign]
    have h := hout (v j) (hunit j) (hsigned j hj) hp hn
    simpa only [habs] using h
  refine ⟨B, x, c, ?_, ?_, hci, fun j hj => (hout' j hj).2⟩
  · intro j
    by_cases hj : j ∈ B
    · have h := hx j hj
      rw [hvalue] at h
      have h' := congrArg abs h
      simpa only [abs_mul, faceSign_abs, one_mul, abs_one] using h'.le
    · exact (hout' j hj).1
  · intro i hi
    have hi' := hCS hi
    have hm : i.1 ∈ B := mem_image_of_mem Prod.fst hi'
    refine ⟨hm, ?_⟩
    have h := hx i.1 hm
    rw [horient_key i hi'] at h
    change dot x (faceSign i.2 • v i.1) = 1 at h
    rwa [dot_smul_right] at h

#print axioms seven_enlarge_positive_face

section SevenSignedFlow

open SimpleGraph WeightedCycles

variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V}

/-- The unweighted edge loss is its projection-weighted scalar deficit. -/
noncomputable def sevenTermLoss (projection : Fin 28 → Fin 28 → ℝ)
    (f : Fin 28 → G.Dart → ℝ) (e : G.Dart) (l : Fin 28) (b : Bool) : ℝ :=
  ∑ j, |faceSign b * projection j l| *
    (1 - f j (foldedDart e (faceSign b * projection j l)))

theorem sum_line_fibers {J : Type*} [Fintype J] [DecidableEq J]
    (line : I → J) (w : I → ℝ) (F : J → ℝ) :
    (∑ j, F j * ∑ i, if line i = j then w i else 0) =
      ∑ i, F (line i) * w i := by
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]

theorem sum_vertex_incidence [DecidableEq I]
    (e : I → G.Dart) (w : I → ℝ) (F : V → I → ℝ) :
    (∑ v, ∑ i, F v i * (w i * signedIncidence (e i) v)) =
      (∑ i, w i * F (e i).snd i) - ∑ i, w i * F (e i).fst i := by
  rw [sum_comm, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by
    simp only [signedIncidence, mul_sub, sum_sub_distrib]
    simp_rw [mul_ite, mul_zero, mul_one]
    simp only [sum_ite_eq, mem_univ, ite_true]
    ring

/-- The scalar track estimates for the seven-dimensional frame apply to
every conserved field of positively weighted signed frame labels. -/
theorem seven_signed_flow_deficit_le (hG : G.IsChordal)
    (v : Fin 28 → Fin 7 → ℝ) (hunit : ∀ i, dot (v i) (v i) = 1)
    (hpair : ∀ i j, i ≠ j → |dot (v i) (v j)| = 1 / 3)
    (f : Fin 28 → G.Dart → ℝ) (hf : ∀ j e, |f j e| ≤ 1)
    (hskew : ∀ j e, f j e.symm = -f j e)
    (htri : ∀ j a b c (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c),
      f j ⟨(a,b),hab⟩ + f j ⟨(b,c),hbc⟩ - f j ⟨(a,c),hac⟩ ≤ 1)
    (e : I → G.Dart) (line : I → Fin 28) (sign : I → Bool) (mass : I → ℝ)
    (hm : ∀ i, 0 ≤ mass i)
    (hcons : ∀ x : V, ∀ a : Fin 7, ∑ i,
      mass i * faceSign (sign i) * signedIncidence (e i) x * v (line i) a = 0) :
    let projection := fun j l => dot (v j) (v l) / 4
    let loss := fun i => sevenTermLoss projection f (e i) (line i) (sign i)
    (∀ i k, (e i).fst = (e k).fst → (line i, sign i) ≠ (line k, sign k) →
      loss i < 1 / 3 → loss k < 1 / 3 →
      dot (faceSign (sign i) • v (line i)) (faceSign (sign k) • v (line k)) = 1 / 3) →
    (∀ j (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c), G.Adj a c →
      ∀ l, 18 ≤ foldedProfileLoss projection f j ⟨(a,b),hab⟩ l +
        foldedProfileLoss projection f j ⟨(b,c),hbc⟩ l) →
    (∀ j (assign : G.Dart → Fin 28) (S : StripPiece G), S.colored assign →
      (1 / 2 : ℝ) * (S.boundary.length : ℝ) ≤ (S.chords : ℝ) +
        (S.boundary.map fun d => foldedProfileLoss projection f j d (assign d)).sum / 4) →
    (5 / 2 : ℝ) * (∑ i, mass i) ≤ 300 * (∑ i, mass i * loss i) := by
  classical
  let projection (j l : Fin 28) := dot (v j) (v l) / 4
  let loss (i : I) := sevenTermLoss projection f (e i) (line i) (sign i)
  change (∀ i k, (e i).fst = (e k).fst → (line i, sign i) ≠ (line k, sign k) →
    loss i < 1 / 3 → loss k < 1 / 3 →
    dot (faceSign (sign i) • v (line i)) (faceSign (sign k) • v (line k)) = 1 / 3) →
    _ → _ → (5 / 2 : ℝ) * (∑ i, mass i) ≤ 300 * (∑ i, mass i * loss i)
  intro hgood hear hstrip
  let sgn (i : I) := faceSign (sign i)
  let balance (x : V) (l : Fin 28) : ℝ := ∑ i, if line i = l then
      mass i * sgn i * signedIncidence (e i) x else 0
  let bad (i : I) := decide (¬loss i < 1 / 3)
  let C (x : V) : Finset (Fin 28 × Bool) :=
    (univ.filter fun i => (e i).fst = x ∧ bad i = false).image (fun i => (line i, sign i))
  have hC (x : V) : ∀ p ∈ C x, ∀ q ∈ C x, p ≠ q →
      dot (faceSign p.2 • v p.1) (faceSign q.2 • v q.1) = 1 / 3 := by
    intro p hp q hq hpq
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hq
    have hi' := (mem_filter.mp hi).2
    have hk' := (mem_filter.mp hk).2
    exact hgood i k (hi'.1.trans hk'.1.symm) hpq
      (by simpa [bad] using hi'.2) (by simpa [bad] using hk'.2)
  choose B x c hcap hface hleft hout using fun y =>
    seven_enlarge_positive_face v hunit hpair (C y) (hC y)
  have hconserve (y : V) (u : Fin 7 → ℝ) : (∑ l, dot u (v l) * balance y l) = 0 := by
    rw [show (∑ l, dot u (v l) * balance y l) =
      ∑ i, dot u (v (line i)) * (mass i * sgn i * signedIncidence (e i) y) from
        sum_line_fibers line _ _]
    simp_rw [dot, sum_mul]
    rw [sum_comm]
    calc
      _ = ∑ a : Fin 7, u a * ∑ i,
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
  have hb := weighted_line_imbalance_le (fun i => (e i).fst) (fun i => (e i).snd)
    line sgn mass bad hm (fun i => faceSign_abs (sign i)) B
    (fun y i j => dot (c y i) (v j)) (fun y l => dot (x y) (v l))
    hcap hleft hout hbGood hexpose (fun y i _ => hconserve y (c y i))
  change (∑ y, ∑ l, |balance y l|) ≤ 12 * (∑ i, if bad i then mass i else 0) at hb
  have hnonneg (i : I) : 0 ≤ loss i := by
    apply sum_nonneg
    intro j _
    exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr ((le_abs_self _).trans (hf _ _)))
  have hbad : (∑ i, if bad i then mass i else 0) ≤ 3 * ∑ i, mass i * loss i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    cases hi : bad i
    · simp only [Bool.false_eq_true, ite_false]
      exact mul_nonneg (by norm_num) (mul_nonneg (hm i) (hnonneg i))
    · simp only [ite_true]
      have h := mul_le_mul_of_nonneg_left
        (show (1 / 3 : ℝ) ≤ loss i from by simpa [bad, not_lt] using hi) (hm i)
      linarith only [h]
  have hD : (∑ j, ∑ i, mass i * |sgn i * projection j (line i)| *
      (1 - f j (foldedDart (e i) (sgn i * projection j (line i))))) =
      ∑ i, mass i * loss i := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by
      simp only [loss, sevenTermLoss, sgn, mul_sum, mul_assoc]
  have hproj (j l : Fin 28) : |projection j l| =
      (1 / 12 : ℝ) + if j = l then 1 / 6 else 0 := by
    by_cases h : j = l
    · subst l
      norm_num [projection, hunit]
    · norm_num [projection, h, hpair j l h, abs_div]
  have hmin (j l : Fin 28) : (1 / 12 : ℝ) ≤ |projection j l| := by
    rw [hproj]
    split_ifs <;> norm_num
  have hR (l : Fin 28) : (∑ j, |projection j l|) = (5 / 2 : ℝ) := by
    simp_rw [hproj]
    norm_num [sum_add_distrib]
  have hprojcons (j : Fin 28) (y : V) : ∑ l, projection j l * balance y l = 0 := by
    have h := hconserve y (v j)
    unfold projection
    simp only [div_eq_mul_inv, mul_right_comm _ (4 : ℝ)⁻¹, ← sum_mul]
    rw [h, zero_mul]
  have h := (seven_frame_track_deficit_le hG projection f hf hskew htri hmin hR hear hstrip
    e line sgn mass hm (fun i => faceSign_abs (sign i))) hprojcons
  dsimp only at h
  rw [hD] at h
  apply h
  change (∑ y, ∑ l, |balance y l|) ≤ _
  linarith only [hb, hbad]

#print axioms seven_signed_flow_deficit_le

end SevenSignedFlow

end KLLChordalGap
