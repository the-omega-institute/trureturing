/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/SevenOutgoing
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Good outgoing frame labels at a chordal vertex form a positive face. -/
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenStrip
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenFace

/-! Outgoing contact restrictions for the dimension-seven frame. -/

namespace KLLChordalGap

open Finset SimpleGraph WeightedCycles

theorem profile_neg (p w : Fin 7 → ℝ) (hne : dot p w ≠ 0) :
    sevenProfile (-p) w = -sevenProfile p w := by
  unfold sevenProfile
  rw [dot_neg_l]
  rcases lt_or_gt_of_ne hne with h | h
  · norm_num [not_lt_of_gt h, neg_pos.mpr h]
  · norm_num [h, not_lt_of_gt (neg_neg_of_pos h)]

private theorem signed_label (v : Fin 28 → Fin 7 → ℝ) (tag : Fin 28 × Bool) :
    faceSign tag.2 • v tag.1 = v tag.1 ∨ faceSign tag.2 • v tag.1 = -v tag.1 := by
  cases tag.2 <;> simp [faceSign, *]

private theorem signed_dot_ne_zero (v : Fin 28 → Fin 7 → ℝ)
    (hv : ∀ i, dot (v i) (v i) = 1)
    (hoff : ∀ i k, i ≠ k → |dot (v i) (v k)| = 1 / 3)
    (tag : Fin 28 × Bool) (j : Fin 28) :
    dot (faceSign tag.2 • v tag.1) (v j) ≠ 0 := by
  rcases signed_label v tag with h | h
  · simpa [h] using dot_ne_zero v hv hoff tag.1 j
  · simpa [h, dot_neg_l] using dot_ne_zero v hv hoff tag.1 j

theorem signed_profile (v : Fin 28 → Fin 7 → ℝ)
    (hv : ∀ i, dot (v i) (v i) = 1)
    (hoff : ∀ i k, i ≠ k → |dot (v i) (v k)| = 1 / 3)
    (tag : Fin 28 × Bool) (j : Fin 28) :
    sevenProfile (faceSign tag.2 • v tag.1) (v j) =
      faceSign tag.2 * projectionSign (dot (v j) (v tag.1) / 4) := by
  have hn := dot_ne_zero v hv hoff tag.1 j
  have hproj : sevenProfile (v tag.1) (v j) =
      projectionSign (dot (v j) (v tag.1) / 4) := by
    rw [dot_symm (v j) (v tag.1)]
    unfold sevenProfile projectionSign
    rcases lt_or_gt_of_ne hn with h | h
    · have h' : ¬ 0 ≤ dot (v tag.1) (v j) / 4 :=
        not_le_of_gt (div_neg_of_neg_of_pos h (by norm_num : (0 : ℝ) < 4))
      simp [not_lt_of_gt h, h']
    · simp [h, (div_pos h (by norm_num : (0 : ℝ) < 4)).le]
  rcases tag with ⟨i, b⟩
  cases b
  · simpa [faceSign] using hproj
  · simpa [faceSign, profile_neg _ _ hn] using congrArg Neg.neg hproj

private theorem profile_deficit_nonneg (p w : Fin 7 → ℝ) (r : ℝ) (hr : |r| ≤ 1) :
    0 ≤ 1 - sevenProfile p w * r := by
  apply sub_nonneg.mpr
  refine (le_abs_self _).trans ?_
  rwa [abs_mul, profile_unit, one_mul]

variable {V : Type*} {G : SimpleGraph V}

private theorem unweighted_le_seven_loss (v : Fin 28 → Fin 7 → ℝ)
    (hv : ∀ i, dot (v i) (v i) = 1)
    (hoff : ∀ i k, i ≠ k → |dot (v i) (v k)| = 1 / 3)
    (f : Fin 28 → G.Dart → ℝ) (hcap : ∀ j e, |f j e| ≤ 1)
    (hskew : ∀ j e, f j e.symm = -f j e) (e : G.Dart) (tag : Fin 28 × Bool) :
    (∑ j : Fin 28, (1 - sevenProfile (faceSign tag.2 • v tag.1) (v j) * f j e)) / 12 ≤
      sevenTermLoss (fun j i => dot (v j) (v i) / 4) f e tag.1 tag.2 := by
  unfold sevenTermLoss
  rw [sum_div]
  apply sum_le_sum
  intro j _
  rw [foldedDart_value (f j) (hskew j) e (faceSign_abs tag.2)
    (div_ne_zero (dot_ne_zero v hv hoff j tag.1) (by norm_num))]
  rw [← signed_profile v hv hoff tag j, abs_mul, faceSign_abs, one_mul]
  have hweight : (1 / 12 : ℝ) ≤ |dot (v j) (v tag.1) / 4| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    by_cases he : j = tag.1
    · subst j
      rw [hv, abs_one]
      norm_num
    · rw [hoff j tag.1 he]
      norm_num
  rw [div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_right _ (profile_deficit_nonneg _ _ _ (hcap j e))
  norm_num at hweight ⊢
  exact hweight

private theorem same_dart_loss (v : Fin 28 → Fin 7 → ℝ)
    (hv : ∀ i, dot (v i) (v i) = 1)
    (hoff : ∀ i k, i ≠ k → |dot (v i) (v k)| = 1 / 3)
    (hframe : ∀ x : Fin 7 → ℝ, (∑ k, dot x (v k) • v k) = (4 : ℝ) • x)
    (a b : Fin 28 × Bool) (hne : a ≠ b) (r : Fin 28 → ℝ) (hr : ∀ j, |r j| ≤ 1) :
    8 ≤ (∑ j : Fin 28, (1 - sevenProfile (faceSign a.2 • v a.1) (v j) * r j)) +
      (∑ j : Fin 28, (1 - sevenProfile (faceSign b.2 • v b.1) (v j) * r j)) := by
  classical
  let p := faceSign a.2 • v a.1
  let q := faceSign b.2 • v b.1
  have hp : p = v a.1 ∨ p = -v a.1 := signed_label v a
  have hq : q = v b.1 ∨ q = -v b.1 := signed_label v b
  have hnp : ∀ j, dot p (v j) ≠ 0 := signed_dot_ne_zero v hv hoff a
  have hnq : ∀ j, dot q (v j) ≠ 0 := signed_dot_ne_zero v hv hoff b
  have hc : ∃ S : Finset (Fin 28), 4 ≤ S.card ∧
      ∀ j ∈ S, sevenProfile p (v j) = -sevenProfile q (v j) := by
    by_cases hab : a.1 = b.1
    · have hb : a.2 ≠ b.2 := fun h => hne (Prod.ext hab h)
      have hpq : p = -q := by
        dsimp [p, q]
        rw [hab]
        rcases a with ⟨i,s⟩
        rcases b with ⟨k,t⟩
        cases s <;> cases t <;> simp_all [faceSign]
      exact ⟨univ, by simp, fun j _ => hpq ▸ profile_neg q (v j) (hnq j)⟩
    · have hq' : -q = v b.1 ∨ -q = -v b.1 := by
        rcases hq with h | h
        · exact Or.inr (congrArg Neg.neg h)
        · exact Or.inl (by rw [h, neg_neg])
      have hpair : dot p (-q) = 1 / 3 ∨ dot p (-q) = -(1 / 3) := by
        rcases hq' with h | h
        · rw [h]
          exact label_pair v hoff p hp hab
        · rw [h, dot_neg_r]
          rcases label_pair v hoff p hp hab with h' | h' <;> rw [h'] <;> norm_num
      obtain ⟨S, col, hcol, hpos, hneg⟩ :=
        signed_support_data v hv hoff hframe hab p (-q) hp hq' rfl hpair
      refine ⟨S, ?_, ?_⟩
      · rcases hpair with h | h
        · rw [(hpos h).1]
          decide
        · rw [(hneg h).1]
          decide
      · intro j hj
        have hc := (hcol j hj).2.2
        have h := profile_equal_on_shared v p (-q) (col j) hc.2.2
          (by rw [hc.1]; norm_num) (by rw [hc.2.1]; norm_num)
        rw [profile_neg q (v j) (hnq j)] at h
        have ha := profile_unit p (v j)
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp ha with h' | h'
        · rw [h'] at h ⊢
          simpa using h.symm
        · rw [h'] at h ⊢
          linarith
  obtain ⟨S, hcard, hdisagree⟩ := hc
  change 8 ≤ (∑ j, (1 - sevenProfile p (v j) * r j)) +
    (∑ j, (1 - sevenProfile q (v j) * r j))
  rw [← sum_add_distrib]
  calc
    (8 : ℝ) ≤ (S.card : ℝ) * 2 := by exact_mod_cast (show 8 ≤ S.card * 2 by omega)
    _ = ∑ _j ∈ S, (2 : ℝ) := by simp
    _ = ∑ j ∈ S, ((1 - sevenProfile p (v j) * r j) +
        (1 - sevenProfile q (v j) * r j)) := by
      apply sum_congr rfl
      intro j hj
      rw [hdisagree j hj]
      ring
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ S)
      intro j _ _
      exact add_nonneg (profile_deficit_nonneg p (v j) (r j) (hr j))
        (profile_deficit_nonneg q (v j) (r j) (hr j))

/-- Distinct outgoing labels with loss below one third pair positively. -/
theorem seven_good_outgoing (v : Fin 28 → Fin 7 → ℝ)
    (hv : ∀ i, dot (v i) (v i) = 1)
    (hoff : ∀ i k, i ≠ k → |dot (v i) (v k)| = 1 / 3)
    (hframe : ∀ x : Fin 7 → ℝ, (∑ k, dot x (v k) • v k) = (4 : ℝ) • x)
    (f : Fin 28 → G.Dart → ℝ) (hcap : ∀ k e, |f k e| ≤ 1)
    (hskew : ∀ j e, f j e.symm = -f j e)
    (curl : V → V → V → (Fin 7 → ℝ))
    (hrows : ∀ (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) k,
      f k ⟨(a,b),hab⟩ + f k ⟨(b,c),hbc⟩ - f k ⟨(a,c),hac⟩ = dot (v k) (curl a b c))
    (hcurl : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj a c → ∀ k, |dot (v k) (curl a b c)| ≤ 1)
    (ord : V → ℕ) (ho : G.IsPEO ord) (e e' : G.Dart) (hfst : e.fst = e'.fst)
    (he : ord e.fst < ord e.snd) (he' : ord e'.fst < ord e'.snd)
    (a b : Fin 28 × Bool) (hne : a ≠ b)
    (ha : sevenTermLoss (fun j i => dot (v j) (v i) / 4) f e a.1 a.2 < 1 / 3)
    (hb : sevenTermLoss (fun j i => dot (v j) (v i) / 4) f e' b.1 b.2 < 1 / 3) :
    dot (faceSign a.2 • v a.1) (faceSign b.2 • v b.1) = 1 / 3 := by
  let p := faceSign a.2 • v a.1
  let q := faceSign b.2 • v b.1
  let D (x : Fin 7 → ℝ) (d : G.Dart) := ∑ j : Fin 28, (1 - sevenProfile x (v j) * f j d)
  have hh₁ : D p e < 4 := by
    have h := unweighted_le_seven_loss v hv hoff f hcap hskew e a
    change D p e / 12 ≤ _ at h
    linarith only [h, ha]
  have hh₂ : D q e' < 4 := by
    have h := unweighted_le_seven_loss v hv hoff f hcap hskew e' b
    change D q e' / 12 ≤ _ at h
    linarith only [h, hb]
  have hnsnd : e.snd ≠ e'.snd := by
    intro h
    have heq : e = e' := Dart.ext _ _ (Prod.ext hfst h)
    have hbad := same_dart_loss v hv hoff hframe a b hne (fun j => f j e) (fun j => hcap j e)
    change 8 ≤ D p e + D q e at hbad
    rw [← heq] at hh₂
    linarith only [hbad, hh₁, hh₂]
  let x := e.snd
  let y := e.fst
  let z := e'.snd
  have hxy : G.Adj x y := e.adj.symm
  have hyz : G.Adj y z := by
    change G.Adj e.fst e'.snd
    rw [hfst]
    exact e'.adj
  have ho' : ord y < ord z := by
    change ord e.fst < ord e'.snd
    rwa [hfst]
  have hxz : G.Adj x z := ho.isClique_later y ⟨he, e.adj⟩ ⟨ho', hyz⟩ hnsnd
  have hde : (⟨(x,y),hxy⟩ : G.Dart) = e.symm := rfl
  have hde' : (⟨(y,z),hyz⟩ : G.Dart) = e' := Dart.ext _ _ (Prod.ext hfst rfl)
  have hrev : D (-p) e.symm = D p e := by
    dsimp only [D]
    apply sum_congr rfl
    intro j _
    rw [hskew j e, profile_neg p (v j) (signed_dot_ne_zero v hv hoff a j)]
    ring
  have hp : p = v a.1 ∨ p = -v a.1 := signed_label v a
  have hq : q = v b.1 ∨ q = -v b.1 := signed_label v b
  have hp' : -p = v a.1 ∨ -p = -v a.1 := by
    rcases hp with h | h
    · exact Or.inr (congrArg Neg.neg h)
    · exact Or.inl (by rw [h, neg_neg])
  change dot p q = 1 / 3
  by_cases hl : a.1 = b.1
  · have hb' : a.2 ≠ b.2 := fun h => hne (Prod.ext hl h)
    have hpq : -p = q := by
      dsimp [p, q]
      rw [hl]
      rcases a with ⟨i,s⟩
      rcases b with ⟨k,t⟩
      cases s <;> cases t <;> simp_all [faceSign]
    have hbad := seven_equal_ear_loss v hv hoff hframe q hq
      (fun j => f j ⟨(x,y),hxy⟩) (fun j => f j ⟨(y,z),hyz⟩) (fun j => f j ⟨(x,z),hxz⟩)
      (curl x y z) (hrows x y z hxy hyz hxz) (fun j => hcap j _) (hcurl x y z hxy hyz hxz)
    rw [sum_add_distrib, hde, hde'] at hbad
    change 18 ≤ D q e.symm + D q e' at hbad
    rw [← hpq, hrev, hpq] at hbad
    linarith only [hbad, hh₁, hh₂]
  have hpq : dot p q = 1 / 3 ∨ dot p q = -(1 / 3) := by
    rcases hq with h | h
    · rw [h]
      exact label_pair v hoff p hp hl
    · rw [h, dot_neg_r]
      rcases label_pair v hoff p hp hl with h' | h' <;> rw [h'] <;> norm_num
  rcases hpq with hpq | hpq
  · exact hpq
  · have hdot : dot (-p) q = 1 / 3 := by rw [dot_neg_l, hpq, neg_neg]
    have hbad := seven_graph_positive_contact v hv hoff hframe f hcap curl hrows hcurl
      x y z hxy hyz hxz hl (-p) q hp' hq hdot
    rw [hde, hde'] at hbad
    change 8 ≤ D (-p) e.symm + D q e' at hbad
    rw [hrev] at hbad
    linarith only [hbad, hh₁, hh₂]

end KLLChordalGap
