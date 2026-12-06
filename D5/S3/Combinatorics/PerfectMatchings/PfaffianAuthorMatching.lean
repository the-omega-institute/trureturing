/- GID: D5/S3/Combinatorics/PerfectMatchings/PfaffianAuthorMatching
   generality: G
   mirror-B: D5/B/S3/Combinatorics/PerfectMatchings/PfaffianAuthorMatching
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The increasing one-based relabeling preserves the frozen matching products and crossing signs. -/

import D5.S3.Combinatorics.PerfectMatchings.PfaffianMatchingOrder
import D5.S3.Combinatorics.PerfectMatchings.AlternatingCyclePfaffian
import D5.S3.Combinatorics.PerfectMatchings.IntervalPfaffianPolynomial

/-! The oriented edge-set specification in Johnson's §3 on the one-based board
`Icc 1 (2*k)` using the signed sum definitions from
`IntervalPfaffianPolynomial`. The comparison is independent of the
coefficient-positivity theorem. -/

open scoped BigOperators

namespace D5.S3.Combinatorics.PerfectMatchings.PfaffianMatchingOrder

open D5.S0.Certificates.Combinatorics.DeformedJucysMurphyNoncommutation (P)
open D5.S0.Certificates.Combinatorics.NormalizedPfaffianCount
open D5.S0.Certificates.IshikawaKoutschanMotzkinPfaffianRefutation (pfaffian)
open CallanA002067Hafnian (matchingEquiv matchingMate_eq_iff)

noncomputable section

attribute [local instance] matchingFintype

/-- Johnson's one-based board. -/
def oneBasedBoard (k : ℕ) : Finset ℕ := Finset.Icc 1 (2 * k)

/-- The forward label shift adds one. The inverse subtracts one from a board label. -/
def oneBasedIndex (k : ℕ) : Pos k ≃o {i : ℕ // i ∈ oneBasedBoard k} where
  toFun i := ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by have := i.isLt; omega⟩⟩
  invFun i := ⟨i.val - 1, by have hi := Finset.mem_Icc.mp i.property; omega⟩
  left_inv i := by apply Fin.ext; simp
  right_inv i := by
    apply Subtype.ext
    have hi := (Finset.mem_Icc.mp i.property).1
    change i.val - 1 + 1 = i.val
    omega
  map_rel_iff' := by intro i j; change i.val + 1 ≤ j.val + 1 ↔ i.val ≤ j.val; omega

private def label {k : ℕ} (i : Pos k) : ℕ := (oneBasedIndex k i).val

private theorem label_injective {k : ℕ} : Function.Injective (@label k) :=
  fun _ _ h => (oneBasedIndex k).injective (Subtype.ext h)

private theorem label_lt {k : ℕ} {i j : Pos k} : label i < label j ↔ i < j :=
  (oneBasedIndex k).lt_iff_lt

private theorem label_rank {k i : ℕ} (hi : i ∈ oneBasedBoard k) :
    label ((oneBasedIndex k).symm ⟨i, hi⟩) = i := by simp [label]

/-- The author's specification, as increasing edges on `Icc 1 (2*k)` with unique incidence. -/
def oneBasedMatchings (k : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (((oneBasedBoard k) ×ˢ (oneBasedBoard k)).filter (fun e => e.1 < e.2)).powerset.filter
    (fun M => ∀ i ∈ oneBasedBoard k, (M.filter (fun e => e.1 = i ∨ e.2 = i)).card = 1)

/-- The author's crossing convention counts each crossing once, ordered by lower labels. -/
def oneBasedCrossings (M : Finset (ℕ × ℕ)) : ℕ :=
  ((M ×ˢ M).filter (fun e => e.1.1 < e.2.1 ∧ e.2.1 < e.1.2 ∧ e.1.2 < e.2.2)).card

private theorem author_edge {k : ℕ} (M : oneBasedMatchings k) {e : ℕ × ℕ}
    (he : e ∈ M.val) : e.1 ∈ oneBasedBoard k ∧ e.2 ∈ oneBasedBoard k ∧ e.1 < e.2 := by
  have hm := (Finset.mem_filter.mp M.property).1
  simpa only [Finset.mem_filter, Finset.mem_product, and_assoc] using
    Finset.mem_powerset.mp hm he

private theorem author_incident {k : ℕ} (M : oneBasedMatchings k) (i : Pos k) :
    ∃! e : ℕ × ℕ, e ∈ M.val ∧ (e.1 = label i ∨ e.2 = label i) := by
  have hi := (Finset.mem_filter.mp M.property).2 _ (oneBasedIndex k i).property
  simpa only [Finset.mem_filter, label] using Finset.card_eq_one_iff_existsUnique.mp hi

private def edgeLabel {k : ℕ} (p : P k) : Pos k ↪ ℕ × ℕ :=
  ⟨fun i => (label i, label (p.val i)),
    fun _ _ h => label_injective (congrArg Prod.fst h)⟩

private def edgesOf {k : ℕ} (p : P k) : Finset (ℕ × ℕ) :=
  (lowerEndpoints p).map (edgeLabel p)

private theorem edgesOf_label_iff {k : ℕ} (p : P k) (i j : Pos k) :
    (label i, label j) ∈ edgesOf p ↔ i < j ∧ p.val i = j := by
  classical
  unfold edgesOf
  simp only [Finset.mem_map, lowerEndpoints, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, he⟩
    have hxi := label_injective (congrArg Prod.fst he)
    have hxj := label_injective (congrArg Prod.snd he)
    subst x
    exact ⟨hxj ▸ hx, hxj⟩
  · rintro ⟨h, rfl⟩
    exact ⟨i, h, rfl⟩

private theorem edgesOf_incident {k : ℕ} (p : P k) (i : Pos k) :
    ∃! e : ℕ × ℕ, e ∈ edgesOf p ∧ (e.1 = label i ∨ e.2 = label i) := by
  classical
  rcases lt_or_gt_of_ne (p.property.2 i) with hh | hh
  · refine ⟨(label (p.val i), label i), ⟨(edgesOf_label_iff p _ _).mpr
      ⟨hh, p.property.1 i⟩, Or.inr rfl⟩, ?_⟩
    rintro e ⟨he, h | h⟩ <;> obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp he
    · have hji := label_injective h
      subst j
      exact (hh.not_gt (by simpa [lowerEndpoints] using hj)).elim
    · have hji := label_injective h
      have hj' := show j = p.val i from (p.property.1 j).symm.trans (congrArg p.val hji)
      change (label j, label (p.val j)) = _
      rw [hj', p.property.1 i]
  · refine ⟨(label i, label (p.val i)), ⟨(edgesOf_label_iff p _ _).mpr ⟨hh, rfl⟩,
      Or.inl rfl⟩, ?_⟩
    rintro e ⟨he, h | h⟩ <;> obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp he
    · have hji := label_injective h
      subst j
      rfl
    · have hji := label_injective h
      have hj' := show j = p.val i from (p.property.1 j).symm.trans (congrArg p.val hji)
      have hab : j < p.val j := by simpa [lowerEndpoints] using hj
      exact (hh.not_gt (hj' ▸ hji ▸ hab)).elim

private def toAuthor {k : ℕ} (p : P k) : oneBasedMatchings k := by
  refine ⟨edgesOf p, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩⟩
  · intro e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp he
    have h : i < p.val i := by simpa [lowerEndpoints] using hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(oneBasedIndex k i).property, (oneBasedIndex k (p.val i)).property⟩, label_lt.mpr h⟩
  · intro i hi
    let j := (oneBasedIndex k).symm ⟨i, hi⟩
    apply Finset.card_eq_one_iff_existsUnique.mpr
    simpa only [Finset.mem_filter, j, label_rank] using edgesOf_incident p j

private def edgeBetween {k : ℕ} (i j : Pos k) : ℕ × ℕ :=
  (label (min i j), label (max i j))

private theorem edgeBetween_existsUnique {k : ℕ} (M : oneBasedMatchings k) (i : Pos k) :
    ∃! j, edgeBetween i j ∈ M.val := by
  obtain ⟨e, ⟨he, hei⟩, hue⟩ := author_incident M i
  obtain ⟨hf, hs, hlt⟩ := author_edge M he
  let a := (oneBasedIndex k).symm ⟨e.1, hf⟩
  let b := (oneBasedIndex k).symm ⟨e.2, hs⟩
  have ha : label a = e.1 := label_rank hf
  have hb : label b = e.2 := label_rank hs
  have hab : a < b := label_lt.mp (ha ▸ hb ▸ hlt)
  have incident (j : Pos k) (hj : edgeBetween i j ∈ M.val) : edgeBetween i j = e := by
    apply hue
    refine ⟨hj, ?_⟩
    rcases le_total i j with h | h
    · exact Or.inl (congrArg label (min_eq_left h))
    · exact Or.inr (congrArg label (max_eq_left h))
  rcases hei with hei | hei
  · have hai : a = i := label_injective (ha.trans hei)
    refine ⟨b, by simpa only [edgeBetween, ← hai, min_eq_left hab.le, max_eq_right hab.le,
      ha, hb, Prod.mk.eta] using he, ?_⟩
    intro j hj
    rcases le_total i j with h | h
    · exact label_injective (by simpa only [edgeBetween, max_eq_right h, hb] using (congrArg Prod.snd (incident j hj)))
    · have hh := congrArg Prod.snd (incident j hj)
      simp only [edgeBetween, max_eq_left h] at hh
      exact (hlt.ne (hei.trans hh)).elim
  · have hbi : b = i := label_injective (hb.trans hei)
    refine ⟨a, by simpa only [edgeBetween, ← hbi, min_eq_right hab.le, max_eq_left hab.le,
      ha, hb, Prod.mk.eta] using he, ?_⟩
    intro j hj
    rcases le_total j i with h | h
    · exact label_injective (by simpa only [edgeBetween, min_eq_right h, ha] using (congrArg Prod.fst (incident j hj)))
    · have hh := congrArg Prod.fst (incident j hj)
      simp only [edgeBetween, min_eq_left h] at hh
      exact (hlt.ne (hh.symm.trans hei.symm)).elim

private def authorGraph {k : ℕ} (M : oneBasedMatchings k) :
    (⊤ : SimpleGraph (Pos k)).Subgraph where
  verts := Set.univ
  Adj i j := edgeBetween i j ∈ M.val
  adj_sub := by
    intro i j h
    rw [SimpleGraph.top_adj]
    intro hij
    subst j
    have hlt := (author_edge M h).2.2
    simp [edgeBetween] at hlt
  edge_vert := by simp
  symm := ⟨by intro i j h; simpa only [edgeBetween, min_comm j i, max_comm j i] using h⟩

private theorem authorGraph_perfect {k : ℕ} (M : oneBasedMatchings k) :
    (authorGraph M).IsPerfectMatching :=
  SimpleGraph.Subgraph.isPerfectMatching_iff.mpr (edgeBetween_existsUnique M)

private def fromAuthor {k : ℕ} (M : oneBasedMatchings k) : P k :=
  matchingEquiv k ⟨authorGraph M, authorGraph_perfect M⟩

private theorem fromAuthor_iff {k : ℕ} (M : oneBasedMatchings k) (i j : Pos k) :
    (fromAuthor M).val i = j ↔ edgeBetween i j ∈ M.val :=
  matchingMate_eq_iff (authorGraph M) (authorGraph_perfect M) i j

/-- Oriented edge sets and frozen partner maps are in bijection, with `Fin`
index `i` sent to author label `i.val+1`. The inverse follows the unique edge
at the one-based label and subtracts one from the opposite endpoint. -/
def oneBasedMatchingEquiv (k : ℕ) : P k ≃ oneBasedMatchings k where
  toFun := toAuthor
  invFun := fromAuthor
  left_inv p := by
    apply Subtype.ext
    funext i
    apply (fromAuthor_iff _ _ _).mpr
    change edgeBetween i (p.val i) ∈ edgesOf p
    rcases lt_or_gt_of_ne (p.property.2 i) with h | h
    · simpa only [edgeBetween, min_eq_right h.le, max_eq_left h.le] using
        (edgesOf_label_iff p (p.val i) i).mpr ⟨h, p.property.1 i⟩
    · simpa only [edgeBetween, min_eq_left h.le, max_eq_right h.le] using
        (edgesOf_label_iff p i (p.val i)).mpr ⟨h, rfl⟩
  right_inv M := by
    apply Subtype.ext
    ext e
    change e ∈ edgesOf (fromAuthor M) ↔ e ∈ M.val
    constructor
    · intro he
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp he
      have hxp : x < (fromAuthor M).val x := by simpa [lowerEndpoints] using hx
      have he := (fromAuthor_iff M x ((fromAuthor M).val x)).mp rfl
      change (label x, label ((fromAuthor M).val x)) ∈ M.val
      simpa only [edgeBetween,
        min_eq_left hxp.le, max_eq_right hxp.le] using he
    · intro he
      obtain ⟨ha, hb, hlt⟩ := author_edge M he
      let i := (oneBasedIndex k).symm ⟨e.1, ha⟩
      let j := (oneBasedIndex k).symm ⟨e.2, hb⟩
      have hi : label i = e.1 := label_rank ha
      have hj : label j = e.2 := label_rank hb
      have hij : i < j := label_lt.mp (by simpa only [hi, hj] using hlt)
      have hm : (fromAuthor M).val i = j := (fromAuthor_iff M _ _).mpr
        (by simpa only [edgeBetween, min_eq_left hij.le, max_eq_right hij.le,
          hi, hj, Prod.mk.eta] using he)
      simpa only [hi, hj, Prod.mk.eta] using (edgesOf_label_iff (fromAuthor M) i j).mpr ⟨hij, hm⟩


private theorem oneBasedCrossings_eq {k : ℕ} (p : P k) :
    oneBasedCrossings (oneBasedMatchingEquiv k p).val = Fintype.card (CrossType p) := by
  classical
  let f := (edgeLabel p).prodMap (edgeLabel p)
  have hmap : (crossingPairs p).map f =
      ((edgesOf p) ×ˢ (edgesOf p)).filter
        (fun e => e.1.1 < e.2.1 ∧ e.2.1 < e.1.2 ∧ e.1.2 < e.2.2) := by
    ext e
    constructor
    · intro he
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_map.mp he
      have hp : i ∈ lowerEndpoints p ∧ j ∈ lowerEndpoints p ∧
          i < j ∧ j < p.val i ∧ p.val i < p.val j := by
        simpa [crossingPairs] using hij
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_map.mpr ⟨i, hp.1, rfl⟩, Finset.mem_map.mpr ⟨j, hp.2.1, rfl⟩⟩,
        label_lt.mpr hp.2.2.1, label_lt.mpr hp.2.2.2.1, label_lt.mpr hp.2.2.2.2⟩
    · intro he
      obtain ⟨he, hlt⟩ := Finset.mem_filter.mp he
      obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp he
      obtain ⟨i, hi, h₁⟩ := Finset.mem_map.mp h₁
      obtain ⟨j, hj, h₂⟩ := Finset.mem_map.mp h₂
      rw [← h₁, ← h₂] at hlt
      have hlt' : i < j ∧ j < p.val i ∧ p.val i < p.val j :=
        ⟨label_lt.mp hlt.1, label_lt.mp hlt.2.1, label_lt.mp hlt.2.2⟩
      refine Finset.mem_map.mpr ⟨(i, j), by simpa [crossingPairs, hi, hj] using hlt', ?_⟩
      exact Prod.ext h₁ h₂
  change (((edgesOf p) ×ˢ (edgesOf p)).filter _).card = _
  rw [← hmap, Finset.card_map, Fintype.card_coe]

/-- The sign and the weight product of one matching agree with those of its
one-based oriented edge set. Only upper matrix entries are read. -/
private theorem signedProduct_oneBased {k : ℕ} {R : Type*} [CommRing R]
    (w : Matrix ℕ ℕ R) (p : P k) :
    signedProduct (fun i j => w (i.val + 1) (j.val + 1)) p =
      (-1 : R) ^ oneBasedCrossings (oneBasedMatchingEquiv k p).val *
        ∏ e ∈ (oneBasedMatchingEquiv k p).val, w e.1 e.2 := by
  unfold signedProduct crossingCoefficient crossingUnit matchingProduct
  rw [oneBasedCrossings_eq]
  have hp : (∏ x : lowerEndpoints p, w (label x.val) (label (p.val x.val))) =
      ∏ e ∈ (oneBasedMatchingEquiv k p).val, w e.1 e.2 := by
    change _ = ∏ e ∈ (lowerEndpoints p).map (edgeLabel p), w e.1 e.2
    rw [Finset.prod_map, Finset.prod_coe_sort_eq_attach]
    exact Finset.prod_attach _ (fun x => w (label x) (label (p.val x)))
  change _ * (∏ x : lowerEndpoints p, w (label x.val) (label (p.val x.val))) = _
  rw [hp]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
    Int.cast_one]

/-- The one-based edge-set expansion agrees with the frozen D5 Pfaffian. -/
theorem pfaffian_oneBased {k : ℕ} {R : Type*} [CommRing R] (w : Matrix ℕ ℕ R) :
    pfaffian (Matrix.of fun i j : Pos k => w (i.val + 1) (j.val + 1)) =
      IntervalPfaffianPolynomial.pfaffian (Finset.Icc 1 (2 * k)) w := by
  change _ = ∑ M ∈ oneBasedMatchings k,
    (-1 : R) ^ oneBasedCrossings M * ∏ e ∈ M, w e.1 e.2
  classical
  rw [pfaffian_eq_sum_signedProduct]
  calc
    _ = ∑ M : oneBasedMatchings k,
      (-1 : R) ^ oneBasedCrossings M.val * ∏ e ∈ M.val, w e.1 e.2 :=
        Fintype.sum_equiv (oneBasedMatchingEquiv k)
          (fun p => signedProduct (fun i j => w (i.val + 1) (j.val + 1)) p)
          (fun M => (-1 : R) ^ oneBasedCrossings M.val * ∏ e ∈ M.val, w e.1 e.2)
          (signedProduct_oneBased w)
    _ = _ := by
      rw [Finset.sum_coe_sort_eq_attach]
      exact Finset.sum_attach _ (fun M => (-1 : R) ^ oneBasedCrossings M * ∏ e ∈ M, w e.1 e.2)

end
end D5.S3.Combinatorics.PerfectMatchings.PfaffianMatchingOrder
