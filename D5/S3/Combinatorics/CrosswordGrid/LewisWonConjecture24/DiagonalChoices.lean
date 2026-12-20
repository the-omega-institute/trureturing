/- GID: D5/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24/DiagonalChoices
   generality: I
   mirror-B: none(waiver:covered-by-lewis-won-conjecture-2-4-blueprint)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Exact assignment capacities for a contiguous diagonal of black cells. -/

import Mathlib.Data.Finset.Prod
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.Definitions
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.MixedChoices
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.NestedChoices

open D5.S3.Combinatorics.CrosswordRookCounts
open scoped BigOperators Nat

set_option autoImplicit false

namespace D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24

variable {n l k : ℕ}

@[simp] private theorem mem_diagonal {c : Cell n} :
    c ∈ diagonal n l k ↔ ¬ (c.1 = c.2 ∧ InBand l k c.1) := by
  classical
  simp [diagonal]

private theorem ordinaryRow_diagonal (i : Fin n) :
    OrdinaryRow (diagonal n l k) i ↔ ¬ InBand l k i := by
  constructor
  · exact fun h hi => mem_diagonal.mp (h i) ⟨rfl, hi⟩
  · exact fun h _ => mem_diagonal.mpr fun hc => h hc.2

private theorem ordinaryCol_diagonal (j : Fin n) :
    OrdinaryCol (diagonal n l k) j ↔ ¬ InBand l k j := by
  constructor
  · exact fun h hj => mem_diagonal.mp (h j) ⟨rfl, hj⟩
  · intro h i
    apply mem_diagonal.mpr
    rintro ⟨eq, hi⟩
    change i = j at eq
    exact h (eq ▸ hi)

noncomputable def band (n l k : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (InBand l k)

@[simp] private theorem mem_band {i : Fin n} : i ∈ band n l k ↔ InBand l k i := by
  classical
  simp [band]

private theorem card_band (h : l + k ≤ n) : (band n l k).card = k := by
  let e : Fin k ≃ ↥(band n l k) :=
    { toFun := fun i => ⟨⟨l + i.val, by omega⟩, mem_band.mpr (by change l ≤ l + i.val ∧ l + i.val < l + k; omega)⟩
      invFun := fun i =>
        have hi := mem_band.mp i.property
        ⟨i.val.val - l, by unfold InBand at hi; omega⟩
      left_inv := fun i => Fin.ext (by dsimp; omega)
      right_inv := fun i => by
        have hi := mem_band.mp i.property
        apply Subtype.ext
        apply Fin.ext
        dsimp
        unfold InBand at hi
        omega }
  simpa using (Fintype.card_congr e).symm

private theorem card_ordinary_diagonal (h : l + k ≤ n) :
    (ordinaryRows (diagonal n l k)).card = n - k ∧
      (ordinaryCols (diagonal n l k)).card = n - k := by
  classical
  have hr : ordinaryRows (diagonal n l k) = Finset.univ \ band n l k := by
    ext i
    simp [ordinaryRow_diagonal]
  have hc : ordinaryCols (diagonal n l k) = Finset.univ \ band n l k := by
    ext i
    simp [ordinaryCol_diagonal]
  simp [hr, hc, Finset.card_sdiff_of_subset (Finset.subset_univ _), card_band h]

/-- The available ordinary lines on each side of the diagonal band.
The Boolean value is true for the side above the band indices. -/
noncomputable def sidePool (n l k : ℕ) (b : Bool) : Finset (Fin n) :=
  Finset.univ.filter fun j => if b then l + k ≤ j.val else j.val < l

private theorem card_sidePool (h : l + k ≤ n) (b : Bool) :
    (sidePool n l k b).card = if b then n - (l + k) else l := by
  let start := if b then l + k else l
  let len := if b then n - (l + k) else l
  have hstart : ∀ j : Fin n, j ∈ sidePool n l k b ↔
      (if b then start ≤ j.val else j.val < start) := by
    intro j
    cases b <;> simp [sidePool, start]
  let offset := if b then l + k else 0
  have hmem : ∀ j : Fin n, j ∈ sidePool n l k b ↔
      offset ≤ j.val ∧ j.val < offset + len := by
    intro j
    have hj := j.isLt
    cases b <;> simp [hstart, start, len, offset]
    omega
  have hoff : offset + len ≤ n := by
    cases b
    · simp [offset, len]; omega
    · simp [offset, len]; omega
  let e : Fin len ≃ ↥(sidePool n l k b) :=
    { toFun := fun i => ⟨⟨offset + i.val, by omega⟩, (hmem _).mpr (by dsimp; omega)⟩
      invFun := fun j =>
        have hj := (hmem _).mp j.property
        ⟨j.val.val - offset, by omega⟩
      left_inv := fun i => Fin.ext (by dsimp; omega)
      right_inv := fun j => by
        have hj := (hmem _).mp j.property
        apply Subtype.ext
        apply Fin.ext
        dsimp
        omega }
  simpa using (Fintype.card_congr e).symm

/-- Label an across word on a special row by its row and side. -/
def acrossLabel (c : Cell n) : Fin n × Bool := (c.1, decide (c.1 < c.2))

private theorem sameAcross_diagonal_iff {c d : Cell n} (hs : InBand l k c.1)
    (hc : c ∈ diagonal n l k) (hd : d ∈ diagonal n l k) :
    SameAcross (diagonal n l k) c d ↔ acrossLabel c = acrossLabel d := by
  have hcle : c.1 ≠ c.2 := fun eq => mem_diagonal.mp hc ⟨eq, hs⟩
  constructor
  · rintro ⟨eq, hw⟩
    unfold acrossLabel
    refine Prod.ext (x := (c.1, decide (c.1 < c.2))) (y := (d.1, decide (d.1 < d.2))) eq ?_
    change decide (c.1 < c.2) = decide (d.1 < d.2)
    rw [← eq]
    rw [decide_eq_decide]
    by_contra h
    have hmin : min c.2 d.2 ≤ c.1 := by
      rw [min_le_iff]
      push Not at h
      omega
    have hmax : c.1 ≤ max c.2 d.2 := by
      rw [le_max_iff]
      push Not at h
      omega
    exact mem_diagonal.mp (hw c.1 hmin hmax) ⟨rfl, hs⟩
  · intro he
    have eq : c.1 = d.1 := congrArg (fun p : Fin n × Bool => p.1) he
    have hdle : c.1 ≠ d.2 := fun h => mem_diagonal.mp hd ⟨eq.symm.trans h, eq ▸ hs⟩
    have hb := congrArg Prod.snd he
    change decide (c.1 < c.2) = decide (d.1 < d.2) at hb
    rw [← eq, decide_eq_decide] at hb
    refine ⟨eq, fun j hj hJ => mem_diagonal.mpr ?_⟩
    rintro ⟨hjEq, _⟩
    change c.1 = j at hjEq
    subst j
    rw [min_le_iff] at hj
    rw [le_max_iff] at hJ
    omega

private theorem pool_of_ordinaryCol {c : Cell n} (hs : InBand l k c.1)
    (ho : OrdinaryCol (diagonal n l k) c.2) :
    c.2 ∈ sidePool n l k (acrossLabel c).2 := by
  rw [ordinaryCol_diagonal] at ho
  simp only [sidePool, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold InBand at hs ho
  change (if decide (c.1 < c.2) then l + k ≤ c.2.val else c.2.val < l)
  by_cases h : c.1 < c.2 <;> simp [h] <;> omega

private theorem pool_cell {i j : Fin n} {b : Bool} (hi : InBand l k i)
    (hj : j ∈ sidePool n l k b) :
    acrossLabel (i,j) = (i,b) ∧ OrdinaryCol (diagonal n l k) j := by
  simp only [sidePool, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  rw [ordinaryCol_diagonal]
  unfold InBand at hi ⊢
  cases b
  · have h : ¬ i < j := by simp at hj; omega
    refine ⟨by simp [acrossLabel, h], ?_⟩
    simp at hj
    omega
  · have h : i < j := by simp at hj; omega
    refine ⟨by simp [acrossLabel, h], ?_⟩
    simp at hj
    omega


variable {E : SpecialMatchings (diagonal n l k)}

noncomputable def unmatched (E : SpecialMatchings (diagonal n l k)) (b : Bool) :
    Finset (Fin n) :=
  (band n l k).filter fun i => (i,b) ∉ E.val.image acrossLabel

@[simp] private theorem mem_unmatched {i : Fin n} {b : Bool} :
    i ∈ unmatched E b ↔ InBand l k i ∧ (i,b) ∉ E.val.image acrossLabel := by
  simp [unmatched]

private theorem band_of_matching {c : Cell n} (hc : c ∈ E.val) : InBand l k c.1 :=
  Classical.not_not.mp (fun h => (E.property.special c hc).1 ((ordinaryRow_diagonal _).mpr h))

private theorem matching_label_injective :
    Set.InjOn acrossLabel (↑E.val : Set (Cell n)) := by
  intro c hc d hd eq
  by_contra ne
  exact (E.property.nonattacking c hc d hd ne).1
    ((sameAcross_diagonal_iff (band_of_matching hc) (E.property.white hc)
      (E.property.white hd)).mpr eq)

private noncomputable def unmatchedWords (E : SpecialMatchings (diagonal n l k)) :
    Finset (Fin n × Bool) :=
  (band n l k ×ˢ Finset.univ) \ E.val.image acrossLabel

private theorem unmatchedWords_card (h : l + k ≤ n) :
    (unmatchedWords E).card = 2 * k - E.val.card := by
  have hs : E.val.image acrossLabel ⊆ band n l k ×ˢ Finset.univ := by
    intro w hw
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_product.mpr ⟨mem_band.mpr (band_of_matching hc), Finset.mem_univ _⟩
  rw [unmatchedWords, Finset.card_sdiff_of_subset hs,
    Finset.card_image_of_injOn (matching_label_injective (E := E)), Finset.card_product,
    card_band h]
  simp [Nat.mul_comm]

private def unmatchedEquiv (E : SpecialMatchings (diagonal n l k)) :
    (Σ b : Bool, ↥(unmatched E b)) ≃ ↥(unmatchedWords E) where
  toFun p := ⟨(p.2.val,p.1), by
    simpa [unmatchedWords] using (mem_unmatched.mp p.2.property)⟩
  invFun w := ⟨w.val.2, ⟨w.val.1, mem_unmatched.mpr (by
    simpa [unmatchedWords] using w.property)⟩⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl

private theorem card_unmatched_le (h : l + k ≤ n) (b : Bool) :
    (unmatched E b).card ≤ k := by
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (card_band h)

private theorem card_unmatched_add (h : l + k ≤ n) :
    (unmatched E false).card + (unmatched E true).card = 2 * k - E.val.card := by
  have eq := Fintype.card_congr (unmatchedEquiv E)
  rw [Fintype.card_sigma, Fintype.card_coe, unmatchedWords_card h] at eq
  simpa [Fintype.sum_bool, Nat.add_comm] using eq

private theorem card_matching_le (h : l + k ≤ n) : E.val.card ≤ 2 * k := by
  have hs : E.val.image acrossLabel ⊆ band n l k ×ˢ Finset.univ := by
    intro w hw
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_product.mpr ⟨mem_band.mpr (band_of_matching hc), Finset.mem_univ _⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injOn (matching_label_injective (E := E)), Finset.card_product,
    card_band h] at hc
  simpa [Nat.mul_comm] using hc

private abbrev Assignments (E : SpecialMatchings (diagonal n l k)) :=
  ∀ b : Bool, ↥(unmatched E b) ↪ ↥(sidePool n l k b)

private def assignmentCell (f : Assignments E) (p : Σ b : Bool, ↥(unmatched E b)) :
    Cell n := (p.2.val, (f p.1 p.2).val)

private theorem assignment_label (f : Assignments E) (p : Σ b : Bool, ↥(unmatched E b)) :
    acrossLabel (assignmentCell f p) = (p.2.val,p.1) :=
  (pool_cell (mem_unmatched.mp p.2.property).1 (f p.1 p.2).property).1

private theorem assignment_lines (f : Assignments E) (p : Σ b : Bool, ↥(unmatched E b)) :
    InBand l k (assignmentCell f p).1 ∧
      OrdinaryCol (diagonal n l k) (assignmentCell f p).2 :=
  ⟨(mem_unmatched.mp p.2.property).1,
    (pool_cell (mem_unmatched.mp p.2.property).1 (f p.1 p.2).property).2⟩

private theorem sigma_eq_of_label {p q : Σ b : Bool, ↥(unmatched E b)}
    (h : (p.2.val,p.1) = (q.2.val,q.1)) : p = q := by
  rcases p with ⟨b, i⟩
  rcases q with ⟨b', j⟩
  have hb := congrArg (fun w : Fin n × Bool => w.2) h
  change b = b' at hb
  subst b'
  have hij := congrArg (fun w : Fin n × Bool => w.1) h
  have : i = j := Subtype.ext hij
  subst j
  rfl

private def assignmentEmbedding (f : Assignments E) :
    (Σ b : Bool, ↥(unmatched E b)) ↪ Cell n :=
  ⟨assignmentCell f, fun _ _ h =>
    sigma_eq_of_label ((assignment_label f _).symm.trans
      ((congrArg acrossLabel h).trans (assignment_label f _)))⟩

private noncomputable def assignmentGraph (f : Assignments E) : Finset (Cell n) :=
  Finset.univ.map (assignmentEmbedding f)

private theorem mem_assignmentGraph (f : Assignments E) {c : Cell n} :
    c ∈ assignmentGraph f ↔ ∃ p, assignmentCell f p = c := by
  simp only [assignmentGraph, Finset.mem_map, Finset.mem_univ, true_and]
  rfl

private theorem assignment_nonattack (f : Assignments E) {c d : Cell n}
    (hc : c ∈ E.val ∪ assignmentGraph f) (hd : d ∈ E.val ∪ assignmentGraph f)
    (ne : c ≠ d) : ¬ SameAcross (diagonal n l k) c d := by
  rcases Finset.mem_union.mp hc with hc | hc <;> rcases Finset.mem_union.mp hd with hd | hd
  · exact (E.property.nonattacking c hc d hd ne).1
  · obtain ⟨q, rfl⟩ := (mem_assignmentGraph f).mp hd
    intro hw
    have eq := (sameAcross_diagonal_iff (band_of_matching hc) (E.property.white hc)
      ((assignment_lines f q).2 _)).mp hw
    exact (mem_unmatched.mp q.2.property).2
      (Finset.mem_image.mpr ⟨c, hc, eq.trans (assignment_label f q)⟩)
  · obtain ⟨p, rfl⟩ := (mem_assignmentGraph f).mp hc
    intro hw
    have eq := (sameAcross_diagonal_iff (assignment_lines f p).1
      ((assignment_lines f p).2 _) (E.property.white hd)).mp hw
    rw [assignment_label] at eq
    exact (mem_unmatched.mp p.2.property).2 (Finset.mem_image.mpr ⟨d, hd, eq.symm⟩)
  · obtain ⟨p, rfl⟩ := (mem_assignmentGraph f).mp hc
    obtain ⟨q, rfl⟩ := (mem_assignmentGraph f).mp hd
    intro hw
    have eq := (sameAcross_diagonal_iff (assignment_lines f p).1
      ((assignment_lines f p).2 _) ((assignment_lines f q).2 _)).mp hw
    exact ne (congrArg (assignmentCell f) (sigma_eq_of_label
      ((assignment_label f p).symm.trans (eq.trans (assignment_label f q)))))

private noncomputable def acrossOfAssignments (f : Assignments E) : AcrossChoices E := by
  refine ⟨assignmentGraph f, ⟨?_, ?_, ?_, fun _ hc _ hd ne =>
    assignment_nonattack f hc hd ne, ?_⟩⟩
  · intro c hc
    obtain ⟨p, rfl⟩ := (mem_assignmentGraph f).mp hc
    exact (assignment_lines f p).2 _
  · intro c hc
    obtain ⟨p, rfl⟩ := (mem_assignmentGraph f).mp hc
    exact ⟨fun ho => (ordinaryRow_diagonal _).mp ho (assignment_lines f p).1,
      (assignment_lines f p).2⟩
  · intro c hc d hd eq
    obtain ⟨⟨b,i⟩, rfl⟩ := (mem_assignmentGraph f).mp hc
    obtain ⟨⟨b',j⟩, rfl⟩ := (mem_assignmentGraph f).mp hd
    change (f b i).val = (f b' j).val at eq
    have hb : b = b' := by
      have hp : (f b' j).val ∈ sidePool n l k b := eq ▸ (f b i).property
      have hq := (f b' j).property
      have h₁ := (pool_cell (mem_unmatched.mp i.property).1 hp).1
      have h₂ := (pool_cell (mem_unmatched.mp i.property).1 hq).1
      exact congrArg (fun w : Fin n × Bool => w.2) (h₁.symm.trans h₂)
    subst b'
    have hij : i = j := (f b).injective (Subtype.ext eq)
    subst j
    rfl
  · intro c hc hs
    have hi : InBand l k c.1 :=
      Classical.not_not.mp (fun h => hs ((ordinaryRow_diagonal _).mpr h))
    by_cases h : acrossLabel c ∈ E.val.image acrossLabel
    · obtain ⟨d, hd, eq⟩ := Finset.mem_image.mp h
      exact ⟨d, Finset.mem_union_left _ hd,
        (sameAcross_diagonal_iff hi hc (E.property.white hd)).mpr eq.symm⟩
    · let p : Σ b : Bool, ↥(unmatched E b) :=
        ⟨(acrossLabel c).2, ⟨c.1, mem_unmatched.mpr ⟨hi, h⟩⟩⟩
      exact ⟨assignmentCell f p,
        Finset.mem_union_right _ ((mem_assignmentGraph f).mpr ⟨p, rfl⟩),
        (sameAcross_diagonal_iff hi hc ((assignment_lines f p).2 _)).mpr
          (assignment_label f p).symm⟩

private theorem across_rook_exists (hl : k ≤ l) (hr : l + 2 * k ≤ n)
    (X : AcrossChoices E) {b : Bool} (i : ↥(unmatched E b)) :
    ∃ c ∈ X.val, acrossLabel c = (i.val,b) := by
  obtain ⟨hi, he⟩ := mem_unmatched.mp i.property
  have hk : 0 < k := by unfold InBand at hi; omega
  have hp : (sidePool n l k b).Nonempty := by
    rw [← Finset.card_pos, card_sidePool (by omega)]
    cases b <;> simp <;> omega
  obtain ⟨j, hj⟩ := hp
  obtain ⟨hlabel, ho⟩ := pool_cell hi hj
  have hw := ho i.val
  obtain ⟨c, hc, hsame⟩ := X.property.covers (i.val,j) hw
    (fun ho' => (ordinaryRow_diagonal _).mp ho' hi)
  have hcw : c ∈ diagonal n l k :=
    (Finset.mem_union.mp hc).elim (fun h => E.property.white h) (fun h => X.property.white h)
  have eq := (sameAcross_diagonal_iff hi hw hcw).mp hsame
  rw [hlabel] at eq
  exact ⟨c, (Finset.mem_union.mp hc).resolve_left
    (fun hm => he (Finset.mem_image.mpr ⟨c, hm, eq.symm⟩)), eq.symm⟩

private theorem across_rook_unique (X : AcrossChoices E) {c d : Cell n}
    (hc : c ∈ X.val) (hd : d ∈ X.val) (eq : acrossLabel c = acrossLabel d) : c = d := by
  by_contra ne
  have hi := Classical.not_not.mp
    (fun h => (X.property.lines c hc).1 ((ordinaryRow_diagonal _).mpr h))
  exact X.property.nonattacking c (Finset.mem_union_right _ hc)
    d (Finset.mem_union_right _ hd) ne
    ((sameAcross_diagonal_iff hi (X.property.white hc) (X.property.white hd)).mpr eq)

private noncomputable def assignmentsOfAcross (hl : k ≤ l) (hr : l + 2 * k ≤ n)
    (X : AcrossChoices E) : Assignments E := by
  intro b
  let c (i : ↥(unmatched E b)) := (across_rook_exists hl hr X i).choose
  have spec (i : ↥(unmatched E b)) := (across_rook_exists hl hr X i).choose_spec
  refine ⟨fun i => ⟨(c i).2, ?_⟩, ?_⟩
  · have hi := Classical.not_not.mp
      (fun h => (X.property.lines (c i) (spec i).1).1 ((ordinaryRow_diagonal _).mpr h))
    have hp := pool_of_ordinaryCol hi (X.property.lines (c i) (spec i).1).2
    rwa [(spec i).2] at hp
  · intro i j eq
    have hc := X.property.injectiveCol _ (spec i).1 _ (spec j).1
      (congrArg Subtype.val eq)
    apply Subtype.ext
    exact congrArg (fun w : Fin n × Bool => w.1)
      ((spec i).2.symm.trans ((congrArg acrossLabel hc).trans (spec j).2))

private theorem assignmentsOfAcross_cell (hl : k ≤ l) (hr : l + 2 * k ≤ n)
    (X : AcrossChoices E) (p : Σ b : Bool, ↥(unmatched E b)) :
    assignmentCell (assignmentsOfAcross hl hr X) p ∈ X.val := by
  have h := (across_rook_exists hl hr X p.2).choose_spec
  have he : assignmentCell (assignmentsOfAcross hl hr X) p =
      (across_rook_exists hl hr X p.2).choose := by
    apply Prod.ext
    · exact (congrArg (fun w : Fin n × Bool => w.1) h.2).symm
    · rfl
  rw [he]
  exact h.1

private noncomputable def acrossAssignmentsEquiv (hl : k ≤ l) (hr : l + 2 * k ≤ n) :
    Assignments E ≃ AcrossChoices E where
  toFun := acrossOfAssignments
  invFun := assignmentsOfAcross hl hr
  left_inv f := by
    funext b
    apply Function.Embedding.ext
    intro i
    apply Subtype.ext
    let p : Σ b : Bool, ↥(unmatched E b) := ⟨b,i⟩
    have h := assignmentsOfAcross_cell hl hr (acrossOfAssignments f) p
    obtain ⟨q, hq⟩ := (mem_assignmentGraph f).mp h
    have hpq : q = p := sigma_eq_of_label ((assignment_label f q).symm.trans
      ((congrArg acrossLabel hq).trans (assignment_label _ p)))
    subst q
    exact (congrArg Prod.snd hq).symm
  right_inv X := by
    apply Subtype.ext
    ext c
    change c ∈ assignmentGraph (assignmentsOfAcross hl hr X) ↔ c ∈ X.val
    rw [mem_assignmentGraph]
    constructor
    · rintro ⟨p, rfl⟩
      exact assignmentsOfAcross_cell hl hr X p
    · intro hc
      have hi : InBand l k c.1 := Classical.not_not.mp
        (fun h => (X.property.lines c hc).1 ((ordinaryRow_diagonal _).mpr h))
      have he : acrossLabel c ∉ E.val.image acrossLabel := by
        intro he
        obtain ⟨d, hd, eq⟩ := Finset.mem_image.mp he
        have ne : c ≠ d := fun h =>
          (E.property.special d hd).2 (h ▸ (X.property.lines c hc).2)
        exact X.property.nonattacking c (Finset.mem_union_right _ hc)
          d (Finset.mem_union_left _ hd) ne
          ((sameAcross_diagonal_iff hi (X.property.white hc) (E.property.white hd)).mpr eq.symm)
      let p : Σ b : Bool, ↥(unmatched E b) :=
        ⟨(acrossLabel c).2, ⟨c.1, mem_unmatched.mpr ⟨hi, he⟩⟩⟩
      exact ⟨p, across_rook_unique X (assignmentsOfAcross_cell hl hr X p) hc
        (assignment_label _ p)⟩

private theorem card_acrossChoice_diagonal (hl : k ≤ l) (hr : l + 2 * k ≤ n) :
    Fintype.card (AcrossChoices E) =
      l.descFactorial (unmatched E false).card *
        (n - (l + k)).descFactorial (unmatched E true).card := by
  rw [← Fintype.card_congr (acrossAssignmentsEquiv hl hr (E := E))]
  unfold Assignments
  rw [Fintype.card_pi]
  simp [Fintype.card_embedding_eq, card_sidePool (show l + k ≤ n by omega),
    Nat.mul_comm]

private theorem card_acrossChoice_cells_diagonal (hl : k ≤ l) (hr : l + 2 * k ≤ n)
    (X : AcrossChoices E) : X.val.card = 2 * k - E.val.card := by
  have eq := congrArg (fun s : AcrossChoices E => s.val.card)
    ((acrossAssignmentsEquiv hl hr).apply_symm_apply X)
  change (assignmentGraph _).card = X.val.card at eq
  rw [assignmentGraph, Finset.card_map, Finset.card_univ, Fintype.card_congr (unmatchedEquiv E),
    Fintype.card_coe, unmatchedWords_card (by omega)] at eq
  exact eq.symm

end D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
