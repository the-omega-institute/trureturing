/- GID: D5/S3/Combinatorics/Graph/Hypercube/LiminalBurningUpper
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Hypercube/LiminalBurningUpper
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Construct the Arsonist strategy finishing by round n minus one in dimension at least seven. -/

import D5.S3.Combinatorics.Graph.Hypercube.LiminalBurning

/-! Geometry of delayed victory at round `n - 2` in the cube. -/

set_option autoImplicit false



namespace D5.S3.Combinatorics.Graph.Hypercube.LiminalBurning.UpperGeometry

open D5.S3.Combinatorics.Graph.Hypercube.LiminalBurning
open Finset
open scoped symmDiff

private theorem distance_card {n : ℕ} (a b : Vertex n) :
    distance a b + a.card = b.card + 2 * (a \ b).card := by
  have hd : distance a b = (a \ b).card + (b \ a).card := by
    unfold distance
    rw [symmDiff_def]
    exact card_union_of_disjoint (s := a \ b) (t := b \ a)
      (disjoint_left.mpr fun j hj hj' => (mem_sdiff.mp hj).2 (mem_sdiff.mp hj').1)
  have ha := card_sdiff_add_card_inter a b
  have hb := card_sdiff_add_card_inter b a
  rw [inter_comm b a] at hb
  omega

@[simp] private theorem distance_empty {n : ℕ} (a : Vertex n) :
    distance (∅ : Vertex n) a = a.card := by
  change ((⊥ : Vertex n) ∆ a).card = _
  rw [bot_symmDiff]

private theorem card_le_dimension {n : ℕ} (a : Vertex n) : a.card ≤ n := by
  simpa using card_le_univ a

private theorem card_compl_add {n : ℕ} (a : Vertex n) :
    aᶜ.card + a.card = n := by
  simp

private theorem full_or_coatom {n : ℕ} {v : Vertex n} (hv : n - 1 ≤ v.card) :
    v = univ ∨ ∃ x : Fin n, v = ({x} : Vertex n)ᶜ := by
  have hc := card_compl_add v
  by_cases hz : vᶜ.card = 0
  · left
    simpa using congrArg (fun a : Vertex n => aᶜ) (card_eq_zero.mp hz)
  · have ho : vᶜ.card = 1 := by omega
    obtain ⟨i, hi⟩ := card_eq_one.mp ho
    exact Or.inr ⟨i, by simpa using congrArg (fun a : Vertex n => aᶜ) hi⟩

/-- A legal source that does not already cover both top ranks. -/
private def Small {n : ℕ} (j : ℕ) (a : Vertex n) : Prop := j ≤ a.card ∧ a.card ≤ j + 1

/-- A vertex still beyond a source's radius at the deadline. -/
private def Far {n : ℕ} (j : ℕ) (a v : Vertex n) : Prop := n - 1 - j < distance a v

private theorem high_covers {n j : ℕ} {a v : Vertex n} (_hj : j ≤ n - 2)
    (ha : j + 2 ≤ a.card) (hv : n - 1 ≤ v.card) : ¬ Far j a v := by
  have hd := distance_card a v
  have hsub : a \ v ⊆ vᶜ := fun _ hx => by simpa using (mem_sdiff.mp hx).2
  have hc := card_le_card hsub
  have hv' := card_compl_add v
  have hbound := card_le_dimension v
  unfold Far
  omega

private theorem far_full {n j : ℕ} {a : Vertex n} (_hj : j ≤ n - 2)
    (ha : Small j a) (h : Far j a univ) : a.card = j := by
  have hd := distance_card a (univ : Vertex n)
  rw [show a \ (univ : Vertex n) = ∅ by ext x; simp, card_empty] at hd
  simp at hd
  unfold Small at ha
  unfold Far at h
  omega

private theorem far_coatom {n j : ℕ} {a : Vertex n} {x : Fin n} (_hj : j ≤ n - 2)
    (ha : Small j a) (h : Far j a ({x} : Vertex n)ᶜ) : x ∈ a := by
  by_contra hx
  have he : a \ ({x} : Vertex n)ᶜ = ∅ := by
    ext y
    by_cases hy : y = x <;> simp_all
  have hd := distance_card a ({x} : Vertex n)ᶜ
  have hc := card_compl_add ({x} : Vertex n)
  simp only [card_singleton] at hc
  rw [he, card_empty] at hd
  unfold Small at ha
  unfold Far at h
  omega

/-- Two surviving vertices in the top ranks force either four minimum sizes
and a common coordinate, or two distinct common coordinates. -/
private theorem common_of_two {n t : ℕ} {a b c d v w : Vertex n}
    (hn : 7 ≤ n) (ht : t = n - 2)
    (ha : Small 2 a) (hb : Small 3 b) (hc : Small 4 c) (hd : Small t d)
    (hv : n - 1 ≤ v.card) (hw : n - 1 ≤ w.card) (hne : v ≠ w)
    (hvfar : Far 2 a v ∧ Far 3 b v ∧ Far 4 c v ∧ Far t d v)
    (hwfar : Far 2 a w ∧ Far 3 b w ∧ Far 4 c w ∧ Far t d w) :
    (∃ i, i ∈ a ∧ i ∈ b ∧ i ∈ c ∧ i ∈ d ∧
        a.card = 2 ∧ b.card = 3 ∧ c.card = 4 ∧ d.card = t) ∨
    (∃ i j, i ≠ j ∧ i ∈ a ∧ i ∈ b ∧ i ∈ c ∧ i ∈ d ∧
        j ∈ a ∧ j ∈ b ∧ j ∈ c ∧ j ∈ d) := by
  have full (hf : Far 2 a univ ∧ Far 3 b univ ∧ Far 4 c univ ∧ Far t d univ) :
      a.card = 2 ∧ b.card = 3 ∧ c.card = 4 ∧ d.card = t :=
    ⟨far_full (by omega) ha hf.1, far_full (by omega) hb hf.2.1,
      far_full (by omega) hc hf.2.2.1, far_full (by omega) hd hf.2.2.2⟩
  have coat {x : Fin n}
      (hf : Far 2 a ({x} : Vertex n)ᶜ ∧ Far 3 b ({x} : Vertex n)ᶜ ∧
        Far 4 c ({x} : Vertex n)ᶜ ∧ Far t d ({x} : Vertex n)ᶜ) :
      x ∈ a ∧ x ∈ b ∧ x ∈ c ∧ x ∈ d :=
    ⟨far_coatom (by omega) ha hf.1, far_coatom (by omega) hb hf.2.1,
      far_coatom (by omega) hc hf.2.2.1, far_coatom (by omega) hd hf.2.2.2⟩
  rcases full_or_coatom hv with rfl | ⟨i, rfl⟩
  · rcases full_or_coatom hw with rfl | ⟨j, rfl⟩
    · exact False.elim (hne rfl)
    · obtain ⟨ja, jb, jc, jd⟩ := coat hwfar
      exact Or.inl ⟨j, ja, jb, jc, jd, full hvfar⟩
  · obtain ⟨ia, ib, ic, id⟩ := coat hvfar
    rcases full_or_coatom hw with rfl | ⟨j, rfl⟩
    · exact Or.inl ⟨i, ia, ib, ic, id, full hwfar⟩
    · exact Or.inr ⟨i, j, fun h => hne (by rw [h]), ia, ib, ic, id, coat hwfar⟩

private theorem missed_of_far {n i j : ℕ} {a b : Vertex n}
    (h : j - i < distance a b) (hsize : b.card + i ≤ j + a.card) :
    a \ b ≠ ∅ := by
  intro he
  have hd := distance_card a b
  rw [he, card_empty] at hd
  omega

private theorem sdiff_card_add_inter {n : ℕ} (a b : Vertex n) :
    (a \ b).card + (a ∩ b).card = a.card :=
  card_sdiff_add_card_inter a b

private theorem inter_card_le_size {n : ℕ} {a b : Vertex n} (ha : a.card ≤ 3)
    (hb : b.card ≤ 4) (hba : 1 < distance a b) : (a ∩ b).card ≤ 2 := by
  have h := distance_card a b
  have h' := sdiff_card_add_inter a b
  omega

private theorem inter_subsets_of_coatoms {n : ℕ} {a b c d : Vertex n}
    (hi : (a ∩ b).card ≤ 2) (h : ∃ i j, i ≠ j ∧
      i ∈ a ∧ i ∈ b ∧ i ∈ c ∧ i ∈ d ∧ j ∈ a ∧ j ∈ b ∧ j ∈ c ∧ j ∈ d) :
    (a ∩ b).card = 2 ∧ a ∩ b ⊆ c ∧ a ∩ b ⊆ d := by
  obtain ⟨i, j, hij, ia, ib, ic, id, ja, jb, jc, jd⟩ := h
  have hp : ({i, j} : Vertex n) ⊆ a ∩ b := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_inter.mpr ⟨ia, ib⟩
    · exact mem_inter.mpr ⟨ja, jb⟩
  have hcard : ({i, j} : Vertex n).card = 2 := by simp [hij]
  have he := eq_of_subset_of_card_le hp (by omega)
  rw [← he]
  exact ⟨hcard, by simp [insert_subset_iff, ic, jc], by simp [insert_subset_iff, id, jd]⟩

private theorem inter_subsets_of_full {n : ℕ} {a b c d : Vertex n}
    (ha : a.card = 2) (hb : b.card = 3) (hba : 1 < distance a b)
    (h : ∃ i, i ∈ a ∧ i ∈ b ∧ i ∈ c ∧ i ∈ d) :
    (a ∩ b).card = 1 ∧ a ∩ b ⊆ c ∧ a ∩ b ⊆ d := by
  obtain ⟨i, ia, ib, ic, id⟩ := h
  have hp : ({i} : Vertex n) ⊆ a ∩ b := singleton_subset_iff.mpr (mem_inter.mpr ⟨ia, ib⟩)
  have hc := distance_card a b
  have hc' := sdiff_card_add_inter a b
  have hs : (a ∩ b).card ≤ ({i} : Vertex n).card := by simp only [card_singleton]; omega
  have he := eq_of_subset_of_card_le hp hs
  rw [← he]
  simp [ic, id]

/-- The potential final survivors depend only on the first source, rounds
two through four, and the source at the penultimate round. -/
private def Delays {n : ℕ} (a b c d : Vertex n) : Prop :=
  ∃ v w : Vertex n, v ≠ w ∧ n - 1 ≤ v.card ∧ n - 1 ≤ w.card ∧
    (Far 2 a v ∧ Far 3 b v ∧ Far 4 c v ∧ Far (n - 2) d v) ∧
    (Far 2 a w ∧ Far 3 b w ∧ Far 4 c w ∧ Far (n - 2) d w)

private theorem delays_structure {n : ℕ} {a b c d : Vertex n}
    (hn : 7 ≤ n) (ha : Small 2 a) (hb : Small 3 b) (hc : Small 4 c)
    (hd : Small (n - 2) d) (hba : 1 < distance a b) (h : Delays a b c d) :
    ((a ∩ b).card = 1 ∧ a.card = 2 ∧ b.card = 3 ∧ c.card = 4 ∧ d.card = n - 2 ∨
     (a ∩ b).card = 2) ∧ a ∩ b ⊆ c ∧ a ∩ b ⊆ d := by
  obtain ⟨v, w, hne, hv, hw, hfv, hfw⟩ := h
  rcases common_of_two hn rfl ha hb hc hd hv hw hne hfv hfw with h | h
  · obtain ⟨i, ia, ib, ic, id, hsz⟩ := h
    obtain ⟨hi, hIc, hId⟩ := inter_subsets_of_full hsz.1 hsz.2.1 hba ⟨i, ia, ib, ic, id⟩
    exact ⟨Or.inl ⟨hi, hsz⟩, hIc, hId⟩
  · obtain ⟨hi, hIc, hId⟩ := inter_subsets_of_coatoms (inter_card_le_size ha.2 hb.2 hba) h
    exact ⟨Or.inr hi, hIc, hId⟩

private theorem compl_eq_of_two {n : ℕ} {d : Vertex n} {i j : Fin n}
    (hd : d.card = n - 2) (hn : 2 ≤ n) (hne : i ≠ j)
    (hi : i ∉ d) (hj : j ∉ d) : dᶜ = {i, j} := by
  have hc := card_compl_add d
  apply (eq_of_subset_of_card_le (s := ({i, j} : Vertex n)) (t := dᶜ) ?_ ?_).symm
  · simp [insert_subset_iff, hi, hj]
  · simp [hne]
    omega

private theorem compl_eq_of_one {n : ℕ} {d : Vertex n} {i : Fin n}
    (hd : d.card = n - 1) (hn : 1 ≤ n) (hi : i ∉ d) : dᶜ = {i} := by
  have hc := card_compl_add d
  apply (eq_of_subset_of_card_le (s := ({i} : Vertex n)) (t := dᶜ) ?_ ?_).symm
  · simp [hi]
  · simp
    omega

private theorem sdiff_sdiff_of_inter {n : ℕ} {a b d : Vertex n} (h : a ∩ b ⊆ d) :
    a \ d ⊆ a \ b := by
  intro x hx
  obtain ⟨ha, hd⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨ha, fun hb => hd (h (mem_inter.mpr ⟨ha, hb⟩))⟩

private theorem other_sdiff {n : ℕ} {a b d : Vertex n} (h : a ∩ b ⊆ d) :
    b \ d ⊆ b \ a := by
  apply sdiff_sdiff_of_inter
  rwa [inter_comm]

private theorem card_other_sdiff {n : ℕ} (a b : Vertex n) :
    (b \ a).card + (a ∩ b).card = b.card := by
  rw [inter_comm]
  exact sdiff_card_add_inter b a

private theorem small_extra_unique {n : ℕ} {s : Vertex n} (hs : s.card ≤ 1)
    {i j : Fin n} (hi : i ∈ s) (hj : j ∈ s) : i = j := by
  by_contra hne
  have hp : ({i, j} : Vertex n) ⊆ s := by simp [insert_subset_iff, hi, hj]
  have hc := card_le_card hp
  simp [hne] at hc
  omega

private theorem remaining_extra_unique {n : ℕ} {a b c : Vertex n}
    (hIc : a ∩ b ⊆ c) (hbc : b \ c ≠ ∅) (hcard : (b \ a).card ≤ 2)
    {i j : Fin n} (hi : i ∈ (b \ a) ∩ c) (hj : j ∈ (b \ a) ∩ c) : i = j := by
  have hp : 0 < ((b \ a) \ c).card := by
    apply card_pos.mpr
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hbc
    exact ⟨x, mem_sdiff.mpr ⟨other_sdiff hIc hx, (mem_sdiff.mp hx).2⟩⟩
  have hc := sdiff_card_add_inter (b \ a) c
  exact small_extra_unique (by omega) hi hj

private theorem misses {n : ℕ} {a b : Vertex n} (h : a \ b ≠ ∅) :
    ∃ x ∈ a, x ∉ b := by
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr h
  exact ⟨x, mem_sdiff.mp hx⟩

private theorem misses_after_two {n : ℕ} {a b c d : Vertex n}
    (hIc : a ∩ b ⊆ c) (hId : a ∩ b ⊆ d) (ha : (a \ b).card ≤ 1)
    (hac : a \ c ≠ ∅) (had : a \ d ≠ ∅) :
    ∃ z ∈ a \ b, z ∉ c ∧ z ∉ d := by
  obtain ⟨z, hz, hz'⟩ := misses hac
  obtain ⟨w, hw, hw'⟩ := misses had
  have hzab := sdiff_sdiff_of_inter hIc (mem_sdiff.mpr ⟨hz, hz'⟩)
  have hwab := sdiff_sdiff_of_inter hId (mem_sdiff.mpr ⟨hw, hw'⟩)
  have he := small_extra_unique ha hzab hwab
  exact ⟨z, hzab, hz', he.symm ▸ hw'⟩

private theorem compl_injective {n : ℕ} {d e : Vertex n} (h : dᶜ = eᶜ) : d = e := by
  simpa using congrArg (fun s : Vertex n => sᶜ) h

/-- At most one legal choice at the penultimate round leaves two vertices
outside the final radii of the first, second, third, fourth and new fires. -/
private theorem delays_unique {n : ℕ} {a b c d e : Vertex n} (hn : 7 ≤ n)
    (ha : Small 2 a) (hb : Small 3 b) (hc : Small 4 c)
    (hba : 1 < distance a b) (hca : 2 < distance a c) (hcb : 1 < distance b c)
    (hd : Small (n - 2) d) (hda : n - 2 - 2 < distance a d)
    (hdb : n - 2 - 3 < distance b d) (hdc : n - 2 - 4 < distance c d)
    (he : Small (n - 2) e) (hea : n - 2 - 2 < distance a e)
    (heb : n - 2 - 3 < distance b e) (hec : n - 2 - 4 < distance c e)
    (hdel : Delays a b c d) (hel : Delays a b c e) : d = e := by
  obtain ⟨hsd, hIc, hId⟩ := delays_structure hn ha hb hc hd hba hdel
  obtain ⟨hse, _, hIe⟩ := delays_structure hn ha hb hc he hba hel
  have ha' := sdiff_card_add_inter a b
  have hb' := card_other_sdiff a b
  have hacard := ha
  have hbcard := hb
  have hccard := hc
  have hdcard := hd
  have hecard := he
  unfold Small at hacard hbcard hccard hdcard hecard
  have two_missing (z : Fin n) (hz : z ∉ b) (hzc : z ∉ c)
      {x : Vertex n} (hIx : a ∩ b ⊆ x) (hsize : x.card = n - 2)
      (hzx : z ∉ x) (hbx : b \ x ≠ ∅) (hcx : c \ x ≠ ∅) :
      ∃ r ∈ (b \ a) ∩ c, xᶜ = {z, r} := by
    obtain ⟨r, hr, hrx⟩ := misses hbx
    have hr' := other_sdiff hIx (mem_sdiff.mpr ⟨hr, hrx⟩)
    have hzr : z ≠ r := fun eq => hz (eq.symm ▸ hr)
    have hcompl := compl_eq_of_two hsize (by omega) hzr hzx hrx
    obtain ⟨y, hy, hyx⟩ := misses hcx
    have hy' : y ∈ ({z, r} : Vertex n) := by
      rw [← hcompl]
      simpa using hyx
    simp only [mem_insert, mem_singleton] at hy'
    have hrc : r ∈ c := by
      rcases hy' with rfl | rfl
      · exact (hzc hy).elim
      · exact hy
    exact ⟨r, mem_inter.mpr ⟨hr', hrc⟩, hcompl⟩
  have uniqueness_two {x y : Vertex n} {z : Fin n} (hbc : b \ c ≠ ∅) (hcard : (b \ a).card ≤ 2)
      (hx : ∃ r ∈ (b \ a) ∩ c, xᶜ = {z, r})
      (hy : ∃ r ∈ (b \ a) ∩ c, yᶜ = {z, r}) : x = y := by
    obtain ⟨r, hr, hr'⟩ := hx
    obtain ⟨q, hq, hq'⟩ := hy
    have eq := remaining_extra_unique hIc hbc hcard hr hq
    exact compl_injective (by rw [hr', hq', eq])
  rcases hsd with ⟨hi, ha2, hb3, hc4, hdsize⟩ | hi
  · have hesize : e.card = n - 2 := by rcases hse with hh | hh <;> omega
    have hac : a \ c ≠ ∅ := missed_of_far (i := 2) (j := 4) hca (by omega)
    obtain ⟨z, hz, hzc, hzd⟩ := misses_after_two hIc hId (by omega) hac
      (missed_of_far hda (by omega))
    obtain ⟨y, hy, _, hye⟩ := misses_after_two hIc hIe (by omega) hac
      (missed_of_far hea (by omega))
    have hze : z ∉ e := (small_extra_unique (by omega) hz hy).symm ▸ hye
    have hzb := (mem_sdiff.mp hz).2
    apply uniqueness_two (missed_of_far (i := 3) (j := 4) hcb (by omega)) (by omega)
    · exact two_missing z hzb hzc hId hdsize hzd
        (missed_of_far hdb (by omega)) (missed_of_far hdc (by omega))
    · exact two_missing z hzb hzc hIe hesize hze
        (missed_of_far heb (by omega)) (missed_of_far hec (by omega))
  · by_cases ha3 : a.card = 3
    · have hac : a \ c ≠ ∅ := missed_of_far (i := 2) (j := 4) hca (by omega)
      obtain ⟨z, hz, hzc, hzd⟩ := misses_after_two hIc hId (by omega) hac
        (missed_of_far hda (by omega))
      obtain ⟨y, hy, _, hye⟩ := misses_after_two hIc hIe (by omega) hac
        (missed_of_far hea (by omega))
      have hze : z ∉ e := (small_extra_unique (by omega) hz hy).symm ▸ hye
      have hzb := (mem_sdiff.mp hz).2
      by_cases hb4 : b.card = 4
      · have hbd := missed_of_far hdb (by omega)
        have hbe := missed_of_far heb (by omega)
        have low {x : Vertex n} (hsmall : Small (n - 2) x) (hzx : z ∉ x)
            (hbx : b \ x ≠ ∅) : x.card = n - 2 := by
          unfold Small at hsmall
          by_contra hs
          have hcomp := compl_eq_of_one (by omega) (by omega) hzx
          obtain ⟨r, hr, hrx⟩ := misses hbx
          have hmem : r ∈ xᶜ := by simpa using hrx
          rw [hcomp, mem_singleton] at hmem
          exact hzb (hmem ▸ hr)
        apply uniqueness_two (missed_of_far (i := 3) (j := 4) hcb (by omega)) (by omega)
        · have hdsize := low hd hzd hbd
          exact two_missing z hzb hzc hId hdsize hzd hbd (missed_of_far hdc (by omega))
        · have hesize := low he hze hbe
          exact two_missing z hzb hzc hIe hesize hze hbe (missed_of_far hec (by omega))
      · have hb3 : b.card = 3 := by omega
        obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (b \ a).card by omega)
        have hpb := (mem_sdiff.mp hp).1
        have low {x : Vertex n} (hIx : a ∩ b ⊆ x) (hx : x.card = n - 2)
            (hzx : z ∉ x) (hbx : n - 2 - 3 < distance b x) : xᶜ = {z, p} := by
          obtain ⟨r, hr, hrx⟩ := misses (missed_of_far hbx (by omega))
          have hmem := other_sdiff hIx (mem_sdiff.mpr ⟨hr, hrx⟩)
          have eq := small_extra_unique (by omega) hmem hp
          exact compl_eq_of_two hx (by omega) (fun hh => hzb (hh.symm ▸ hpb))
            hzx (eq ▸ hrx)
        have shape {x : Vertex n} (hs : Small (n - 2) x) (hIx : a ∩ b ⊆ x)
            (hzx : z ∉ x) (hbx : n - 2 - 3 < distance b x)
            (hcx : n - 2 - 4 < distance c x) :
            xᶜ = if c.card = 4 then {z} else {z, p} := by
          unfold Small at hs
          have excludes (hpc : p ∉ c) (hcomp : xᶜ = {z, p}) : c \ x = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro y hy
            obtain ⟨hyc, hyx⟩ := mem_sdiff.mp hy
            have hy' : y ∈ xᶜ := by simpa using hyx
            rw [hcomp] at hy'
            simp only [mem_insert, mem_singleton] at hy'
            rcases hy' with rfl | rfl
            · exact hzc hyc
            · exact hpc hyc
          by_cases hc4 : c.card = 4
          · rw [ite_eq_left hc4]
            have hbc := missed_of_far (i := 3) (j := 4) hcb (by omega)
            obtain ⟨r, hr, hrc⟩ := misses hbc
            have hr' := other_sdiff hIc (mem_sdiff.mpr ⟨hr, hrc⟩)
            have hpc := small_extra_unique (by omega) hr' hp ▸ hrc
            apply compl_eq_of_one _ (by omega) hzx
            by_contra hx
            exact missed_of_far hcx (by omega) (excludes hpc (low hIx (by omega) hzx hbx))
          · rw [ite_eq_right hc4]
            apply low hIx _ hzx hbx
            by_contra hx
            have hcomp := compl_eq_of_one (by omega) (by omega) hzx
            obtain ⟨r, hr, hrx⟩ := misses (missed_of_far hcx (by omega))
            have hmem : r ∈ xᶜ := by simpa using hrx
            rw [hcomp, mem_singleton] at hmem
            exact hzc (hmem ▸ hr)
        exact compl_injective ((shape hd hId hzd hdb hdc).trans (shape he hIe hze heb hec).symm)
    · have ha2 : a.card = 2 := by omega
      have hai : a ∩ b = a := eq_of_subset_of_card_le inter_subset_left (by omega)
      have hb4 : b.card = 4 := by
        have h := distance_card a b
        omega
      have hccard5 : c.card = 5 := by
        have hsub : a ⊆ c := hai ▸ hIc
        have hdist := distance_card a c
        rw [sdiff_eq_empty_iff_subset.mpr hsub, card_empty] at hdist
        omega
      have hbc := missed_of_far (i := 3) (j := 4) hcb (by omega)
      have shape {x : Vertex n} (hs : Small (n - 2) x) (hIx : a ∩ b ⊆ x)
          (hax : n - 2 - 2 < distance a x) (hbx : n - 2 - 3 < distance b x)
          (hcx : n - 2 - 4 < distance c x) : ∃ r ∈ (b \ a) ∩ c, xᶜ = {r} := by
        unfold Small at hs
        have hax' : a ⊆ x := hai ▸ hIx
        have he := sdiff_eq_empty_iff_subset.mpr hax'
        have hd := distance_card a x
        rw [he, card_empty] at hd
        have hx : x.card = n - 1 := by omega
        obtain ⟨r, hr, hrx⟩ := misses (missed_of_far hbx (by omega))
        have he := compl_eq_of_one hx (by omega) hrx
        obtain ⟨q, hq, hqx⟩ := misses (missed_of_far hcx (by omega))
        have hq' : q ∈ xᶜ := by simpa using hqx
        rw [he, mem_singleton] at hq'
        exact ⟨r, mem_inter.mpr ⟨other_sdiff hIx (mem_sdiff.mpr ⟨hr, hrx⟩), hq' ▸ hq⟩, he⟩
      obtain ⟨r, hr, hr'⟩ := shape hd hId hda hdb hdc
      obtain ⟨q, hq, hq'⟩ := shape he hIe hea heb hec
      have eq := remaining_extra_unique hIc hbc (by omega) hr hq
      exact compl_injective (by rw [hr', hq', eq])


end D5.S3.Combinatorics.Graph.Hypercube.LiminalBurning.UpperGeometry

/-! The Arsonist can finish by round `n - 1` for every capacity `k ≥ 2`
in the cumulative reveal game on the cube of dimension `n ≥ 7`. -/

open Finset
open scoped symmDiff

namespace D5.S3.Combinatorics.Graph.Hypercube.LiminalBurning

open UpperGeometry

private theorem eligible_new {n k : ℕ} {s : State n} {m : Finset (Vertex n)} {a : Vertex n}
    (hm : LegalMenu k s m) (ha : a ∈ m) : a ∈ eligible s m :=
  mem_sdiff.mpr ⟨mem_union_right _ ha,
    fun hb => (mem_sdiff.mp (hm.1 ha)).2 (mem_union_left _ hb)⟩

/-- A bound on the survivors after a prescribed number of propagation steps,
expressed at the current state without making further ignitions. -/
private def Reaches {n : ℕ} (s : State n) (r : ℕ) (x : Vertex n) : Prop :=
  ∃ a ∈ s.burned, distance a x ≤ r

private theorem reaches_zero {n : ℕ} {s : State n} {x : Vertex n} :
    Reaches s 0 x ↔ x ∈ s.burned := by
  simp [Reaches, distance, eq_comm]

private theorem reaches_succ {n r : ℕ} {s : State n} {x : Vertex n} :
    Reaches s (r + 1) x ↔ Reaches s r x ∨ ∃ y, Reaches s r y ∧ Adjacent y x := by
  simp only [Reaches, distance_succ_iff (r := r)]
  constructor
  · rintro ⟨a, ha, hax | ⟨y, hay, hyx⟩⟩
    · exact Or.inl ⟨a, ha, hax⟩
    · exact Or.inr ⟨y, ⟨a, ha, hay⟩, hyx⟩
  · rintro (⟨a, ha, hax⟩ | ⟨y, ⟨a, ha, hay⟩, hyx⟩)
    · exact ⟨a, ha, Or.inl hax⟩
    · exact ⟨a, ha, Or.inr ⟨y, hay, hyx⟩⟩

private theorem reaches_spread {n r : ℕ} {s : State n} {x : Vertex n} :
    Reaches ⟨spread s.burned, s.revealed⟩ r x ↔ Reaches s (r + 1) x := by
  induction r generalizing x with
  | zero =>
    rw [reaches_zero, mem_spread]
    simp only [Reaches, distance_succ_iff (r := 0)]
    simp only [Nat.le_zero, distance, card_eq_zero, Finset.symmDiff_eq_empty]
    constructor
    · rintro (hx | ⟨a, ha, hax⟩)
      · exact ⟨x, hx, Or.inl rfl⟩
      · exact ⟨a, ha, Or.inr ⟨a, rfl, hax⟩⟩
    · rintro ⟨a, ha, rfl | ⟨y, rfl, hyx⟩⟩
      · exact Or.inl ha
      · exact Or.inr ⟨a, ha, hyx⟩
  | succ r ih =>
    simp only [Reaches, distance_succ_iff (r := r)]
    constructor
    · rintro ⟨a, ha, hx | ⟨c, hc, hcx⟩⟩
      · obtain ⟨b, hb, hbx⟩ := ih.mp ⟨a, ha, hx⟩
        exact ⟨b, hb, hbx.trans (by omega)⟩
      · obtain ⟨b, hb, hbc⟩ := ih.mp ⟨a, ha, hc⟩
        exact ⟨b, hb, (distance_succ_iff b x (r + 1)).mpr (Or.inr ⟨c, hbc, hcx⟩)⟩
    · rintro ⟨b, hb, hbx⟩
      rcases (distance_succ_iff b x (r + 1)).mp hbx with h | ⟨c, hc, hcx⟩
      · obtain ⟨a, ha, hax⟩ := ih.mpr ⟨b, hb, h⟩
        exact ⟨a, ha, Or.inl hax⟩
      · obtain ⟨a, ha, hac⟩ := ih.mpr ⟨b, hb, hc⟩
        exact ⟨a, ha, Or.inr ⟨c, hac, hcx⟩⟩

private theorem wins_of_one_remaining {n k r : ℕ} {s : State n} (hk : 0 < k)
    (h : ∀ x y, ¬ Reaches s (r + 1) x → ¬ Reaches s (r + 1) y → x = y) :
    Wins k (r + 1) s := by
  induction r generalizing s with
  | zero =>
    by_cases hf : spread s.burned = univ
    · exact Or.inl hf
    · refine Or.inr fun m hm => ?_
      obtain ⟨a, ha⟩ := eligible_nonempty hk hm hf
      refine ⟨a, ha, eq_univ_of_forall fun x => ?_⟩
      change x ∈ insert a (spread s.burned)
      by_cases hx : x ∈ spread s.burned
      · exact mem_insert_of_mem hx
      · have outside {y : Vertex n} (hy : y ∉ spread s.burned) : ¬ Reaches s 1 y :=
          fun hh => hy (reaches_zero.mp (reaches_spread.mpr hh))
        exact mem_insert.mpr (Or.inl (h x a (outside hx) (outside (mem_sdiff.mp ha).2)))
  | succ r ih =>
    by_cases hf : spread s.burned = univ
    · exact Or.inl hf
    · refine Or.inr fun m hm => ?_
      obtain ⟨a, ha⟩ := eligible_nonempty hk hm hf
      refine ⟨a, ha, ih fun x y hx hy => h x y ?_ ?_⟩
      · intro hh
        obtain ⟨b, hb, hbx⟩ := reaches_spread.mpr hh
        exact hx ⟨b, mem_insert_of_mem hb, hbx⟩
      · intro hh
        obtain ⟨b, hb, hby⟩ := reaches_spread.mpr hh
        exact hy ⟨b, mem_insert_of_mem hb, hby⟩

private def Exposed {n : ℕ} (s : State n) (t : ℕ) (fires : ℕ → Vertex n) : Prop :=
  ∀ x, x ∈ s.burned ↔ ∃ i, 1 ≤ i ∧ i ≤ t ∧ distance (fires i) x ≤ t - i

private theorem exposed_reaches {n t r : ℕ} {s : State n} {fires : ℕ → Vertex n}
    (h : Exposed s t fires) (x : Vertex n) :
    Reaches s r x ↔ ∃ i, 1 ≤ i ∧ i ≤ t ∧ distance (fires i) x ≤ t + r - i := by
  induction r generalizing x with
  | zero => simpa only [reaches_zero, Nat.add_zero] using h x
  | succ r ih =>
    rw [reaches_succ]
    simp only [ih]
    constructor
    · rintro (⟨i, hi, hit, hd⟩ | ⟨y, ⟨i, hi, hit, hd⟩, hyx⟩)
      · exact ⟨i, hi, hit, hd.trans (by omega)⟩
      · have hdy := (distance_succ_iff (fires i) x (t + r - i)).mpr
          (Or.inr ⟨y, hd, hyx⟩)
        exact ⟨i, hi, hit, hdy.trans (by omega)⟩
    · rintro ⟨i, hi, hit, hd⟩
      rcases (distance_succ_iff (fires i) x (t + r - i)).mp (hd.trans (by omega)) with
        hd | ⟨y, hy, hyx⟩
      · exact Or.inl ⟨i, hi, hit, hd⟩
      · exact Or.inr ⟨y, ⟨i, hi, hit, hy⟩, hyx⟩

private theorem exposed_spread {n t : ℕ} {s : State n} {fires : ℕ → Vertex n}
    (h : Exposed s t fires) (x : Vertex n) :
    x ∈ spread s.burned ↔ ∃ i, 1 ≤ i ∧ i ≤ t ∧ distance (fires i) x ≤ t + 1 - i :=
  (reaches_zero.symm.trans reaches_spread).trans (exposed_reaches h x)

private theorem exposed_ignite {n t : ℕ} {s : State n} {fires : ℕ → Vertex n}
    (h : Exposed s t fires) (m : Finset (Vertex n)) (a : Vertex n) :
    Exposed (ignite s m a) (t + 1) (Function.update fires (t + 1) a) := by
  intro x
  change x ∈ insert a (spread s.burned) ↔ _
  rw [mem_insert, exposed_spread h]
  constructor
  · rintro (rfl | ⟨i, hi, hit, hd⟩)
    · exact ⟨t + 1, by omega, le_rfl, by simp [distance]⟩
    · refine ⟨i, hi, by omega, ?_⟩
      simpa [Function.update_of_ne (show i ≠ t + 1 by omega)] using hd
  · rintro ⟨i, hi, hit, hd⟩
    by_cases he : i = t + 1
    · subst i
      exact Or.inl (by simpa [distance, eq_comm] using hd)
    · exact Or.inr ⟨i, hi, by omega, by simpa [Function.update_of_ne he] using hd⟩

private def shift {n : ℕ} (a x : Vertex n) : Vertex n := x ∆ a

private theorem shift_injective {n : ℕ} (a : Vertex n) : Function.Injective (shift a) := by
  intro x y h
  simpa [shift, symmDiff_symmDiff_cancel_right] using congrArg (shift a) h

private theorem shift_distance {n : ℕ} (a x y : Vertex n) :
    distance (shift a x) (shift a y) = distance x y := by
  change ((x ∆ a) ∆ (y ∆ a)).card = (x ∆ y).card
  rw [symmDiff_symmDiff_symmDiff_comm, symmDiff_self, symmDiff_bot]

private theorem shift_first_distance {n : ℕ} (a x : Vertex n) :
    distance a x = (shift a x).card :=
  congrArg card (symmDiff_comm a x)

/-- Two distinct vertices outside all currently available radii at the deadline. -/
private def TwoOutside {n : ℕ} (s : State n) (t : ℕ) : Prop :=
  ∃ x y, x ≠ y ∧ ¬ Reaches s (n - 1 - t) x ∧ ¬ Reaches s (n - 1 - t) y

private theorem wins_of_not_two {n k t : ℕ} {s : State n} (hk : 0 < k)
    (ht : t ≤ n - 2) (hn : 7 ≤ n) (h : ¬ TwoOutside s t) :
    Wins k (n - 1 - t) s := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (show n - 1 - t ≠ 0 by omega)
  rw [hr]
  apply wins_of_one_remaining hk
  intro x y hx hy
  by_contra hnex
  exact h ⟨x, y, hnex, hr.symm ▸ hx, hr.symm ▸ hy⟩

private theorem high_orbit {n t : ℕ} {s : State n} {fires : ℕ → Vertex n}
    (h : Exposed s t fires) (ht : 1 ≤ t) (hT : t ≤ n - 1) {x : Vertex n}
    (hx : ¬ Reaches s (n - 1 - t) x) : n - 1 ≤ (shift (fires 1) x).card := by
  by_contra hh
  apply hx
  apply (exposed_reaches h x).mpr
  refine ⟨1, le_rfl, ht, ?_⟩
  rw [shift_first_distance]
  omega

private theorem final_far {n t i : ℕ} {s : State n} {fires : ℕ → Vertex n}
    (h : Exposed s t fires) (hi : 1 ≤ i) (hit : i ≤ t)
    {x : Vertex n} (hx : ¬ Reaches s (n - 1 - t) x) :
    Far i (shift (fires 1) (fires i)) (shift (fires 1) x) := by
  unfold Far
  rw [shift_distance]
  by_contra! hd
  exact hx ((exposed_reaches h x).mpr ⟨i, hi, hit, hd.trans (by omega)⟩)

private theorem small_if_two {n t : ℕ} {s : State n} {fires : ℕ → Vertex n}
    (h : Exposed s t fires) (hT : t ≤ n - 2) (hn : 7 ≤ n) (ht : 1 ≤ t)
    (hout : TwoOutside s t) {i : ℕ} (hi : 1 ≤ i) (hit : i ≤ t) :
    (shift (fires 1) (fires i)).card ≤ i + 1 := by
  obtain ⟨x, y, _, hx, _⟩ := hout
  by_contra! hbig
  exact high_covers (show i ≤ n - 2 by omega) (by omega : i + 2 ≤ (shift (fires 1) (fires i)).card)
    (high_orbit h ht (by omega) hx) (final_far h hi hit hx)

private theorem twice_fresh {n t : ℕ} {s : State n} {fires : ℕ → Vertex n}
    (hn : 7 ≤ n) (ht : t + 1 = n - 2) (hx : Exposed s t fires)
    (hout : TwoOutside s t)
    (hr : ∀ x, n - 1 ≤ (shift (fires 1) x).card → x ∈ s.revealed → x ∈ s.burned) :
    2 ≤ (fresh s).card := by
  let u := shift (fires 1) univ
  have hu : shift (fires 1) u = univ := by simp [u, shift]
  have hucard : (shift (fires 1) u).card = n := by simp [hu]
  obtain ⟨v, hv, hvr⟩ : ∃ v, v ≠ u ∧ ¬ Reaches s (n - 1 - t) v := by
    obtain ⟨x, y, hxy, hx', hy'⟩ := hout
    by_cases he : x = u
    · exact ⟨y, fun h => hxy (he.trans h.symm), hy'⟩
    · exact ⟨x, he, hx'⟩
  have hvb : v ∉ spread s.burned := by
    intro h
    obtain ⟨i, hi, hit, hd⟩ := (exposed_spread hx v).mp h
    exact hvr ((exposed_reaches hx v).mpr ⟨i, hi, hit, hd.trans (by omega)⟩)
  have hub : u ∉ spread s.burned := by
    intro h
    obtain ⟨i, hi, hit, hd⟩ := (exposed_spread hx u).mp h
    have hsmall := small_if_two hx (by omega) hn (by omega) hout hi hit
    have hdist := distance_card (shift (fires 1) (fires i)) (shift (fires 1) u)
    rw [shift_distance, hucard] at hdist
    omega
  have add_fresh {x : Vertex n} (hc : n - 1 ≤ (shift (fires 1) x).card)
      (hb : x ∉ spread s.burned) : x ∈ fresh s := by
    have hnr : x ∉ s.revealed := fun h =>
      hb ((mem_spread _ _).mpr (Or.inl (hr x hc h)))
    simp [fresh, hb, hnr]
  have hup := add_fresh (by omega : n - 1 ≤ (shift (fires 1) u).card) hub
  have hvp := add_fresh (high_orbit hx (by omega) (by omega) hvr) hvb
  have hpair : ({v, u} : Finset (Vertex n)) ⊆ fresh s := by
    simp [insert_subset_iff, hup, hvp]
  simpa [hv] using card_le_card hpair

private theorem bad_penultimate_unique {n t : ℕ} {s : State n} {fires : ℕ → Vertex n}
    {m : Finset (Vertex n)} {d e : Vertex n}
    (hn : 7 ≤ n) (ht : t + 1 = n - 2) (hx : Exposed s t fires)
    (hout : TwoOutside s t)
    (hmin : ∀ i, 2 ≤ i → i ≤ t → i ≤ (shift (fires 1) (fires i)).card)
    (hsep : ∀ i j, 1 ≤ i → i < j → j ≤ t → j - i < distance (fires i) (fires j))
    (hd : d ∈ eligible s m) (he : e ∈ eligible s m)
    (hbad_d : TwoOutside (ignite s m d) (t + 1))
    (hbad_e : TwoOutside (ignite s m e) (t + 1)) : d = e := by
  let center := fires 1
  have legal_dist {a : Vertex n} (ha : a ∈ eligible s m) {i : ℕ}
      (hi : 1 ≤ i) (hit : i ≤ t) : t + 1 - i < distance (fires i) a := by
    by_contra! h
    exact (mem_sdiff.mp ha).2 ((exposed_spread hx a).mpr ⟨i, hi, hit, h⟩)
  have small (i : ℕ) (hi : 2 ≤ i) (hit : i ≤ t) : Small i (shift center (fires i)) :=
    ⟨hmin i hi hit, small_if_two hx (by omega) hn (by omega) hout (by omega) hit⟩
  have last {a : Vertex n} (ha : a ∈ eligible s m) (hbad : TwoOutside (ignite s m a) (t + 1)) :
      Small (n - 2) (shift center a) ∧
        Delays (shift center (fires 2)) (shift center (fires 3))
          (shift center (fires 4)) (shift center a) := by
    have hex := exposed_ignite hx m a
    have hcenter : Function.update fires (t + 1) a 1 = center :=
      Function.update_of_ne (by omega) _ _
    have hlast : Function.update fires (t + 1) a (t + 1) = a := by simp
    have hmin' := legal_dist ha (i := 1) le_rfl (by omega)
    rw [shift_first_distance] at hmin'
    change t + 1 - 1 < (shift center a).card at hmin'
    have hmax := small_if_two hex (by omega) hn (by omega) hbad
      (show 1 ≤ t + 1 by omega) le_rfl
    rw [hcenter, hlast, ht] at hmax
    refine ⟨⟨by omega, hmax⟩, ?_⟩
    obtain ⟨v, w, hne, hv, hw⟩ := hbad
    have survivor {x : Vertex n} (h : ¬ Reaches (ignite s m a) (n - 1 - (t + 1)) x) :
        n - 1 ≤ (shift center x).card ∧
          Far 2 (shift center (fires 2)) (shift center x) ∧
          Far 3 (shift center (fires 3)) (shift center x) ∧
          Far 4 (shift center (fires 4)) (shift center x) ∧
          Far (n - 2) (shift center a) (shift center x) := by
      have hweight := high_orbit hex (by omega) (by omega) h
      rw [hcenter] at hweight
      refine ⟨hweight, ?_⟩
      have early (i : ℕ) (hi : 1 ≤ i) (hit : i ≤ t) :
          Far i (shift center (fires i)) (shift center x) := by
        have hf := final_far hex hi (show i ≤ t + 1 by omega) h
        rwa [hcenter, Function.update_of_ne (show i ≠ t + 1 by omega)] at hf
      have hf := final_far hex (show 1 ≤ t + 1 by omega) le_rfl h
      rw [hcenter, hlast, ht] at hf
      exact ⟨early 2 (by omega) (by omega), early 3 (by omega) (by omega),
        early 4 (by omega) (by omega), hf⟩
    exact ⟨shift center v, shift center w, fun eq => hne (shift_injective center eq),
      (survivor hv).1, (survivor hw).1, (survivor hv).2, (survivor hw).2⟩
  obtain ⟨hds, hdd⟩ := last hd hbad_d
  obtain ⟨hes, hed⟩ := last he hbad_e
  have sep (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hjt : j ≤ t) :
      j - i < distance (shift center (fires i)) (shift center (fires j)) := by
    rw [shift_distance]
    exact hsep i j hi hij hjt
  have late {a : Vertex n} (ha : a ∈ eligible s m) (i : ℕ) (hi : 1 ≤ i) (hit : i ≤ t) :
      n - 2 - i < distance (shift center (fires i)) (shift center a) := by
    rw [shift_distance, ← ht]
    exact legal_dist ha hi hit
  apply shift_injective center
  exact delays_unique hn (small 2 (by omega) (by omega)) (small 3 (by omega) (by omega))
    (small 4 (by omega) (by omega)) (sep 2 3 (by omega) (by omega) (by omega))
    (sep 2 4 (by omega) (by omega) (by omega)) (sep 3 4 (by omega) (by omega) (by omega))
    hds (late hd 2 (by omega) (by omega)) (late hd 3 (by omega) (by omega))
    (late hd 4 (by omega) (by omega))
    hes (late he 2 (by omega) (by omega)) (late he 3 (by omega) (by omega))
    (late he 4 (by omega) (by omega)) hdd hed

private theorem strategy_from_history {n k : ℕ} (hn : 7 ≤ n) (hk : 2 ≤ k) (r : ℕ)
    {t : ℕ} {s : State n} {fires : ℕ → Vertex n}
    (ht : 1 ≤ t) (deadline : t + (r + 2) = n - 1)
    (hx : Exposed s t fires)
    (hsep : ∀ i j, 1 ≤ i → i < j → j ≤ t → j - i < distance (fires i) (fires j))
    (hreveal : 2 ≤ t → ∀ x, n - 1 ≤ (shift (fires 1) x).card →
      x ∈ s.revealed → x ∈ s.burned) : Wins k (r + 2) s := by
  induction r generalizing t s fires with
  | zero =>
    have hpen : t + 1 = n - 2 := by omega
    by_cases hout : TwoOutside s t
    · by_cases hfull : spread s.burned = univ
      · exact Or.inl hfull
      · refine Or.inr fun m hm => ?_
        have hf := twice_fresh hn hpen hx hout (hreveal (by omega))
        have hmc : 2 ≤ m.card := by rw [hm.2]; omega
        obtain ⟨d, hd⟩ := card_pos.mp (show 0 < m.card by omega)
        obtain ⟨e, he, hne⟩ : ∃ e ∈ m, e ≠ d := by
          have hcard := card_erase_add_one hd
          obtain ⟨e, he⟩ := card_pos.mp (show 0 < (m.erase d).card by omega)
          exact ⟨e, (mem_erase.mp he).2, (mem_erase.mp he).1⟩
        have hd' := eligible_new hm hd
        have he' := eligible_new hm he
        have hmin (i : ℕ) (hi : 2 ≤ i) (hit : i ≤ t) : i ≤ (shift (fires 1) (fires i)).card := by
          have hs := hsep 1 i (by omega) (by omega) hit
          rw [shift_first_distance] at hs
          omega
        by_cases hbad_d : TwoOutside (ignite s m d) (t + 1)
        · have hgood_e : ¬ TwoOutside (ignite s m e) (t + 1) :=
            fun hbad_e => hne (bad_penultimate_unique hn hpen hx hout hmin hsep
                hd' he' hbad_d hbad_e).symm
          refine ⟨e, he', ?_⟩
          have hw := wins_of_not_two (k := k) (by omega) (by omega) hn hgood_e
          rwa [show n - 1 - (t + 1) = 1 by omega] at hw
        · refine ⟨d, hd', ?_⟩
          have hw := wins_of_not_two (k := k) (by omega) (by omega) hn hbad_d
          rwa [show n - 1 - (t + 1) = 1 by omega] at hw
    · have hw := wins_of_not_two (k := k) (by omega) (by omega) hn hout
      rwa [show n - 1 - t = 2 by omega] at hw
  | succ r ih =>
    by_cases hfull : spread s.burned = univ
    · exact Or.inl hfull
    · refine Or.inr fun m hm => ?_
      by_cases hgood : ∃ a ∈ eligible s m, ¬ TwoOutside (ignite s m a) (t + 1)
      · obtain ⟨a, ha, hgood⟩ := hgood
        refine ⟨a, ha, ?_⟩
        have hw := wins_of_not_two (k := k) (by omega) (by omega) hn hgood
        rwa [show n - 1 - (t + 1) = r + 2 by omega] at hw
      · obtain ⟨a, ha⟩ := eligible_nonempty (by omega : 0 < k) hm hfull
        refine ⟨a, ha, ih (by omega) (by omega) (exposed_ignite hx m a) ?_ ?_⟩
        · intro i j hi hij hj
          by_cases hj' : j = t + 1
          · subst j
            rw [Function.update_self, Function.update_of_ne (show i ≠ t + 1 by omega)]
            by_contra! hd
            exact (mem_sdiff.mp ha).2 ((exposed_spread hx a).mpr ⟨i, hi, by omega, hd⟩)
          · have hi' : i ≠ t + 1 := by omega
            rw [Function.update_of_ne hj', Function.update_of_ne hi']
            exact hsep i j hi hij (by omega)
        · intro _ x hweight hxr
          change x ∈ insert a (spread s.burned)
          by_cases hxb : x ∈ spread s.burned
          · exact mem_insert_of_mem hxb
          · have hxe : x ∈ eligible s m := mem_sdiff.mpr ⟨hxr, hxb⟩
            have hout : TwoOutside (ignite s m x) (t + 1) := by
              by_contra h
              exact hgood ⟨x, hxe, h⟩
            have hs := small_if_two (exposed_ignite hx m x) (by omega) hn (by omega) hout
              (show 1 ≤ t + 1 by omega) le_rfl
            rw [Function.update_of_ne (show 1 ≠ t + 1 by omega)] at hweight hs
            rw [Function.update_self] at hs
            omega

/-- For every dimension at least seven and capacity at least two, the Arsonist
wins within `n - 1` rounds under the cumulative reveal rule. -/
theorem fixed_k_upper (n k : ℕ) (hn : 7 ≤ n) (hk : 2 ≤ k) :
    Wins k (n - 1) (initial n) := by
  obtain ⟨r, hr⟩ : ∃ r, n - 1 = (r + 2) + 1 := ⟨n - 4, by omega⟩
  rw [hr]
  refine Or.inr fun m hm => ?_
  have hfull : spread (initial n).burned ≠ univ := by
    have hz : spread (initial n).burned = ∅ := by simp [initial, spread]
    rw [hz]
    exact fun h => Finset.notMem_empty (∅ : Vertex n) (h.symm ▸ mem_univ _)
  obtain ⟨a, ha⟩ := eligible_nonempty (by omega : 0 < k) hm hfull
  refine ⟨a, ha, strategy_from_history hn hk r (t := 1) (fires := fun _ => a)
      (by omega) (by omega) ?_ (by omega) (by omega)⟩
  intro x
  change x ∈ insert a (spread (∅ : Finset (Vertex n))) ↔ _
  have hz : spread (∅ : Finset (Vertex n)) = ∅ := by simp [spread]
  rw [hz, insert_empty_eq, mem_singleton]
  constructor
  · rintro rfl
    exact ⟨1, le_rfl, le_rfl, by simp [distance]⟩
  · rintro ⟨i, h₁, hi, hd⟩
    have : i = 1 := by omega
    subst i
    simpa [distance, eq_comm] using hd

end D5.S3.Combinatorics.Graph.Hypercube.LiminalBurning
