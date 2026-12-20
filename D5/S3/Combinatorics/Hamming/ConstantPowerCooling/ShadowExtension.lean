/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ShadowExtension
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/ShadowExtension
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: A common extension of the core and exterior in a pair-avoiding shadow. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CoreExpansion

/-! Common extensions on a support of size twice the uniformity plus one. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

variable {V : Type*} [DecidableEq V]

private def tightBlock (G : SimpleGraph V) (C R B D : Finset V) : Prop :=
  B ⊆ C ∧ D ⊆ R ∧ B.card = D.card + 1 ∧ ∀ y ∈ C \ B, ∀ z ∈ D, G.Adj y z

private theorem block_cut (G : SimpleGraph V) (C R : Finset V)
    (eq : R.card + 1 = C.card)
    (ex : ∀ D ⊆ R, D.Nonempty → ∀ B ⊆ C,
      (∀ y ∈ C \ B, ∀ z ∈ D, G.Adj y z) → D.card + 1 ≤ B.card)
    (a : V) (ha : a ∈ C) (z : V) (hz : z ∈ R) :
    ∃ B ⊆ C, a ∈ B ∧ (C \ B).Nonempty ∧
      ∀ H D, tightBlock G C R H D → ∀ i ∈ B, i ∈ H → ∀ j ∈ C \ B, j ∈ H → z ∈ D := by
  classical
  let L := C.powerset.filter fun B => ∃ D, tightBlock G C R B D ∧ z ∉ D
  have one : ({a} : Finset V) ∈ L := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by simp [ha]), ∅, ?_, by simp⟩
    simp [tightBlock, ha]
  obtain ⟨B, hb, mx⟩ := Finset.exists_max_image (L.filter fun B => a ∈ B)
    Finset.card ⟨{a}, Finset.mem_filter.mpr ⟨one, by simp⟩⟩
  obtain ⟨bl, ab⟩ := Finset.mem_filter.mp hb
  obtain ⟨_, E, ⟨bc, er, be, ce⟩, ze⟩ := Finset.mem_filter.mp bl
  have lt : E.card < R.card := Finset.card_lt_card ⟨er, fun h => ze (h hz)⟩
  have out : (C \ B).Nonempty := by
    have n := Finset.card_sdiff_add_card_eq_card bc
    exact Finset.card_pos.mp (show 0 < (C \ B).card by omega)
  refine ⟨B, bc, ab, out, ?_⟩
  rintro H D ⟨hc, dr, hd, cd⟩ i ib ih j hj jh
  by_contra zd
  have inter : (E ∩ D).card + 1 ≤ (B ∩ H).card := by
    by_cases k : (E ∩ D).Nonempty
    · apply ex _ (fun _ h => er (Finset.mem_inter.mp h).1) k _
        (fun _ h => bc (Finset.mem_inter.mp h).1)
      intro y hy v hv
      obtain ⟨yc, yn⟩ := Finset.mem_sdiff.mp hy
      by_cases yb : y ∈ B
      · exact cd y (Finset.mem_sdiff.mpr ⟨yc, fun yh => yn (Finset.mem_inter.mpr ⟨yb, yh⟩)⟩)
          v (Finset.mem_inter.mp hv).2
      exact ce y (Finset.mem_sdiff.mpr ⟨yc, yb⟩) v (Finset.mem_inter.mp hv).1
    rw [Finset.not_nonempty_iff_eq_empty.mp k, Finset.card_empty]
    exact Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr ⟨ib, ih⟩⟩
  have un : ∀ y ∈ C \ (B ∪ H), ∀ v ∈ E ∪ D, G.Adj y v := by
    intro y hy v hv
    obtain ⟨yc, yn⟩ := Finset.mem_sdiff.mp hy
    exact (Finset.mem_union.mp hv).elim
      (ce y (Finset.mem_sdiff.mpr ⟨yc, fun h => yn (Finset.mem_union_left _ h)⟩) v)
      (cd y (Finset.mem_sdiff.mpr ⟨yc, fun h => yn (Finset.mem_union_right _ h)⟩) v)
  have sub := Finset.union_subset bc hc
  have sr := Finset.union_subset er dr
  have nu : (B ∪ H).card = (E ∪ D).card + 1 := by
    have u := Finset.card_union_add_card_inter E D
    have v := Finset.card_union_add_card_inter B H
    have lo : (E ∪ D).card + 1 ≤ (B ∪ H).card := by
      by_cases k : (E ∪ D).Nonempty
      · exact ex _ sr k _ sub un
      rw [Finset.not_nonempty_iff_eq_empty.mp k, Finset.card_empty]
      exact Finset.card_pos.mpr ⟨a, Finset.mem_union_left _ ab⟩
    omega
  have big : B ∪ H ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub,
    E ∪ D, ⟨sub, sr, nu, un⟩, fun h => (Finset.mem_union.mp h).elim ze zd⟩
  exact (not_lt_of_ge (mx _ (Finset.mem_filter.mpr ⟨big, Finset.mem_union_left _ ab⟩)))
    (Finset.card_lt_card ⟨Finset.subset_union_left, fun h =>
      (Finset.mem_sdiff.mp hj).2 (h (Finset.mem_union_right _ jh))⟩)

private theorem force_pair (G : SimpleGraph V) (C R : Finset V)
    (eq : R.card + 1 = C.card)
    (ex : ∀ D ⊆ R, D.Nonempty → ∀ B ⊆ C,
      (∀ y ∈ C \ B, ∀ z ∈ D, G.Adj y z) → D.card + 1 ≤ B.card)
    (z w : V) (hz : z ∈ R) (hw : w ∈ R) :
    ∃ i ∈ C, ∃ j ∈ C, i ≠ j ∧
      ∀ H D, tightBlock G C R H D → i ∈ H → j ∈ H → z ∈ D ∧ w ∈ D := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
  obtain ⟨B, bc, ab, ⟨x, hx⟩, p⟩ := block_cut G C R eq ex a ha z hz
  obtain ⟨E, ec, ae, ⟨y, hy⟩, q⟩ := block_cut G C R eq ex a ha w hw
  obtain ⟨xc, xb⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨yc, ye⟩ := Finset.mem_sdiff.mp hy
  by_cases xe : x ∈ E
  · by_cases yb : y ∈ B
    · exact ⟨x, xc, y, yc, fun e => xb (e.symm ▸ yb), fun H D t i j =>
        ⟨p H D t y yb j x hx i, q H D t x xe i y hy j⟩⟩
    exact ⟨a, ha, y, yc, fun e => ye (e ▸ ae), fun H D t i j =>
      ⟨p H D t a ab i y (Finset.mem_sdiff.mpr ⟨yc, yb⟩) j, q H D t a ae i y hy j⟩⟩
  exact ⟨a, ha, x, xc, fun e => xb (e ▸ ab), fun H D t i j =>
    ⟨p H D t a ab i x hx j, q H D t a ae i x (Finset.mem_sdiff.mpr ⟨xc, xe⟩) j⟩⟩

variable [Fintype V]

private theorem core_mem {F : Finset (Finset V)} {y : V} :
    y ∈ commonCore F ↔ ∀ A ∈ F, y ∈ A := by simp [commonCore]

private theorem extend_pair (G : SimpleGraph V) (r : ℕ)
    (free : G.CliqueFree (r + 1 + 1))
    (avoid : ∀ x y : V, x ≠ y → ∃ A : Finset V,
      x ∉ A ∧ y ∉ A ∧ G.IsClique (A : Set V) ∧ A.card = r)
    (F : Finset (Finset V)) (hf : F.Nonempty)
    (full : ∀ A : Finset V, A ∈ F ↔ G.IsClique (A : Set V) ∧ A.card = r + 1)
    (C U R : Finset V) (cdef : C = commonCore F) (udef : U = F.biUnion id)
    (rdef : R = Finset.univ \ U) (eq : R.card + 1 = C.card)
    (ex : ∀ D ⊆ R, D.Nonempty → ∀ B ⊆ C,
      (∀ y ∈ C \ B, ∀ z ∈ D, G.Adj y z) → D.card + 1 ≤ B.card)
    (z w : V) (hz : z ∈ R) (hw : w ∈ R) :
    (z ≠ w → G.Adj z w) ∧ ∃ M ∈ F, ∀ v ∈ M, v ∉ C → G.Adj z v ∧ G.Adj w v := by
  obtain ⟨i, ic, j, jc, ij, force⟩ := force_pair G C R eq ex z w hz hw
  obtain ⟨A, ia, ja, ca, na⟩ := avoid i j ij
  let D := A \ U
  let B := C \ A
  let M := C ∪ (A ∩ U)
  have cu : C ⊆ U := by
    obtain ⟨T, ht⟩ := hf
    rw [cdef, udef]
    exact fun v hv => Finset.mem_biUnion.mpr ⟨T, ht, core_mem.mp hv T ht⟩
  have edge (y : V) (hy : y ∈ C) (v : V) (hv : v ∈ M) (ne : y ≠ v) : G.Adj y v := by
    have vu : v ∈ U := (Finset.mem_union.mp hv).elim (fun h => cu h)
      (fun h => (Finset.mem_inter.mp h).2)
    rw [udef] at vu
    rw [cdef] at hy
    obtain ⟨T, ht, vt⟩ := Finset.mem_biUnion.mp vu
    exact ((full T).mp ht).1 (core_mem.mp hy T ht) vt ne
  have cm : G.IsClique (M : Set V) := by
    intro y hy v hv ne
    rcases Finset.mem_union.mp hy with h | h
    · exact edge y h v hv ne
    rcases Finset.mem_union.mp hv with k | k
    · exact (edge v k y hy ne.symm).symm
    exact ca (Finset.mem_inter.mp h).1 (Finset.mem_inter.mp k).1 ne
  have top : M.card ≤ r + 1 := by
    by_contra! gt
    obtain ⟨T, sub, n⟩ := Finset.exists_subset_card_eq (show r + 1 + 1 ≤ M.card from gt)
    exact free T ⟨fun _ h _ k e => cm (sub h) (sub k) e, n⟩
  have ds : D ⊆ R := by
    rw [rdef]
    exact fun _ h => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp h).2⟩
  have bs : B ⊆ C := fun _ h => (Finset.mem_sdiff.mp h).1
  have bi : i ∈ B := Finset.mem_sdiff.mpr ⟨ic, ia⟩
  have bj : j ∈ B := Finset.mem_sdiff.mpr ⟨jc, ja⟩
  have low : 1 < B.card := Finset.one_lt_card.mpr ⟨i, bi, j, bj, ij⟩
  have size : M.card + D.card = r + B.card := by
    have e : C ∩ (A ∩ U) = C ∩ A := by
      ext v
      simp only [Finset.mem_inter]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, cu h.1⟩⟩
    have a := Finset.card_union_add_card_inter C (A ∩ U)
    rw [e] at a
    have b := Finset.card_sdiff_add_card_inter C A
    have d := Finset.card_sdiff_add_card_inter A U
    unfold M D B
    omega
  have cross : ∀ y ∈ C \ B, ∀ v ∈ D, G.Adj y v := by
    intro y hy v hv
    obtain ⟨yc, yn⟩ := Finset.mem_sdiff.mp hy
    have ya : y ∈ A := by
      by_contra n
      exact yn (Finset.mem_sdiff.mpr ⟨yc, n⟩)
    obtain ⟨va, vn⟩ := Finset.mem_sdiff.mp hv
    exact ca ya va (fun e => vn (e ▸ cu yc))
  have lower := ex D ds (Finset.card_pos.mp (by omega)) B bs cross
  obtain ⟨zd, wd⟩ := force B D ⟨bs, ds, by omega, cross⟩ bi bj
  have ok (u : V) (hu : u ∈ D) (v : V) (hv : v ∈ M) (h : v ∉ C) : G.Adj u v := by
    obtain ⟨va, vu⟩ := Finset.mem_inter.mp ((Finset.mem_union.mp hv).resolve_left h)
    obtain ⟨ua, un⟩ := Finset.mem_sdiff.mp hu
    exact ca ua va (fun e => un (e.symm ▸ vu))
  exact ⟨fun e => ca (Finset.mem_sdiff.mp zd).1 (Finset.mem_sdiff.mp wd).1 e,
    M, (full M).mpr ⟨cm, by omega⟩, fun v hv h => ⟨ok z zd v hv h, ok w wd v hv h⟩⟩

theorem shadow_common_extension (r : ℕ) (nv : Fintype.card V = 2 * r + 1)
    (W : Finset (Finset V)) (uniform : ∀ A ∈ W, A.card = r)
    (avoid : ∀ x y : V, x ≠ y → ∃ A ∈ W, x ∉ A ∧ y ∉ A)
    (free : (packedGraph W id).CliqueFree (r + 1 + 1))
    (F : Finset (Finset V)) (hf : F.Nonempty)
    (full : ∀ A : Finset V, A ∈ F ↔
      (packedGraph W id).IsClique (A : Set V) ∧ A.card = r + 1) :
    let C := commonCore F
    let U := F.biUnion id
    let R := Finset.univ \ U
    C.Nonempty ∧ R.card + 1 = C.card ∧ (U \ C).card = 2 * (r + 1 - C.card) ∧
      ∃ T ⊆ U \ C, T.card = r + 1 - C.card ∧
        (packedGraph W id).IsClique (↑(C ∪ T) : Set V) ∧
        (packedGraph W id).IsClique (↑(R ∪ T) : Set V) := by
  let G := packedGraph W id
  let C := commonCore F
  let U := F.biUnion id
  let R := Finset.univ \ U
  have av (x y : V) (ne : x ≠ y) : ∃ A : Finset V,
      x ∉ A ∧ y ∉ A ∧ G.IsClique (A : Set V) ∧ A.card = r := by
    obtain ⟨A, ha, xa, ya⟩ := avoid x y ne
    exact ⟨A, xa, ya, fun u hu v hv e => (packedGraph_adj_iff W id u v).mpr
      ⟨A, ha, hu, Finset.mem_erase.mpr ⟨e.symm, hv⟩⟩, uniform A ha⟩
  obtain ⟨cn, eq, np, ex⟩ := maximum_core_expansion G r nv free av F hf full
  refine ⟨cn, eq, np, ?_⟩
  have pair := extend_pair G r free av F hf full C U R rfl rfl rfl eq ex
  have tight : (commonCore F).card + (F.biUnion id).card = 2 * (r + 1) := by
    have n : R.card + U.card = 2 * r + 1 := by
      rw [← nv, ← Finset.card_univ]
      exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
    change R.card + 1 = C.card at eq
    change C.card + U.card = _
    omega
  let ok := fun z v : V => v ∉ C → G.Adj z v
  have localPair (D : Finset V) (ds : D ⊆ R) (nd : D.card ≤ 2) :
      ∃ A ∈ F, ∀ w ∈ D, ∀ v ∈ A, ok w v := by
    by_cases dn : D.Nonempty
    · obtain ⟨z, hz⟩ := dn
      have aux (w : V) (hw : w ∈ D) (cover : ∀ u ∈ D, u = z ∨ u = w) :
          ∃ A ∈ F, ∀ u ∈ D, ∀ v ∈ A, ok u v := by
        obtain ⟨M, hm, p⟩ := (pair z w (ds hz) (ds hw)).2
        refine ⟨M, hm, ?_⟩
        intro u hu v hv h
        rcases cover u hu with e | e
        · subst u
          exact (p v hv h).1
        · subst u
          exact (p v hv h).2
      by_cases k : ∃ w ∈ D, z ≠ w
      · obtain ⟨w, hw, zw⟩ := k
        apply aux w hw
        intro u hu
        by_contra! bad
        exact (not_lt_of_ge nd) (Finset.two_lt_card_iff.mpr
          ⟨u, z, w, hu, hz, hw, bad.1, bad.2, zw⟩)
      exact aux z hz fun u hu => Or.inl (by
        by_contra h
        exact k ⟨u, hu, Ne.symm h⟩)
    obtain ⟨A, ha⟩ := hf
    exact ⟨A, ha, fun w hw => (dn ⟨w, hw⟩).elim⟩
  obtain ⟨M, hm, all⟩ := tight_clique_pairwise_gluing G (r + 1) free F
    (fun A h => (full A).mp h) tight (fun A h n _ => (full A).mpr ⟨h, n⟩) ok R localPair
  obtain ⟨cm, nm⟩ := (full M).mp hm
  have sub : C ⊆ M := fun _ h => core_mem.mp h M hm
  refine ⟨M \ C, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨vm, vc⟩ := Finset.mem_sdiff.mp hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨M, hm, vm⟩, vc⟩
  · rw [Finset.card_sdiff_of_subset sub, nm]
  · have s : C ∪ (M \ C) ⊆ M := Finset.union_subset sub
      (fun _ h => (Finset.mem_sdiff.mp h).1)
    exact fun _ i _ j e => cm (s i) (s j) e
  · intro u hu v hv e
    rcases Finset.mem_union.mp hu with h | h <;> rcases Finset.mem_union.mp hv with k | k
    · exact (pair u v h k).1 e
    · exact all u h v (Finset.mem_sdiff.mp k).1 (Finset.mem_sdiff.mp k).2
    · exact (all v k u (Finset.mem_sdiff.mp h).1 (Finset.mem_sdiff.mp h).2).symm
    · exact cm (Finset.mem_sdiff.mp h).1 (Finset.mem_sdiff.mp k).1 e

theorem shadow_common_extension_19 (nv : Fintype.card V = 19)
    (W : Finset (Finset V)) (uniform : ∀ A ∈ W, A.card = 9)
    (avoid : ∀ x y : V, x ≠ y → ∃ A ∈ W, x ∉ A ∧ y ∉ A)
    (free : (packedGraph W id).CliqueFree 11)
    (F : Finset (Finset V)) (hf : F.Nonempty)
    (full : ∀ A : Finset V, A ∈ F ↔
      (packedGraph W id).IsClique (A : Set V) ∧ A.card = 10) :
    let C := commonCore F
    let U := F.biUnion id
    let R := Finset.univ \ U
    C.Nonempty ∧ R.card + 1 = C.card ∧ (U \ C).card = 2 * (10 - C.card) ∧
      ∃ T ⊆ U \ C, T.card = 10 - C.card ∧
        (packedGraph W id).IsClique (↑(C ∪ T) : Set V) ∧
        (packedGraph W id).IsClique (↑(R ∪ T) : Set V) := by
  exact shadow_common_extension 9 nv W uniform avoid free F hf full

end CPECCBridge
