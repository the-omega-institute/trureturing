/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/CentralChord
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Pell necessity when a central horizontal chord divides the four pieces. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.ChordCase
import D5.S3.Geometry.Polygons.Roldan.FourPiece.JunctionRegions

/-! Pell necessity when a central horizontal chord divides the four pieces. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open D5.S3.Geometry.Polygons.Roldan.Lattice
open D5.S3.Geometry.Polygons.Roldan.Interfaces
open D5.S3.Geometry.Polygons.Roldan.Classification
open D5.S3.Geometry.Polygons.Roldan.TwoChord
  (Symmetry image_eq_of_mem congruent_trans congruent_symm cells_eq_of_region_eq)
open Set

private theorem classify_upper_half {n : ℤ} {p : Pieces4} {i j : Fin 4}
    (hn : 2 ≤ n) (hp : Partitions n p) (hd : defect p < n)
    (hne : i ≠ j)
    (hcover : piece p i ∪ piece p j = (hex n).region ∩ Axis.upper .y 0) :
    (∃ t : Fin 4, (t = i ∨ t = j) ∧ ∃ k : ℤ, 0 < k ∧ k < n ∧
      piece p t = (top n (n-k)).region) ∨
      ∃ t : Fin 4, (t = i ∨ t = j) ∧ ∃ k : ℤ, -n ≤ k ∧ k ≤ 0 ∧
        area p t = 2*n*(n+k) ∧ Congruent (piece p t) (halfParallelogram n k).region := by
  obtain ⟨a,k,b,hi,hj⟩ := hp.split_upper_half_by_cut (by omega) hne hcover
  have transverse {q : Pieces4} (hq : Partitions n q) (hdq : defect q < n)
      {r s : Fin 4} (k : ℤ)
      (hr : piece q r = (hex n).region ∩ Axis.upper .y 0 ∩ Axis.lower .x k)
      (hs : piece q s = (hex n).region ∩ Axis.upper .y 0 ∩ Axis.upper .x k) :
      -n ≤ k ∧ k ≤ 0 ∧ area q r = 2*n*(n+k) ∧
        piece q r = (halfParallelogram n k).region := by
    obtain ⟨hlo,hhi⟩ := upper_half_cut_level_bounds hq hr hs
    have hk : k ≤ 0 := by
      by_contra! hpos
      have htri := area_of_region (hs.trans (upper_half_triangle hpos.le hhi.le).symm)
      rw [upper_half_triangle_area hpos.le hhi.le] at htri
      have hbig := (hq.small_defect_area_bounds hn hdq s).1
      nlinarith only [htri, hbig, mul_nonneg hpos.le (show 0 ≤ 2*n-k by omega)]
    have he := hr.trans (upper_half_parallelogram hk hlo.le).symm
    exact ⟨hlo.le,hk,(area_of_region he).trans (upper_half_parallelogram_area hk hlo.le),he⟩
  have classify {r s : Fin 4} (hrLabel : r = i ∨ r = j) (hsLabel : s = i ∨ s = j)
      (a : Axis) (k : ℤ)
      (hr : piece p r = (hex n).region ∩ Axis.upper .y 0 ∩ a.lower k)
      (hs : piece p s = (hex n).region ∩ Axis.upper .y 0 ∩ a.upper k) :
      (∃ t : Fin 4, (t = i ∨ t = j) ∧ ∃ k : ℤ, 0 < k ∧ k < n ∧
          piece p t = (top n (n-k)).region) ∨
        ∃ t : Fin 4, (t = i ∨ t = j) ∧ ∃ k : ℤ, -n ≤ k ∧ k ≤ 0 ∧
          area p t = 2*n*(n+k) ∧ Congruent (piece p t) (halfParallelogram n k).region := by
    cases a with
    | y =>
      left
      obtain ⟨hpos,hkn,hs'⟩ := parallel_upper_half_cut hp hr hs
      exact ⟨s, hsLabel, k, hpos, hkn, hs'.trans (upper_cap_region (by omega))⟩
    | x =>
      obtain ⟨hlo,hk,ha,he⟩ := transverse hp hd k hr hs
      exact Or.inr ⟨r,hrLabel,k,hlo,hk,ha,⟨Equiv.refl _, by simpa, fun _ _ => rfl⟩⟩
    | sum =>
      obtain ⟨hms,hmr⟩ := mirror_upper_half_sum_cut hr hs
      obtain ⟨hlo,hk,ha,he⟩ := transverse (hp.mapped .mirror)
        ((mapped_defect .mirror p).trans_lt hd) (-k) hms hmr
      rw [mapped_area] at ha
      exact Or.inr ⟨s,hsLabel,-k,hlo,hk,ha,he ▸ piece_congruent_mapped .mirror p s⟩
  cases b
  · exact classify (Or.inl rfl) (Or.inr rfl) a k hi hj
  · exact classify (Or.inr rfl) (Or.inl rfl) a k hj hi

private theorem upper_half_sum {n : ℤ} {p : Pieces4} {i j : Fin 4}
    (hn : 0 ≤ n) (hp : Partitions n p) (hij : i ≠ j)
    (hU : piece p i ∪ piece p j = (hex n).region ∩ Axis.upper .y 0) :
    area p i + area p j = 3*n^2 := by
  have hre : realization (p i ∪ p j) = (top n (n-0)).region := by
    rw [realization_union]
    exact hU.trans (upper_cap_region (by omega))
  have hcard := congrArg Finset.card (cells_eq_of_region_eq hre)
  rw [Finset.card_union_of_disjoint (hp.disjoint hij)] at hcard
  have harea : area p i + area p j = (top n (n-0)).area := by
    unfold area Bounds.area
    exact_mod_cast hcard
  rw [top_cap_area (by omega) hn] at harea
  nlinarith only [harea]

private theorem two_side_labels {i j r s : Fin 4}
    (hij : i ≠ j) (hrs : r ≠ s)
    (hne : Disjoint ({i,j} : Finset (Fin 4)) {r,s}) :
    ∀ a : Fin 4, (a = i ∨ a = j) ∨ (a = r ∨ a = s) := by
  have hu : ({i,j} : Finset (Fin 4)) ∪ {r,s} = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hne, Finset.card_pair hij, Finset.card_pair hrs]
    decide
  intro a
  have ha : a ∈ ({i,j} : Finset (Fin 4)) ∪ {r,s} := hu ▸ Finset.mem_univ a
  rw [Finset.mem_union] at ha
  simpa only [Finset.mem_insert, Finset.mem_singleton] using ha

private theorem mixed_central_arithmetic {n t k : ℤ} {p : Pieces4} {i j r s : Fin 4}
    (hn : 3 ≤ n) (hd : defect p = 2)
    (hU : area p i + area p j = 3*n^2) (hL : area p r + area p s = 3*n^2)
    (hlabels : ∀ a : Fin 4, (a = i ∨ a = j) ∨ (a = r ∨ a = s))
    {u v : Fin 4} (hu : u = i ∨ u = j) (hv : v = r ∨ v = s)
    (hcap : area p u = (2*n-k)^2-n^2) (hk : k < n)
    (htrans : area p v = 2*n*(n+t)) :
    ∃ m x : ℤ, 0 < m ∧ 0 < x ∧ n = 2*m ∧ x^2 - 10*m^2 = 1 := by
  have close : ∀ a b : Fin 4, area p a ≤ area p b + 2 := by
    intro a b
    simpa [hd] using area_le_area_add_defect p a b
  have hsmall : -2 ≤ n*(n+4*t) ∧ n*(n+4*t) ≤ 2 := by
    have id : n*(n+4*t) = 2*(2*n*(n+t)) - 3*n^2 := by ring
    rw [id, ← htrans, ← hL]
    have h₁ := close r s
    have h₂ := close s r
    rcases hv with h | h <;> rw [h] <;> omega
  have hzero : n+4*t = 0 := by
    have h₁ := hsmall.1
    have h₂ := hsmall.2
    rcases lt_trichotomy (n+4*t) 0 with h | h | h
    · have hb : n*(n+4*t) ≤ n*(-1) :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · exact h
    · have hb : n*1 ≤ n*(n+4*t) :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
  have hvsum : 2*area p v = 3*n^2 := by nlinarith only [htrans, congrArg (n * ·) hzero]
  have heq : area p r = area p v ∧ area p s = area p v := by
    rcases hv with rfl | rfl <;> omega
  have hclose := close i j
  have hclose' := close j i
  have hnonzero : area p i ≠ area p j := by
    intro h
    have hall : ∀ a : Fin 4, area p a = area p v := by
      intro a
      rcases hlabels a with (rfl | rfl) | (rfl | rfl) <;> omega
    obtain ⟨a,ha⟩ := greatestArea_attained p
    obtain ⟨b,hb⟩ := leastArea_attained p
    have he := (hall a).trans (hall b).symm
    unfold defect at hd
    omega
  obtain ⟨m,hm⟩ : ∃ m : ℤ, n = 2*m ∧ m = -2*t := ⟨-2*t, by omega, rfl⟩
  let x := 2*n-k
  have hx : 0 < x := by dsimp [x]; omega
  have hb : -1 ≤ x^2 - 10*m^2 ∧ x^2 - 10*m^2 ≤ 1 ∧ x^2 - 10*m^2 ≠ 0 := by
    have hh : 2*area p u - 3*n^2 = 2*(x^2 - 10*m^2) := by
      change area p u = x^2 - n^2 at hcap
      rw [hcap, hm.1]
      ring
    rcases hu with rfl | rfl <;> omega
  have hneg : x^2 - 10*m^2 ≠ -1 := by
    intro hn'
    have hmul : 10*m^2 = 8*(5*t^2) := by rw [hm.2]; ring
    have hf : x^2 % 8 = 7 := by omega
    have hsq : x^2 % 8 = (x % 8)^2 % 8 := by
      simp [pow_two, Int.mul_emod]
    have hr : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
        x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
    rcases hr with h | h | h | h | h | h | h | h <;> rw [h] at hsq <;> norm_num at hsq <;> omega
  exact ⟨m,x,by omega,hx,hm.1,by omega⟩

/-- A partition with a central two-by-two horizontal split and defect two has
the positive Pell parameter of Corollary 5.5. -/
private theorem Partitions.pell_of_central_halves {n : ℤ} {p : Pieces4} {i j r s : Fin 4}
    (hn : 3 ≤ n) (hp : Partitions n p) (hnc : Noncongruent p) (hd : defect p = 2)
    (hij : i ≠ j) (hrs : r ≠ s)
    (hne : Disjoint ({i,j} : Finset (Fin 4)) {r,s})
    (hU : piece p i ∪ piece p j = (hex n).region ∩ Axis.upper .y 0)
    (hL : piece p r ∪ piece p s = (hex n).region ∩ Axis.lower .y 0) :
    ∃ m x : ℤ, 0 < m ∧ 0 < x ∧ n = 2*m ∧ x^2 - 10*m^2 = 1 := by
  have hL' : piece (D5.S3.Geometry.Polygons.Roldan.FourPiece.mapped .negate p) r ∪ piece (D5.S3.Geometry.Polygons.Roldan.FourPiece.mapped .negate p) s =
      (hex n).region ∩ Axis.upper .y 0 := by
    rw [mapped_piece, mapped_piece, ← Set.image_union, hL,
      Set.image_inter Symmetry.negate.plane.injective,
      image_eq_of_mem _ (Symmetry.negate.mem_hex n)]
    exact congrArg ((hex n).region ∩ ·)
      (image_eq_of_mem _ (Symmetry.negate.mem_half .y 0 false))
  have sumU := upper_half_sum (by omega) hp hij hU
  have sumL := upper_half_sum (by omega) (hp.mapped .negate) hrs hL'
  simp only [mapped_area] at sumL
  have labels := two_side_labels hij hrs hne
  have distinct {u v : Fin 4} (hu : u = i ∨ u = j) (hv : v = r ∨ v = s) : u ≠ v := by
    intro he
    subst v
    exact Finset.disjoint_left.mp hne (by simpa using hu : u ∈ ({i,j} : Finset (Fin 4)))
      (by simpa using hv : u ∈ ({r,s} : Finset (Fin 4)))
  have close : ∀ u v : Fin 4, area p u ≤ area p v + 2 := by
    intro u v
    simpa [hd] using area_le_area_add_defect p u v
  have ord_eq {a b : ℤ} (ha : n < a) (hb : n < b)
      (hp₁ : a^2 ≤ b^2 + 2) (hp₂ : b^2 ≤ a^2 + 2) : a = b := by
    rcases lt_trichotomy a b with h | h | h
    · have hm := mul_nonneg (show 0 ≤ b-a-1 by omega) (show 0 ≤ b+a by omega)
      nlinarith only [hm, hp₂, ha, hb, hn]
    · exact h
    · have hm := mul_nonneg (show 0 ≤ a-b-1 by omega) (show 0 ≤ a+b by omega)
      nlinarith only [hm, hp₁, ha, hb, hn]
  rcases classify_upper_half (by omega) hp (by omega) hij hU with
    ⟨u,hu,k,hk,hkn,hcap⟩ | ⟨u,hu,t,_,_,au,hcu⟩
  · have au := (area_of_region hcap).trans (top_cap_area hk.le hkn.le)
    rcases classify_upper_half (by omega) (hp.mapped .negate)
        (by rw [mapped_defect, hd]; omega) hrs hL' with
      ⟨v,hv,l,hl,hln,hcap'⟩ | ⟨v,hv,l,_,_,av,_⟩
    · have av := (area_of_region hcap').trans (top_cap_area hl.le hln.le)
      rw [mapped_area] at av
      have hc₁ := close u v
      have hc₂ := close v u
      have he : 2*n-k = 2*n-l := ord_eq (by omega) (by omega) (by omega) (by omega)
      have hkl : k = l := by omega
      subst l
      have heq : piece p u = piece (D5.S3.Geometry.Polygons.Roldan.FourPiece.mapped .negate p) v := hcap.trans hcap'.symm
      have hc : Congruent (piece p u) (piece p v) :=
        heq ▸ congruent_symm (piece_congruent_mapped .negate p v)
      exact (hnc (distinct hu hv) hc).elim
    · rw [mapped_area] at av
      exact mixed_central_arithmetic hn hd sumU sumL labels hu hv au hkn av
  · rcases classify_upper_half (by omega) (hp.mapped .negate)
        (by rw [mapped_defect, hd]; omega) hrs hL' with
      ⟨v,hv,k,hk,hkn,hcap⟩ | ⟨v,hv,l,_,_,av,hcv⟩
    · have av := (area_of_region hcap).trans (top_cap_area hk.le hkn.le)
      rw [mapped_area] at av
      exact mixed_central_arithmetic hn hd sumL sumU (fun a => (labels a).symm) hv hu av hkn au
    · rw [mapped_area] at av
      have hc₁ := close u v
      have hc₂ := close v u
      have he : t = l := by
        rcases lt_trichotomy t l with h | h | h
        · have hm := mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ l-t-1 by omega)
          nlinarith only [hm, au, av, hc₂, hn]
        · exact h
        · have hm := mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ t-l-1 by omega)
          nlinarith only [hm, au, av, hc₁, hn]
      subst l
      exact (hnc (distinct hu hv) (congruent_trans hcu
        (congruent_symm (congruent_trans (piece_congruent_mapped .negate p v) hcv)))).elim

theorem Partitions.pell_of_horizontal_central_chord {n : ℤ} {p : Pieces4}
    (hn : 3 ≤ n) (hp : Partitions n p) (hnc : Noncongruent p) (hd : defect p = 2)
    (hc : ChordInNetwork n p .y 0) :
    ∃ m x : ℤ, 0 < m ∧ 0 < x ∧ n = 2*m ∧ x^2 - 10*m^2 = 1 := by
  classical
  have hN : 2 ≤ n := by omega
  have hsep := hp.separated_by_chord (show 0 < n by omega) hc
  let U : Finset (Fin 4) := Finset.univ.filter (fun i => piece p i ⊆ Axis.upper .y 0)
  let L : Finset (Fin 4) := Finset.univ.filter (fun i => piece p i ⊆ Axis.lower .y 0)
  have memU (i : Fin 4) : i ∈ U ↔ piece p i ⊆ Axis.upper .y 0 := by simp [U]
  have memL (i : Fin 4) : i ∈ L ↔ piece p i ⊆ Axis.lower .y 0 := by simp [L]
  have hdisj : Disjoint U L := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact side_opposite_excluded hp i true ((memU i).mp hi) ((memL i).mp hj)
  have hunion : U ∪ L = Finset.univ := by
    ext i
    simp only [Finset.mem_union, memU, memL, Finset.mem_univ, iff_true]
    exact (hsep i).symm
  have hstrict (b : Bool) := sideBounds_nonempty (by omega : -n < 0) (by omega : 0 < n) b
  have cover_side (b : Bool) (S : Finset (Fin 4))
      (hmem : ∀ i, i ∈ S ↔ piece p i ⊆ side .y 0 b) :
      (⋃ i ∈ S, piece p i) = (hex n).region ∩ side .y 0 b := by
    have hsep' (i : Fin 4) : piece p i ⊆ side .y 0 b ∨ piece p i ⊆ side .y 0 (!b) := by
      cases b
      · exact hsep i
      · exact (hsep i).symm
    rw [← side_union (show 0 < n by omega) hp hsep' (hstrict b)]
    ext z
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i,hi,hz⟩ => ⟨⟨i,(hmem i).mp hi⟩,hz⟩,
      fun ⟨i,hz⟩ => ⟨i,(hmem i).mpr i.property,hz⟩⟩
  have hU := cover_side true U memU
  have hL := cover_side false L memL
  have positive_side {S : Finset (Fin 4)} (b : Bool)
      (hcov : (⋃ i ∈ S, piece p i) = (hex n).region ∩ side .y 0 b) : 0 < S.card := by
    obtain ⟨z,hz,hs⟩ := hstrict b
    have hs' : z ∈ side .y 0 b := by
      cases b
      · exact le_of_lt (show z.2 < ((0 : ℤ) : ℝ) from hs)
      · exact le_of_lt (show ((0 : ℤ) : ℝ) < z.2 from hs)
    have hmem : z ∈ (hex n).region ∩ side .y 0 b := ⟨hz,hs'⟩
    rw [← hcov] at hmem
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨i,hi,_⟩ := hmem
    exact Finset.card_pos.mpr ⟨i,hi⟩
  have hUpos := positive_side true hU
  have hLpos := positive_side false hL
  by_cases hUone : U.card = 1
  · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hUone
    have hcov : piece p i = (hex n).region ∩ Axis.upper .y 0 := by
      simpa [hi, side] using hU
    have harea := (area_of_region (hcov.trans (upper_cap_region (by omega)))).trans
      (top_cap_area le_rfl (by omega : 0 ≤ n))
    have hsmall := (hp.small_defect_area_bounds hN (by omega) i).2
    exfalso
    nlinarith only [harea, hsmall]
  have hLtwo : 2 ≤ L.card := by
    by_contra! h
    obtain ⟨r,hr⟩ := Finset.card_eq_one.mp (show L.card = 1 by omega)
    have hcov : piece p r = (hex n).region ∩ Axis.lower .y 0 := by
      simpa [hr, side] using hL
    exact (not_lt_of_ge (lower_half_area_ge (by omega) le_rfl hcov))
      (hp.small_defect_area_bounds hN (by omega) r).2
  have hcards := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin] at hcards
  obtain ⟨i,j,hij,hUeq⟩ := Finset.card_eq_two.mp (show U.card = 2 by omega)
  obtain ⟨r,s,hrs,hLeq⟩ := Finset.card_eq_two.mp (show L.card = 2 by omega)
  have hcovU : piece p i ∪ piece p j = (hex n).region ∩ Axis.upper .y 0 := by
    simpa [hUeq, side] using hU
  have hcovL : piece p r ∪ piece p s = (hex n).region ∩ Axis.lower .y 0 := by
    simpa [hLeq, side] using hL
  exact hp.pell_of_central_halves hn hnc hd hij hrs (by simpa [hUeq,hLeq] using hdisj)
    hcovU hcovL

end D5.S3.Geometry.Polygons.Roldan.FourPiece
