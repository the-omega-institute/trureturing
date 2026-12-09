/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderEight/FirstTriple
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderEight/Certificate.check15_orderEight; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderEight/Second3.check15_8_size3_second3
   digest: Completeness of the cover and signed-weight checker for order-eight first triples. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.FineShards
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderEightCovers
import Batteries.Tactic.OpenPrivate

/-! Completeness of the length-fifteen cover checker for an order-eight first triple. -/

set_option autoImplicit false
open scoped List

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

open private CoverPath CoverPath.length_eq CoverPath.nonempty_points absSum assign15 assign15_complete
  budget_three choices cover15_complete cover15_data
  filter_eq_of_sublist largest_sides max_side_ge_two max_side_identity split_data
  test units_of_max from D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.FineShards
open OrderEight (anchor triples without fits splitGroup rows)

private theorem split_anchor {a : ℕ} {rest : List ℕ} {s : Split}
    (hs : s ∈ splitsOfRest 8 a rest) : anchor s = a := by
  rw [splitsOfRest_eq] at hs
  obtain ⟨_, _, h⟩ := List.mem_filterMap.mp hs
  simp only [Bool.cond_eq_ite] at h
  split at h <;> cases h
  rfl

private theorem CoverPath.groups {fuel : ℕ} {xs : List ℕ} {ss : List Split}
    (path : CoverPath 8 fuel xs ss) (hn : xs.Nodup) (s : Split) (hs : s ∈ ss) :
    ∃ ys, ys <+ xs ∧ s.points.Perm ys ∧ s ∈ splitGroup ys := by
  induction path with
  | done => simp at hs
  | last ht =>
    simp only [List.mem_singleton] at hs
    subst s
    exact ⟨_, .refl _, (split_data (List.nodup_cons.mp hn).2 ht).1, ht⟩
  | @step fuel a later t ts ht path ih =>
    have hl := (List.nodup_cons.mp hn).2
    rcases List.mem_cons.mp hs with rfl | hs
    · obtain ⟨_, _, ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨rest, hr, ht⟩ := List.mem_flatMap.mp ht
      have sub := (List.mem_sublistsLen.mp hr).1
      exact ⟨a :: rest, sub.cons_cons a, (split_data (hl.sublist sub) ht).1, ht⟩
    · obtain ⟨ys, sub, hp, hm⟩ := ih (hl.filter _) hs
      exact ⟨ys, (sub.trans List.filter_sublist).cons a, hp, hm⟩

private theorem CoverPath.ordered {fuel : ℕ} {xs : List ℕ} {ss : List Split}
    (path : CoverPath 8 fuel xs ss) (hs : xs.Pairwise (· < ·)) :
    ss.Pairwise (fun a b => anchor a < anchor b) := by
  induction path with
  | done => simp
  | last => simp
  | @step fuel a later t ts ht path ih =>
    obtain ⟨low, laterSorted⟩ := List.pairwise_cons.mp hs
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih (laterSorted.filter _)⟩
    intro s hm
    obtain ⟨ys, hsub, _, hsplit⟩ := path.groups (laterSorted.nodup.filter _) s hm
    cases ys with
    | nil => simp [splitGroup] at hsplit
    | cons b rest =>
      obtain ⟨_, _, h⟩ := List.mem_flatMap.mp ht
      obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h
      rw [split_anchor h, split_anchor hsplit]
      exact low _ (List.mem_of_mem_filter (hsub.subset (by simp)))

-- The singleton has the largest label, and the label shift determines its offset.
private theorem triple_form {a b c : ℕ} {s : Split}
    (hab : a < b) (hbc : b < c) (hs : s ∈ splitsOfRest 8 a [b, c]) :
    s = ⟨[a, b], [c]⟩ ∧ c = 8 + a + b := by
  have hsub : [b, c].sublists = [[], [b], [c], [b, c]] := rfl
  rw [splitsOfRest_eq] at hs
  obtain ⟨p, hp, eq⟩ := List.mem_filterMap.mp hs
  rw [hsub] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  simp only [Bool.cond_eq_ite] at eq
  split at eq
  · rename_i hb
    cases eq
    rcases hp with rfl | rfl | rfl | rfl <;>
      simp [shiftedSum, (ne_of_lt hbc), (ne_of_gt hbc)] at hb ⊢ <;> omega
  · contradiction

private theorem triple_of_group {ys : List ℕ} {s : Split}
    (sub : ys <+ offsets 15) (hp : s.points.Perm ys) (hs : s ∈ splitGroup ys)
    (sz : s.points.length = 3) : s ∈ triples := by
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp (hp.length_eq.symm.trans sz)
  have sorted := (List.pairwise_lt_range' (s := 1) (n := 15)).sublist sub
  have hab := (List.pairwise_cons.mp sorted).1 b (by simp)
  have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 c (by simp)
  obtain ⟨rfl, hc⟩ := triple_form hab hbc hs
  have ha := List.mem_range'_1.mp (sub.subset (by simp : a ∈ [a, b, c]))
  have hc' := List.mem_range'_1.mp (sub.subset (by simp : c ∈ [a, b, c]))
  refine List.mem_filterMap.mpr ⟨[a, b], List.mem_sublistsLen.mpr ⟨?_, rfl⟩, ?_⟩
  · have short : [a, b] <+ offsets 15 := (List.sublist_append_left [a, b] [c]).trans sub
    have eq : offsets 15 = offsets 6 ++ List.range' 7 9 := by decide
    rw [eq] at short
    apply List.Sublist.of_sublist_append_left ?_ short
    intro x hx hm
    have hx' := List.mem_range'_1.mp hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  · have eq : 8 + (a + b) = c := by omega
    simp [eq, show c ≤ 15 by omega]

private theorem no_three_triples (s t u : Split)
    (hs : s ∈ triples) (ht : t ∈ triples) (hu : u ∈ triples)
    (hst : List.Disjoint s.points t.points) (hsu : List.Disjoint s.points u.points)
    (htu : List.Disjoint t.points u.points) : False := by
  let disjoint (a b : Split) := a.points.all fun x => !b.points.contains x
  have none : (triples.any fun a => triples.any fun b => triples.any fun c =>
    disjoint a b && disjoint a c && disjoint b c) = false := by decide +kernel
  have test (a b : Split) (h : List.Disjoint a.points b.points) : disjoint a b = true := by
    apply List.all_eq_true.mpr
    intro x hx
    simp [List.disjoint_left.mp h hx]
  have hit : (triples.any fun a => triples.any fun b => triples.any fun c =>
    disjoint a b && disjoint a c && disjoint b c) = true := by
    rw [List.any_eq_true]
    refine ⟨s, hs, ?_⟩
    rw [List.any_eq_true]
    refine ⟨t, ht, ?_⟩
    rw [List.any_eq_true]
    exact ⟨u, hu, by simp [test s t hst, test s u hsu, test t u htu]⟩
  rw [none] at hit
  contradiction

set_option maxHeartbeats 1500000 in
private theorem orderEight_shape {s : Split} {ss : List Split}
    (hpath : CoverPath 8 4 (offsets 15) (s :: ss))
    (hp : ((s :: ss).flatMap Split.points).Perm (offsets 15))
    (hbal : ∀ t ∈ s :: ss, shiftedSum 8 t.plus = shiftedSum 8 t.minus)
    (hcount : (s :: ss).countP (fun t => t.imbalance != 0) ≠ 1)
    (hs : s.points.length = 3) :
    ∃ t q f, ss.Perm [t, q, f] ∧ t.points.length = 3 ∧ q.points.length = 4 ∧
      f.points.length = 5 := by
  have hn := hp.symm.nodup List.nodup_range'
  have size := CoverPath.length_eq hpath
  have hnd (t) (ht : t ∈ s :: ss) : t.points.Nodup := by
    obtain ⟨_, sub, perm, _⟩ := hpath.groups List.nodup_range' t ht
    exact perm.symm.nodup ((show (offsets 15).Nodup from List.nodup_range').sublist sub)
  have lo (t) (ht : t ∈ s :: ss) :=
    max_side_ge_two (by decide) t (hnd t ht) (CoverPath.nonempty_points hpath t ht) (hbal t ht)
  have budget : absSum (s :: ss) = 3 := budget_three (by decide) hp hbal hcount
  have high := largest_sides size hp.length_eq budget lo
  have unit (t) (ht : t ∈ s :: ss) := units_of_max (by decide) t (high t ht) (hnd t ht)
    (CoverPath.nonempty_points hpath t ht) (fun x hx => by
      obtain ⟨_, sub, perm, _⟩ := hpath.groups List.nodup_range' t ht
      have hr := List.mem_range'_1.mp (sub.subset (perm.mem_iff.mp hx))
      omega) (hbal t ht)
  have bounds (t) (ht : t ∈ s :: ss) :
      (3 ≤ t.points.length ∧ t.points.length ≤ 6) ∧
        t.imbalance.natAbs = t.points.length % 2 := by
    have h := max_side_identity t
    have l := lo t ht
    have r := high t ht
    have u := unit t ht
    omega
  have trip (t) (ht : t ∈ s :: ss) (sz : t.points.length = 3) : t ∈ triples := by
    obtain ⟨_, sub, perm, hm⟩ := hpath.groups List.nodup_range' t ht
    exact triple_of_group sub perm hm sz
  have hlen : ss.length = 3 := by simp at size; omega
  obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.mp hlen
  have hx := bounds x (by simp)
  have hy := bounds y (by simp)
  have hz := bounds z (by simp)
  have total := hp.length_eq
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append] at total
  change _ = 15 at total
  change s.imbalance.natAbs + (x.imbalance.natAbs +
    (y.imbalance.natAbs + (z.imbalance.natAbs + 0))) = 3 at budget
  have hs' := (bounds s (by simp)).2
  have ns : s ∈ triples := trip s (by simp) hs
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nodup_append'] at hn
  have noXY (sx : x.points.length = 3) (sy : y.points.length = 3) : False :=
    no_three_triples s x y ns (trip x (by simp) sx) (trip y (by simp) sy)
      (List.disjoint_left.mpr fun _ ha hb => List.disjoint_left.mp hn.2.2 ha (by simp [hb]))
      (List.disjoint_left.mpr fun _ ha hb => List.disjoint_left.mp hn.2.2 ha (by simp [hb]))
      (List.disjoint_left.mpr fun _ ha hb => List.disjoint_left.mp hn.2.1.2.2 ha (by simp [hb]))
  have noXZ (sx : x.points.length = 3) (sz : z.points.length = 3) : False :=
    no_three_triples s x z ns (trip x (by simp) sx) (trip z (by simp) sz)
      (List.disjoint_left.mpr fun _ ha hb => List.disjoint_left.mp hn.2.2 ha (by simp [hb]))
      (List.disjoint_left.mpr fun _ ha hb => List.disjoint_left.mp hn.2.2 ha (by simp [hb]))
      (List.disjoint_left.mpr fun _ ha hb => List.disjoint_left.mp hn.2.1.2.2 ha (by simp [hb]))
  have noYZ (sy : y.points.length = 3) (sz : z.points.length = 3) : False :=
    no_three_triples s y z ns (trip y (by simp) sy) (trip z (by simp) sz)
      (List.disjoint_left.mpr fun _ ha hb => List.disjoint_left.mp hn.2.2 ha (by simp [hb]))
      (List.disjoint_left.mpr fun _ ha hb => List.disjoint_left.mp hn.2.2 ha (by simp [hb]))
      hn.2.1.2.1.2.2
  have casesShape :
      (x.points.length = 3 ∧ y.points.length = 3) ∨
      (x.points.length = 3 ∧ z.points.length = 3) ∨
      (y.points.length = 3 ∧ z.points.length = 3) ∨
      (x.points.length = 3 ∧ y.points.length = 4 ∧ z.points.length = 5) ∨
      (x.points.length = 3 ∧ z.points.length = 4 ∧ y.points.length = 5) ∨
      (y.points.length = 3 ∧ x.points.length = 4 ∧ z.points.length = 5) ∨
      (y.points.length = 3 ∧ z.points.length = 4 ∧ x.points.length = 5) ∨
      (z.points.length = 3 ∧ x.points.length = 4 ∧ y.points.length = 5) ∨
      (z.points.length = 3 ∧ y.points.length = 4 ∧ x.points.length = 5) := by omega
  rcases casesShape with h | h | h | h | h | h | h | h | h
  · exact (noXY h.1 h.2).elim
  · exact (noXZ h.1 h.2).elim
  · exact (noYZ h.1 h.2).elim
  · exact ⟨x, y, z, .rfl, h⟩
  · exact ⟨x, z, y, (List.Perm.swap z y []).cons x, h⟩
  · exact ⟨y, x, z, List.Perm.swap y x [z], h⟩
  · exact ⟨y, z, x, (List.Perm.swap y x [z]).trans ((List.Perm.swap z x []).cons y), h⟩
  · exact ⟨z, x, y, ((List.Perm.swap z y []).cons x).trans (List.Perm.swap z x [y]), h⟩
  · exact ⟨z, y, x, (List.Perm.swap y x [z]).trans (((List.Perm.swap z x []).cons y).trans
      (List.Perm.swap z y [x])), h⟩


private theorem orderEight_mem {s : Split} {ss : List Split} {b : ℕ}
    (path : CoverPath 8 4 (offsets 15) (s :: ss))
    (hp : ((s :: ss).flatMap Split.points).Perm (offsets 15))
    (hbal : ∀ t ∈ s :: ss, shiftedSum 8 t.plus = shiftedSum 8 t.minus)
    (hcount : (s :: ss).countP (fun t => t.imbalance != 0) ≠ 1)
    (hs : s.points.length = 3) (first : s.plus = [1, b]) :
    ((s :: ss).map fun t => (t.plus, t.minus)) ∈ rows b := by
  obtain ⟨t, q, f, perm, ht, hq, _⟩ := orderEight_shape path hp hbal hcount hs
  have inPath (v : Split) (hv : v ∈ [t, q, f]) : v ∈ s :: ss :=
    List.mem_cons_of_mem _ (perm.mem_iff.mpr hv)
  obtain ⟨ps, sSub, sPerm, sGroup⟩ := path.groups List.nodup_range' s (by simp)
  obtain ⟨pt, tSub, tPerm, tGroup⟩ := path.groups List.nodup_range' t (inPath t (by simp))
  obtain ⟨pq, qSub, qPerm, qGroup⟩ := path.groups List.nodup_range' q (inPath q (by simp))
  obtain ⟨pf, fSub, fPerm, fGroup⟩ := path.groups List.nodup_range' f (inPath f (by simp))
  have sTriple := triple_of_group sSub sPerm sGroup hs
  have tTriple := triple_of_group tSub tPerm tGroup ht
  have full : (s.points ++ (t.points ++ (q.points ++ f.points))).Perm (offsets 15) := by
    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using
      (((perm.cons s).flatMap_right Split.points).symm.trans hp)
  have nd := full.symm.nodup List.nodup_range'
  simp only [List.nodup_append'] at nd
  let unused := without (offsets 15) s
  let rest := without unused t
  have missS {x : ℕ} (hx : x ∈ t.points ++ (q.points ++ f.points)) : x ∉ s.points :=
    fun h => List.disjoint_left.mp nd.2.2 h hx
  have missT {x : ℕ} (hx : x ∈ q.points ++ f.points) : x ∉ t.points :=
    fun h => List.disjoint_left.mp nd.2.1.2.2 h hx
  have fitsT : fits unused t = true := by
    apply List.all_eq_true.mpr
    intro x hx
    have hm : x ∈ t.points ++ (q.points ++ f.points) := by simp [hx]
    have all : x ∈ offsets 15 := full.mem_iff.mp (by simp [hm])
    simp [unused, without, all, missS hm]
  have restMem (x : ℕ) : x ∈ rest ↔ x ∈ q.points ++ f.points := by
    have all := full.mem_iff (a := x)
    simp only [List.mem_append] at all
    simp [rest, unused, without]
    constructor
    · rintro ⟨ho, nt, ns⟩
      exact ((all.mpr ho).resolve_left ns).resolve_left nt
    · intro hx
      have hm : x ∈ t.points ++ (q.points ++ f.points) := by simp [hx]
      exact ⟨full.mem_iff.mp (by simp [hm]), missT (List.mem_append.mpr hx), missS hm⟩
  have qSub' : pq <+ rest := by
    simp only [rest, unused, without, List.filter_filter]
    apply List.sublist_filter_iff.mpr
    refine ⟨pq, qSub, (List.filter_eq_self.mpr ?_).symm⟩
    intro x hx
    have hq' := qPerm.mem_iff.mpr hx
    have hqf : x ∈ q.points ++ f.points := by simp [hq']
    have hm : x ∈ t.points ++ (q.points ++ f.points) := by simp [hqf]
    simp [missT hqf, missS hm]
  have fEq : without rest q = pf := by
    simp only [without, rest, unused, List.filter_filter]
    apply filter_eq_of_sublist List.nodup_range' fSub
    intro x hx
    have hr := restMem x
    have hd : x ∈ f.points → x ∉ q.points :=
      fun hf hq' => List.disjoint_left.mp nd.2.1.2.1.2.2 hq' hf
    have eq : x ∈ pf ↔ x ∈ f.points := fPerm.mem_iff.symm
    constructor
    · intro hm
      have h : x ∉ q.points ∧ x ∉ t.points ∧ x ∉ s.points := by
        simpa using hm
      have ho : x ∈ offsets 15 := hx
      apply eq.mpr
      exact (List.mem_append.mp (hr.mp (by simp [rest, unused, without, ho, h.2.1, h.2.2]))).resolve_left h.1
    · intro hm
      have hf := eq.mp hm
      have hqf : x ∈ q.points ++ f.points := by simp [hf]
      have htf : x ∈ t.points ++ (q.points ++ f.points) := by simp [hqf]
      simp [hd hf, missT hqf, missS htf]
  have tailOrdered : ss.Pairwise (fun a b => anchor a < anchor b) :=
    (List.pairwise_cons.mp (path.ordered List.pairwise_lt_range')).2
  apply List.mem_flatMap.mpr
  refine ⟨s, List.mem_filter.mpr ⟨sTriple, by simp [first]⟩, List.mem_map.mpr ⟨s :: ss, ?_, rfl⟩⟩
  apply List.mem_flatMap.mpr
  refine ⟨t, List.mem_filter.mpr ⟨tTriple, fitsT⟩, List.mem_flatMap.mpr ⟨pq, ?_, ?_⟩⟩
  · exact List.mem_sublistsLen.mpr ⟨qSub', qPerm.length_eq.symm.trans hq⟩
  · apply List.mem_flatMap.mpr
    refine ⟨q, qGroup, List.mem_flatMap.mpr ⟨f, ?_, ?_⟩⟩
    · exact fEq.symm ▸ fGroup
    · exact List.mem_map.mpr ⟨ss, List.mem_filter.mpr
        ⟨List.mem_permutations'.mpr perm, decide_eq_true tailOrdered⟩, rfl⟩

set_option maxHeartbeats 1000000 in
/-- An exhaustive check of the structural covers rejects the original order-eight
first-triple shard at length fifteen. -/
theorem reject15_orderEight_firstTriple {b : ℕ} (hb : b ∈ List.range' 2 14)
    (reject : ∀ gs ∈ rows b, ∀ k ∈ offsets 8,
      hasWitness15WithFirstWeights 8 gs [(k : ℤ), -(k : ℤ)] = false) :
    hasWitness15InFirstGroup 8 3 b = false := by
  apply List.any_eq_false.mpr
  intro tail htail hit
  obtain ⟨s, hs, hit⟩ := List.any_eq_true.mp hit
  obtain ⟨sub, len⟩ := List.mem_sublistsLen.mp htail
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp len
  let later := List.range' 2 14
  have hbr := List.mem_range'_1.mp hb
  have splitRange : later = List.range' 2 (b - 2) ++ b :: List.range' (b + 1) (15 - b) := by
    change List.range' 2 14 = _
    calc
      List.range' 2 14 = List.range' 2 ((b - 2) + (15 - b + 1)) := by
        rw [show (b - 2) + (15 - b + 1) = 14 by omega]
      _ = _ := by rw [← List.range'_append_1, show 2 + (b - 2) = b by omega]; rfl
  have part : [b, c] <+ later := by
    rw [splitRange]
    exact (sub.cons_cons b).trans (List.sublist_append_right ..)
  have sorted := (List.pairwise_lt_range' (s := 2) (n := 14)).sublist part
  have hbc := (List.pairwise_cons.mp sorted).1 c (by simp)
  obtain ⟨rfl, _⟩ := triple_form (by omega) hbc hs
  let s : Split := ⟨[1, b], [c]⟩
  let unused := later.filter (fun x => !s.points.contains x)
  have hl : later.Nodup := List.nodup_range'
  have hu : unused.Nodup := hl.filter _
  obtain ⟨ss, hperm, hbal, hpath, htest⟩ :=
    cover15_data hu (cover15_complete 8 3 hu _ hit)
  have hsplit : s ∈ splits 8 6 1 later :=
    List.mem_flatMap.mpr ⟨2, by decide, List.mem_flatMap.mpr
      ⟨[b, c], List.mem_sublistsLen.mpr ⟨part, rfl⟩, hs⟩⟩
  have filt : later.filter s.points.contains = [b, c] := by
    apply filter_eq_of_sublist hl part
    intro x hx
    have hr := List.mem_range'_1.mp hx
    simp [s, Split.points, show x ≠ 1 by omega]
  have all : ((s :: ss).flatMap Split.points).Perm (offsets 15) := by
    rw [List.flatMap_cons]
    change (1 :: ([b, c] ++ ss.flatMap Split.points)).Perm (1 :: later)
    apply List.Perm.cons
    rw [← filt]
    exact ((List.Perm.refl _).append hperm).trans (List.filter_append_perm s.points.contains later)
  have balance (t) (ht : t ∈ s :: ss) : shiftedSum 8 t.plus = shiftedSum 8 t.minus := by
    rcases List.mem_cons.mp ht with rfl | ht
    · exact (split_data (hl.sublist part) hs).2
    · exact hbal t ht
  change ((s :: ss).countP (fun t => t.imbalance != 0) != 1) &&
    assign 15 (s :: ss) (offsets 8) [] 0 = true at htest
  have good := Bool.and_eq_true_iff.mp htest
  have covered := orderEight_mem (CoverPath.step hsplit hpath) all balance
    (bne_iff_ne.mp good.1) (show s.points.length = 3 by rfl) (show s.plus = [1, b] by rfl)
  have found := assign15_complete _ _ _ _ good.2
  rw [assign15, List.any_eq_true] at found
  obtain ⟨w, hw, pass⟩ := found
  have signed : ∃ k ∈ offsets 8, w ∈ [(k : ℤ), -(k : ℤ)] := by
    unfold choices at hw
    split at hw
    · exact List.mem_flatMap.mp hw
    · dsimp only at hw
      have zero : (if s.imbalance == 1 then -(0 : ℤ) else 0) = 0 := by split <;> simp
      rw [zero] at hw
      simp [show 0 ∉ offsets 8 by decide] at hw
      simpa using hw.2
  obtain ⟨k, hk, hw⟩ := signed
  have no := reject _ covered k hk
  have roundTrip (ts : List Split) :
      (ts.map fun t => (t.plus, t.minus)).map (fun (p, q) => Split.mk p q) = ts := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      cases t
      simp [ih]
  simp only [hasWitness15WithFirstWeights, roundTrip] at no
  have yes := (Bool.and_eq_true_iff.mp pass).2
  exact List.any_eq_false.mp no w hw (by simpa only [zero_add] using yes)

#print axioms reject15_orderEight_firstTriple

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
