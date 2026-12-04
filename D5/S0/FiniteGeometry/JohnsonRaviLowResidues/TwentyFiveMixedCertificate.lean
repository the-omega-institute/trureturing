/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveMixedCertificate
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveMixedCertificate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveSlices.compressed_only_pattern_of_product; instance=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveMixedCertificate.occupancies
   digest: The coupled occupancy certificate for a mixed orbit at loss cap twenty-four. -/

import Lean

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25.MixedMass

abbrev Triple := Nat × Nat × Nat

def p3 (n : Nat) : Nat :=
  (#[0,3,5,6,8,9,9,10,10,9,11,12,12,13,13,12,12,11,9,10,10,9,9,8,6,5,3,0] :
    Array Nat).getD n 0

def p4 (n : Nat) : Nat :=
  (#[0,4,7,9,12,14,15,17,18,18,21,23,24,26,27,27,28,28,27,29,30,30,31,31,
     30,30,29,27,30,32,33,35,36,36,37,37,36,38,39,39,40] :
    Array Nat).getD (min n (81-n)) 0

def add (x y : Triple) : Triple := (x.1+y.1,x.2.1+y.2.1,x.2.2+y.2.2)
private def sub (x y : Triple) : Triple := (x.1-y.1,x.2.1-y.2.1,x.2.2-y.2.2)
def le (x y : Triple) : Bool := x.1 ≤ y.1 && x.2.1 ≤ y.2.1 && x.2.2 ≤ y.2.2
def sum (x : Triple) : Nat := x.1+x.2.1+x.2.2
def spread (x : Triple) : Nat := max x.1 (max x.2.1 x.2.2) - min x.1 (min x.2.1 x.2.2)
def vertical (a b c : Triple) : Nat :=
  spread (a.1,b.1,c.1) + spread (a.2.1,b.2.1,c.2.1) + spread (a.2.2,b.2.2,c.2.2)

def sections (n total : Nat) : List (Triple × Nat) :=
  (List.range (n / 3 + 1)).flatMap fun a =>
    let lo := max a (n-a-27)
    let hi := (n-a)/2
    (List.range (hi+1-lo)).filterMap fun i =>
      let b := lo+i
      let c := n-a-b
      let d := c-a
      if d ≤ 24 && d + p3 a + p3 b + p3 c ≤ total then some ((a,b,c),d) else none

private def directions (sizes totals : Triple) : List Triple :=
  let first := sections sizes.1 totals.1
  let second := sections sizes.2.1 totals.2.1
  let third := sections sizes.2.2 totals.2.2
  (first.flatMap fun (a,i) =>
    second.flatMap fun (b,j) =>
      third.filterMap fun (c,k) =>
        if i+j+k ≤ 24 && vertical a b c ≤ 24 then some (i,j,k) else none).eraseDups

private def pairs (ds : List Triple) (totals : Triple) : List Triple :=
  (ds.flatMap fun a => ds.filterMap fun b =>
    if le (add a b) totals then some (add a b) else none).eraseDups

private def possible (ds : List Triple) (totals : Triple) : Bool :=
  let ps := pairs ds totals
  ps.any fun p => ps.contains (sub totals p)

def occupancies (m : Nat) : List Triple :=
  let a := 81-m
  (List.range (41-(a-24))).flatMap fun i =>
    let u := a-24+i
    (List.range (41-u)).filterMap fun j =>
      let v := u+j
      if p4 a+p4 u+p4 v ≤ 96 then some (a,u,v) else none

def lower (x : Triple) : Triple := (p4 x.1,p4 x.2.1,p4 x.2.2)

def sectionsCost (s : Triple) (d : Nat) : Nat := d + p3 s.1 + p3 s.2.1 + p3 s.2.2

private def coarseDirections (sizes : Triple) : List Triple :=
  let l := lower sizes
  let slack := 96-sum l
  let first := sections sizes.1 (l.1+slack)
  let second := sections sizes.2.1 (l.2.1+slack)
  let third := sections sizes.2.2 (l.2.2+slack)
  first.flatMap fun (a,i) =>
    second.flatMap fun (b,j) =>
      third.filterMap fun (c,k) =>
        if i+j+k ≤ 24 && vertical a b c ≤ 24 &&
          max l.1 (sectionsCost a i) + max l.2.1 (sectionsCost b j) +
            max l.2.2 (sectionsCost c k) ≤ 96 then some (i,j,k) else none

private def coarsePossible (sizes : Triple) : Bool :=
  let l := lower sizes
  let ds := coarseDirections sizes
  (ds.any fun d => l.1 ≤ 4*d.1) &&
    (ds.any fun d => l.2.1 ≤ 4*d.2.1) &&
    (ds.any fun d => l.2.2 ≤ 4*d.2.2)

private def coarseAt (m : Nat) : List Triple := (occupancies m).filter coarsePossible

private def totalsFor (sizes : Triple) : List Triple :=
  let (x,y,z) := lower sizes
  (List.range (97-x-y-z)).flatMap fun p =>
    (List.range (97-x-p-y-z)).flatMap fun q =>
      (List.range (97-x-p-y-q-z)).map fun r =>
        (x+p,y+q,z+r)

private def exceptions (sizes : Triple) : List (Triple × Triple) :=
  ((totalsFor sizes).filter fun totals => possible (directions sizes totals) totals).map
    (sizes, ·)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem exceptional_rows :
    [(42,18,18),(42,18,19),(41,17,17),(41,17,18),(41,18,18),(41,18,19)].flatMap exceptions =
      [((42,18,18),(39,27,27))] := by
  decide +kernel

private def exceptionDirections : List Triple := directions (42,18,18) (39,27,27)

private def exceptionQuadruples : List (Triple × Triple × Triple × Triple) :=
  exceptionDirections.flatMap fun a =>
    exceptionDirections.flatMap fun b =>
      exceptionDirections.flatMap fun c =>
        exceptionDirections.filterMap fun d =>
          if add (add a b) (add c d) == (39,27,27) then some (a,b,c,d) else none

def isExceptional (ds : Triple × Triple × Triple × Triple) : Bool :=
  let lo : Triple := (6,9,9)
  let hi : Triple := (21,0,0)
  ds == (hi,lo,lo,lo) || ds == (lo,hi,lo,lo) || ds == (lo,lo,hi,lo) || ds == (lo,lo,lo,hi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem exceptional_axes : exceptionQuadruples.all isExceptional = true := by
  decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25.MixedMass

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25.MixedMass

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem coarse_27 : coarseAt 27 = [] := by decide +kernel

private theorem coarse_28 : coarseAt 28 = [] := by decide +kernel

private theorem coarse_29 : coarseAt 29 = [] := by decide +kernel

private theorem coarse_30 : coarseAt 30 = [] := by decide +kernel

private theorem coarse_31 : coarseAt 31 = [] := by decide +kernel

private theorem coarse_32 : coarseAt 32 = [] := by decide +kernel

private theorem coarse_33 : coarseAt 33 = [] := by decide +kernel

private theorem coarse_34 : coarseAt 34 = [] := by decide +kernel

private theorem coarse_35 : coarseAt 35 = [] := by decide +kernel

private theorem coarse_36 : coarseAt 36 = [] := by decide +kernel

private theorem coarse_37 : coarseAt 37 = [] := by decide +kernel

private theorem coarse_38 : coarseAt 38 = [] := by decide +kernel

private theorem coarse_39 : coarseAt 39 = [(42,18,18),(42,18,19)] := by decide +kernel

private theorem coarse_40 : coarseAt 40 = [(41,17,17),(41,17,18),(41,18,18),(41,18,19)] := by decide +kernel

private def coarseCandidates : List Triple := [(42,18,18),(42,18,19),(41,17,17),(41,17,18),(41,18,18),(41,18,19)]

private theorem coarse_checked :
    ((List.range 14).flatMap fun i => coarseAt (27+i)) = coarseCandidates := by
  change ([27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40].flatMap coarseAt) = _
  simp only [List.flatMap_cons, List.flatMap_nil, coarse_27, coarse_28, coarse_29, coarse_30, coarse_31, coarse_32, coarse_33, coarse_34, coarse_35, coarse_36, coarse_37, coarse_38, coarse_39, coarse_40]
  rfl

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25.MixedMass

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25.MixedMass

theorem sections_complete {a b c T : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 27)
    (hd : c-a ≤ 24) (hP : sectionsCost (a,b,c) (c-a) ≤ T) :
    ((a,b,c),c-a) ∈ sections (a+b+c) T := by
  unfold sections
  apply List.mem_flatMap.mpr
  refine ⟨a, List.mem_range.mpr (by omega), ?_⟩
  let lo := max a (a+b+c-a-27)
  have hlo : lo ≤ b := by dsimp [lo]; omega
  apply List.mem_filterMap.mpr
  refine ⟨b-lo, List.mem_range.mpr (by omega), ?_⟩
  change (let b' := lo+(b-lo)
          let c' := a+b+c-a-b'
          let d := c'-a
          if d ≤ 24 && d + p3 a + p3 b' + p3 c' ≤ T then some ((a,b',c'),d) else none) = _
  have hb' : lo+(b-lo) = b := by omega
  have hc' : a+b+c-a-b = c := by omega
  simp only [hb', hc']
  dsimp [sectionsCost] at hP
  simp [hd, hP]

private theorem occupancy_complete {m u v : Nat}
    (hm : m ≤ 40) (huv : u ≤ v) (hv : v ≤ 40) (hspread : 81-m-u ≤ 24)
    (hcost : p4 (81-m) + p4 u + p4 v ≤ 96) :
    (81-m,u,v) ∈ occupancies m := by
  let a := 81-m
  have hu : a-24 ≤ u := by omega
  unfold occupancies
  apply List.mem_flatMap.mpr
  refine ⟨u-(a-24), List.mem_range.mpr (by omega), ?_⟩
  have hu' : a-24+(u-(a-24)) = u := by omega
  change _ ∈ (List.range (41-(a-24+(u-(a-24))))).filterMap _
  simp only [hu']
  apply List.mem_filterMap.mpr
  refine ⟨v-u, List.mem_range.mpr (by omega), ?_⟩
  have hv' : u+(v-u) = v := by omega
  change (if p4 a+p4 (a-24+(u-(a-24)))+p4 ((a-24+(u-(a-24)))+(v-u)) ≤ 96
          then some (a,a-24+(u-(a-24)),(a-24+(u-(a-24)))+(v-u)) else none) =
    some (a,u,v)
  rw [hu', hv']
  exact ite_eq_left hcost

private theorem totals_complete {sizes T : Triple}
    (h1 : (lower sizes).1 ≤ T.1)
    (h2 : (lower sizes).2.1 ≤ T.2.1)
    (h3 : (lower sizes).2.2 ≤ T.2.2) (hT : sum T ≤ 96) :
    T ∈ totalsFor sizes := by
  let x := p4 sizes.1
  let y := p4 sizes.2.1
  let z := p4 sizes.2.2
  change x ≤ T.1 at h1
  change y ≤ T.2.1 at h2
  change z ≤ T.2.2 at h3
  let p := T.1-x
  let q := T.2.1-y
  let r := T.2.2-z
  have hP : x+p = T.1 := by dsimp [x,p]; omega
  have hQ : y+q = T.2.1 := by dsimp [y,q]; omega
  have hR : z+r = T.2.2 := by dsimp [z,r]; omega
  have hb : T.1+T.2.1+T.2.2 ≤ 96 := hT
  unfold totalsFor
  change T ∈ (List.range (97-x-y-z)).flatMap _
  apply List.mem_flatMap.mpr
  refine ⟨p, List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨q, List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_map.mpr
  refine ⟨r, List.mem_range.mpr (by omega), ?_⟩
  change (x+p,y+q,z+r) = T
  rw [hP,hQ,hR]

private def ValidRow (sizes totals a b c : Triple) (i j k : Nat) : Prop :=
  (a,i) ∈ sections sizes.1 totals.1 ∧
  (b,j) ∈ sections sizes.2.1 totals.2.1 ∧
  (c,k) ∈ sections sizes.2.2 totals.2.2 ∧
  i+j+k ≤ 24 ∧ vertical a b c ≤ 24

private theorem directions_complete {sizes totals a b c : Triple} {i j k : Nat}
    (h : ValidRow sizes totals a b c i j k) : (i,j,k) ∈ directions sizes totals := by
  rcases h with ⟨ha,hb,hc,hs,hv⟩
  unfold directions
  apply List.mem_eraseDups.mpr
  apply List.mem_flatMap.mpr
  refine ⟨(a,i), ha, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨(b,j), hb, ?_⟩
  apply List.mem_filterMap.mpr
  exact ⟨(c,k), hc, by simp [hs,hv]⟩

private theorem sections_mono_cost {s : Triple} {d n T U : Nat} (h : (s,d) ∈ sections n T)
    (hTU : T ≤ U) : (s,d) ∈ sections n U := by
  simp only [sections, List.mem_flatMap, List.mem_filterMap] at h ⊢
  rcases h with ⟨a,ha,i,hi,h⟩
  refine ⟨a,ha,i,hi,?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  split at h
  next hcond =>
    have hlarge : _ ∧ _ := ⟨hcond.1, Nat.le_trans hcond.2 hTU⟩
    rw [ite_eq_left hlarge]
    exact h
  next => contradiction

private theorem sections_cost {s : Triple} {d n T : Nat} (h : (s,d) ∈ sections n T) :
    sectionsCost s d ≤ T := by
  simp only [sections, List.mem_flatMap, List.mem_filterMap] at h
  rcases h with ⟨a,ha,i,hi,h⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  split at h
  next hcond =>
    have he := Option.some.inj h
    cases he
    exact hcond.2
  next => contradiction

private theorem coarseDirections_complete {sizes totals a b c : Triple} {i j k : Nat}
    (h : ValidRow sizes totals a b c i j k)
    (h1 : (lower sizes).1 ≤ totals.1)
    (h2 : (lower sizes).2.1 ≤ totals.2.1)
    (h3 : (lower sizes).2.2 ≤ totals.2.2)
    (hT : sum totals ≤ 96) :
    (i,j,k) ∈ coarseDirections sizes := by
  rcases h with ⟨ha,hb,hc,hs,hv⟩
  let l := lower sizes
  let slack := 96-sum l
  have hTL : totals.1+totals.2.1+totals.2.2 ≤ 96 := hT
  change l.1 ≤ totals.1 at h1
  change l.2.1 ≤ totals.2.1 at h2
  change l.2.2 ≤ totals.2.2 at h3
  have hlS : sum l = l.1+l.2.1+l.2.2 := rfl
  have h₁ : totals.1 ≤ l.1+slack := by dsimp [slack]; omega
  have h₂ : totals.2.1 ≤ l.2.1+slack := by dsimp [slack]; omega
  have h₃ : totals.2.2 ≤ l.2.2+slack := by dsimp [slack]; omega
  have ha' := sections_cost ha
  have hb' := sections_cost hb
  have hc' := sections_cost hc
  have hcost :
      max l.1 (sectionsCost a i) + max l.2.1 (sectionsCost b j) +
      max l.2.2 (sectionsCost c k) ≤ 96 := by
    have w₁ : max l.1 (sectionsCost a i) ≤ totals.1 := Nat.max_le.mpr ⟨h1,ha'⟩
    have w₂ : max l.2.1 (sectionsCost b j) ≤ totals.2.1 := Nat.max_le.mpr ⟨h2,hb'⟩
    have w₃ : max l.2.2 (sectionsCost c k) ≤ totals.2.2 := Nat.max_le.mpr ⟨h3,hc'⟩
    omega
  unfold coarseDirections
  apply List.mem_flatMap.mpr
  refine ⟨(a,i), sections_mono_cost ha h₁, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨(b,j), sections_mono_cost hb h₂, ?_⟩
  apply List.mem_filterMap.mpr
  exact ⟨(c,k), sections_mono_cost hc h₃, by simp [l,hs,hv,hcost]⟩

def FourSum (a b c d : Triple) : Triple := add (add a b) (add c d)

private theorem coarsePossible_complete {sizes a b c d : Triple}
    (ha : a ∈ coarseDirections sizes) (hb : b ∈ coarseDirections sizes)
    (hc : c ∈ coarseDirections sizes) (hd : d ∈ coarseDirections sizes)
    (h1 : (lower sizes).1 ≤ (FourSum a b c d).1)
    (h2 : (lower sizes).2.1 ≤ (FourSum a b c d).2.1)
    (h3 : (lower sizes).2.2 ≤ (FourSum a b c d).2.2) :
    coarsePossible sizes = true := by
  have facet (f : Triple → Nat) (n : Nat) (hn : n ≤ f a + f b + f c + f d) :
      (coarseDirections sizes).any (fun x => n ≤ 4*f x) = true := by
    apply List.any_eq_true.mpr
    by_cases wa : n ≤ 4*f a
    · exact ⟨a, ha, decide_eq_true wa⟩
    by_cases wb : n ≤ 4*f b
    · exact ⟨b, hb, decide_eq_true wb⟩
    by_cases wc : n ≤ 4*f c
    · exact ⟨c, hc, decide_eq_true wc⟩
    exact ⟨d, hd, decide_eq_true (by omega)⟩
  simp only [coarsePossible, Bool.and_eq_true]
  exact ⟨⟨facet Prod.fst _ (by dsimp [FourSum, add] at h1; omega),
          facet (fun x => x.2.1) _ (by dsimp [FourSum, add] at h2; omega)⟩,
    facet (fun x => x.2.2) _ (by dsimp [FourSum, add] at h3; omega)⟩

private theorem possible_complete {ds : List Triple} {a b c d : Triple}
    (ha : a ∈ ds) (hb : b ∈ ds) (hc : c ∈ ds) (hd : d ∈ ds) :
    possible ds (FourSum a b c d) = true := by
  let T := FourSum a b c d
  have pair {x y : Triple} (hx : x ∈ ds) (hy : y ∈ ds) (hl : le (add x y) T = true) :
      add x y ∈ pairs ds T := by
    unfold pairs
    apply List.mem_eraseDups.mpr
    apply List.mem_flatMap.mpr
    refine ⟨x, hx, List.mem_filterMap.mpr ⟨y, hy, ?_⟩⟩
    simp [hl]
  have hp := pair ha hb (by simp [le, T, FourSum, add, Nat.le_add_right])
  have hq := pair hc hd (by simp [le, T, FourSum, add, Nat.le_add_left])
  have hsub : sub T (add a b) = add c d := by
    simp [T, FourSum, sub, add, Nat.add_sub_cancel_left]
  apply List.any_eq_true.mpr
  refine ⟨add a b, hp, List.contains_iff_mem.mpr ?_⟩
  change sub T (add a b) ∈ pairs ds T
  rwa [hsub]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem low_occupancies : ((List.range 10).flatMap fun i => occupancies (17+i)) = [] := by
  decide +kernel

def AdmitsDirection (sizes totals d : Triple) : Prop :=
  ∃ a b c : Triple, ValidRow sizes totals a b c d.1 d.2.1 d.2.2

private theorem mem_sections_mass {t : Triple} {d n T : Nat}
    (h : (t,d) ∈ sections n T) : sum t = n := by
  simp only [sections, List.mem_flatMap, List.mem_filterMap] at h
  obtain ⟨a, ha, i, hi, h⟩ := h
  simp only [List.mem_range] at ha hi
  split at h
  · simp only [Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp only [sum]
    omega
  · contradiction

theorem only_pattern {m u v : Nat} {a b c d : Triple}
    (hm : m ≤ 40) (huv : u ≤ v) (hv : v ≤ 40)
    (hlo : le (lower (81-m,u,v)) (FourSum a b c d) = true)
    (ha : AdmitsDirection (81-m,u,v) (FourSum a b c d) a)
    (hb : AdmitsDirection (81-m,u,v) (FourSum a b c d) b)
    (hc : AdmitsDirection (81-m,u,v) (FourSum a b c d) c)
    (hd : AdmitsDirection (81-m,u,v) (FourSum a b c d) d) :
    (81-m,u,v) = (42,18,18) ∧ FourSum a b c d = (39,27,27) ∧
      isExceptional (a,b,c,d) = true := by
  have hspread : 81 - m - u ≤ 24 := by
    obtain ⟨p, q, r, h⟩ := ha
    have hp := mem_sections_mass h.1
    have hq := mem_sections_mass h.2.1
    have hvertical := h.2.2.2.2
    simp only [sum] at hp hq
    simp only [vertical, spread] at hvertical
    omega
  have hbudget : sum (FourSum a b c d) ≤ 96 := by
    obtain ⟨_, _, _, ha⟩ := ha
    obtain ⟨_, _, _, hb⟩ := hb
    obtain ⟨_, _, _, hc⟩ := hc
    obtain ⟨_, _, _, hd⟩ := hd
    have qa := ha.2.2.2.1
    have qb := hb.2.2.2.1
    have qc := hc.2.2.2.1
    have qd := hd.2.2.2.1
    simp only [sum, FourSum, add]
    omega
  let sz : Triple := (81-m,u,v)
  let T := FourSum a b c d
  change le (lower sz) T = true at hlo
  simp only [le, Bool.and_eq_true, decide_eq_true_eq] at hlo
  rcases hlo with ⟨⟨h1,h2⟩,h3⟩
  have hoccCost : p4 (81-m)+p4 u+p4 v ≤ 96 :=
    Nat.le_trans (Nat.add_le_add (Nat.add_le_add h1 h2) h3) hbudget
  have hocc := occupancy_complete hm huv hv hspread hoccCost
  have hTot := totals_complete h1 h2 h3 hbudget
  have hdir (x : Triple) (hx : AdmitsDirection sz T x) :
      x ∈ directions sz T ∧ x ∈ coarseDirections sz := by
    rcases x with ⟨i,j,k⟩
    rcases hx with ⟨p,q,r,h⟩
    exact ⟨directions_complete h, coarseDirections_complete h h1 h2 h3 hbudget⟩
  obtain ⟨ha',ha''⟩ := hdir a ha
  obtain ⟨hb',hb''⟩ := hdir b hb
  obtain ⟨hc',hc''⟩ := hdir c hc
  obtain ⟨hd',hd''⟩ := hdir d hd
  have hcp := coarsePossible_complete ha'' hb'' hc'' hd'' h1 h2 h3
  have hcm : sz ∈ coarseAt m := List.mem_filter.mpr ⟨hocc,hcp⟩
  have hm27 : 27 ≤ m := by
    by_cases h : 27 ≤ m
    · exact h
    exfalso
    have hm17 : 17+(m-17) = m := by omega
    have hnil : sz ∈ (List.range 10).flatMap (fun i => occupancies (17+i)) :=
      List.mem_flatMap.mpr ⟨m-17, List.mem_range.mpr (by omega), by simpa only [hm17]⟩
    rw [low_occupancies] at hnil
    exact List.not_mem_nil hnil
  have hm' : 27+(m-27) = m := by omega
  have hcc : sz ∈ coarseCandidates := by
    rw [← coarse_checked]
    exact List.mem_flatMap.mpr ⟨m-27, List.mem_range.mpr (by omega), by simpa only [hm']⟩
  have hpos := possible_complete ha' hb' hc' hd'
  have he : (sz,T) ∈ exceptions sz := by
    apply List.mem_map.mpr
    exact ⟨T, List.mem_filter.mpr ⟨hTot,hpos⟩, rfl⟩
  have he' := List.mem_flatMap.mpr ⟨sz,hcc,he⟩
  change _ ∈ [(42,18,18),(42,18,19),(41,17,17),(41,17,18),(41,18,18),(41,18,19)].flatMap exceptions at he'
  rw [exceptional_rows, List.mem_singleton] at he'
  have hsz : sz = (42,18,18) := congrArg Prod.fst he'
  have hT : T = (39,27,27) := congrArg Prod.snd he'
  refine ⟨hsz,hT,?_⟩
  rw [hsz,hT] at ha' hb' hc' hd'
  have hmQ : (a,b,c,d) ∈ exceptionQuadruples := by
    unfold exceptionQuadruples
    apply List.mem_flatMap.mpr
    refine ⟨a, ha', List.mem_flatMap.mpr ⟨b, hb', List.mem_flatMap.mpr ⟨c, hc', ?_⟩⟩⟩
    apply List.mem_filterMap.mpr
    have hSum : add (add a b) (add c d) = (39,27,27) := hT
    exact ⟨d, hd', by simp [hSum]⟩
  exact List.all_eq_true.mp exceptional_axes _ hmQ

def p2row (a b c : Nat) : Nat :=
  (c-a) + (if a = 1 ∨ a = 2 then 1 else 0) +
    (if b = 1 ∨ b = 2 then 1 else 0) + (if c = 1 ∨ c = 2 then 1 else 0)

theorem rank_two_small {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    (a+b+c = 1 → p2row a b c = 2) ∧
    (a+b+c = 4 → p2row a b c = 4) := by
  have h : ∀ x y z : Fin 5, x.val ≤ y.val → y.val ≤ z.val →
      (x.val+y.val+z.val = 1 → p2row x.val y.val z.val = 2) ∧
      (x.val+y.val+z.val = 4 → p2row x.val y.val z.val = 4) := by decide +kernel
  constructor
  · intro hs
    exact (h ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ hab hbc).1 hs
  · intro hs
    exact (h ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ hab hbc).2 hs

theorem six_point_slice {a b c : Nat} :
    (a ≤ b ∧ b ≤ c ∧ a+b+c = 6 ∧ c-a = 3) ↔
      (a,b,c) = (0,3,3) ∨ (a,b,c) = (1,1,4) := by
  simp only [Prod.mk.injEq]
  omega

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25.MixedMass
