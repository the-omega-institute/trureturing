/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedRows
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedRows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Soundness of the mixed-section row and nested-profile checks. -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedData

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

theorem rankTwo_complete {a b c : Nat} (ha : a ≤ 3) (hb : b ≤ a) (hc : c ≤ b) :
    ⟨(2^a-1) ||| ((2^b-1) <<< 3) ||| ((2^c-1) <<< 6),
      a+b+c, partialLine a+partialLine b+partialLine c, a-c, 0⟩ ∈ rankTwo := by
  unfold rankTwo
  exact List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨b, List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨c, List.mem_range.mpr (by omega), rfl⟩⟩⟩

theorem rankThree_complete {a b c : Slice}
    (ha : a ∈ rankTwo) (hb : b ∈ rankTwo) (hc : c ∈ rankTwo)
    (hba : below b a = true) (hcb : below c b = true) :
    ⟨a.bits ||| (b.bits <<< 9) ||| (c.bits <<< 18), a.mass+b.mass+c.mass,
     a.dx+b.dx+c.dx, a.dy+b.dy+c.dy, a.mass-c.mass⟩ ∈ rankThree := by
  unfold rankThree
  exact List.mem_flatMap.mpr ⟨b, hb,
    List.mem_flatMap.mpr ⟨a, List.mem_filter.mpr ⟨ha, hba⟩,
      List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, hcb⟩, rfl⟩⟩⟩

private theorem mass_group_complete {a : Slice} (ha : a ∈ rankThree) (hm : a.mass < 28) :
    a ∈ byMass.getD a.mass [] := by
  have hr : a.mass < (List.range 28).length := by simpa using hm
  have hvalue : (List.range 28)[a.mass]'hr = a.mass := by simp
  simpa [byMass, Array.getD_getElem?, List.getElem?_map, List.getElem?_eq_getElem hr, hvalue] using
    (List.mem_filter.mpr ⟨ha, by simp⟩ :
      a ∈ rankThree.filter (fun s => s.mass == a.mass))

private theorem realized_complete {a b c : Slice}
    (ha : a ∈ rankThree) (hb : b ∈ rankThree) (hc : c ∈ rankThree)
    (hma : a.mass < 28) (hba : b.mass ≤ a.mass) (hcb : c.mass ≤ b.mass)
    (hbelowBA : below b a = true) (hbelowCB : below c b = true) :
    realized (a.mass+b.mass+c.mass, a.dx+b.dx+c.dx, a.dy+b.dy+c.dy,
      a.dz+b.dz+c.dz, a.mass-c.mass) = true := by
  unfold realized
  apply List.any_eq_true.mpr
  refine ⟨b.mass, List.mem_range.mpr (by omega), ?_⟩
  have hUpper : (a.mass+b.mass+c.mass-b.mass+(a.mass-c.mass))/2 = a.mass := by omega
  have hLower : a.mass-(a.mass-c.mass) = c.mass := by omega
  simp only [hUpper, hLower, BEq.rfl, hcb, hba, Bool.true_and, decide_true]
  apply List.any_eq_true.mpr
  refine ⟨a, mass_group_complete ha hma, ?_⟩
  have hx : a.dx ≤ a.dx+b.dx+c.dx := by omega
  have hy : a.dy ≤ a.dy+b.dy+c.dy := by omega
  have hz : a.dz ≤ a.dz+b.dz+c.dz := by omega
  simp only [hx, hy, hz, decide_true, Bool.true_and]
  apply List.any_eq_true.mpr
  refine ⟨b, mass_group_complete hb (by omega), ?_⟩
  have hxy : a.dx+b.dx ≤ a.dx+b.dx+c.dx := by omega
  have hyy : a.dy+b.dy ≤ a.dy+b.dy+c.dy := by omega
  have hzy : a.dz+b.dz ≤ a.dz+b.dz+c.dz := by omega
  simp only [hbelowBA, hxy, hyy, hzy, decide_true, Bool.true_and]
  exact List.any_eq_true.mpr ⟨c, mass_group_complete hc (by omega), by simp [hbelowCB]⟩


end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

theorem sections_complete {a b c T : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 27)
    (hd : c-a ≤ 25) (hP : sectionsCost (a,b,c) (c-a) ≤ T) :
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
          if d ≤ 25 && d + p3 a + p3 b' + p3 c' ≤ T then some ((a,b',c'),d) else none) = _
  have hb' : lo+(b-lo) = b := by omega
  have hc' : a+b+c-a-b = c := by omega
  simp only [hb', hc']
  dsimp [sectionsCost] at hP
  simp [hd, hP]

private theorem occupancy_complete {m u v : Nat}
    (hm : m ≤ 40) (huv : u ≤ v) (hv : v ≤ 40) (hspread : 81-m-u ≤ 25)
    (hcost : p4 (81-m) + p4 u + p4 v ≤ 100) :
    (81-m,u,v) ∈ occupancies m := by
  let a := 81-m
  have hu : a-25 ≤ u := by omega
  unfold occupancies
  apply List.mem_flatMap.mpr
  refine ⟨u-(a-25), List.mem_range.mpr (by omega), ?_⟩
  have hu' : a-25+(u-(a-25)) = u := by omega
  change _ ∈ (List.range (41-(a-25+(u-(a-25))))).filterMap _
  simp only [hu']
  apply List.mem_filterMap.mpr
  refine ⟨v-u, List.mem_range.mpr (by omega), ?_⟩
  have hv' : u+(v-u) = v := by omega
  change (if p4 a+p4 (a-25+(u-(a-25)))+p4 ((a-25+(u-(a-25)))+(v-u)) ≤ 100
          then some (a,a-25+(u-(a-25)),(a-25+(u-(a-25)))+(v-u)) else none) =
    some (a,u,v)
  rw [hu', hv']
  exact ite_eq_left hcost

private theorem totals_complete {sizes T : Triple}
    (h1 : (lower sizes).1 ≤ T.1)
    (h2 : (lower sizes).2.1 ≤ T.2.1)
    (h3 : (lower sizes).2.2 ≤ T.2.2) (hT : sum T ≤ 100) :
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
  have hb : T.1+T.2.1+T.2.2 ≤ 100 := hT
  unfold totalsFor
  change T ∈ (List.range (101-x-y-z)).flatMap _
  apply List.mem_flatMap.mpr
  refine ⟨p, List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨q, List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_map.mpr
  refine ⟨r, List.mem_range.mpr (by omega), ?_⟩
  change (x+p,y+q,z+r) = T
  rw [hP,hQ,hR]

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

def FourSum (a b c d : Triple) : Triple := add (add a b) (add c d)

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

private theorem reaches_complete {ds : List Triple} {a b c d : Triple}
    (ha : a ∈ ds) (hb : b ∈ ds) (hc : c ∈ ds) (hd : d ∈ ds) :
    reaches ds (FourSum a b c d) = true := by
  have facet (f : Triple → Nat) (n : Nat) (hn : n ≤ f a + f b + f c + f d) :
      ds.any (fun x => n ≤ 4*f x) = true := by
    apply List.any_eq_true.mpr
    by_cases wa : n ≤ 4*f a
    · exact ⟨a, ha, decide_eq_true wa⟩
    by_cases wb : n ≤ 4*f b
    · exact ⟨b, hb, decide_eq_true wb⟩
    by_cases wc : n ≤ 4*f c
    · exact ⟨c, hc, decide_eq_true wc⟩
    exact ⟨d, hd, decide_eq_true (by omega)⟩
  simp only [reaches, Bool.and_eq_true]
  exact ⟨⟨facet Prod.fst _ (by dsimp [FourSum, add]; omega),
          facet (fun x => x.2.1) _ (by dsimp [FourSum, add]; omega)⟩,
          facet (fun x => x.2.2) _ (by dsimp [FourSum, add]; omega)⟩

private theorem pair_vertical (a b c : Triple) :
    vertical a b b ≤ vertical a b c ∧
    vertical b a a ≤ vertical a b c ∧
    vertical a c c ≤ vertical a b c ∧
    vertical c a a ≤ vertical a b c ∧
    vertical b c c ≤ vertical a b c ∧
    vertical c b b ≤ vertical a b c := by
  have col (x y z : Nat) :
      spread (x,y,y) ≤ spread (x,y,z) ∧
      spread (y,x,x) ≤ spread (x,y,z) ∧
      spread (x,z,z) ≤ spread (x,y,z) ∧
      spread (z,x,x) ≤ spread (x,y,z) ∧
      spread (y,z,z) ≤ spread (x,y,z) ∧
      spread (z,y,y) ≤ spread (x,y,z) := by
    simp only [spread, Nat.max_self, Nat.min_self]
    omega
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := col a.1 b.1 c.1
  obtain ⟨i1,i2,i3,i4,i5,i6⟩ := col a.2.1 b.2.1 c.2.1
  obtain ⟨j1,j2,j3,j4,j5,j6⟩ := col a.2.2 b.2.2 c.2.2
  simp only [vertical]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem room {l T : Triple}
    (h1 : l.1 ≤ T.1) (h2 : l.2.1 ≤ T.2.1) (h3 : l.2.2 ≤ T.2.2) (hT : sum T ≤ 100) :
    T.1 ≤ l.1 + (100 - sum l) ∧ T.2.1 ≤ l.2.1 + (100 - sum l) ∧
    T.2.2 ≤ l.2.2 + (100 - sum l) := by
  dsimp [sum] at *
  exact ⟨by omega, by omega, by omega⟩

private theorem le_components {x y : Triple} :
    le x y = true ↔ x.1 ≤ y.1 ∧ x.2.1 ≤ y.2.1 ∧ x.2.2 ≤ y.2.2 := by
  simp [le, and_assoc]

private theorem requirements_complete {sizes T a b c : Triple} {i j k : Nat}
    (h : ValidRow sizes T a b c i j k) (hl : le (lower sizes) T = true)
    (hT : sum T ≤ 100) (haxis : sum T ≤ i+j+k+75) :
    ∃ req, ((i,j,k),req) ∈ rowRequirements sizes ∧ le req T = true := by
  rcases h with ⟨ha,hb,hc,hs,hv⟩
  rcases le_components.mp hl with ⟨h1,h2,h3⟩
  obtain ⟨hr1,hr2,hr3⟩ := room h1 h2 h3 hT
  let l := lower sizes
  let p := max l.1 (sectionsCost a i)
  let q := max l.2.1 (sectionsCost b j)
  let r := max l.2.2 (sectionsCost c k)
  have hp : p ≤ T.1 := Nat.max_le.mpr ⟨h1, sections_cost ha⟩
  have hq : q ≤ T.2.1 := Nat.max_le.mpr ⟨h2, sections_cost hb⟩
  have hr : r ≤ T.2.2 := Nat.max_le.mpr ⟨h3, sections_cost hc⟩
  have hcost : p+q+r ≤ 100 := by dsimp [sum] at hT; omega
  have hfloor : sum l ≤ i+j+k+75 := by
    dsimp [sum] at hT haxis ⊢
    omega
  have hab : i+j ≤ 25 := by omega
  have habv : vertical a b b ≤ 25 := Nat.le_trans (pair_vertical a b c).1 hv
  refine ⟨(p,q,r), ?_, le_components.mpr ⟨hp,hq,hr⟩⟩
  unfold rowRequirements
  apply List.mem_eraseDups.mpr
  apply List.mem_flatMap.mpr
  refine ⟨(a,i), sections_mono_cost ha hr1, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨(b,j), sections_mono_cost hb hr2, ?_⟩
  simp only [hab, habv, decide_true, Bool.and_self, ↓reduceIte]
  apply List.mem_filterMap.mpr
  exact ⟨(c,k), sections_mono_cost hc hr3, by simp [p,q,r,l,hs,hfloor,hcost,hv]⟩

private theorem hasPartners_complete {l₁ l₂ l₃ i j k : Nat} {a b c : Triple}
    {xs ys zs : List (Triple × Nat)}
    (hx : (a,i) ∈ xs) (hy : (b,j) ∈ ys) (hz : (c,k) ∈ zs)
    (hi : l₁ ≤ 4*i) (hs : i+j+k ≤ 25)
    (hcost : max l₁ (sectionsCost a i) + max l₂ (sectionsCost b j) +
      max l₃ (sectionsCost c k) ≤ 100)
    (hvy : vertical a b b ≤ 25) (hvz : vertical a c c ≤ 25) :
    hasPartners l₁ l₂ l₃ xs ys zs = true := by
  unfold hasPartners
  apply List.any_eq_true.mpr
  refine ⟨(a,i), hx, ?_⟩
  have h2 : l₂ ≤ max l₂ (sectionsCost b j) := Nat.le_max_left ..
  have h3 : l₃ ≤ max l₃ (sectionsCost c k) := Nat.le_max_left ..
  simp only [hi, decide_true, Bool.true_and, Bool.and_eq_true]
  exact ⟨List.any_eq_true.mpr ⟨(b,j), hy, by
      simp [show i+j ≤ 25 by omega, show max l₁ (sectionsCost a i) + max l₂ (sectionsCost b j) + l₃ ≤ 100 by omega, hvy]⟩,
    List.any_eq_true.mpr ⟨(c,k), hz, by
      simp [show i+k ≤ 25 by omega, show max l₁ (sectionsCost a i) + max l₃ (sectionsCost c k) + l₂ ≤ 100 by omega, hvz]⟩⟩

private theorem partners_of_valid {sizes T : Triple} {i j k : Nat}
    (h : AdmitsDirection sizes T (i,j,k)) (hl : le (lower sizes) T = true)
    (hT : sum T ≤ 100) :
    let l := lower sizes
    let slack := 100 - sum l
    let xs := sections sizes.1 (l.1 + slack)
    let ys := sections sizes.2.1 (l.2.1 + slack)
    let zs := sections sizes.2.2 (l.2.2 + slack)
    (l.1 ≤ 4*i → hasPartners l.1 l.2.1 l.2.2 xs ys zs = true) ∧
    (l.2.1 ≤ 4*j → hasPartners l.2.1 l.1 l.2.2 ys xs zs = true) ∧
    (l.2.2 ≤ 4*k → hasPartners l.2.2 l.1 l.2.1 zs xs ys = true) := by
  rcases h with ⟨a,b,c,ha,hb,hc,hs,hv⟩
  rcases le_components.mp hl with ⟨h1,h2,h3⟩
  obtain ⟨hr1,hr2,hr3⟩ := room h1 h2 h3 hT
  obtain ⟨v1,v2,v3,v4,v5,v6⟩ := pair_vertical a b c
  have ha' := sections_mono_cost ha hr1
  have hb' := sections_mono_cost hb hr2
  have hc' := sections_mono_cost hc hr3
  have hp := Nat.max_le.mpr ⟨h1, sections_cost ha⟩
  have hq := Nat.max_le.mpr ⟨h2, sections_cost hb⟩
  have hr := Nat.max_le.mpr ⟨h3, sections_cost hc⟩
  dsimp [sum] at hT
  exact ⟨fun hi => hasPartners_complete ha' hb' hc' hi hs (by omega)
            (Nat.le_trans v1 hv) (Nat.le_trans v3 hv),
         fun hj => hasPartners_complete hb' ha' hc' hj (by omega) (by omega)
            (Nat.le_trans v2 hv) (Nat.le_trans v5 hv),
         fun hk => hasPartners_complete hc' ha' hb' hk (by omega) (by omega)
            (Nat.le_trans v4 hv) (Nat.le_trans v6 hv)⟩

private theorem direction_cap {sizes T d : Triple} (h : AdmitsDirection sizes T d) : sum d ≤ 25 := by
  obtain ⟨a,b,c,_,_,_,hh,_⟩ := h
  exact hh

private theorem quick_complete {sizes a b c d : Triple}
    (hl : le (lower sizes) (FourSum a b c d) = true) (hT : sum (FourSum a b c d) ≤ 100)
    (ha : AdmitsDirection sizes (FourSum a b c d) a)
    (hb : AdmitsDirection sizes (FourSum a b c d) b)
    (hc : AdmitsDirection sizes (FourSum a b c d) c)
    (hd : AdmitsDirection sizes (FourSum a b c d) d) :
    quick sizes = true := by
  let l := lower sizes
  let T := FourSum a b c d
  have above (f : Triple → Nat) {n : Nat} (hn : n ≤ f a + f b + f c + f d) :
      n ≤ 4 * f a ∨ n ≤ 4 * f b ∨ n ≤ 4 * f c ∨ n ≤ 4 * f d := by omega
  rcases le_components.mp hl with ⟨h1,h2,h3⟩
  have wa := partners_of_valid (i := a.1) (j := a.2.1) (k := a.2.2) ha hl hT
  have wb := partners_of_valid (i := b.1) (j := b.2.1) (k := b.2.2) hb hl hT
  have wc := partners_of_valid (i := c.1) (j := c.2.1) (k := c.2.2) hc hl hT
  have wd := partners_of_valid (i := d.1) (j := d.2.1) (k := d.2.2) hd hl hT
  have h1' : l.1 ≤ a.1+b.1+c.1+d.1 := by change l.1 ≤ _ at h1; dsimp [FourSum,add] at h1; omega
  have h2' : l.2.1 ≤ a.2.1+b.2.1+c.2.1+d.2.1 := by change l.2.1 ≤ _ at h2; dsimp [FourSum,add] at h2; omega
  have h3' : l.2.2 ≤ a.2.2+b.2.2+c.2.2+d.2.2 := by change l.2.2 ≤ _ at h3; dsimp [FourSum,add] at h3; omega
  simp only [quick, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rcases above Prod.fst h1' with h|h|h|h
    · exact wa.1 h
    · exact wb.1 h
    · exact wc.1 h
    · exact wd.1 h
  · rcases above (fun x => x.2.1) h2' with h|h|h|h
    · exact wa.2.1 h
    · exact wb.2.1 h
    · exact wc.2.1 h
    · exact wd.2.1 h
  · rcases above (fun x => x.2.2) h3' with h|h|h|h
    · exact wa.2.2 h
    · exact wb.2.2 h
    · exact wc.2.2 h
    · exact wd.2.2 h

private theorem eligible_complete {sizes T d : Triple}
    (h : AdmitsDirection sizes T d) (hl : le (lower sizes) T = true)
    (hT : sum T ≤ 100) (haxis : sum T ≤ sum d+75) :
    d ∈ eligible (rowRequirements sizes) T := by
  rcases d with ⟨i,j,k⟩
  rcases h with ⟨a,b,c,h⟩
  obtain ⟨req, hmem, hle⟩ := requirements_complete h hl hT haxis
  unfold eligible
  exact List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨((i,j,k),req), hmem, by simp [hle,haxis]⟩)

private theorem bounds_complete {ds : List Triple} {a b c d : Triple}
    (ha : a ∈ ds) (hb : b ∈ ds) (hc : c ∈ ds) (hd : d ∈ ds) :
    bounds ds (FourSum a b c d) = true := by
  have facet (f : Triple → Nat) (n : Nat) (hn : f a + f b + f c + f d ≤ n) :
      ds.any (fun x => 4*f x ≤ n) = true := by
    apply List.any_eq_true.mpr
    by_cases wa : 4*f a ≤ n
    · exact ⟨a, ha, decide_eq_true wa⟩
    by_cases wb : 4*f b ≤ n
    · exact ⟨b, hb, decide_eq_true wb⟩
    by_cases wc : 4*f c ≤ n
    · exact ⟨c, hc, decide_eq_true wc⟩
    exact ⟨d, hd, decide_eq_true (by omega)⟩
  simp only [bounds, Bool.and_eq_true]
  exact ⟨⟨⟨reaches_complete ha hb hc hd,
            facet Prod.fst _ (by dsimp [FourSum, add]; omega)⟩,
          facet (fun x => x.2.1) _ (by dsimp [FourSum, add]; omega)⟩,
    facet (fun x => x.2.2) _ (by dsimp [FourSum, add]; omega)⟩

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

/-- The four axes keep the same section labels throughout the sum. -/
theorem minority_profile_from_certificate
    (checked : ∀ m < 41, (occupancies m).all checkSize = true)
    {m u v : Nat} {a b c d : Triple}
    (hm : m ≤ 40) (huv : u ≤ v) (hv : v ≤ 40) (hspread : 81-m-u ≤ 25)
    (hlo : le (lower (81-m,u,v)) (FourSum a b c d) = true)
    (hbudget : sum (FourSum a b c d) ≤ 100)
    (ha : AdmitsDirection (81-m,u,v) (FourSum a b c d) a)
    (hb : AdmitsDirection (81-m,u,v) (FourSum a b c d) b)
    (hc : AdmitsDirection (81-m,u,v) (FourSum a b c d) c)
    (hd : AdmitsDirection (81-m,u,v) (FourSum a b c d) d) :
    minorityProfile u a b c d ∈ minorityProfiles := by
  let sz : Triple := (81-m,u,v)
  let T := FourSum a b c d
  let ds := eligible (rowRequirements sz) T
  have hh : le (lower sz) T = true := hlo
  have hp : quick sz = true := quick_complete hh hbudget ha hb hc hd
  simp only [le, Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨⟨h1,h2⟩,h3⟩ := hh
  have hoccCost : p4 (81-m)+p4 u+p4 v ≤ 100 :=
    Nat.le_trans (Nat.add_le_add (Nat.add_le_add h1 h2) h3) hbudget
  have hocc := occupancy_complete hm huv hv hspread hoccCost
  have hTot := totals_complete h1 h2 h3 hbudget
  have capA := direction_cap ha
  have capB := direction_cap hb
  have capC := direction_cap hc
  have capD := direction_cap hd
  have hSum : sum T = sum a + sum b + sum c + sum d := by
    simp only [T, sum, FourSum, add]
    omega
  have ha' : a ∈ ds := eligible_complete ha hlo hbudget (by omega)
  have hb' : b ∈ ds := eligible_complete hb hlo hbudget (by omega)
  have hc' : c ∈ ds := eligible_complete hc hlo hbudget (by omega)
  have hd' : d ∈ ds := eligible_complete hd hlo hbudget (by omega)
  have hreach := reaches_complete ha' hb' hc' hd'
  have hfloor : reaches ((rowRequirements sz).map Prod.fst) (lower sz) = true := by
    have included {e : Triple} (he : e ∈ ds) :
        e ∈ (rowRequirements sz).map Prod.fst := by
      unfold ds eligible at he
      obtain ⟨⟨f, req⟩, hf, h⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp he)
      change (if le req T && sum T ≤ sum f + 75 then some f else none) = some e at h
      by_cases he : (le req T && sum T ≤ sum f + 75) = true
      · have hfe : f = e := Option.some.inj (by simpa only [he, ite_true] using h)
        exact List.mem_map.mpr ⟨(f,req), hf, hfe⟩
      · simp [he] at h
    have mono (f : Triple → Nat) {x y : Nat} (hxy : x ≤ y)
        (h : ds.any (fun e => y ≤ 4*f e) = true) :
        ((rowRequirements sz).map Prod.fst).any (fun e => x ≤ 4*f e) = true := by
      obtain ⟨e,he,hle⟩ := List.any_eq_true.mp h
      exact List.any_eq_true.mpr ⟨e,included he,decide_eq_true (Nat.le_trans hxy (of_decide_eq_true hle))⟩
    simp only [reaches, Bool.and_eq_true] at hreach ⊢
    exact ⟨⟨mono Prod.fst h1 hreach.1.1, mono (fun e => e.2.1) h2 hreach.1.2⟩,
      mono (fun e => e.2.2) h3 hreach.2⟩
  have hcheck := List.all_eq_true.mp (checked m (by omega)) sz hocc
  have htAll : (totalsFor sz).all (checkTotals sz (rowRequirements sz)) = true := by
    simpa [checkSize, checkCoarse, hp, hfloor] using hcheck
  have hct := List.all_eq_true.mp htAll T hTot
  have hbounds : bounds ds T = true := bounds_complete ha' hb' hc' hd'
  have hpos : possible ds T = true := possible_complete ha' hb' hc' hd'
  unfold checkTotals at hct
  change (if !bounds ds T || !possible ds T then true else _) = true at hct
  simp only [hbounds, hpos, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hct
  have hquad := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hct a ha') b hb') c hc'
  have hle : le (add (add a b) c) T = true := by
    simp only [le, T, FourSum, add, Bool.and_eq_true, decide_eq_true_eq]
    omega
  have hlast : sub T (add (add a b) c) = d := by
    rcases d with ⟨x,y,z⟩
    simp only [T, FourSum, add, sub, Prod.mk.injEq]
    exact ⟨by omega, by omega, by omega⟩
  have hmem : (eligible (rowRequirements sz) T).contains d = true := List.contains_iff_mem.mpr hd'
  simp only [hle, hlast, hmem, Bool.not_true, Bool.false_or] at hquad
  exact List.contains_iff_mem.mp hquad

/-- Geometry coverage expressed using the three nested rank-three slices along the last axis. -/
def NestedProfile (p : Profile) : Prop :=
  ∃ a b c : Slice, a ∈ rankThree ∧ b ∈ rankThree ∧ c ∈ rankThree ∧
    a.mass < 28 ∧ b.mass ≤ a.mass ∧ c.mass ≤ b.mass ∧
    below b a = true ∧ below c b = true ∧
    p = (a.mass+b.mass+c.mass, a.dx+b.dx+c.dx, a.dy+b.dy+c.dy,
      a.dz+b.dz+c.dz, a.mass-c.mass)

theorem not_nested_of_minority_profile {p : Profile} (h : p ∈ minorityProfiles) :
    ¬ NestedProfile p := by
  have hfalse : realized p = false := by
    simpa using List.all_eq_true.mp checked_geometry p h
  rintro ⟨a,b,c,ha,hb,hc,hm,hba,hcb,hsub1,hsub2,rfl⟩
  have htrue := realized_complete ha hb hc hm hba hcb hsub1 hsub2
  rw [htrue] at hfalse
  contradiction

/-- The profile network leaves an already ordered quadruple in the same order. -/
theorem sortFour_of_ordered {a b c d : Nat} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    sortFour a b c d = (a,b,c,d) := by
  have hac := Nat.le_trans hab hbc
  have hbd := Nat.le_trans hbc hcd
  simp [sortFour, Nat.min_eq_left hab, Nat.max_eq_right hab, Nat.min_eq_left hcd,
    Nat.max_eq_right hcd, Nat.max_eq_right hac, Nat.min_eq_left hbd, Nat.min_eq_right hbc,
    Nat.max_eq_left hbc, Nat.min_eq_left hac, Nat.max_eq_right hbd]

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed
