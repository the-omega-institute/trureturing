/- GID: D5/S1/Words/Sumfree/GreedyThreeSumfreeBoundaryClassification
   generality: G
   mirror-B: D5/B/S1/Words/Sumfree/GreedyThreeSumfreeBoundaryClassification
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The strict boundary family has an exact range and least periodic parameters. -/

import D5.S1.Words.Sumfree.GreedyThreeSumfreeGeneralFamily

namespace D5.S1.Words.Sumfree.GreedyThreeSumfreeBoundaryClassification

open D5.S1.Words.Sumfree.GreedyThreeSumfreeGeneralFamily (S greedyPrefix PeriodFrom)
open D5.S1.Words.Sumfree.GreedyThreeSumfreeTwoParameter (RestrictedThreeSum)
open D5.S1.Words.Sumfree.GreedyThreeSumfreeTwoParameter.Reuse

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private theorem range_of_complement {f g d : Nat} {A : Nat → Prop}
    (hseed : ∀ z, z ∈ [g+d, g, f] ↔ z ≤ g+d ∧ A z)
    (hpos : ∀ z, A z → 0 < z)
    (hexclude : ∀ z, RestrictedThreeSum A z → ¬ A z)
    (hcover : ∀ z, g+d < z → ¬ A z → RestrictedThreeSum A z)
    (z : Nat) : S f g d z ↔ A z := by
  have invariant (n : Nat) :
      g+d+n ≤ (greedyPrefix f g d n).headD 0 ∧
      ∀ v, v ∈ greedyPrefix f g d n ↔ v ≤ (greedyPrefix f g d n).headD 0 ∧ A v := by
    induction n with
    | zero => exact ⟨by simp [greedyPrefix], hseed⟩
    | succ n ih =>
      let s := greedyPrefix f g d n
      let u := Nat.find (next_exists s)
      change g+d+n ≤ s.headD 0 ∧ ∀ v, v ∈ s ↔ v ≤ s.headD 0 ∧ A v at ih
      have hu : s.headD 0 < u ∧ forbidden s u = false := Nat.find_spec (next_exists s)
      have hgap {v : Nat} (hv : s.headD 0 < v) (hvu : v < u) : ¬ A v := by
        have hn := Nat.find_min (next_exists s) hvu
        have hb : forbidden s v = true := by
          cases hb : forbidden s v <;> simp_all
        obtain ⟨x,hx,y,hy,w,hw,hxy,hyw,he⟩ := (forbidden_correct s v).mp hb
        exact hexclude v ⟨x,y,w,hxy,hyw,((ih.2 x).mp hx).2,
          ((ih.2 y).mp hy).2,((ih.2 w).mp hw).2,he⟩
      have huA : A u := by
        by_contra hn
        obtain ⟨x,y,w,hxy,hyw,hx,hy,hw,he⟩ := hcover u (by omega) hn
        have hxpos := hpos x hx
        have hbound {v : Nat} (hv : v < u) (hvA : A v) : v ∈ s := by
          exact (ih.2 v).mpr ⟨by by_contra h; exact hgap (by omega) hv hvA, hvA⟩
        have hb := (forbidden_correct s u).mpr
          ⟨x,hbound (by omega) hx,y,hbound (by omega) hy,w,hbound (by omega) hw,hxy,hyw,he⟩
        rw [hu.2] at hb
        contradiction
      change g+d+n+1 ≤ u ∧ ∀ v, v ∈ u :: s ↔ v ≤ u ∧ A v
      refine ⟨by omega, ?_⟩
      intro v
      rw [List.mem_cons]
      constructor
      · rintro (rfl | hv)
        · exact ⟨le_rfl, huA⟩
        · obtain ⟨hle, hvA⟩ := (ih.2 v).mp hv
          exact ⟨by omega, hvA⟩
      · rintro ⟨hle,hv⟩
        by_cases heq : v = u
        · exact Or.inl heq
        · exact Or.inr ((ih.2 v).mpr
            ⟨by by_contra h; exact hgap (by omega) (by omega) hv, hv⟩)
  constructor
  · rintro ⟨n,hn⟩
    exact ((invariant n).2 z |>.mp hn).2
  · intro hz
    exact ⟨z, ((invariant z).2 z).mpr ⟨by have := (invariant z).1; omega, hz⟩⟩

private def Head (d z : Nat) : Prop :=
  z = 1 ∨ z = d-1 ∨ (2*d-1 ≤ z ∧ z ≤ 3*d-2) ∨ z = 4*d-1

private def Tail (d z : Nat) : Prop :=
  ∃ q r : Nat, 1 ≤ q ∧ 2*d-2 ≤ r ∧ r ≤ 3*d-3 ∧ z = q*(8*d-3)+r

private def Candidate (d z : Nat) : Prop := Head d z ∨ Tail d z

private theorem tail_lower_bound {d z : Nat} (h : Tail d z) : 10*d-5 ≤ z := by
  obtain ⟨q,r,hq,hr,_,rfl⟩ := h
  have hm : 8*d-3 ≤ q*(8*d-3) := Nat.le_mul_of_pos_left _ hq
  omega

private theorem head_sum_excluded {d x y w : Nat} (hd : 6 ≤ d)
    (hx : Head d x) (hy : Head d y) (hw : Head d w)
    (hxy : x < y) (hyw : y < w) : ¬ Candidate d (x+y+w) := by
  have hsum : 3*d-1 ≤ x+y+w ∧ x+y+w ≤ 10*d-6 ∧ x+y+w ≠ 4*d-1 := by
    rcases hx with rfl | rfl | hx | rfl <;>
      rcases hy with rfl | rfl | hy | rfl <;>
      rcases hw with rfl | rfl | hw | rfl <;> omega
  rintro (hh | ht)
  · unfold Head at hh
    omega
  · have := tail_lower_bound ht
    omega

private theorem gap_disjoint {d q r : Nat} (hd : 6 ≤ d) (hq : 1 ≤ q)
    (hr₁ : 3*d-2 ≤ r) (hr₂ : r ≤ 10*d-6) :
    ¬ Candidate d (q*(8*d-3)+r) := by
  rintro (hh | ⟨p,s,_,hs₁,hs₂,he⟩)
  · have hm : 8*d-3 ≤ q*(8*d-3) := Nat.le_mul_of_pos_left _ hq
    unfold Head at hh
    omega
  · by_cases hp : p ≤ q
    · have hm := Nat.mul_le_mul_right (8*d-3) hp
      omega
    · have hp' : q+1 ≤ p := by omega
      have hm := Nat.mul_le_mul_right (8*d-3) hp'
      rw [Nat.succ_mul] at hm
      omega

private theorem mixed_one {d x y r : Nat} (hd : 6 ≤ d) (hx : Head d x)
    (hy : Head d y) (hxy : x < y)
    (hr₁ : 2*d-2 ≤ r) (hr₂ : r ≤ 3*d-3) :
    3*d-2 ≤ x+y+r ∧ x+y+r ≤ 10*d-6 := by
  rcases hx with rfl | rfl | hx | rfl <;>
    rcases hy with rfl | rfl | hy | rfl <;> omega

private theorem mixed_two {d x r s : Nat} (hd : 6 ≤ d) (hx : Head d x)
    (hr₁ : 2*d-2 ≤ r) (hr₂ : r ≤ 3*d-3) (hs₁ : 2*d-2 ≤ s) (hs₂ : s ≤ 3*d-3) :
    3*d-2 ≤ x+r+s ∧ x+r+s ≤ 10*d-6 := by
  rcases hx with rfl | rfl | hx | rfl <;> omega

private theorem excluded {d z : Nat} (hd : 6 ≤ d) (hs : RestrictedThreeSum (Candidate d) z) :
    ¬ Candidate d z := by
  obtain ⟨x,y,w,hxy,hyw,hx,hy,hw,rfl⟩ := hs
  have headBeforeTail {a b : Nat} (ha : Head d a) (hb : Tail d b) : a < b := by
    have := tail_lower_bound hb
    unfold Head at ha
    omega
  rcases hw with hw | hw
  · have hx' : Head d x := hx.resolve_right (fun h => by have := headBeforeTail hw h; omega)
    have hy' : Head d y := hy.resolve_right (fun h => by have := headBeforeTail hw h; omega)
    exact head_sum_excluded hd hx' hy' hw hxy hyw
  · obtain ⟨q,r,hq,hr₁,hr₂,rfl⟩ := hw
    rcases hy with hy | hy
    · have hx' : Head d x := hx.resolve_right (fun h => by have := headBeforeTail hy h; omega)
      have hgap := mixed_one hd hx' hy hxy hr₁ hr₂
      have he : x+y+(q*(8*d-3)+r) = q*(8*d-3)+(x+y+r) := by omega
      rw [he]
      exact gap_disjoint hd hq hgap.1 hgap.2
    · obtain ⟨p,s,hp,hs₁,hs₂,rfl⟩ := hy
      rcases hx with hx | ⟨t,u,ht,hu₁,hu₂,rfl⟩
      · have hgap := mixed_two hd hx hs₁ hs₂ hr₁ hr₂
        have he : x+(p*(8*d-3)+s)+(q*(8*d-3)+r) =
            (p+q)*(8*d-3)+(x+s+r) := by rw [Nat.add_mul]; omega
        rw [he]
        exact gap_disjoint hd (by omega) hgap.1 hgap.2
      · have he : (t*(8*d-3)+u)+(p*(8*d-3)+s)+(q*(8*d-3)+r) =
            (t+p+q)*(8*d-3)+(u+s+r) := by rw [Nat.add_mul, Nat.add_mul]; omega
        rw [he]
        exact gap_disjoint hd (by omega) (by omega) (by omega)

private theorem early_coverage {d z : Nat} (hd : 6 ≤ d) (hz : 2*d-1 < z)
    (hz' : z < 10*d-5) (hn : ¬ Candidate d z) : RestrictedThreeSum (Candidate d) z := by
  have hi {x : Nat} (h₁ : 2*d-1 ≤ x) (h₂ : x ≤ 3*d-2) : Candidate d x :=
    Or.inl (Or.inr (Or.inr (Or.inl ⟨h₁,h₂⟩)))
  have h₁ : Candidate d 1 := Or.inl (Or.inl rfl)
  have hu : Candidate d (d-1) := Or.inl (Or.inr (Or.inl rfl))
  have hv : Candidate d (4*d-1) := Or.inl (Or.inr (Or.inr (Or.inr rfl)))
  have hlo : 3*d-1 ≤ z := by by_contra h; exact hn (hi (by omega) (by omega))
  by_cases hshort : z ≤ 4*d-2
  · exact ⟨1,d-1,z-d,by omega,by omega,h₁,hu,hi (by omega) (by omega),by omega⟩
  have hlong : 4*d ≤ z := by
    by_contra h
    have he : z = 4*d-1 := by omega
    exact hn (he ▸ hv)
  by_cases htwo : z ≤ 6*d-4
  · obtain ⟨x,y,hx,hxy,hy,he⟩ := sum_two_distinct_interval
      (L := 2*d-1) (U := 3*d-2) (z := z-1) (by omega) (by omega)
    exact ⟨1,x,y,by omega,hxy,h₁,hi hx (by omega),hi (by omega) hy,by omega⟩
  by_cases htwo' : z ≤ 7*d-6
  · obtain ⟨x,y,hx,hxy,hy,he⟩ := sum_two_distinct_interval
      (L := 2*d-1) (U := 3*d-2) (z := z-(d-1)) (by omega) (by omega)
    exact ⟨d-1,x,y,by omega,hxy,hu,hi hx (by omega),hi (by omega) hy,by omega⟩
  by_cases hpair : z ≤ 7*d-2
  · exact ⟨1,z-4*d,4*d-1,by omega,by omega,h₁,hi (by omega) (by omega),hv,by omega⟩
  by_cases hthree : z ≤ 9*d-9
  · obtain ⟨x,y,w,hx,hxy,hyw,hw,he⟩ := sum_three_distinct_interval
      (L := 2*d-1) (U := 3*d-2) (z := z) (by omega) (by omega)
    exact ⟨x,y,w,hxy,hyw,hi hx (by omega),hi (by omega) (by omega),hi (by omega) hw,he⟩
  obtain ⟨x,y,hx,hxy,hy,he⟩ := sum_two_distinct_interval
    (L := 2*d-1) (U := 3*d-2) (z := z-(4*d-1)) (by omega) (by omega)
  exact ⟨x,y,4*d-1,hxy,by omega,hi hx (by omega),hi (by omega) hy,hv,by omega⟩

private theorem gap_covered {d q r : Nat} (hd : 6 ≤ d) (hq : 1 ≤ q)
    (hr₁ : 3*d-2 ≤ r) (hr₂ : r ≤ 10*d-6) :
    RestrictedThreeSum (Candidate d) (q*(8*d-3)+r) := by
  have htail {s : Nat} (hs₁ : 2*d-2 ≤ s) (hs₂ : s ≤ 3*d-3) :
      Candidate d (q*(8*d-3)+s) :=
    Or.inr ⟨q,s,hq,hs₁,hs₂,rfl⟩
  have hm : 8*d-3 ≤ q*(8*d-3) := Nat.le_mul_of_pos_left _ hq
  have hi {x : Nat} (h₁ : 2*d-1 ≤ x) (h₂ : x ≤ 3*d-2) : Candidate d x :=
    Or.inl (Or.inr (Or.inr (Or.inl ⟨h₁,h₂⟩)))
  have h₁ : Candidate d 1 := Or.inl (Or.inl rfl)
  have hu : Candidate d (d-1) := Or.inl (Or.inr (Or.inl rfl))
  have hv : Candidate d (4*d-1) := Or.inl (Or.inr (Or.inr (Or.inr rfl)))
  by_cases ha : r ≤ 4*d-3
  · exact ⟨1,d-1,q*(8*d-3)+(r-d),by omega,by omega,h₁,hu,
      htail (by omega) (by omega),by omega⟩
  by_cases hb : r ≤ 6*d-4
  · obtain ⟨x,s,hx₁,hx₂,hs₁,hs₂,he⟩ := sum_two_intervals
      (L := 2*d-1) (U := 3*d-2) (V := 2*d-2) (W := 3*d-3) (z := r-1)
      (by omega) (by omega) (by omega)
    exact ⟨1,x,q*(8*d-3)+s,by omega,by omega,h₁,hi hx₁ hx₂,htail hs₁ hs₂,by omega⟩
  by_cases hc : r ≤ 9*d-8
  · obtain ⟨v,s,hv₁,hv₂,hs₁,hs₂,he⟩ := sum_two_intervals
      (L := 4*d-1) (U := 6*d-5) (V := 2*d-2) (W := 3*d-3) (z := r)
      (by omega) (by omega) (by omega)
    obtain ⟨x,y,hx,hxy,hy,hev⟩ := sum_two_distinct_interval
      (L := 2*d-1) (U := 3*d-2) (z := v) (by omega) (by omega)
    exact ⟨x,y,q*(8*d-3)+s,hxy,by omega,hi hx (by omega),hi (by omega) hy,
      htail hs₁ hs₂,by omega⟩
  obtain ⟨x,s,hx₁,hx₂,hs₁,hs₂,he⟩ := sum_two_intervals
    (L := 2*d-1) (U := 3*d-2) (V := 2*d-2) (W := 3*d-3) (z := r-(4*d-1))
    (by omega) (by omega) (by omega)
  exact ⟨x,4*d-1,q*(8*d-3)+s,by omega,by omega,hi hx₁ hx₂,hv,htail hs₁ hs₂,by omega⟩

private theorem covered {d z : Nat} (hd : 6 ≤ d) (hz : 2*d-1 < z) (hn : ¬ Candidate d z) :
    RestrictedThreeSum (Candidate d) z := by
  by_cases hsmall : z < 10*d-5
  · exact early_coverage hd hz hsmall hn
  let m := 8*d-3
  let q := (z-(2*d-2))/m
  let s := (z-(2*d-2))%m
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le (by dsimp [m]; omega)).mpr (by dsimp [m]; omega)
  have hs : s < m := Nat.mod_lt _ (by dsimp [m]; omega)
  have he := Nat.mod_add_div (z-(2*d-2)) m
  change s + m*q = z-(2*d-2) at he
  rw [Nat.mul_comm m q] at he
  have hz' : z = q*m+(s+(2*d-2)) := by omega
  have hgap : 3*d-2 ≤ s+(2*d-2) := by
    by_contra h
    exact hn (Or.inr ⟨q,s+(2*d-2),hq,by omega,by omega,hz'⟩)
  rw [hz']
  exact gap_covered hd hq hgap (by dsimp [m] at hs; omega)

/-- The corrected range for every parameter from six onwards. -/
private theorem exact_range {d : Nat} (hd : 6 ≤ d) (z : Nat) :
    S 1 (d-1) d z ↔ Candidate d z := by
  apply range_of_complement ?_ ?_ (fun _ => excluded hd) ?_
  · intro v
    simp only [List.mem_cons, List.not_mem_nil, or_false, Candidate]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨le_rfl, Or.inl (Or.inr (Or.inr (Or.inl (by omega))))⟩
      · exact ⟨by omega, Or.inl (Or.inr (Or.inl rfl))⟩
      · exact ⟨by omega, Or.inl (Or.inl rfl)⟩
    · rintro ⟨hle,hh | ht⟩
      · unfold Head at hh
        omega
      · have := tail_lower_bound ht
        omega
  · intro v hv
    rcases hv with hh | ht
    · unfold Head at hh
      omega
    · have := tail_lower_bound ht
      omega
  · intro v hv
    exact covered hd (by omega)

private structure Pattern where
  head : List Nat
  base : List Nat
  modulus : Nat

private def Pattern.member (P : Pattern) (n : Nat) : Bool :=
  P.head.contains n || P.base.any (fun b => decide (b ≤ n ∧ n % P.modulus = b % P.modulus))

private def Pattern.residue (P : Pattern) (n : Nat) : Bool :=
  P.base.any (fun b => decide (n % P.modulus = b % P.modulus))

private theorem Pattern.member_iff (P : Pattern) (n : Nat) :
    P.member n = true ↔
      n ∈ P.head ∨ ∃ b ∈ P.base, b ≤ n ∧ n % P.modulus = b % P.modulus := by
  simp [Pattern.member, List.any_eq_true]

private theorem Pattern.residue_iff (P : Pattern) (n : Nat) :
    P.residue n = true ↔ ∃ b ∈ P.base, n % P.modulus = b % P.modulus := by
  simp [Pattern.residue, List.any_eq_true]

private theorem Pattern.residue_eq_of_mod_eq (P : Pattern) {x y : Nat}
    (h : x % P.modulus = y % P.modulus) : P.residue x = P.residue y := by
  simp [Pattern.residue, h]

private theorem sum_mod_congr {m x y w a b c : Nat}
    (hx : x % m = a % m) (hy : y % m = b % m) (hw : w % m = c % m) :
    (x+y+w) % m = (a+b+c) % m := by
  rw [Nat.add_mod (x+y) w m, Nat.add_mod (a+b) c m]
  rw [Nat.add_mod x y m, Nat.add_mod a b m, hx, hy, hw]

private def Pattern.exclusionCertificate (P : Pattern) : Bool :=
  (P.head.all fun x => P.head.all fun y => P.head.all fun w =>
      !(decide (x < y ∧ y < w) && P.member (x+y+w))) &&
  (P.head.all fun x => P.head.all fun y => P.base.all fun w =>
      !(decide (x < y) && P.residue (x+y+w))) &&
  (P.head.all fun x => P.base.all fun y => P.base.all fun w =>
      !P.residue (x+y+w)) &&
  (P.base.all fun x => P.base.all fun y => P.base.all fun w =>
      !P.residue (x+y+w))

private theorem Pattern.excluded (P : Pattern) (cutoff : Nat)
    (hhead : ∀ x ∈ P.head, x ≤ cutoff)
    (hbase : ∀ b ∈ P.base, cutoff < b)
    (cert : P.exclusionCertificate = true)
    (n : Nat) (hs : RestrictedThreeSum (fun v => P.member v = true) n) :
    ¬ P.member n = true := by
  obtain ⟨x,y,w,hxy,hyw,hx,hy,hw,rfl⟩ := hs
  rw [P.member_iff] at hx hy hw
  have noTailSum {w v : Nat} (hw : cutoff < w) (hv : w ≤ v)
      (hr : P.residue v = false) : ¬ P.member v = true := by
    rw [P.member_iff]
    rintro (hh | ⟨b,hb,_,hr'⟩)
    · have := hhead v hh
      omega
    · have htrue := (P.residue_iff v).mpr ⟨b,hb,hr'⟩
      rw [hr] at htrue
      contradiction
  simp only [Pattern.exclusionCertificate, Bool.and_eq_true, List.all_eq_true] at cert
  rcases hw with hw | ⟨c,hc,hcw,hwr⟩
  · have hx' : x ∈ P.head := hx.resolve_right (by
      rintro ⟨a,ha,hax,_⟩
      have := hbase a ha
      have := hhead w hw
      omega)
    have hy' : y ∈ P.head := hy.resolve_right (by
      rintro ⟨b,hb,hby,_⟩
      have := hbase b hb
      have := hhead w hw
      omega)
    have h := cert.1.1.1 x hx' y hy' w hw
    simpa [hxy, hyw] using h
  · have hw' : cutoff < w := by have := hbase c hc; omega
    apply noTailSum hw' (by omega)
    rcases hy with hy | ⟨b,hb,hby,hyr⟩
    · have hx' : x ∈ P.head := hx.resolve_right (by
        rintro ⟨a,ha,hax,_⟩
        have := hbase a ha
        have := hhead y hy
        omega)
      rw [P.residue_eq_of_mod_eq (sum_mod_congr rfl rfl hwr)]
      simpa [hxy] using cert.1.1.2 x hx' y hy c hc
    · rcases hx with hx | ⟨a,ha,_,hxr⟩
      · rw [P.residue_eq_of_mod_eq (sum_mod_congr rfl hyr hwr)]
        simpa using cert.1.2 x hx b hb c hc
      · rw [P.residue_eq_of_mod_eq (sum_mod_congr hxr hyr hwr)]
        simpa using cert.2 a ha b hb c hc

private theorem Pattern.lift_member (P : Pattern) {cutoff z : Nat}
    (h : P.member z = true) (hz : cutoff < z)
    (hhead : ∀ x ∈ P.head, x ≤ cutoff) (q : Nat) :
    P.member (z + q*P.modulus) = true := by
  rw [P.member_iff] at h ⊢
  rcases h with h | ⟨b,hb,hbz,hm⟩
  · have := hhead z h
    omega
  · exact Or.inr ⟨b,hb,by omega,by simpa using hm⟩

private def Pattern.coverageCertificate (P : Pattern) (seedEnd start : Nat)
    (witnesses : Array (Nat × Nat × Nat)) : Bool :=
  (List.range (start+P.modulus)).all fun n =>
    decide (n ≤ seedEnd) || P.member n ||
      let (x,y,w) := witnesses[n]?.getD (0,0,0)
      decide (x < y ∧ y < w ∧ x+y+w=n) && P.member x && P.member y && P.member w

private theorem Pattern.covered (P : Pattern) (cutoff seedEnd start : Nat)
    (hm : 0 < P.modulus) (hstart : 3*cutoff < start) (hseedStart : seedEnd < start)
    (hhead : ∀ x ∈ P.head, x ≤ cutoff)
    (witnesses : Array (Nat × Nat × Nat))
    (cert : P.coverageCertificate seedEnd start witnesses = true)
    (n : Nat) (hn : seedEnd < n) (hnot : ¬ P.member n = true) :
    RestrictedThreeSum (fun v => P.member v = true) n := by
  have finite {v : Nat} (hv : seedEnd < v) (hv' : v < start+P.modulus)
      (hnot : ¬ P.member v = true) :
      RestrictedThreeSum (fun a => P.member a = true) v := by
    have ht := (List.all_eq_true.mp cert) v (List.mem_range.mpr hv')
    cases he : witnesses[v]?.getD (0,0,0) with
    | mk x yw =>
      obtain ⟨y,w⟩ := yw
      have h : P.member v = false := by
        cases hm : P.member v
        · rfl
        · exact (hnot hm).elim
      simp only [he, show ¬ v ≤ seedEnd by omega, decide_false, h, Bool.false_or,
        Bool.and_eq_true, decide_eq_true_eq] at ht
      exact ⟨x,y,w,ht.1.1.1.1,ht.1.1.1.2.1,ht.1.1.2,ht.1.2,ht.2,ht.1.1.1.2.2⟩
  by_cases hsmall : n < start+P.modulus
  · exact finite hn hsmall hnot
  let q := (n-start)/P.modulus
  let r := start+(n-start)%P.modulus
  have hr : start ≤ r := by dsimp [r]; omega
  have hr' : r < start+P.modulus := by
    dsimp [r]
    have := Nat.mod_lt (n-start) hm
    omega
  have heq : n = r+q*P.modulus := by
    have h := Nat.mod_add_div (n-start) P.modulus
    rw [Nat.mul_comm] at h
    dsimp [r,q]
    omega
  have hnot' : ¬ P.member r = true := fun h => hnot
    (heq ▸ P.lift_member h (by omega : cutoff < r) hhead q)
  have hseed : seedEnd < r := by omega
  obtain ⟨x,y,w,hxy,hyw,hx,hy,hw,he⟩ := finite hseed hr' hnot'
  have hw' : cutoff < w := by omega
  exact ⟨x,y,w+q*P.modulus,hxy,by omega,hx,hy,P.lift_member hw hw' hhead q,by omega⟩

private def Pattern.seedCertificate (P : Pattern) (g d : Nat) : Bool :=
  (List.range (g+d+1)).all fun n => P.member n == [g+d,g,1].contains n

private theorem Pattern.exactRange (P : Pattern) (g d cutoff start : Nat)
    (hhead : ∀ x ∈ P.head, x ≤ cutoff) (hbase : ∀ b ∈ P.base, cutoff < b)
    (hm : 0 < P.modulus) (hstart : 3*cutoff < start) (hseedStart : g+d < start)
    (hseedLower : 1 ≤ g+d) (hzero : P.member 0 = false) (hseed : P.seedCertificate g d = true)
    (hexclude : P.exclusionCertificate = true) (witnesses : Array (Nat × Nat × Nat))
    (hcover : P.coverageCertificate (g+d) start witnesses = true)
    (z : Nat) : S 1 g d z ↔ P.member z = true := by
  apply range_of_complement ?_ ?_ (P.excluded cutoff hhead hbase hexclude)
    (P.covered cutoff (g+d) start hm hstart hseedStart hhead witnesses hcover)
  · have same {n : Nat} (hn : n ≤ g+d) :
        P.member n = [g+d,g,1].contains n := by
      have ht := (List.all_eq_true.mp hseed) n (List.mem_range.mpr (by omega))
      simpa using ht
    intro n
    constructor
    · intro h
      have hn : n ≤ g+d := by simp at h; omega
      exact ⟨hn,by simpa [same hn] using h⟩
    · rintro ⟨hn,h⟩
      simpa [same hn] using h
  · intro n hn
    by_contra h
    obtain rfl : n = 0 := by omega
    rw [hzero] at hn
    contradiction

private def pattern3 : Pattern := ⟨[1, 2, 5, 6, 7], [11], 5⟩

private def witnesses3 : Array (Nat × Nat × Nat) := #[
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (1, 2, 5), (1, 2, 6), (1, 2, 7), (0, 0, 0), (1, 5, 6), (1, 5, 7), (1, 2, 11), (2, 6, 7),
  (0, 0, 0), (1, 5, 11), (1, 6, 11), (1, 2, 16), (2, 7, 11), (0, 0, 0), (1, 5, 16), (1, 6, 16),
  (1, 2, 21), (2, 7, 16), (0, 0, 0)]

private theorem exact_range3 (z : Nat) : S 1 2 3 z ↔ pattern3.member z = true := by
  apply pattern3.exactRange 2 3 7 22 ?_ ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) witnesses3 (by decide)
  · intro x hx
    simp [pattern3] at hx
    omega
  · intro x hx
    simp [pattern3] at hx
    omega

private def pattern5 : Pattern := ⟨[1, 4, 9, 10, 11, 12, 13, 19, 37, 45, 46, 72, 79], [80, 81, 114, 115, 116, 123, 149, 150, 158, 176], 104⟩

private def witnesses5 : Array (Nat × Nat × Nat) := #[
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 4, 9), (1, 4, 10),
  (1, 4, 11), (1, 4, 12), (1, 4, 13), (0, 0, 0), (1, 9, 10), (1, 9, 11), (1, 9, 12), (1, 9, 13),
  (1, 4, 19), (1, 11, 13), (1, 12, 13), (4, 10, 13), (4, 11, 13), (1, 9, 19), (1, 10, 19), (1, 11, 19),
  (1, 12, 19), (1, 13, 19), (4, 11, 19), (4, 12, 19), (4, 13, 19), (0, 0, 0), (9, 10, 19), (9, 11, 19),
  (9, 12, 19), (9, 13, 19), (1, 4, 37), (11, 13, 19), (12, 13, 19), (0, 0, 0), (0, 0, 0), (1, 9, 37),
  (1, 10, 37), (1, 11, 37), (1, 4, 45), (1, 4, 46), (4, 11, 37), (4, 12, 37), (4, 13, 37), (1, 9, 45),
  (1, 9, 46), (1, 10, 46), (1, 11, 46), (1, 12, 46), (1, 13, 46), (4, 11, 46), (4, 12, 46), (4, 13, 46),
  (9, 10, 45), (1, 19, 45), (1, 19, 46), (9, 12, 46), (4, 19, 45), (4, 19, 46), (11, 13, 46), (12, 13, 46),
  (0, 0, 0), (9, 19, 45), (9, 19, 46), (10, 19, 46), (11, 19, 46), (1, 4, 72), (13, 19, 46), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (1, 9, 72), (1, 10, 72), (1, 4, 79), (1, 4, 80), (1, 4, 81), (4, 11, 72),
  (4, 12, 72), (1, 9, 79), (1, 9, 80), (1, 9, 81), (1, 10, 81), (1, 11, 81), (1, 12, 81), (1, 13, 81),
  (4, 11, 81), (4, 12, 81), (4, 13, 81), (1, 19, 79), (1, 19, 80), (1, 19, 81), (4, 19, 79), (4, 19, 80),
  (4, 19, 81), (11, 13, 81), (12, 13, 81), (9, 19, 79), (9, 19, 80), (9, 19, 81), (1, 37, 72), (11, 19, 81),
  (12, 19, 81), (4, 37, 72), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 37, 79), (1, 37, 80), (1, 4, 114),
  (1, 4, 115), (1, 4, 116), (4, 37, 81), (0, 0, 0), (1, 9, 114), (1, 9, 115), (1, 9, 116), (1, 10, 116),
  (1, 4, 123), (1, 12, 116), (1, 13, 116), (4, 11, 116), (4, 12, 116), (1, 9, 123), (1, 10, 123), (1, 11, 123),
  (1, 12, 123), (1, 13, 123), (4, 11, 123), (4, 12, 123), (4, 13, 123), (12, 13, 116), (9, 10, 123), (1, 19, 123),
  (9, 12, 123), (9, 13, 123), (4, 19, 123), (11, 13, 123), (12, 13, 123), (0, 0, 0), (0, 0, 0), (9, 19, 123),
  (1, 37, 114), (1, 37, 115), (1, 4, 149), (1, 4, 150), (4, 37, 115), (4, 37, 116), (0, 0, 0), (1, 9, 149),
  (1, 9, 150), (1, 10, 150), (1, 11, 150), (1, 4, 158), (1, 13, 150), (4, 11, 150), (4, 12, 150), (4, 13, 150),
  (1, 9, 158), (1, 10, 158), (1, 11, 158), (1, 12, 158), (1, 13, 158), (4, 11, 158), (4, 12, 158), (4, 13, 158),
  (0, 0, 0), (9, 10, 158), (1, 19, 158), (9, 12, 158), (9, 13, 158), (1, 4, 176), (11, 13, 158), (12, 13, 158),
  (0, 0, 0), (0, 0, 0), (1, 9, 176), (1, 10, 176), (1, 11, 176), (1, 4, 184), (1, 4, 185), (4, 11, 176),
  (4, 12, 176), (4, 13, 176), (1, 9, 184), (1, 9, 185), (1, 10, 185), (1, 11, 185), (1, 12, 185), (1, 13, 185),
  (4, 11, 185), (4, 12, 185), (4, 13, 185), (1, 79, 123), (1, 19, 184), (1, 19, 185), (4, 79, 123), (4, 19, 184),
  (4, 19, 185), (11, 13, 185), (12, 13, 185), (9, 79, 123), (9, 19, 184), (9, 19, 185), (1, 37, 176), (11, 19, 185),
  (12, 19, 185), (4, 37, 176), (0, 0, 0), (0, 0, 0), (0, 0, 0), (19, 79, 123), (1, 37, 184), (1, 4, 218),
  (1, 4, 219), (1, 4, 220), (4, 37, 185), (0, 0, 0), (1, 9, 218), (1, 9, 219), (1, 9, 220), (1, 10, 220),
  (1, 4, 227), (1, 12, 220), (1, 13, 220), (4, 11, 220), (4, 12, 220), (1, 9, 227), (1, 10, 227), (1, 11, 227),
  (1, 12, 227), (1, 13, 227), (4, 11, 227), (4, 12, 227), (4, 13, 227), (12, 13, 220), (9, 10, 227), (1, 19, 227),
  (9, 12, 227), (1, 72, 176), (4, 19, 227), (11, 13, 227), (4, 72, 176), (0, 0, 0), (0, 0, 0), (9, 19, 227),
  (1, 37, 218), (1, 37, 219), (1, 4, 253), (1, 4, 254), (4, 37, 219), (4, 37, 220), (0, 0, 0), (1, 9, 253),
  (1, 9, 254), (1, 10, 254), (1, 11, 254), (1, 4, 262), (1, 13, 254), (4, 11, 254), (4, 12, 254), (4, 13, 254),
  (1, 9, 262), (1, 10, 262), (1, 11, 262), (1, 12, 262), (1, 13, 262), (4, 11, 262), (4, 12, 262), (4, 13, 262),
  (0, 0, 0), (9, 10, 262), (1, 19, 262), (9, 12, 262), (9, 13, 262), (1, 4, 280), (11, 13, 262), (12, 13, 262),
  (0, 0, 0), (0, 0, 0), (1, 9, 280), (1, 10, 280), (1, 11, 280), (1, 4, 288), (1, 4, 289), (4, 11, 280),
  (4, 12, 280), (4, 13, 280), (1, 9, 288), (1, 9, 289), (1, 10, 289), (1, 11, 289), (1, 12, 289), (1, 13, 289),
  (4, 11, 289), (4, 12, 289), (4, 13, 289), (1, 79, 227), (1, 19, 288), (1, 19, 289), (4, 79, 227), (4, 19, 288),
  (4, 19, 289), (11, 13, 289), (12, 13, 289), (9, 79, 227), (9, 19, 288), (9, 19, 289), (1, 37, 280), (11, 19, 289),
  (12, 19, 289), (4, 37, 280), (0, 0, 0), (0, 0, 0), (0, 0, 0), (19, 79, 227), (1, 37, 288), (1, 4, 322),
  (1, 4, 323), (1, 4, 324), (4, 37, 289), (0, 0, 0), (1, 9, 322), (1, 9, 323), (1, 9, 324), (1, 10, 324),
  (1, 4, 331), (1, 12, 324), (1, 13, 324), (4, 11, 324), (4, 12, 324), (1, 9, 331)]

private theorem exact_range5 (z : Nat) : S 1 4 5 z ↔ pattern5.member z = true := by
  apply pattern5.exactRange 4 5 79 238 ?_ ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) witnesses5 (by decide)
  · intro x hx
    simp [pattern5] at hx
    omega
  · intro x hx
    simp [pattern5] at hx
    omega

private def pattern4 : Pattern := ⟨[1, 3, 7, 8, 9, 10, 15], [29, 35, 36], 27⟩

private def witnesses4 : Array (Nat × Nat × Nat) := #[
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 3, 7),
  (1, 3, 8), (1, 3, 9), (1, 3, 10), (0, 0, 0),
  (1, 7, 8), (1, 7, 9), (1, 7, 10), (1, 3, 15),
  (1, 9, 10), (3, 8, 10), (3, 9, 10), (1, 7, 15),
  (1, 8, 15), (1, 9, 15), (1, 10, 15), (3, 9, 15),
  (3, 10, 15), (0, 0, 0), (7, 8, 15), (7, 9, 15),
  (7, 10, 15), (1, 3, 29), (9, 10, 15), (0, 0, 0),
  (0, 0, 0), (1, 7, 29), (1, 8, 29), (1, 3, 35),
  (1, 3, 36), (3, 9, 29), (3, 10, 29), (1, 7, 35),
  (1, 7, 36), (1, 8, 36), (1, 9, 36), (1, 10, 36),
  (3, 9, 36), (3, 10, 36), (7, 8, 35), (1, 15, 35),
  (1, 15, 36), (3, 15, 35), (3, 15, 36), (9, 10, 36),
  (0, 0, 0), (7, 15, 35), (7, 15, 36), (8, 15, 36),
  (1, 3, 56), (10, 15, 36), (0, 0, 0), (0, 0, 0),
  (1, 7, 56), (1, 8, 56), (1, 3, 62), (1, 3, 63),
  (3, 9, 56), (3, 10, 56), (1, 7, 62), (1, 7, 63),
  (1, 8, 63)]

private theorem exact_range4 (z : Nat) : S 1 3 4 z ↔ pattern4.member z = true := by
  apply pattern4.exactRange 3 4 15 46 ?_ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) witnesses4 (by decide)
  · intro x hx
    simp [pattern4] at hx
    omega
  · intro x hx
    simp [pattern4] at hx
    omega

def gap (s : Nat → Nat) (i : Nat) : Nat := s (i + 1) - s i

/-- Every positive gap period and every admissible onset, and every positive
characteristic modulus, for an increasing enumeration of the range. -/
def ExactPeriods (A : Nat → Prop) (k p m : Nat) : Prop :=
  0 < k ∧ 0 < p ∧ 0 < m ∧
  ∃ s : Nat → Nat, StrictMono s ∧ (∀ z, A z ↔ ∃ i, s i = z) ∧
    (∀ K P, 0 < P →
      ((∀ i, K ≤ i → gap s (i + P) = gap s i) ↔ k ≤ K ∧ p ∣ P)) ∧
    (∀ q, 0 < q → ((∃ N, PeriodFrom A q N) ↔ m ∣ q)) ∧
    (∀ i, k ≤ i → s (i + p) = s i + m)

private theorem iterate_shift {s : Nat → Nat} {k p m : Nat}
    (advance : ∀ i, k ≤ i → s (i + p) = s i + m) (i : Nat) (hi : k ≤ i) (l : Nat) :
    s (i + p * l) = s i + m * l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, advance _ (by omega), ih, Nat.mul_succ, Nat.add_assoc]

private theorem move_marker {s : Nat → Nat} {k p r G K P : Nat} (hp : 0 < p)
    (marker : ∀ t, gap s (k + t) = G ↔ t % p = r) (hr : r < p)
    (period : ∀ i, K ≤ i → gap s (i + P) = gap s i) : p ∣ P := by
  let t := r + p * K
  have ht : K ≤ k + t := by
    have := Nat.le_mul_of_pos_left K hp
    dsimp [t]
    omega
  have hmod : t % p = r := by simp [t, Nat.mod_eq_of_lt hr]
  have hm := (marker t).mpr hmod
  have hshift : (t + P) % p = r := (marker _).mp (by
    rw [← Nat.add_assoc, period _ ht, hm])
  rw [Nat.add_mod, hmod, Nat.add_mod_mod] at hshift
  have he := Nat.mod_add_div (r + P) p
  rw [hshift] at he
  exact ⟨(r + P) / p, by omega⟩

private theorem adjacent_of_period {A : Nat → Prop} {s : Nat → Nat} (mono : StrictMono s)
    (range : ∀ z, A z ↔ ∃ i, s i = z) {i j q N : Nat}
    (hN : N ≤ s i) (period : PeriodFrom A q N) (hj : s j = s i + q) :
    s (j + 1) = s (i + 1) + q := by
  have hi' : s i < s (i + 1) := mono (Nat.lt_succ_self i)
  have hj' : s j < s (j + 1) := mono (Nat.lt_succ_self j)
  obtain ⟨l, hl⟩ := (range _).mp ((period (s (i + 1)) (by omega)).mpr ((range _).mpr ⟨i + 1, rfl⟩))
  have hjl : j < l := mono.lt_iff_lt.mp (by omega)
  apply le_antisymm
  · have := mono.monotone (show j + 1 ≤ l by omega)
    omega
  · have hA : A (s (j + 1) - q) := (period _ (by omega)).mp (by
      rw [show s (j + 1) - q + q = s (j + 1) by omega]
      exact (range _).mpr ⟨j + 1, rfl⟩)
    obtain ⟨a, ha⟩ := (range _).mp hA
    have hia : i < a := mono.lt_iff_lt.mp (by omega)
    have : s (i + 1) ≤ s a := mono.monotone (Nat.succ_le_of_lt hia)
    omega

private theorem translate_tail {A : Nat → Prop} {s : Nat → Nat} (mono : StrictMono s)
    (range : ∀ z, A z ↔ ∃ i, s i = z) {i j q N : Nat}
    (hN : N ≤ s i) (period : PeriodFrom A q N) (hj : s j = s i + q) (t : Nat) :
    s (j + t) = s (i + t) + q := by
  induction t with
  | zero => simpa using hj
  | succ t ih =>
    have := mono.monotone (show i ≤ i + t by omega)
    simpa only [Nat.add_assoc] using adjacent_of_period mono range (by omega) period ih

private theorem characteristic_periods_of_gaps {A : Nat → Prop} {s : Nat → Nat}
    (mono : StrictMono s) (range : ∀ z, A z ↔ ∃ i, s i = z) {k p m : Nat}
    (advance : ∀ i, k ≤ i → s (i + p) = s i + m)
    (gapPeriods : ∀ K P, 0 < P →
      ((∀ i, K ≤ i → gap s (i + P) = gap s i) ↔ k ≤ K ∧ p ∣ P))
    (q : Nat) (hq : 0 < q) : (∃ N, PeriodFrom A q N) ↔ m ∣ q := by
  constructor
  · rintro ⟨N, period⟩
    let i := k + N
    have hi : k ≤ i := by dsimp [i]; omega
    have hN : N ≤ s i := by
      have leSelf (n : Nat) : n ≤ s n := by
        induction n with
        | zero => omega
        | succ n ih =>
          exact Nat.succ_le_of_lt (ih.trans_lt (mono (Nat.lt_succ_self n)))
      have := leSelf i
      dsimp [i] at *
      omega
    obtain ⟨j, hj⟩ := (range _).mp ((period _ hN).mpr ((range _).mpr ⟨i, rfl⟩))
    have hij : i < j := mono.lt_iff_lt.mp (by omega)
    let P := j - i
    have ht (a : Nat) (ha : i ≤ a) : s (a + P) = s a + q := by
      have h := translate_tail mono range hN period hj (a - i)
      have h₁ : j + (a - i) = a + P := by dsimp [P]; omega
      have h₂ : i + (a - i) = a := by omega
      rwa [h₁, h₂] at h
    have hg (a : Nat) (ha : i ≤ a) : gap s (a + P) = gap s a := by
      unfold gap
      rw [show a + P + 1 = a + 1 + P by omega, ht (a + 1) (by omega), ht a ha]
      omega
    obtain ⟨l, hl⟩ := ((gapPeriods i P (by dsimp [P]; omega)).mp hg).2
    have h := ht i le_rfl
    rw [hl, iterate_shift advance i hi l] at h
    exact ⟨l, by omega⟩
  · rintro ⟨l, rfl⟩
    refine ⟨s k, ?_⟩
    intro z hz
    constructor
    · intro h
      obtain ⟨j, hj⟩ := (range _).mp h
      have hj' : k + p * l ≤ j := mono.le_iff_le.mp (by
        rw [iterate_shift advance k le_rfl l, hj]
        omega)
      have he := iterate_shift advance (j - p * l) (by omega) l
      rw [show j - p * l + p * l = j by omega, hj] at he
      exact (range _).mpr ⟨j - p * l, by omega⟩
    · intro h
      obtain ⟨i, hi⟩ := (range _).mp h
      have hki : k ≤ i := mono.le_iff_le.mp (by rwa [hi])
      exact (range _).mpr ⟨i + p * l, by rw [iterate_shift advance i hki l, hi]⟩

/-- The unique largest cyclic gap forces all periods to preserve its phase.
The preceding mismatch prevents every earlier onset, including for longer periods. -/
private theorem exactPeriods_of_unique_gap {A : Nat → Prop} {s : Nat → Nat}
    (mono : StrictMono s) (range : ∀ z, A z ↔ ∃ i, s i = z)
    {k p m r G : Nat} (hk : 0 < k) (hp : 0 < p) (hm : 0 < m) (hr : r < p)
    (advance : ∀ i, k ≤ i → s (i + p) = s i + m)
    (marker : ∀ t, gap s (k + t) = G ↔ t % p = r)
    (mismatch : gap s (k - 1) ≠ gap s (k + (p - 1))) : ExactPeriods A k p m := by
  have shift (i : Nat) (hi : k ≤ i) (l : Nat) : gap s (i + p * l) = gap s i := by
    unfold gap
    rw [show i + p * l + 1 = i + 1 + p * l by omega,
      iterate_shift advance _ (by omega) l, iterate_shift advance _ hi l]
    omega
  have gapPeriods (K P : Nat) (hP : 0 < P) :
      (∀ i, K ≤ i → gap s (i + P) = gap s i) ↔ k ≤ K ∧ p ∣ P := by
    constructor
    · intro period
      have hdiv := move_marker hp marker hr period
      refine ⟨?_, hdiv⟩
      by_contra h
      obtain ⟨l, hl⟩ := hdiv
      cases l with
      | zero => simp [hl] at hP
      | succ l =>
        have he := period (k - 1) (by omega)
        rw [hl, Nat.mul_succ, show k - 1 + (p * l + p) = k + (p - 1) + p * l by omega,
          shift _ (by omega) l] at he
        exact mismatch he.symm
    · rintro ⟨hK, l, rfl⟩ i hi
      exact shift i (by omega) l
  exact ⟨hk, hp, hm, s, mono, range, gapPeriods,
    characteristic_periods_of_gaps mono range advance gapPeriods, advance⟩

private structure Blocks where
  k : Nat
  p : Nat
  m : Nat
  head : Nat → Nat
  base : Nat → Nat

private def Blocks.tail (B : Blocks) (t : Nat) : Nat :=
  B.base (t % B.p) + (t / B.p) * B.m

private def Blocks.term (B : Blocks) (i : Nat) : Nat :=
  if i < B.k then B.head i else B.tail (i - B.k)

private def Blocks.Mem (B : Blocks) (z : Nat) : Prop :=
  (∃ i < B.k, B.head i = z) ∨ (∃ i < B.p, ∃ q, B.base i + q * B.m = z)

private def Blocks.cyclicGap (B : Blocks) (i : Nat) : Nat :=
  if i + 1 < B.p then B.base (i + 1) - B.base i else B.base 0 + B.m - B.base i

private theorem Blocks.range (B : Blocks) (hp : 0 < B.p) (z : Nat) :
    B.Mem z ↔ ∃ i, B.term i = z := by
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, q, rfl⟩)
    · exact ⟨i, by simp [Blocks.term, hi]⟩
    · refine ⟨B.k + (i + B.p * q), ?_⟩
      unfold Blocks.term
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
      simp [Blocks.tail, Nat.add_mul_div_left _ _ hp, Nat.mod_eq_of_lt hi,
        Nat.div_eq_of_lt hi]
  · rintro ⟨i, rfl⟩
    by_cases hi : i < B.k
    · exact Or.inl ⟨i, hi, by simp [Blocks.term, hi]⟩
    · exact Or.inr ⟨(i - B.k) % B.p, Nat.mod_lt _ hp, (i - B.k) / B.p,
        by simp [Blocks.term, hi, Blocks.tail]⟩

private theorem Blocks.step (B : Blocks) (hp : 0 < B.p) (t : Nat) :
    B.tail (t + 1) =
      if t % B.p + 1 < B.p then B.base (t % B.p + 1) + (t / B.p) * B.m
      else B.base 0 + (t / B.p + 1) * B.m := by
  have hdiv := Nat.mod_add_div t B.p
  have hr := Nat.mod_lt t hp
  by_cases h : t % B.p + 1 < B.p
  · have he : t + 1 = (t % B.p + 1) + B.p * (t / B.p) := by omega
    conv_lhs => rw [he]
    simp [Blocks.tail, h, Nat.add_mul_div_left _ _ hp, Nat.mod_eq_of_lt h,
      Nat.div_eq_of_lt h]
  · have he : t + 1 = 0 + B.p * (t / B.p + 1) := by rw [Nat.mul_succ]; omega
    conv_lhs => rw [he]
    simp [Blocks.tail, h, hp]

private theorem Blocks.periods (B : Blocks) (hk : 0 < B.k) (hp : 0 < B.p) (hm : 0 < B.m)
    (headInc : ∀ i, i + 1 < B.k → B.head i < B.head (i + 1))
    (baseInc : ∀ i, i + 1 < B.p → B.base i < B.base (i + 1))
    (first : B.head (B.k - 1) < B.base 0)
    (wrap : B.base (B.p - 1) < B.base 0 + B.m)
    {r G : Nat} (hr : r < B.p)
    (marker : ∀ i, i < B.p → (B.cyclicGap i = G ↔ i = r))
    (mismatch : B.base 0 - B.head (B.k - 1) ≠ B.cyclicGap (B.p - 1)) :
    ExactPeriods B.Mem B.k B.p B.m := by
  have tailAt (t : Nat) : B.term (B.k + t) = B.tail t := by
    simp [Blocks.term, show ¬ B.k + t < B.k by omega]
  have start : B.term B.k = B.base 0 := by
    simpa [Blocks.tail] using tailAt 0
  have gapAt (t : Nat) : gap B.term (B.k + t) = B.cyclicGap (t % B.p) := by
    unfold gap
    rw [Nat.add_assoc, tailAt, tailAt, B.step hp]
    unfold Blocks.cyclicGap
    by_cases h : t % B.p + 1 < B.p
    · simp [Blocks.tail, h]
      omega
    · simp [Blocks.tail, h, Nat.add_mul]
      omega
  have mono : StrictMono B.term := by
    apply strictMono_nat_of_lt_succ
    intro i
    change B.term i < B.term (i + 1)
    by_cases h : i + 1 < B.k
    · simpa [Blocks.term, h, show i < B.k by omega] using headInc i h
    by_cases hi : i < B.k
    · have he : i + 1 = B.k := by omega
      rw [he, start, Blocks.term, ite_eq_left hi, show i = B.k - 1 by omega]
      exact first
    · have he : i = B.k + (i - B.k) := by omega
      conv_lhs => rw [he, tailAt]
      rw [show i + 1 = B.k + (i - B.k + 1) by omega, tailAt, B.step hp]
      unfold Blocks.tail
      split
      · rename_i hh
        have := baseInc _ hh
        omega
      · rename_i hh
        have hr' := Nat.mod_lt (i - B.k) hp
        have he' : (i - B.k) % B.p = B.p - 1 := by omega
        rw [he', Nat.add_mul]
        omega
  have advance (i : Nat) (hi : B.k ≤ i) : B.term (i + B.p) = B.term i + B.m := by
    have he : i - B.k + B.p = i + B.p - B.k := by omega
    simp [Blocks.term, show ¬ i < B.k by omega, show ¬ i + B.p < B.k by omega,
      Blocks.tail, ← he, Nat.add_div_right _ hp, Nat.add_mul, Nat.add_assoc]
  apply exactPeriods_of_unique_gap mono (B.range hp) hk hp hm hr advance
  · intro t
    rw [gapAt]
    exact marker _ (Nat.mod_lt _ hp)
  ·
    have hlast : gap B.term (B.k - 1) = B.base 0 - B.head (B.k - 1) := by
      unfold gap
      rw [show B.k - 1 + 1 = B.k by omega, start, Blocks.term, ite_eq_left (by omega)]
    rw [hlast, gapAt, Nat.mod_eq_of_lt (show B.p - 1 < B.p by omega)]
    exact mismatch

private def listBlocks (P : Pattern) : Blocks :=
  ⟨P.head.length, P.base.length, P.modulus,
    fun i => P.head[i]?.getD 0, fun i => P.base[i]?.getD 0⟩

private theorem list_entries (xs : List Nat) (z : Nat) :
    (∃ i < xs.length, xs[i]?.getD 0 = z) ↔ z ∈ xs := by
  rw [List.mem_iff_getElem]
  constructor <;> rintro ⟨i, hi, h⟩
  · exact ⟨i, hi, by simpa [List.getElem?_eq_getElem hi] using h⟩
  · exact ⟨i, hi, by simpa [List.getElem?_eq_getElem hi] using h⟩

private theorem shift_iff {b z m : Nat} :
    (∃ q, b + q * m = z) ↔ b ≤ z ∧ z % m = b % m := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨by omega, by simp [Nat.mul_comm q m]⟩
  · rintro ⟨hle, hr⟩
    have hb := Nat.mod_add_div b m
    have hz := Nat.mod_add_div z m
    have hdiv : b / m ≤ z / m := Nat.div_le_div_right hle
    refine ⟨z / m - b / m, ?_⟩
    rw [Nat.mul_comm, Nat.mul_sub_left_distrib]
    have := Nat.mul_le_mul_left m hdiv
    omega

private theorem listBlocks_member (P : Pattern) (z : Nat) :
    (listBlocks P).Mem z ↔ P.member z = true := by
  have hhead := list_entries P.head z
  have hbase : (∃ i < P.base.length, ∃ q, P.base[i]?.getD 0 + q * P.modulus = z) ↔
      ∃ b ∈ P.base, b ≤ z ∧ z % P.modulus = b % P.modulus := by
    constructor
    · rintro ⟨i, hi, q, hq⟩
      exact ⟨_, (list_entries _ _).mp ⟨i, hi, rfl⟩, shift_iff.mp ⟨q, hq⟩⟩
    · rintro ⟨b, hb, hh⟩
      obtain ⟨i, hi, he⟩ := (list_entries _ _).mpr hb
      exact ⟨i, hi, he ▸ shift_iff.mpr hh⟩
  change ((∃ i < P.head.length, P.head[i]?.getD 0 = z) ∨
    (∃ i < P.base.length, ∃ q, P.base[i]?.getD 0 + q * P.modulus = z)) ↔ _
  rw [hhead, hbase]
  simp [Pattern.member, List.any_eq_true]

private def uniformBlocks (d : Nat) : Blocks :=
  ⟨d + 3, d, 8*d-3,
    fun i => if i = 0 then 1 else if i = 1 then d-1
      else if i = d+2 then 4*d-1 else 2*d-1+(i-2),
    fun i => 10*d-5+i⟩

private theorem uniformBlocks_candidate {d : Nat} (hd : 6 ≤ d) (z : Nat) :
    (uniformBlocks d).Mem z ↔ Candidate d z := by
  have head : (∃ i < d + 3, (uniformBlocks d).head i = z) ↔ Head d z := by
    unfold Head
    constructor
    · rintro ⟨i, hi, hh⟩
      dsimp [uniformBlocks] at hh
      split at hh <;> try omega
      split at hh <;> try omega
      split at hh <;> omega
    · rintro (rfl | rfl | hz | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · refine ⟨z-(2*d-1)+2, by omega, ?_⟩
        dsimp [uniformBlocks]
        split <;> omega
      · refine ⟨d+2, by omega, ?_⟩
        simp [uniformBlocks, show d+2 ≠ 1 by omega]
  have tail : (∃ i < d, ∃ q, (uniformBlocks d).base i + q * (8*d-3) = z) ↔ Tail d z := by
    clear head
    unfold Tail
    constructor
    · rintro ⟨i, hi, q, hq⟩
      refine ⟨q+1, 2*d-2+i, by omega, by omega, by omega, ?_⟩
      dsimp [uniformBlocks] at hq
      rw [Nat.add_mul]
      omega
    · rintro ⟨q, s, hq, hs, hs', rfl⟩
      refine ⟨s-(2*d-2), by omega, q-1, ?_⟩
      dsimp [uniformBlocks]
      have he : (q-1)*(8*d-3) + (8*d-3) = q*(8*d-3) := by
        calc
          _ = (q-1+1)*(8*d-3) := (Nat.succ_mul _ _).symm
          _ = _ := by rw [Nat.sub_add_cancel hq]
      omega
  exact or_congr head tail

private theorem uniformPeriods {d : Nat} (hd : 6 ≤ d) :
    ExactPeriods (S 1 (d-1) d) (d+3) d (8*d-3) := by
  have eqRange : S 1 (d-1) d = (uniformBlocks d).Mem :=
    funext fun z => propext ((exact_range hd z).trans (uniformBlocks_candidate hd z).symm)
  rw [eqRange]
  apply (uniformBlocks d).periods (r := d-1) (G := 7*d-2)
  · change 0 < d+3
    omega
  · exact by change 0 < d; omega
  · exact by change 0 < 8*d-3; omega
  · intro i hi
    change i+1 < d+3 at hi
    by_cases h0 : i = 0
    · subst i
      change 1 < d-1
      omega
    by_cases h1 : i = 1
    · subst i
      simp [uniformBlocks, show d ≠ 0 by omega]
      omega
    have hi' : i ≠ d+2 := by omega
    simp [uniformBlocks, h0, h1, hi']
    split <;> omega
  · intro i _
    change 10*d-5+i < 10*d-5+(i+1)
    omega
  · simp [uniformBlocks, show d+3-1 = d+2 by omega, show d+2 ≠ 1 by omega]
    omega
  · change 10*d-5+(d-1) < (10*d-5+0) + (8*d-3)
    omega
  · change d-1 < d
    omega
  · intro i hi
    change i < d at hi
    by_cases h : i+1 < d
    · simp [Blocks.cyclicGap, uniformBlocks, h]
      omega
    · simp [Blocks.cyclicGap, uniformBlocks, h]
      omega
  · have h : ¬ d-1+1 < d := by omega
    simp [Blocks.cyclicGap, uniformBlocks, h, show d+3-1 = d+2 by omega, show d+2 ≠ 1 by omega]
    omega

private theorem listPeriods (P : Pattern)
    (hk : 0 < P.head.length) (hp : 0 < P.base.length) (hm : 0 < P.modulus)
    (headInc : ∀ i : Fin P.head.length, i.val + 1 < P.head.length →
      P.head[i.val]?.getD 0 < P.head[i.val + 1]?.getD 0)
    (baseInc : ∀ i : Fin P.base.length, i.val + 1 < P.base.length →
      P.base[i.val]?.getD 0 < P.base[i.val + 1]?.getD 0)
    (first : (listBlocks P).head (P.head.length - 1) < (listBlocks P).base 0)
    (wrap : (listBlocks P).base (P.base.length - 1) < (listBlocks P).base 0 + P.modulus)
    {r G : Nat} (hr : r < P.base.length)
    (marker : ∀ i : Fin P.base.length, ((listBlocks P).cyclicGap i.val = G ↔ i.val = r))
    (mismatch : (listBlocks P).base 0 - (listBlocks P).head (P.head.length - 1) ≠
      (listBlocks P).cyclicGap (P.base.length - 1))
    {A : Nat → Prop} (exactRange : ∀ z, A z ↔ P.member z = true) :
    ExactPeriods A P.head.length P.base.length P.modulus := by
  have eqRange : A = (listBlocks P).Mem :=
    funext fun z => propext ((exactRange z).trans (listBlocks_member P z).symm)
  rw [eqRange]
  apply (listBlocks P).periods (G := G) hk hp hm ?_ ?_ first wrap hr ?_ mismatch
  · intro i hi
    exact headInc ⟨i, (Nat.lt_succ_self i).trans hi⟩ hi
  · intro i hi
    exact baseInc ⟨i, (Nat.lt_succ_self i).trans hi⟩ hi
  · intro i hi
    exact marker ⟨i, hi⟩

/-- The corrected head and tail for the strict family with seeds
`1, d - 1, 2 * d - 1`. -/
def correctedRange (d z : Nat) : Prop :=
  if d = 3 then pattern3.member z = true
  else if d = 4 then pattern4.member z = true
  else if d = 5 then pattern5.member z = true
  else Candidate d z

def preperiod (d : Nat) : Nat := if d = 3 then 5 else if d = 5 then 13 else d + 3

def period (d : Nat) : Nat := if d = 3 then 1 else if d = 4 then 3 else if d = 5 then 10 else d

def leastModulus (d : Nat) : Nat :=
  if d = 3 then 5 else if d = 4 then 27 else if d = 5 then 104 else 8 * d - 3

/-- For every parameter, the strict greedy range, every positive gap period
and its allowable onsets, and every positive characteristic modulus. -/
theorem classification (d : Nat) (hd : 3 ≤ d) :
    (∀ z, S 1 (d - 1) d z ↔ correctedRange d z) ∧
    ExactPeriods (S 1 (d - 1) d) (preperiod d) (period d) (leastModulus d) := by
  by_cases h3 : d = 3
  · subst d
    refine ⟨exact_range3, ?_⟩
    exact listPeriods pattern3 (r := 0) (G := 5) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) exact_range3
  by_cases h4 : d = 4
  · subst d
    refine ⟨exact_range4, ?_⟩
    exact listPeriods pattern4 (r := 2) (G := 20) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) exact_range4
  by_cases h5 : d = 5
  · subst d
    refine ⟨exact_range5, ?_⟩
    exact listPeriods pattern5 (r := 1) (G := 33) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) exact_range5
  have h6 : 6 ≤ d := by omega
  simpa [correctedRange, preperiod, period, leastModulus, h3, h4, h5] using
    And.intro (exact_range h6) (uniformPeriods h6)

end D5.S1.Words.Sumfree.GreedyThreeSumfreeBoundaryClassification
