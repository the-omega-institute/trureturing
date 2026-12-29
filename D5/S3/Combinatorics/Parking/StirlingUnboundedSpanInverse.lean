/- GID: D5/S3/Combinatorics/Parking/StirlingUnboundedSpanInverse
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Parking/StirlingUnboundedSpanInverse
   mirror-E: none(waiver:exact-displacement-fibre)
   anchors: []
   utility: none
   digest: Exact inverse of maximal-skip descending pair prefixes in literal Stirling parking. -/
import D5.S3.Combinatorics.Parking.StirlingUnboundedSpanFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Parking.StirlingUnboundedSpanInverse

open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum
open D5.S3.Combinatorics.Parking.StirlingOrbitSeed
open D5.S3.Combinatorics.Parking.StirlingForcedShell
open D5.S3.Combinatorics.Parking.StirlingUnboundedSpanFamily

private theorem bounded_pref {n : ℕ} {w : List ℕ} (hw : IsStirling n w)
    {x : ℕ} (hx : x∈w) : 1≤x ∧ x≤n := by
  have hc := List.count_pos_iff.mpr hx
  rw [hw.2.1] at hc
  by_contra hh
  simp [hh] at hc

private theorem after_length (u occ : List ℕ) :
    (afterParking u occ).length=u.length+occ.length := by
  induction u generalizing occ with
  | nil => simp [afterParking]
  | cons p ps ih => simp [afterParking,ih]; omega

private theorem after_mono (u occ : List ℕ) {x : ℕ} (hx : x∈occ) :
    x∈afterParking u occ := (afterParking_mem u occ x).mpr (Or.inl hx)

/-- Every preference seen in a parking prefix has its own slot occupied afterwards,
whether or not the corresponding car got that slot. -/
theorem preference_occupied (u occ : List ℕ) {x : ℕ} (hx : x∈u) :
    x∈afterParking u occ := by
  induction u generalizing occ with
  | nil => simp at hx
  | cons p ps ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl|hx
    · obtain ⟨hl,_,hs⟩ := firstFree_least occ x
      change x∈afterParking ps (firstFree occ x::occ)
      apply after_mono
      by_cases hh : firstFree occ x=x
      · simp [hh]
      · simp only [List.mem_cons]
        right
        exact hs x le_rfl (by omega)
    · exact ih _ hx

/-- A zero-displacement preference has not occurred in any earlier prefix. -/
theorem zero_preference_fresh (pre : List ℕ) (q : ℕ)
    (hz : firstFree (afterParking pre []) q=q) : q∉pre := by
  intro h
  have hm := preference_occupied pre [] h
  have hf := (firstFree_least (afterParking pre []) q).2.1
  exact hf (by simpa [hz] using hm)

/-- Immediately after a zero-displacement first occurrence, the next preference
cannot be smaller; if it is larger it too is a first occurrence. -/
theorem following_preference (n : ℕ) (pre tail : List ℕ) (q r : ℕ)
    (hw : IsStirling n (pre++q::r::tail))
    (hz : firstFree (afterParking pre []) q=q) :
    q≤r ∧ (q<r → r∉pre) := by
  have hqbound := bounded_pref hw (x:=q) (by simp)
  have hq := hw.2.1 q
  rw [ite_eq_left hqbound] at hq
  have hpre := List.count_eq_zero_of_not_mem (zero_preference_fresh pre q hz)
  constructor
  · by_contra! hr
    have htail : q∈tail := List.count_pos_iff.mp (by
      simp [List.count_append,List.count_cons,hpre,show r≠q by omega] at hq
      omega)
    have hsub := (List.singleton_sublist.mpr htail).cons_cons r |>.cons_cons q
    have hall := (List.nil_sublist (l:=pre)).append hsub
    exact hw.2.2 q r (by omega) (by simpa using hall)
  · intro hr hmem
    have hsub := (List.singleton_sublist.mpr hmem).append
      ((List.nil_sublist (l:=tail)).cons_cons r |>.cons_cons q)
    exact hw.2.2 r q (by omega) (by simpa using hsub)

/-- When a car skips exactly as many spots as there are prior occupied entries,
the skipped interval exhausts the occupied set. -/
theorem full_skip_interval (occ : List ℕ) (p : ℕ)
    (hd : firstFree occ p-p=occ.length) :
    ∀ s, s∈occ ↔ p≤s ∧ s<p+occ.length := by
  obtain ⟨hl,_,hs⟩ := firstFree_least occ p
  have he : firstFree occ p=p+occ.length := by omega
  let R := (List.range' p occ.length).toFinset
  have hR (s : ℕ) : s∈R ↔ p≤s ∧ s<p+occ.length := by
    simp only [R,List.mem_toFinset,List.mem_range']
    constructor
    · rintro ⟨i,hi,he⟩
      omega
    · intro h
      exact ⟨s-p,by omega,by omega⟩
  have hcard : R.card=occ.length := by
    unfold R
    rw [List.toFinset_card_of_nodup (List.nodup_range' 1),List.length_range']
  have hsub : R ⊆ occ.toFinset := by
    intro s hmem
    have h := (hR s).mp hmem
    apply List.mem_toFinset.mpr
    exact hs s h.1 (by omega)
  have hle : occ.toFinset.card≤occ.length := List.toFinset_card_le occ
  have hsame : R=occ.toFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
  intro s
  rw [← hR s,hsame]
  simp

/-- An even step with maximum possible displacement following an odd zero must
close the immediately preceding pair, and previous spots are the exact interval. -/
theorem maximal_pair_inverse (n : ℕ) (pre tail : List ℕ) (q r : ℕ)
    (hw : IsStirling n (pre++q::r::tail))
    (hz : firstFree (afterParking pre []) q=q)
    (hd : firstFree (q::afterParking pre []) r-r=pre.length+1) :
    q=r ∧ (∀ s,s∈afterParking pre [] ↔ q+1≤s ∧ s≤q+pre.length) := by
  obtain ⟨hl,_⟩ := following_preference n pre tail q r hw hz
  have hlen : (q::afterParking pre []).length=pre.length+1 := by simp [after_length]
  have hi := full_skip_interval (q::afterParking pre []) r (by omega)
  have hqr := (hi q).mp (by simp)
  have he : q=r := by omega
  subst r
  have hfree : q∉afterParking pre [] := by
    have h := (firstFree_least (afterParking pre []) q).2.1
    simpa [hz] using h
  refine ⟨rfl,?_⟩
  intro s
  have hh := hi s
  simp only [List.mem_cons,hlen] at hh
  constructor
  · intro h
    have hs := hh.mp (Or.inr h)
    have hne : s≠q := fun he => hfree (he ▸ h)
    omega
  · intro h
    rcases hh.mpr (by omega) with he|hs
    · omega
    · exact hs

end D5.S3.Combinatorics.Parking.StirlingUnboundedSpanInverse

namespace D5.S3.Combinatorics.Parking.StirlingUnboundedSpanInverse

open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum
open D5.S3.Combinatorics.Parking.StirlingOrbitSeed
open D5.S3.Combinatorics.Parking.StirlingForcedShell
open D5.S3.Combinatorics.Parking.StirlingUnboundedSpanFamily

private theorem split_last_pair (u : List ℕ) (h : 2≤u.length) :
    ∃ pre q r, u=pre++[q,r] := by
  cases he : u.reverse with
  | nil =>
    have hh : u.reverse.length=0 := by rw [he]; rfl
    rw [List.length_reverse] at hh
    omega
  | cons r t =>
    cases ht : t with
    | nil =>
      have hh : u.reverse.length=1 := by rw [he,ht]; rfl
      rw [List.length_reverse] at hh
      omega
    | cons q ts =>
      refine ⟨ts.reverse,q,r,?_⟩
      have hh := congrArg List.reverse he
      simpa [ht,List.reverse_cons,List.append_assoc] using hh

private theorem pairRead_length (j k : ℕ) : (pairRead j k).length=2*k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => simp [pairRead,ih]; omega

private theorem pairRead_snoc (j k : ℕ) :
    pairRead j (k+1)=pairRead j k++[0,2*(j+k)+1] := by
  induction k generalizing j with
  | zero => simp [pairRead]
  | succ k ih =>
    change 0::(2*j+1)::pairRead (j+1) (k+1) =
      0::(2*j+1)::(pairRead (j+1) k++[0,2*(j+(k+1))+1])
    rw [ih]
    have hh : j+1+k=j+(k+1) := by omega
    rw [hh]

private theorem pairs_snoc (a k : ℕ) :
    pairs a (k+1)=pairs a k++[a-k,a-k] := by
  induction k generalizing a with
  | zero => simp [pairs]
  | succ k ih =>
    change a::a::pairs (a-1) (k+1)=a::a::(pairs (a-1) k++[a-(k+1),a-(k+1)])
    rw [ih]
    have hh : a-1-k=a-(k+1) := by omega
    rw [hh]

/-- Exact inverse of an initial repeated maximal-skip block inside any complete
actual Stirling word, at every order and all block lengths. -/
theorem first_block_inverse (n k : ℕ) (u suffix : List ℕ)
    (hLen : u.length=2*k) (hw : IsStirling n (u++suffix))
    (hRead : disAux u []=pairRead 0 k) :
    ∃ a, k≤a ∧ (k>0 → a≤n) ∧ u=pairs a k := by
  induction k generalizing u suffix with
  | zero =>
    have he : u=[] := by simpa using hLen
    exact ⟨0,le_rfl,by omega,by simpa [pairs] using he⟩
  | succ k ih =>
    obtain ⟨pre,q,r,rfl⟩ := split_last_pair u (by omega)
    have hpLen : pre.length=2*k := by simp at hLen; omega
    have hSplit : IsStirling n (pre++q::r::suffix) := by
      simpa [List.append_assoc] using hw
    have hpre : IsStirling n (pre++([q,r]++suffix)) := by
      simpa [List.append_assoc] using hw
    rw [disAux_append,pairRead_snoc] at hRead
    obtain ⟨hR,hpair⟩ := List.append_inj hRead (by rw [disAux_length,pairRead_length,hpLen])
    simp only [disAux,List.cons.injEq] at hpair
    have hq : 1≤q ∧ q≤n := bounded_pref hSplit (by simp)
    have hf : q≤firstFree (afterParking pre []) q := (firstFree_least _ _).1
    have hz : firstFree (afterParking pre []) q=q := by
      have := hpair.1
      omega
    have hd : firstFree (q::afterParking pre []) r-r=pre.length+1 := by
      have h := hpair.2.1
      rw [hz] at h
      omega
    obtain ⟨he,hOcc⟩ := maximal_pair_inverse n pre suffix q r hSplit hz hd
    subst r
    obtain ⟨a,ha,han,hpreEq⟩ := ih pre ([q,q]++suffix) hpLen hpre hR
    by_cases hk : k=0
    · subst k
      have hnil : pre=[] := by simpa [pairs] using hpreEq
      exact ⟨q,by omega,by omega,by simp [hnil,pairs]⟩
    · have hkpos : 0<k := by omega
      have hprev := (descending_pair_growth a 0 k [] [] ha (by simp) (by simp)).1
      have hprev' (s : ℕ) : s∈afterParking pre [] ↔ a-k+1≤s ∧ s≤a+k := by
        rw [hpreEq]
        simpa using hprev s
      have h1 := (hprev' (q+1)).mp ((hOcc (q+1)).mpr (by omega))
      have h2 := (hOcc (a-k+1)).mp ((hprev' (a-k+1)).mpr (by omega))
      have hqe : q=a-k := by omega
      refine ⟨a,by omega,by intro; exact han hkpos,?_⟩
      rw [hpreEq,hqe,pairs_snoc]

end D5.S3.Combinatorics.Parking.StirlingUnboundedSpanInverse

namespace D5.S3.Combinatorics.Parking.StirlingUnboundedSpanInverse
open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum
open D5.S3.Combinatorics.Parking.StirlingOrbitSeed
open D5.S3.Combinatorics.Parking.StirlingForcedShell
open D5.S3.Combinatorics.Parking.StirlingUnboundedSpanFamily

/-- Occupancy by two half-open intervals, the second allowed to be empty. -/
def OccupiedTwo (occ : List ℕ) (l m b j : ℕ) : Prop :=
  ∀ x, x∈occ ↔ (l≤x ∧ x<l+2*m) ∨ (b≤x ∧ x<b+2*j)

/-- A clean pair with the second-block readout extends its own interval, never
crossing the larger first occupied interval. -/
theorem clean_second_growth (occ : List ℕ) (l m b j q : ℕ)
    (hj : j<m) (hOcc : OccupiedTwo occ l m b j)
    (hz : firstFree occ q=q)
    (hd : firstFree (q::occ) q-q=2*j+1) :
    (j>0 → b=q+1) ∧ OccupiedTwo ((q+2*j+1)::q::occ) l m q (j+1) := by
  unfold OccupiedTwo at hOcc ⊢
  obtain ⟨hlo,hfree,hskip⟩ := firstFree_least (q::occ) q
  have hs : firstFree (q::occ) q=q+2*j+1 := by omega
  have hq : q∉occ := by simpa [hz] using (firstFree_least occ q).2.1
  have hS : q+2*j+1∉occ := by
    intro h
    apply hfree
    simp [hs,h]
  have hr : ∀ x, q+1≤x → x<q+2*j+1 → x∈occ := by
    intro x hx hx'
    have h := hskip x (by omega) (by omega)
    simp only [List.mem_cons] at h
    rcases h with h|h
    · omega
    · exact h
  have noI : ∀ x, q+1≤x → x<q+2*j+1 → ¬ (l≤x ∧ x<l+2*m) := by
    intro x hx hx' hi
    have hqo : ¬ (l≤q ∧ q<l+2*m) := fun h => hq ((hOcc q).mpr (Or.inl h))
    have hso : ¬ (l≤q+2*j+1 ∧ q+2*j+1<l+2*m) := fun h => hS ((hOcc _).mpr (Or.inl h))
    omega
  have hJ : ∀ x, q+1≤x → x<q+2*j+1 → b≤x ∧ x<b+2*j := by
    intro x hx hx'
    exact ((hOcc x).mp (hr x hx hx')).resolve_left (noI x hx hx')
  have he : j>0 → b=q+1 := by
    intro hj'
    have h1 := hJ (q+1) (by omega) (by omega)
    have h2 := hJ (q+2*j) (by omega) (by omega)
    omega
  refine ⟨he,?_⟩
  intro x
  simp only [List.mem_cons,hOcc]
  by_cases h0 : j=0
  · subst j
    omega
  · have hb := he (by omega)
    rw [hb]
    omega

/-- A first opening defect in the second readout block cannot be followed by
another pair with the increasing maximal-skip schedule. -/
theorem defect_no_next_pair (occ : List ℕ) (l m b j q r a c : ℕ)
    (hOcc : OccupiedTwo occ l m b j)
    (hqr : q<r) (hza : r<a) (hac : a≤c)
    (hdef : firstFree (q::occ) r-r=2*j+1)
    (hnext : firstFree ((r+2*j+1)::q::occ) a=a)
    (hbad : firstFree (a::(r+2*j+1)::q::occ) c-c=2*j+3) :
    False := by
  unfold OccupiedTwo at hOcc
  obtain ⟨hl,hfree,hskip⟩ := firstFree_least (q::occ) r
  have hs : firstFree (q::occ) r=r+2*j+1 := by omega
  have hr : ∀ x, r≤x → x<r+2*j+1 →
      (l≤x ∧ x<l+2*m) ∨ (b≤x ∧ x<b+2*j) := by
    intro x hx hx'
    have h := hskip x hx (by omega)
    simp only [List.mem_cons,hOcc] at h
    rcases h with h|h
    · omega
    · exact h
  have hI : ∃ x, r≤x ∧ x<r+2*j+1 ∧ l≤x ∧ x<l+2*m := by
    by_contra h
    have hnot (x) (hx : r≤x) (hx' : x<r+2*j+1) : ¬(l≤x ∧ x<l+2*m) :=
      fun hi => h ⟨x,hx,hx',hi.1,hi.2⟩
    have h1 := (hr r le_rfl (by omega)).resolve_left (hnot r le_rfl (by omega))
    have h2 := (hr (r+2*j) (by omega) (by omega)).resolve_left (hnot _ (by omega) (by omega))
    omega
  obtain ⟨x,hxr,hxs,hxl,hxm⟩ := hI
  have hsnot : ¬ (l≤r+2*j+1 ∧ r+2*j+1<l+2*m) := by
    intro h
    apply hfree
    simp only [hs,List.mem_cons,hOcc]
    exact Or.inr (Or.inl h)
  have hIend : l+2*m≤r+2*j+1 := by omega
  have hzaFree : a∉(r+2*j+1)::q::occ := by
    simpa [hnext] using (firstFree_least ((r+2*j+1)::q::occ) a).2.1
  have hag : r+2*j+1<a := by
    by_contra! ha'
    by_cases he : a=r+2*j+1
    · exact hzaFree (by simp [he])
    · have hh:= hr a (by omega) (by omega)
      exact hzaFree (by simp only [List.mem_cons,hOcc]; exact Or.inr (Or.inr hh))
  obtain ⟨hl2,_,hskip2⟩ := firstFree_least (a::(r+2*j+1)::q::occ) c
  have hS2 : firstFree (a::(r+2*j+1)::q::occ) c=c+2*j+3 := by omega
  have hEnds : ∀ y, c<y → y<c+2*j+3 → b≤y ∧ y<b+2*j := by
    intro y hy hy'
    have h := hskip2 y (by omega) (by omega)
    simp only [List.mem_cons,hOcc] at h
    rcases h with he|he|he|he|he <;> omega
  have h1 := hEnds (c+1) (by omega) (by omega)
  have h2 := hEnds (c+2*j+2) (by omega) (by omega)
  omega

/-- Exact arithmetic structure of a last-pair opening defect. The prior low
half of the first interval has already used both copies of those labels. -/
theorem last_defect_shape (occ : List ℕ) (l m b q r : ℕ)
    (hm : 2≤m) (hl : 1≤l) (hq : 1≤q)
    (hOcc : OccupiedTwo occ l m b (m-1))
    (hDisj : l+2*m≤b ∨ b+2*(m-1)≤l)
    (hB : b+(m-2)≤3*m)
    (hqr : q<r)
    (hNew : ¬ (l≤r ∧ r<l+m))
    (hz : firstFree occ q=q)
    (hd : firstFree (q::occ) r-r=2*m-1) :
    l=2 ∧ b=2*m+2 ∧ q=1 ∧ r=2*m+1 ∧
      (∀ x, x∈(r+(2*m-1))::q::occ ↔ 1≤x ∧ x≤4*m) := by
  unfold OccupiedTwo at hOcc
  obtain ⟨hlo,hfree,hskip⟩ := firstFree_least (q::occ) r
  have hS : firstFree (q::occ) r=r+(2*m-1) := by omega
  let s := r+(2*m-1)
  have hfree' : s∉q::occ := by simpa [s,hS] using hfree
  have hr : ∀ x, r≤x → x<s →
      (l≤x ∧ x<l+2*m) ∨ (b≤x ∧ x<b+2*(m-1)) := by
    intro x hx hx'
    have h := hskip x hx (by simpa [hS,s] using hx')
    simp only [List.mem_cons,hOcc] at h
    rcases h with he|he
    · omega
    · exact he
  have hI : ∃ x, r≤x ∧ x<s ∧ l≤x ∧ x<l+2*m := by
    by_contra h
    have hnot (x) (hx : r≤x) (hx' : x<s) : ¬(l≤x ∧ x<l+2*m) :=
      fun hi => h ⟨x,hx,hx',hi.1,hi.2⟩
    have h1 := (hr r le_rfl (by dsimp [s]; omega)).resolve_left (hnot r le_rfl (by dsimp [s]; omega))
    have h2 := (hr (s-1) (by dsimp [s]; omega) (by dsimp [s]; omega)).resolve_left (hnot _ (by dsimp [s]; omega) (by dsimp [s]; omega))
    dsimp [s] at h2
    omega
  obtain ⟨x,hxr,hxs,hxl,hxm⟩ := hI
  have hsnot : ¬ (l≤s ∧ s<l+2*m) := by
    intro h
    exact hfree' (by simp only [List.mem_cons,hOcc]; exact Or.inr (Or.inl h))
  have hIend : l+2*m≤s := by omega
  have hsne : s≠l+2*m := by
    intro he
    apply hNew
    dsimp [s] at he
    omega
  have hJstart : b=l+2*m := by
    have hJ := (hr (l+2*m) (by omega) (by omega)).resolve_left (by omega)
    omega
  have hsnotJ : ¬ (b≤s ∧ s<b+2*(m-1)) := by
    intro h
    exact hfree' (by simp only [List.mem_cons,hOcc]; exact Or.inr (Or.inr h))
  have hsBound : s=b+2*(m-1) := by
    have hlo' : b+2*(m-1)≤s := by omega
    have hs1 : r≤s-1 := by dsimp [s]; omega
    have hprev := hr (s-1) hs1 (by dsimp [s]; omega)
    omega
  have hrEq : r=l+2*m-1 := by dsimp [s] at hsBound; omega
  have hqnot : ¬ (l≤q ∧ q<l+2*m) := by
    intro h
    have hfreeq := (firstFree_least occ q).2.1
    rw [hz] at hfreeq
    exact hfreeq ((hOcc q).mpr (Or.inl h))
  have hl2 : l=2 := by omega
  have hb2 : b=2*m+2 := by omega
  have hq1 : q=1 := by omega
  have hr1 : r=2*m+1 := by omega
  refine ⟨hl2,hb2,hq1,hr1,?_⟩
  intro x
  simp only [List.mem_cons,hOcc]
  rw [hl2,hb2,hq1,hr1]
  omega

end D5.S3.Combinatorics.Parking.StirlingUnboundedSpanInverse

namespace D5.S3.Combinatorics.Parking.StirlingUnboundedSpanInverse
open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum
open D5.S3.Combinatorics.Parking.StirlingOrbitSeed
open D5.S3.Combinatorics.Parking.StirlingForcedShell
open D5.S3.Combinatorics.Parking.StirlingUnboundedSpanFamily

private theorem after_append (u v occ : List ℕ) :
    afterParking (u++v) occ=afterParking v (afterParking u occ) := by
  induction u generalizing occ with
  | nil => rfl
  | cons p ps ih => simp [afterParking,ih]

private theorem open_following (n : ℕ) (pre tail : List ℕ) (q r : ℕ)
    (hw : IsStirling n (pre++q::r::tail)) (hpre : q∉pre) : q≤r := by
  have hb := bounded_pref hw (x:=q) (by simp)
  have hc := hw.2.1 q
  rw [ite_eq_left hb] at hc
  have hzero := List.count_eq_zero_of_not_mem hpre
  by_contra! h
  have hm : q∈tail := List.count_pos_iff.mp (by
    simp [List.count_append,hzero,show r≠q by omega] at hc
    omega)
  have hs := (List.singleton_sublist.mpr hm).cons_cons r |>.cons_cons q
  exact hw.2.2 q r (by omega) (by simpa using (List.nil_sublist (l:=pre)).append hs)

private theorem firstFree_filled (occ : List ℕ) (p b : ℕ)
    (hp : 1≤p ∧ p≤b+1)
    (hOcc : ∀ s,s∈occ ↔ 1≤s ∧ s≤b) :
    firstFree occ p=b+1 := by
  obtain ⟨hl,hf,hs⟩ := firstFree_least occ p
  apply le_antisymm
  · by_contra! h
    have := (hOcc _).mp (hs (b+1) hp.2 h)
    omega
  · by_contra! h
    exact hf ((hOcc _).mpr (by omega))

/-- In a fully occupied interval, the literal displacement readout determines
the complete remaining word of bounded positive preferences. -/
theorem saturated_read_injective (u v occ : List ℕ) (b : ℕ)
    (hu : ∀ p∈u,1≤p ∧ p≤b+1)
    (hv : ∀ p∈v,1≤p ∧ p≤b+1)
    (hOcc : ∀ s,s∈occ ↔ 1≤s ∧ s≤b)
    (h : disAux u occ=disAux v occ) : u=v := by
  induction u generalizing v occ b with
  | nil =>
    cases v with
    | nil => rfl
    | cons q qs => simp [disAux] at h
  | cons p ps ih =>
    cases v with
    | nil => simp [disAux] at h
    | cons q qs =>
      have hp := hu p (by simp)
      have hq := hv q (by simp)
      have hf := firstFree_filled occ p b hp hOcc
      have hg := firstFree_filled occ q b hq hOcc
      simp only [disAux,hf,hg,List.cons.injEq] at h
      have he : p=q := by omega
      subst q
      congr 1
      apply ih qs ((b+1)::occ) (b+1)
      · intro x hx
        have := hu x (by simp [hx])
        omega
      · intro x hx
        have := hv x (by simp [hx])
        omega
      · intro s
        simp only [List.mem_cons,hOcc]
        omega
      · exact h.2

/-- Interval growth of a clean second-block pair is disjoint from the first
occupied interval, including its newly parked endpoints. -/
theorem clean_second_disjoint (occ : List ℕ) (l m b j q : ℕ)
    (hj : j<m) (hOcc : OccupiedTwo occ l m b j)
    (hz : firstFree occ q=q)
    (hd : firstFree (q::occ) q-q=2*j+1) :
    l+2*m≤q ∨ q+2*(j+1)≤l := by
  obtain ⟨hlo,hfree,hskip⟩ := firstFree_least (q::occ) q
  have hs : firstFree (q::occ) q=q+2*j+1 := by omega
  have hq : q∉occ := by simpa [hz] using (firstFree_least occ q).2.1
  have hS : q+2*j+1∉occ := by
    intro h
    exact hfree (by simp [hs,h])
  have hqnot : ¬(l≤q ∧ q<l+2*m) := fun h => hq ((hOcc q).mpr (Or.inl h))
  have hsnot : ¬(l≤q+2*j+1 ∧ q+2*j+1<l+2*m) :=
    fun h => hS ((hOcc _).mpr (Or.inl h))
  omega

end D5.S3.Combinatorics.Parking.StirlingUnboundedSpanInverse

namespace D5.S3.Combinatorics.Parking.StirlingUnboundedSpanInverse
open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum
open D5.S3.Combinatorics.Parking.StirlingOrbitSeed
open D5.S3.Combinatorics.Parking.StirlingForcedShell
open D5.S3.Combinatorics.Parking.StirlingUnboundedSpanFamily

private theorem tail_read_head (d k : ℕ) (hk : 0<k) :
    (tailRead d k).head?=some d := by
  cases k with
  | zero => omega
  | succ k => rfl

/-- Exact inverse continuation: after an actual first descending block, each
second readout pair is clean; the two intervals must be the low/high blocks.
The final readout then determines the complete remaining word. -/
theorem second_block_complete (m a j b k : ℕ) (tail : List ℕ)
    (hm : 2≤m) (ha : m≤a) (han : a≤3*m)
    (hb : j≤b) (hbn : j>0 → b≤3*m) (hjk : j+k=m)
    (hw : IsStirling (3*m) ((pairs a m++pairs b j)++tail))
    (hOcc : OccupiedTwo (afterParking (pairs a m++pairs b j) [])
      (a-m+1) m (b-j+1) j)
    (hDisj : a-m+1+2*m≤b-j+1 ∨ b-j+1+2*j≤a-m+1)
    (hRead : disAux tail (afterParking (pairs a m++pairs b j) []) =
      pairRead j k ++ tailRead (2*m+1) m) :
    ((pairs a m++pairs b j)++tail)=wordA m ∨
    ((pairs a m++pairs b j)++tail)=wordB m := by
  induction k generalizing j b tail with
  | zero =>
    have hej : j=m := by omega
    subst j
    have hbtop := hbn (by omega)
    have hcase : (a=3*m ∧ b=m) ∨ (a=m ∧ b=3*m) := by omega
    have hFull : ∀ s,s∈afterParking (pairs a m++pairs b m) [] ↔ 1≤s ∧ s≤4*m := by
      intro s
      unfold OccupiedTwo at hOcc
      rw [hOcc]
      omega
    have htBound : ∀ p∈tail,1≤p ∧ p≤4*m+1 := by
      intro p hp
      have hh := bounded_pref hw (x:=p) (by simp [hp])
      omega
    have hmBound : ∀ p∈pairs (2*m) m,1≤p ∧ p≤4*m+1 := by
      intro p hp
      have hh := (pairs_mem (2*m) m p (by omega)).mp hp
      omega
    have hDM := saturated_descending_read (2*m) (4*m) m
      (afterParking (pairs a m++pairs b m) []) (by omega) (by omega) hFull
    have heRead : disAux tail (afterParking (pairs a m++pairs b m) []) =
        disAux (pairs (2*m) m) (afterParking (pairs a m++pairs b m) []) := by
      rw [hDM]
      have hh : 4*m+1-2*m=2*m+1 := by omega
      simpa [pairRead,hh] using hRead
    have hTail := saturated_read_injective tail (pairs (2*m) m)
      (afterParking (pairs a m++pairs b m) []) (4*m) htBound hmBound hFull heRead
    rw [hTail]
    rcases hcase with ⟨ha',hb'⟩|⟨ha',hb'⟩
    · left; simp [wordA,ha',hb']
    · right; simp [wordB,ha',hb']
  | succ k ih =>
    let pre := pairs a m++pairs b j
    let occ := afterParking pre []
    have hj : j<m := by omega
    cases tail with
    | nil => simp [disAux,pairRead] at hRead
    | cons q rs =>
      cases rs with
      | nil => simp [disAux,pairRead] at hRead
      | cons r rs =>
        change IsStirling (3*m) (pre++q::r::rs) at hw
        change disAux (q::r::rs) occ=pairRead j (k+1)++tailRead (2*m+1) m at hRead
        change OccupiedTwo occ (a-m+1) m (b-j+1) j at hOcc
        simp only [pairRead,List.cons_append,disAux,List.cons.injEq] at hRead
        have hq := bounded_pref hw (x:=q) (by simp)
        have hr := bounded_pref hw (x:=r) (by simp)
        have hz : firstFree occ q=q := by
          have := (firstFree_least occ q).1
          have := hRead.1
          omega
        have hd : firstFree (q::occ) r-r=2*j+1 := by
          have h := hRead.2.1
          rw [hz] at h
          exact h
        have hs : firstFree (q::occ) r=r+2*j+1 := by
          have := (firstFree_least (q::occ) r).1
          omega
        have hrest : disAux rs ((r+2*j+1)::q::occ) =
            pairRead (j+1) k++tailRead (2*m+1) m := by
          have h := hRead.2.2
          rw [hz,hs] at h
          exact h
        obtain ⟨hqr,hfresh⟩ := following_preference (3*m) pre rs q r hw hz
        have hOccNext : afterParking (pre++[q,r]) []=(r+2*j+1)::q::occ := by
          rw [after_append]
          change afterParking [q,r] occ=_
          simp [afterParking,hz,hs]
        by_cases he : q=r
        · subst r
          obtain ⟨hbEq,hNewOcc⟩ := clean_second_growth occ (a-m+1) m (b-j+1) j q hj hOcc hz hd
          have hNewDis := clean_second_disjoint occ (a-m+1) m (b-j+1) j q hj hOcc hz hd
          have hChoose : ∃ b', j+1≤b' ∧ b'≤3*m ∧
              pairs b' (j+1)=pairs b j++[q,q] ∧ b'-(j+1)+1=q := by
            by_cases hj0 : j=0
            · subst j
              exact ⟨q,by omega,hq.2,by simp [pairs],by omega⟩
            · have heq := hbEq (by omega)
              have hq' : q=b-j := by omega
              refine ⟨b,by omega,hbn (by omega),?_,by omega⟩
              rw [pairs_snoc,hq']
          obtain ⟨b',hb',hbn',hbeq,hbq⟩ := hChoose
          have hpreEq : pairs a m++pairs b' (j+1)=pre++[q,q] := by
            rw [hbeq,List.append_assoc]
          have hWordEq : (pairs a m++pairs b' (j+1))++rs=pre++q::q::rs := by
            rw [hpreEq,List.append_assoc]
            rfl
          have hwi : IsStirling (3*m) ((pairs a m++pairs b' (j+1))++rs) := by
            rw [hWordEq]; exact hw
          have hOccEq : afterParking (pairs a m++pairs b' (j+1)) []=(q+2*j+1)::q::occ := by
            rw [hpreEq,hOccNext]
          have hNewOcc' : OccupiedTwo (afterParking (pairs a m++pairs b' (j+1)) [])
                (a-m+1) m (b'-(j+1)+1) (j+1) := by
            rw [hOccEq,hbq]
            exact hNewOcc
          have hNewDis' : a-m+1+2*m≤b'-(j+1)+1 ∨
               b'-(j+1)+1+2*(j+1)≤a-m+1 := by rw [hbq]; exact hNewDis
          have hR' : disAux rs (afterParking (pairs a m++pairs b' (j+1)) []) =
              pairRead (j+1) k++tailRead (2*m+1) m := by rw [hOccEq]; exact hrest
          have hh := ih (j+1) b' rs hb' (fun _ => hbn') (by omega) hwi hNewOcc' hNewDis' hR'
          rw [hWordEq] at hh
          exact hh
        · have hqr' : q<r := by omega
          have hFresh := hfresh hqr'
          have hFresh' : r∉pre++[q] := by simp [hFresh,he,Ne.symm he]
          cases k with
          | zero =>
            have hjm : j=m-1 := by omega
            have hNB : ¬(a-m+1≤r ∧ r<a-m+1+m) := by
              intro hh
              apply hFresh
              apply List.mem_append_left
              exact (pairs_mem a m r ha).mpr (by omega)
            have hLast := last_defect_shape occ (a-m+1) m (b-j+1) q r hm
              (by omega) hq.1 (by simpa [hjm] using hOcc) (by omega)
              (by have := hbn (by omega); omega) hqr' hNB hz (by omega)
            obtain ⟨hl2,hb2,hq1,hr1,hFull⟩ := hLast
            have hFull' : ∀ x, x∈(r+2*j+1)::q::occ ↔ 1≤x ∧ x≤4*m := by
              intro x
              have hh : r+2*j+1=r+(2*m-1) := by omega
              rw [hh,hFull]
            cases rs with
            | nil =>
              have hh := congrArg List.head? hrest
              simp [disAux,pairRead,tail_read_head _ _ (by omega : 0<m)] at hh
            | cons c ts =>
              have hreadhead := congrArg List.head? hrest
              simp only [disAux,pairRead,List.nil_append,List.head?_cons,tail_read_head _ _ (by omega : 0<m),Option.some.injEq] at hreadhead
              have hc := bounded_pref hw (x:=c) (by simp)
              have hland := firstFree_filled ((r+2*j+1)::q::occ) c (4*m) (by omega) hFull'
              rw [hland] at hreadhead
              have hcEq : c=2*m := by omega
              have hw' : IsStirling (3*m) ((pre++[q])++r::c::ts) := by
                simpa [List.append_assoc] using hw
              have hle := open_following (3*m) (pre++[q]) ts r c hw' hFresh'
              omega
          | succ k =>
            cases rs with
            | nil => simp [disAux,pairRead] at hrest
            | cons c ts =>
              cases ts with
              | nil => simp [disAux,pairRead] at hrest
              | cons d ts =>
                let nextOcc := (r+2*j+1)::q::occ
                change disAux (c::d::ts) nextOcc =
                  pairRead (j+1) (k+1)++tailRead (2*m+1) m at hrest
                simp only [disAux,pairRead,List.cons_append,List.cons.injEq] at hrest
                have hcz : firstFree nextOcc c=c := by
                  have := (firstFree_least nextOcc c).1
                  have := hrest.1
                  omega
                have hd2 : firstFree (c::nextOcc) d-d=2*j+3 := by
                  have hh := hrest.2.1
                  rw [hcz] at hh
                  omega
                have hw' : IsStirling (3*m) ((pre++[q])++r::c::d::ts) := by
                  simpa [List.append_assoc] using hw
                have hle := open_following (3*m) (pre++[q]) (d::ts) r c hw' hFresh'
                have hrc : r<c := by
                  by_contra! h
                  have he' : r=c := by omega
                  have hnot := zero_preference_fresh (pre++[q,r]) c (by simpa [hOccNext,nextOcc] using hcz)
                  apply hnot
                  simp [he']
                have hw'' : IsStirling (3*m) ((pre++[q,r])++c::d::ts) := by
                  simpa [List.append_assoc] using hw
                have hz' : firstFree (afterParking (pre++[q,r]) []) c=c := by
                  rw [hOccNext]
                  exact hcz
                have hcd := (following_preference (3*m) (pre++[q,r]) ts c d hw'' hz').1
                exact False.elim (defect_no_next_pair occ (a-m+1) m (b-j+1) j q r c d
                  hOcc hqr' hrc hcd hd hcz hd2)

end D5.S3.Combinatorics.Parking.StirlingUnboundedSpanInverse

namespace D5.S3.Combinatorics.Parking.StirlingUnboundedSpanInverse
open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum
open D5.S3.Combinatorics.Parking.StirlingOrbitSeed
open D5.S3.Combinatorics.Parking.StirlingForcedShell
open D5.S3.Combinatorics.Parking.StirlingUnboundedSpanFamily

/-- The exact all-order fibre at the repeated maximal-skip readout is the two
displayed words. This is a complete literal inverse, with no finite search. -/
theorem span_fibre_exact (m : ℕ) (hm : 2≤m) (w : List ℕ) :
    IsStirling (3*m) w ∧ dis w=spanDis m ↔ w=wordA m ∨ w=wordB m := by
  constructor
  · rintro ⟨hw,hd⟩
    let u := w.take (2*m)
    let v := w.drop (2*m)
    have hs : u++v=w := List.take_append_drop _ _
    have hLen : u.length=2*m := by
      simp [u,List.length_take,hw.1]
      omega
    have h := hd
    rw [← hs,← disAux_empty,disAux_append,spanDis,List.append_assoc] at h
    obtain ⟨h1,h2⟩ := List.append_inj h (by rw [disAux_length,hLen,pairRead_length])
    obtain ⟨a,ha,han,he⟩ := first_block_inverse (3*m) m u v hLen (by rw [hs]; exact hw) h1
    have hA := (descending_pair_growth a 0 m [] [] ha (by simp) (by simp)).1
    have hOcc : OccupiedTwo (afterParking (pairs a m++pairs 0 0) []) (a-m+1) m (0-0+1) 0 := by
      intro s
      simp only [pairs,List.append_nil] at *
      rw [hA]
      simp
      omega
    have hDisj : a-m+1+2*m≤0-0+1 ∨ 0-0+1+2*0≤a-m+1 := by omega
    have hword : IsStirling (3*m) ((pairs a m++pairs 0 0)++v) := by
      simpa [pairs,← he,hs] using hw
    have hRead : disAux v (afterParking (pairs a m++pairs 0 0) []) =
        pairRead 0 m++tailRead (2*m+1) m := by
      simpa [pairs,← he] using h2
    have hF := second_block_complete m a 0 0 m v hm ha (han (by omega))
      (by omega) (by omega) (by omega) hword hOcc hDisj hRead
    simpa [pairs,← he,hs] using hF
  · rintro (rfl|rfl)
    · exact ⟨wordA_stirling m hm,wordA_dis m hm⟩
    · exact ⟨wordB_stirling m hm,wordB_dis m hm⟩

end D5.S3.Combinatorics.Parking.StirlingUnboundedSpanInverse
