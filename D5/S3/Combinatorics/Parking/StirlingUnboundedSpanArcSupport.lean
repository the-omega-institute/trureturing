/- GID: D5/S3/Combinatorics/Parking/StirlingUnboundedSpanArcSupport
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Parking/StirlingUnboundedSpanArcSupport
   mirror-E: none(waiver:exact-displacement-fibre)
   anchors: []
   utility: none
   digest: Literal two Stirling paths have disjoint early arcs and identical late arcs, giving exact signed support mass. -/
import D5.S3.Combinatorics.Parking.StirlingUnboundedSpanFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Parking.StirlingUnboundedSpanArcSupport
open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum
open D5.S3.Combinatorics.Parking.StirlingOrbitSeed
open D5.S3.Combinatorics.Parking.StirlingForcedShell
open D5.S3.Combinatorics.Parking.StirlingUnboundedSpanFamily

private def prefixA (m : ℕ) := pairs (3*m) m++pairs m m
private def prefixB (m : ℕ) := pairs m m++pairs (3*m) m
private def suffix (m : ℕ) := pairs (2*m) m

private theorem pairs_length (p k : ℕ) : (pairs p k).length=2*k := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => simp [pairs,ih]; omega

private theorem prefixes_length (m : ℕ) : (prefixA m).length=4*m ∧ (prefixB m).length=4*m := by
  constructor <;> simp [prefixA,prefixB,pairs_length] <;> omega

private theorem after_append (u v occ : List ℕ) :
    afterParking (u++v) occ=afterParking v (afterParking u occ) := by
  induction u generalizing occ with
  | nil => rfl
  | cons p ps ih => simp [afterParking,ih]

private theorem after_mem_congr (u occ occ' : List ℕ) (h : ∀ s,s∈occ ↔ s∈occ') :
    ∀ s,s∈afterParking u occ ↔ s∈afterParking u occ' := by
  induction u generalizing occ occ' with
  | nil => exact h
  | cons p ps ih =>
    have he := firstFree_mem_congr occ occ' p h
    simp only [afterParking,he]
    apply ih
    intro s
    simp [h s]

/-- Prefix state records count vector (thus used/open labels) and exact occupied spots. -/
def PrefixState (n : ℕ) (w : List ℕ) (t : ℕ) : List ℕ × Finset ℕ :=
  ((List.range' 1 n).map (fun p => (w.take t).count p),
    (afterParking (w.take t) []).toFinset)

abbrev Arc := ℕ × (List ℕ × Finset ℕ) × Option ℕ × Option ℕ

/-- An arc record includes layer, pre-state, chosen preference and literal displacement. -/
def arcRecord (n : ℕ) (w : List ℕ) (t : ℕ) : Arc :=
  (t, PrefixState n w t, w[t]?, (dis w)[t]?)

/-- Arc variables of a path are indexed by its actual positions. -/
def arcSupport (n : ℕ) (w : List ℕ) : Finset Arc :=
  (Finset.range (2*n)).image (arcRecord n w)

private theorem prefixA_filled (m : ℕ) :
    ∀ s,s∈afterParking (prefixA m) [] ↔ 1≤s ∧ s≤4*m := by
  let occH := afterParking (pairs (3*m) m) []
  have hH := (descending_pair_growth (3*m) 0 m [] [] (by omega) (by simp) (by simp)).1
  have hOccH : ∀ s,s∈occH ↔ 2*m+1≤s ∧ s≤4*m := by
    intro s
    change s∈afterParking (pairs (3*m) m) [] ↔ _
    rw [hH]
    simp
    omega
  have hHL := (descending_pair_growth m 0 m occH occH le_rfl (by intro s; simp)
    (by intro s hs; have := (hOccH s).mp hs; omega)).1
  intro s
  unfold prefixA
  rw [after_append]
  change s∈afterParking (pairs m m) occH ↔ _
  rw [hHL,hOccH]
  omega

private theorem prefixB_filled (m : ℕ) :
    ∀ s,s∈afterParking (prefixB m) [] ↔ 1≤s ∧ s≤4*m := by
  let occL := afterParking (pairs m m) []
  have hL := (descending_pair_growth m 0 m [] [] le_rfl (by simp) (by simp)).1
  have hOccL : ∀ s,s∈occL ↔ 1≤s ∧ s≤2*m := by
    intro s
    change s∈afterParking (pairs m m) [] ↔ _
    rw [hL]
    simp
    omega
  have hLH := (descending_pair_growth (3*m) 0 m occL occL (by omega) (by intro s; simp)
    (by intro s hs; have := (hOccL s).mp hs; omega)).1
  intro s
  unfold prefixB
  rw [after_append]
  change s∈afterParking (pairs (3*m) m) occL ↔ _
  rw [hLH,hOccL]
  omega

/-- The two actual prefix states coincide after the first four-m preferences
have both been consumed, and stay coincident throughout their common tail. -/
theorem late_state_eq (m t : ℕ) (ht : 4*m≤t) :
    PrefixState (3*m) (wordA m) t=PrefixState (3*m) (wordB m) t := by
  have hA : (wordA m).take t=prefixA m++(suffix m).take (t-4*m) := by
    change (prefixA m++suffix m).take t=_
    rw [List.take_append,(prefixes_length m).1,List.take_of_length_le (by rw [(prefixes_length m).1]; exact ht)]
  have hB : (wordB m).take t=prefixB m++(suffix m).take (t-4*m) := by
    change (prefixB m++suffix m).take t=_
    rw [List.take_append,(prefixes_length m).2,List.take_of_length_le (by rw [(prefixes_length m).2]; exact ht)]
  unfold PrefixState
  rw [hA,hB]
  apply Prod.ext
  · apply List.map_congr_left
    intro p hp
    rw [List.count_append,List.count_append]
    have he : (prefixA m).Perm (prefixB m) := List.perm_append_comm
    rw [he.count_eq]
  · apply Finset.ext
    intro s
    simp only [List.mem_toFinset,after_append]
    apply after_mem_congr
    intro x
    rw [prefixA_filled,prefixB_filled]

/-- Layer-indexed arc records are distinct before the common suffix. -/
theorem early_arc_ne (m t : ℕ) (hm : 2≤m) (ht : t<4*m) :
    arcRecord (3*m) (wordA m) t ≠ arcRecord (3*m) (wordB m) t := by
  intro he
  have hPref : (wordA m)[t]?=(wordB m)[t]? :=
    congrArg (fun a : Arc => a.2.2.1) he
  have hh := congrArg (fun w : List Bool => w[t]?) (word_mismatch m hm)
  rw [List.getElem?_zipWith,List.getElem?_append] at hh
  simp only [List.length_replicate,if_pos ht] at hh
  have hr : (List.replicate (4*m) true)[t]?=some true := by
    simp [List.getElem?_replicate,ht]
  rw [hr,hPref] at hh
  cases he' : (wordB m)[t]? with
  | none => simp [he'] at hh
  | some p => simp [he'] at hh

/-- At and after the merge layer the paths have literally identical arc records. -/
theorem late_arc_eq (m t : ℕ) (hm : 2≤m) (ht : 4*m≤t) :
    arcRecord (3*m) (wordA m) t=arcRecord (3*m) (wordB m) t := by
  have hPref : (wordA m)[t]?=(wordB m)[t]? := by
    change (prefixA m++suffix m)[t]?=(prefixB m++suffix m)[t]?
    rw [List.getElem?_append,List.getElem?_append,(prefixes_length m).1,(prefixes_length m).2]
    simp [not_lt.mpr ht]
  unfold arcRecord
  rw [late_state_eq m t ht,hPref,wordA_dis m hm,wordB_dis m hm]

private theorem arc_injective (n : ℕ) (w : List ℕ) : Function.Injective (arcRecord n w) :=
  fun a b h => congrArg Prod.fst h

/-- The positive support of the difference of the two actual unit path indicators
is exactly the four-m early arc records. -/
theorem positive_arc_support (m : ℕ) (hm : 2≤m) :
    arcSupport (3*m) (wordA m) \ arcSupport (3*m) (wordB m) =
      (Finset.range (4*m)).image (arcRecord (3*m) (wordA m)) := by
  ext e
  simp only [arcSupport,Finset.mem_sdiff,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨⟨t,ht,rfl⟩,hn⟩
    refine ⟨t,?_,rfl⟩
    by_contra! h
    exact hn ⟨t,ht,(late_arc_eq m t hm h).symm⟩
  · rintro ⟨t,ht,rfl⟩
    refine ⟨⟨t,by omega,rfl⟩,?_⟩
    rintro ⟨s,hs,he⟩
    have he' : s=t := congrArg Prod.fst he
    subst s
    exact early_arc_ne m t hm ht he.symm

/-- The negative support is likewise the other four-m early arc records. -/
theorem negative_arc_support (m : ℕ) (hm : 2≤m) :
    arcSupport (3*m) (wordB m) \ arcSupport (3*m) (wordA m) =
      (Finset.range (4*m)).image (arcRecord (3*m) (wordB m)) := by
  ext e
  simp only [arcSupport,Finset.mem_sdiff,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨⟨t,ht,rfl⟩,hn⟩
    refine ⟨t,?_,rfl⟩
    by_contra! h
    exact hn ⟨t,ht,late_arc_eq m t hm h⟩
  · rintro ⟨t,ht,rfl⟩
    refine ⟨⟨t,by omega,rfl⟩,?_⟩
    rintro ⟨s,hs,he⟩
    have he' : s=t := congrArg Prod.fst he
    subst s
    exact early_arc_ne m t hm ht he

/-- Each signed side has exact cardinality four-m in the actual arc-record lift. -/
theorem arc_support_mass (m : ℕ) (hm : 2≤m) :
    (arcSupport (3*m) (wordA m) \ arcSupport (3*m) (wordB m)).card=4*m ∧
    (arcSupport (3*m) (wordB m) \ arcSupport (3*m) (wordA m)).card=4*m := by
  rw [positive_arc_support m hm,negative_arc_support m hm,
    Finset.card_image_of_injective _ (arc_injective _ _),
    Finset.card_image_of_injective _ (arc_injective _ _),Finset.card_range]
  exact ⟨rfl,rfl⟩

end D5.S3.Combinatorics.Parking.StirlingUnboundedSpanArcSupport

namespace D5.S3.Combinatorics.Parking.StirlingUnboundedSpanArcSupport
open D5.S3.Combinatorics.Parking.StirlingUnboundedSpanFamily

private theorem pairs_snoc (a k : ℕ) :
    pairs a (k+1)=pairs a k++[a-k,a-k] := by
  induction k generalizing a with
  | zero => simp [pairs]
  | succ k ih =>
    change a::a::pairs (a-1) (k+1)=a::a::(pairs (a-1) k++[a-(k+1),a-(k+1)])
    rw [ih]
    have hh : a-1-k=a-(k+1) := by omega
    rw [hh]

private theorem bottom_count_short (p m t : ℕ) (hm : 1≤m) (hp : m≤p) (ht : t<2*m) :
    ((pairs p m).take t).count (p-m+1)<2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  have he : p-(k+1)+1=p-k := by omega
  rw [he,pairs_snoc,List.take_append,List.count_append,pairs_length]
  have hzero : (pairs p k).count (p-k)=0 := by
    rw [pairs_count p k (p-k) (by omega),ite_eq_right (by omega)]
  have h1 := (List.take_sublist t (pairs p k)).count_le (p-k)
  rw [hzero] at h1
  have h2 := List.count_le_length (a:=p-k) (l:=([p-k,p-k] : List ℕ).take (t-(pairs p k).length))
  simp only [List.length_take,List.length_cons,List.length_nil,pairs_length] at h2
  omega

private theorem state_count_eq {n : ℕ} {u v : List ℕ} {t p : ℕ}
    (hp : p∈List.range' 1 n)
    (h : PrefixState n u t=PrefixState n v t) :
    (u.take t).count p=(v.take t).count p := by
  have he := congrArg Prod.fst h
  change (List.range' 1 n).map (fun p => (u.take t).count p) =
    (List.range' 1 n).map (fun p => (v.take t).count p) at he
  exact List.map_inj_left.mp he p hp

/-- Every internal count/occupancy state on the two branch prefixes is distinct.
In particular the last open pair before time four-m still distinguishes them. -/
theorem early_state_ne (m t : ℕ) (hm : 2≤m) (ht : 0<t) (ht' : t<4*m) :
    PrefixState (3*m) (wordA m) t≠PrefixState (3*m) (wordB m) t := by
  intro he
  by_cases htL : t≤2*m
  · have hlabel : 3*m∈List.range' 1 (3*m) := List.mem_range'.mpr ⟨3*m-1,by omega,by omega⟩
    have hc := state_count_eq hlabel he
    have hA : (wordA m).take t=(pairs (3*m) m).take t := by
      unfold wordA
      rw [List.append_assoc,List.take_append_of_le_length (by simpa [pairs_length] using htL)]
    have hB : (wordB m).take t=(pairs m m).take t := by
      unfold wordB
      rw [List.append_assoc,List.take_append_of_le_length (by simpa [pairs_length] using htL)]
    rw [hA,hB] at hc
    have h0 : (pairs m m).count (3*m)=0 := by rw [pairs_count m m _ le_rfl,ite_eq_right (by omega)]
    have hle := (List.take_sublist t (pairs m m)).count_le (3*m)
    rw [h0] at hle
    have hmem : 3*m∈(pairs (3*m) m).take t := by
      cases m with
      | zero => omega
      | succ m =>
        cases t with
        | zero => omega
        | succ t => simp [pairs]
    have hp := List.count_pos_iff.mpr hmem
    omega
  · have hlabel : 2*m+1∈List.range' 1 (3*m) := List.mem_range'.mpr ⟨2*m,by omega,by omega⟩
    have hc := state_count_eq hlabel he
    have hA : (wordA m).take t=pairs (3*m) m++(pairs m m).take (t-2*m) := by
      unfold wordA
      rw [List.append_assoc,List.take_append,pairs_length,List.take_of_length_le (by rw [pairs_length]; omega)]
      rw [List.take_append_of_le_length (by rw [pairs_length]; omega)]
    have hB : (wordB m).take t=pairs m m++(pairs (3*m) m).take (t-2*m) := by
      unfold wordB
      rw [List.append_assoc,List.take_append,pairs_length,List.take_of_length_le (by rw [pairs_length]; omega)]
      rw [List.take_append_of_le_length (by rw [pairs_length]; omega)]
    rw [hA,hB,List.count_append,List.count_append] at hc
    have hi : (pairs (3*m) m).count (2*m+1)=2 := by rw [pairs_count (3*m) m _ (by omega),ite_eq_left (by omega)]
    have h0 : (pairs m m).count (2*m+1)=0 := by rw [pairs_count m m _ le_rfl,ite_eq_right (by omega)]
    rw [hi,h0] at hc
    have hshort := bottom_count_short (3*m) m (t-2*m) (by omega) (by omega) (by omega)
    have hEq : 3*m-m+1=2*m+1 := by omega
    rw [hEq] at hshort
    omega

end D5.S3.Combinatorics.Parking.StirlingUnboundedSpanArcSupport
