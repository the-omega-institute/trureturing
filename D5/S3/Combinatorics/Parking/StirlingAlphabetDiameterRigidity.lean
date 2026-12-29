/- GID: D5/S3/Combinatorics/Parking/StirlingAlphabetDiameterRigidity
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Parking/StirlingAlphabetDiameterRigidity
   mirror-E: none(waiver:exact-displacement-fibre)
   anchors: []
   utility: none
   digest: Natural and bounded alphabet-local move rigidity of the exact growing-alphabet fibre. -/
import D5.S3.Combinatorics.Parking.StirlingAlphabetDiameterInverse

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Parking.StirlingAlphabetDiameterRigidity
open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum
open D5.S3.Combinatorics.Parking.StirlingOrbitSeed
open D5.S3.Combinatorics.Parking.StirlingAlphabetDiameter
open D5.S3.Combinatorics.Parking.StirlingAlphabetDiameterInverse

private theorem idx_reverse_lt (w : List ℕ) (a : ℕ) (ha : a∈w) :
    w.idxOf a + w.reverse.idxOf a < w.length := by
  induction w with
  | nil => simp at ha
  | cons x xs ih =>
    by_cases hx : x=a
    · subst x
      have hmem : a∈(a::xs).reverse := by simp
      have hb := List.idxOf_lt_length_of_mem hmem
      simpa using hb
    · have hm : a∈xs := by simpa [hx,Ne.symm hx] using ha
      have hmr : a∈xs.reverse := by simpa using hm
      have h := ih hm
      rw [List.reverse_cons,List.idxOf_append_of_mem hmr,List.idxOf_cons]
      simp [hx]
      omega

private theorem interval_bound (w : List ℕ) (a : ℕ) (ha : a∈w) :
    intervalStart w a < intervalStop w a ∧ intervalStop w a ≤ w.length := by
  have h := idx_reverse_lt w a ha
  unfold intervalStart intervalStop
  omega

private def block (w : List ℕ) (a : ℕ) : List ℕ :=
  (w.drop (intervalStart w a)).take (intervalStop w a-intervalStart w a)

private def rest (w : List ℕ) (a : ℕ) : List ℕ :=
  w.take (intervalStart w a) ++ w.drop (intervalStop w a)

private theorem block_head (w : List ℕ) (a : ℕ) (ha : a∈w) :
    (block w a).head?=some a := by
  have h := interval_bound w a ha
  unfold block
  rw [List.head?_take,if_neg (by omega),List.head?_drop]
  exact List.getElem?_idxOf ha

private theorem rest_head {w : List ℕ} {a p : ℕ}
    (hw : w.head?=some p) (hap : p≠a) :
    (rest w a).head?=some p := by
  have hi : intervalStart w a≠0 := by
    cases w with
    | nil => simp at hw
    | cons x xs =>
      have hx : x=p := by simpa using hw
      subst x
      simp [intervalStart,List.idxOf_cons_ne _ hap]
  simp [rest,List.head?_append,List.head?_take,hi,hw]

private theorem interval_of_head (w : List ℕ) (a : ℕ) (h : w.head?=some a) :
    intervalStart w a=0 := by
  cases w with
  | nil => simp at h
  | cons x xs =>
    have hx : x=a := by simpa using h
    subst x
    simp [intervalStart]

private theorem label_of_start_zero {w : List ℕ} {a p : ℕ}
    (hw : w.head?=some p) (h : intervalStart w a=0) : a=p := by
  cases w with
  | nil => simp at hw
  | cons x xs =>
    have hx : x=p := by simpa using hw
    subst x
    by_contra! hh
    have hp : p≠a := Ne.symm hh
    simp [intervalStart,List.idxOf_cons_ne _ hp] at h

private theorem stirling_mem {n : ℕ} {w : List ℕ} (h : IsStirling n w)
    {a : ℕ} (ha : a∈List.range' 1 n) : a∈w := by
  obtain ⟨i,hi,he⟩ := List.mem_range'.mp ha
  have hc := h.2.1 a
  rw [ite_eq_left (by omega : 1≤a ∧ a≤n)] at hc
  exact List.count_pos_iff.mp (by omega)

private theorem tail_no_low (n x : ℕ) (hn : 5≤n) (hx : x∈commonTail n) :
    x=1 ∨ x=3 ∨ 4≤x ∧ x<n := by
  simp only [commonTail,List.mem_append,List.mem_reverse,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with (h|h) | (rfl|rfl)
  · obtain ⟨i,hi,he⟩ := List.mem_range'.mp h
    omega
  · obtain ⟨i,hi,he⟩ := List.mem_range'.mp h
    omega
  · simp
  · simp

private theorem A_full_one (n : ℕ) : intervalStart (wordA n) 1=0 ∧ intervalStop (wordA n) 1=(wordA n).length := by
  constructor
  · exact interval_of_head _ _ (by simp [wordA])
  · unfold intervalStop
    have hrev : (wordA n).reverse.head?=some 1 := by
      simp [wordA,commonTail,List.reverse_append,List.head?_append]
    have hi := interval_of_head (wordA n).reverse 1 hrev
    change (wordA n).reverse.idxOf 1=0 at hi
    omega

private theorem A_two_block (n : ℕ) (hn : 5≤n) : block (wordA n) 2=[2,2] := by
  have hpre : intervalStart (wordA n) 2=1 := by
    simp [wordA,intervalStart,List.idxOf_cons]
  have hpost : intervalStop (wordA n) 2=3 := by
    let t := [3,n,n]++commonTail n
    have hnot : 2∉t := by
      intro h
      simp only [t,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h | h
      · omega
      · have := tail_no_low n 2 hn h
        omega
    have he : wordA n=[1,2,2]++t := by simp [wordA,t]
    have hnotR : 2∉t.reverse := by simpa using hnot
    unfold intervalStop
    rw [he,List.reverse_append,List.idxOf_append,if_neg hnotR]
    simp
    omega
  unfold block
  rw [hpre,hpost]
  simp [wordA]

private theorem B_two_data (n : ℕ) (hn : 5≤n) :
    block (wordB n) 2=[2,n,n,2] ∧ rest (wordB n) 2=[1,3]++commonTail n := by
  have hpre : intervalStart (wordB n) 2=0 := by
    simp [wordB,intervalStart,List.idxOf_cons]
  have hpost : intervalStop (wordB n) 2=4 := by
    let t := [1,3]++commonTail n
    have hnot : 2∉t := by
      intro h
      simp only [t,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h | h
      · omega
      · have := tail_no_low n 2 hn h
        omega
    have he : wordB n=[2,n,n,2]++t := by simp [wordB,t]
    have hnotR : 2∉t.reverse := by simpa using hnot
    unfold intervalStop
    rw [he,List.reverse_append,List.idxOf_append,if_neg hnotR]
    simp
    omega
  constructor
  · unfold block; rw [hpre,hpost]; simp [wordB]
  · unfold rest; rw [hpre,hpost]; simp [wordB]

private theorem B_one_block (n : ℕ) (hn : 5≤n) :
    block (wordB n) 1=[1,3]++commonTail n := by
  have hpre : intervalStart (wordB n) 1=4 := by
    simp [wordB,intervalStart,List.idxOf_cons,show n≠1 by omega]
  have hpost : intervalStop (wordB n) 1=(wordB n).length := by
    unfold intervalStop
    have hrev : (wordB n).reverse.head?=some 1 := by
      simp [wordB,commonTail,List.reverse_append,List.head?_append]
    have hi := interval_of_head (wordB n).reverse 1 hrev
    change (wordB n).reverse.idxOf 1=0 at hi
    omega
  unfold block
  rw [hpre,hpost]
  rw [List.take_of_length_le]
  · simp [wordB]
  · simp

end D5.S3.Combinatorics.Parking.StirlingAlphabetDiameterRigidity

namespace D5.S3.Combinatorics.Parking.StirlingAlphabetDiameterRigidity
open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum
open D5.S3.Combinatorics.Parking.StirlingOrbitSeed
open D5.S3.Combinatorics.Parking.StirlingAlphabetDiameter
open D5.S3.Combinatorics.Parking.StirlingAlphabetDiameterInverse

private theorem no_swap_A_B (n a b : ℕ) (hn : 5≤n) :
    swapLabels a b (wordA n) ≠ wordB n := by
  intro he
  have hh := congrArg (List.take 2) he
  simp [swapLabels,wordA,wordB] at hh
  split_ifs at hh <;> omega

private theorem no_swap_B_A (n a b : ℕ) (hn : 5≤n) :
    swapLabels a b (wordB n) ≠ wordA n := by
  intro he
  have hh := congrArg (List.take 3) he
  simp [swapLabels,wordA,wordB] at hh
  split_ifs at hh <;> omega

private theorem mem_relocation {w z : List ℕ} {a : ℕ}
    (h : z∈relocateInterval w a) :
    ∃ k, (rest w a).take k ++ block w a ++ (rest w a).drop k = z := by
  change z∈(List.range ((rest w a).length+1)).map
    (fun k => (rest w a).take k ++ block w a ++ (rest w a).drop k) at h
  obtain ⟨k,_,hk⟩ := List.mem_map.mp h
  exact ⟨k,hk⟩

private theorem relocation_nonfirst {w z : List ℕ} {a p q : ℕ} (k : ℕ)
    (ha : a∈w) (hw : w.head?=some p) (hz : z.head?=some q)
    (hpq : p≠q) (hap : p≠a)
    (he : (rest w a).take k ++ block w a ++ (rest w a).drop k = z) :
    k=0 ∧ a=q := by
  have hrest := rest_head hw hap
  have hh := congrArg List.head? he
  rw [List.head?_append,List.head?_append,List.head?_take,hrest,block_head w a ha,hz] at hh
  by_cases hk : k=0
  · simp [hk] at hh
    exact ⟨hk,hh⟩
  · simp [hk] at hh
    exact False.elim (hpq hh)

private theorem no_reloc_A_B (n a : ℕ) (hn : 5≤n) (ha : a∈wordA n) :
    wordB n ∉ relocateInterval (wordA n) a := by
  intro h
  obtain ⟨k,he⟩ := mem_relocation h
  by_cases h1 : a=1
  · subst a
    obtain ⟨hi,hj⟩ := A_full_one n
    have hb : block (wordA n) 1=wordA n := by unfold block; rw [hi,hj]; simp
    have hr : rest (wordA n) 1=[] := by unfold rest; rw [hi,hj]; simp
    rw [hb,hr] at he
    simp [wordA,wordB] at he
  · obtain ⟨hk,ha2⟩ := relocation_nonfirst k ha
      (show (wordA n).head?=some 1 by simp [wordA])
      (show (wordB n).head?=some 2 by simp [wordB]) (by decide) (Ne.symm h1) he
    subst k; subst a
    rw [A_two_block n hn] at he
    simp [wordB] at he
    omega

private theorem no_reloc_B_A (n a : ℕ) (hn : 5≤n) (ha : a∈wordB n) :
    wordA n ∉ relocateInterval (wordB n) a := by
  intro h
  obtain ⟨k,he⟩ := mem_relocation h
  by_cases h2 : a=2
  · subst a
    obtain ⟨hb,hr⟩ := B_two_data n hn
    rw [hb,hr] at he
    cases k with
    | zero => simp [wordA] at he
    | succ k =>
      cases k with
      | zero => simp [wordA,show n≠2 by omega] at he
      | succ k => simp [wordA] at he
  · obtain ⟨hk,ha1⟩ := relocation_nonfirst k ha
      (show (wordB n).head?=some 2 by simp [wordB])
      (show (wordA n).head?=some 1 by simp [wordA]) (by decide) (Ne.symm h2) he
    subst k; subst a
    rw [B_one_block n hn] at he
    simp [wordA] at he

private theorem mem_exchange {w z : List ℕ} {a b : ℕ}
    (h : z∈exchangeIntervals w a b) :
    intervalStart w a < intervalStart w b ∧ intervalStop w a ≤ intervalStart w b ∧
    w.take (intervalStart w a) ++ block w b ++
      (w.drop (intervalStop w a)).take (intervalStart w b-intervalStop w a) ++
      block w a ++ w.drop (intervalStop w b) = z := by
  by_cases hh : intervalStart w a < intervalStart w b ∧ intervalStop w a ≤ intervalStart w b
  · simp [exchangeIntervals,hh] at h
    exact ⟨hh.1,hh.2,by simpa [block,List.append_assoc] using h.symm⟩
  · simp [exchangeIntervals,hh] at h

private theorem exchange_head_change {w z : List ℕ} {a b p q : ℕ}
    (hb : b∈w) (hw : w.head?=some p) (hz : z.head?=some q) (hpq : p≠q)
    (he : w.take (intervalStart w a) ++ block w b ++
      (w.drop (intervalStop w a)).take (intervalStart w b-intervalStop w a) ++
      block w a ++ w.drop (intervalStop w b) = z) :
    a=p ∧ b=q := by
  have hh := congrArg List.head? he
  simp only [List.head?_append,List.head?_take,hw,block_head w b hb,hz] at hh
  by_cases hi : intervalStart w a=0
  · simp [hi] at hh
    exact ⟨label_of_start_zero hw hi,hh⟩
  · simp [hi] at hh
    exact False.elim (hpq hh)

private theorem no_exchange_A_B (n a b : ℕ) (hn : 5≤n) (hb : b∈wordA n) :
    wordB n ∉ exchangeIntervals (wordA n) a b := by
  intro h
  obtain ⟨hi,hj,he⟩ := mem_exchange h
  obtain ⟨ha1,hb2⟩ := exchange_head_change hb
    (show (wordA n).head?=some 1 by simp [wordA])
    (show (wordB n).head?=some 2 by simp [wordB]) (by decide) he
  subst a; subst b
  have hfull := (A_full_one n).2
  have hh := interval_bound (wordA n) 2 hb
  omega

private theorem no_exchange_B_A (n a b : ℕ) (hn : 5≤n) (hb : b∈wordB n) :
    wordA n ∉ exchangeIntervals (wordB n) a b := by
  intro h
  obtain ⟨hi,hj,he⟩ := mem_exchange h
  obtain ⟨ha2,hb1⟩ := exchange_head_change hb
    (show (wordB n).head?=some 2 by simp [wordB])
    (show (wordA n).head?=some 1 by simp [wordA]) (by decide) he
  subst a; subst b
  have hzero : intervalStart (wordB n) 2=0 := interval_of_head _ _ (by simp [wordB])
  rw [hzero,B_one_block n hn] at he
  simp [wordA] at he

/-- Neither directed literal natural raw move connects the two actual words. -/
theorem diameter_no_raw_move (n : ℕ) (hn : 5≤n) :
    wordB n ∉ rawMoves n (wordA n) ∧ wordA n ∉ rawMoves n (wordB n) := by
  constructor
  · intro h
    simp only [rawMoves,List.mem_append,List.mem_flatMap,List.mem_map] at h
    rcases h with (⟨a,ha,b,hb,he⟩ | ⟨a,ha,he⟩) | ⟨a,ha,b,hb,he⟩
    · exact no_swap_A_B n a b hn he
    · exact no_reloc_A_B n a hn (stirling_mem (wordA_stirling n hn) ha) he
    · exact no_exchange_A_B n a b hn (stirling_mem (wordA_stirling n hn) hb) he
  · intro h
    simp only [rawMoves,List.mem_append,List.mem_flatMap,List.mem_map] at h
    rcases h with (⟨a,ha,b,hb,he⟩ | ⟨a,ha,he⟩) | ⟨a,ha,b,hb,he⟩
    · exact no_swap_B_A n a b hn he
    · exact no_reloc_B_A n a hn (stirling_mem (wordB_stirling n hn) ha) he
    · exact no_exchange_B_A n a b hn (stirling_mem (wordB_stirling n hn) hb) he

end D5.S3.Combinatorics.Parking.StirlingAlphabetDiameterRigidity

namespace D5.S3.Combinatorics.Parking.StirlingAlphabetDiameterRigidity
open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum
open D5.S3.Combinatorics.Parking.StirlingOrbitSeed
open D5.S3.Combinatorics.Parking.StirlingAlphabetDiameter
open D5.S3.Combinatorics.Parking.StirlingAlphabetDiameterInverse

/-- The alphabet move is reversible, with the same diameter bound. -/
theorem alphabet_move_symm {K : ℕ} {u v : List ℕ} (h : AlphabetMove K u v) :
    AlphabetMove K v u := by
  obtain ⟨pre,x,y,post,hu,hv,hp,hd⟩ := h
  refine ⟨pre,y,x,post,hv,hu,hp.symm,?_⟩
  intro a ha b hb
  exact hd a (hp.mem_iff.mpr ha) b (hp.mem_iff.mpr hb)

/-- The exact six-position replacement attains the required alphabet diameter. -/
theorem diameter_move_attained (n : ℕ) (hn : 5≤n) :
    AlphabetMove (n-1) (wordA n) (wordB n) := by
  refine ⟨[],[1,2,2,3,n,n],[2,n,n,2,1,3],commonTail n,by rfl,by rfl,?_,?_⟩
  · apply List.perm_iff_count.mpr
    intro a
    simp only [List.count_cons,List.count_nil,beq_iff_eq]
    omega
  · intro a ha b hb
    simp at ha hb
    omega

/-- An edge joins two actual vertices of this displacement fibre by a natural
move (either directed orientation) or a contiguous multiset-preserving substitution. -/
def DiameterEdge (n K : ℕ) (u v : List ℕ) : Prop :=
  (IsStirling n u ∧ dis u=diameterDis n) ∧
  (IsStirling n v ∧ dis v=diameterDis n) ∧
  (v∈rawMoves n u ∨ u∈rawMoves n v ∨ AlphabetMove K u v)

/-- Every in-fibre edge is a loop under a strict alphabet diameter cap. -/
theorem diameter_edge_rigid (n K : ℕ) (hn : 5≤n) (hK : K+1<n)
    {u v : List ℕ} (h : DiameterEdge n K u v) : u=v := by
  obtain ⟨hu,hv,hm⟩ := h
  rcases (diameter_fibre_exact n hn u).mp hu with rfl|rfl <;>
    rcases (diameter_fibre_exact n hn v).mp hv with rfl|rfl
  · rfl
  · rcases hm with hm|hm|hm
    · exact False.elim ((diameter_no_raw_move n hn).1 hm)
    · exact False.elim ((diameter_no_raw_move n hn).2 hm)
    · have := word_move_diameter n K hn hm
      omega
  · rcases hm with hm|hm|hm
    · exact False.elim ((diameter_no_raw_move n hn).2 hm)
    · exact False.elim ((diameter_no_raw_move n hn).1 hm)
    · have := word_move_diameter n K hn (alphabet_move_symm hm)
      omega
  · rfl

/-- Every finite path of in-fibre moves is constant under the same diameter cap. -/
theorem diameter_path_rigid (n K : ℕ) (hn : 5≤n) (hK : K+1<n)
    {u v : List ℕ} (h : Relation.ReflTransGen (DiameterEdge n K) u v) : u=v := by
  induction h with
  | refl => rfl
  | tail h he ih => exact ih.trans (diameter_edge_rigid n K hn hK he)

/-- At every order above the cap, the displayed literal two-word fibre is
disconnected even with all capped alphabet substitutions and all three natural moves. -/
theorem every_capped_order_disconnected (n K : ℕ) (hn : 5≤n) (hK : K+1<n) :
    (IsStirling n (wordA n) ∧ dis (wordA n)=diameterDis n) ∧
    (IsStirling n (wordB n) ∧ dis (wordB n)=diameterDis n) ∧
    ¬ Relation.ReflTransGen (DiameterEdge n K) (wordA n) (wordB n) := by
  refine ⟨⟨wordA_stirling n hn,wordA_dis n hn⟩,⟨wordB_stirling n hn,wordB_dis n hn⟩,?_⟩
  intro hp
  have he := diameter_path_rigid n K hn hK hp
  simp [wordA,wordB] at he

end D5.S3.Combinatorics.Parking.StirlingAlphabetDiameterRigidity
