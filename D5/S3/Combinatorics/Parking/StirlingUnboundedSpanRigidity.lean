/- GID: D5/S3/Combinatorics/Parking/StirlingUnboundedSpanRigidity
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Parking/StirlingUnboundedSpanRigidity
   mirror-E: none(waiver:exact-displacement-fibre)
   anchors: []
   utility: none
   digest: Exact natural move rigidity and impossibility of uniform local span in actual Stirling displacement fibres. -/
import D5.S3.Combinatorics.Parking.StirlingUnboundedSpanInverse

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Parking.StirlingUnboundedSpanRigidity
open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum
open D5.S3.Combinatorics.Parking.StirlingOrbitSeed
open D5.S3.Combinatorics.Parking.StirlingUnboundedSpanFamily
open D5.S3.Combinatorics.Parking.StirlingUnboundedSpanInverse

private def AdjacentAll (w : List ℕ) : Prop :=
  ∀ a∈w, ∃ pre post, w=pre++[a,a]++post ∧ a∉pre ∧ a∉post

private theorem pairs_adjacent (p k : ℕ) (hp : k≤p) : AdjacentAll (pairs p k) := by
  induction k generalizing p with
  | zero => simp [AdjacentAll,pairs]
  | succ k ih =>
    intro a ha
    simp only [pairs,List.mem_cons] at ha
    rcases ha with rfl|rfl|ha
    · refine ⟨[],pairs (a-1) k,rfl,by simp,?_⟩
      intro hh
      have := (pairs_mem (a-1) k a (by omega)).mp hh
      omega
    · refine ⟨[],pairs (a-1) k,rfl,by simp,?_⟩
      intro hh
      have := (pairs_mem (a-1) k a (by omega)).mp hh
      omega
    · obtain ⟨pre,post,he,hpre,hpost⟩ := ih (p-1) (by omega) a ha
      have hne : a≠p := by
        have := (pairs_mem (p-1) k a (by omega)).mp ha
        omega
      refine ⟨p::p::pre,post,?_,?_,hpost⟩
      · simp [pairs,he]
      · simp [hne,hpre]

private theorem adjacent_append {u v : List ℕ} (hu : AdjacentAll u) (hv : AdjacentAll v)
    (hdis : ∀ a∈u,a∉v) : AdjacentAll (u++v) := by
  intro a ha
  rcases List.mem_append.mp ha with ha|ha
  · obtain ⟨pre,post,he,hpre,hpost⟩ := hu a ha
    exact ⟨pre,post++v,by simp [he,List.append_assoc],hpre,by simp [hpost,hdis a ha]⟩
  · obtain ⟨pre,post,he,hpre,hpost⟩ := hv a ha
    have hnot : a∉u := fun h => hdis a h ha
    exact ⟨u++pre,post,by simp [he,List.append_assoc],by simp [hnot,hpre],hpost⟩

private theorem pair_disjoint (p q m : ℕ)
    (hp : m≤p) (hq : m≤q) (h : p<q-m+1 ∨ q<p-m+1) :
    ∀ a∈pairs p m,a∉pairs q m := by
  intro a ha hb
  have := (pairs_mem p m a hp).mp ha
  have := (pairs_mem q m a hq).mp hb
  omega

private theorem A_adjacent (m : ℕ) : AdjacentAll (wordA m) := by
  unfold wordA
  apply adjacent_append
  · exact adjacent_append (pairs_adjacent (3*m) m (by omega)) (pairs_adjacent m m le_rfl)
      (pair_disjoint _ _ _ (by omega) le_rfl (by omega))
  · exact pairs_adjacent (2*m) m (by omega)
  · intro a ha hb
    rcases List.mem_append.mp ha with ha|ha
    · exact pair_disjoint _ _ _ (by omega) (by omega) (by omega) a ha hb
    · exact pair_disjoint _ _ _ le_rfl (by omega) (by omega) a ha hb

private theorem B_adjacent (m : ℕ) : AdjacentAll (wordB m) := by
  unfold wordB
  apply adjacent_append
  · exact adjacent_append (pairs_adjacent m m le_rfl) (pairs_adjacent (3*m) m (by omega))
      (pair_disjoint _ _ _ le_rfl (by omega) (by omega))
  · exact pairs_adjacent (2*m) m (by omega)
  · intro a ha hb
    rcases List.mem_append.mp ha with ha|ha
    · exact pair_disjoint _ _ _ le_rfl (by omega) (by omega) a ha hb
    · exact pair_disjoint _ _ _ (by omega) (by omega) (by omega) a ha hb

private def block (w : List ℕ) (a : ℕ) : List ℕ :=
  (w.drop (intervalStart w a)).take (intervalStop w a-intervalStart w a)
private def rest (w : List ℕ) (a : ℕ) : List ℕ :=
  w.take (intervalStart w a) ++ w.drop (intervalStop w a)

private theorem interval_adjacent (w : List ℕ) (a : ℕ) (ha : a∈w) (h : AdjacentAll w) :
    ∃ pre post, w=pre++[a,a]++post ∧
      intervalStart w a=pre.length ∧ intervalStop w a=pre.length+2 ∧
      block w a=[a,a] ∧ rest w a=pre++post := by
  obtain ⟨pre,post,he,hpre,hpost⟩ := h a ha
  have hi : intervalStart w a=pre.length := by
    unfold intervalStart
    rw [he,List.append_assoc,List.idxOf_append,ite_eq_right hpre]
    simp
  have hj : intervalStop w a=pre.length+2 := by
    unfold intervalStop
    rw [he,List.reverse_append,List.reverse_append,List.idxOf_append]
    have hnot : a∉post.reverse := by simpa using hpost
    rw [ite_eq_right hnot]
    simp
    omega
  refine ⟨pre,post,he,hi,hj,?_,?_⟩
  · unfold block
    rw [hi,hj,he,List.append_assoc,List.drop_left]
    simp
  · unfold rest
    rw [hi,hj,he,List.append_assoc,List.take_left]
    rw [← List.drop_drop,List.drop_left]
    simp

private def ham (u v : List ℕ) : ℕ := (List.zipWith (fun a b => a != b) u v).count true

private theorem ham_symm (u v : List ℕ) : ham u v=ham v u := by
  unfold ham
  induction u generalizing v with
  | nil => simp
  | cons a us ih =>
    cases v with
    | nil => simp
    | cons b vs =>
      simp only [List.zipWith_cons_cons,List.count_cons,ih]
      congr 2
      simp [ne_comm]

private theorem ham_self (u : List ℕ) : ham u u=0 := by
  induction u with
  | nil => rfl
  | cons a us ih => simp [ham] at ih ⊢; exact ih

private theorem ham_le (u v : List ℕ) : ham u v≤u.length := by
  unfold ham
  have h := List.count_le_length (a:=true) (l:=List.zipWith (fun a b => a != b) u v)
  rw [List.length_zipWith] at h
  omega

private theorem ham_append {u v u' v' : List ℕ} (h : u.length=v.length) :
    ham (u++u') (v++v')=ham u v+ham u' v' := by
  unfold ham
  rw [List.zipWith_append h,List.count_append]

private theorem ham_swap (w : List ℕ) (a b : ℕ) :
    ham w (swapLabels a b w) ≤ w.count a+w.count b := by
  induction w with
  | nil => simp [ham,swapLabels]
  | cons p ps ih =>
    change ham (p::ps) ((if p=a then b else if p=b then a else p)::swapLabels a b ps) ≤ _
    unfold ham at *
    simp only [List.zipWith_cons_cons,List.count_cons,beq_iff_eq]
    by_cases ha : p=a <;> by_cases hb : p=b <;> simp [ha,hb] at * <;> (try split_ifs at *) <;> omega

end D5.S3.Combinatorics.Parking.StirlingUnboundedSpanRigidity

namespace D5.S3.Combinatorics.Parking.StirlingUnboundedSpanRigidity
open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum
open D5.S3.Combinatorics.Parking.StirlingOrbitSeed
open D5.S3.Combinatorics.Parking.StirlingUnboundedSpanFamily
open D5.S3.Combinatorics.Parking.StirlingUnboundedSpanInverse

private theorem no_relocation_heads (p q p' q' a : ℕ) (u v : List ℕ)
    (hp : p≠p') (hq : q≠p') (hpq : p≠q')
    (ha : a∈p::p::q::q::u) (hAdj : AdjacentAll (p::p::q::q::u)) :
    p'::p'::q'::q'::v ∉ relocateInterval (p::p::q::q::u) a := by
  intro h
  let w := p::p::q::q::u
  let z := p'::p'::q'::q'::v
  change z∈(List.range ((rest w a).length+1)).map
    (fun k => (rest w a).take k ++ block w a ++ (rest w a).drop k) at h
  obtain ⟨k,_,hk⟩ := List.mem_map.mp h
  obtain ⟨pre,post,he,_,_,hb,hr⟩ := interval_adjacent w a ha hAdj
  rw [hb,hr] at hk
  cases pre with
  | nil =>
    simp only [w,List.nil_append,List.cons_append,List.cons.injEq] at he
    have he' : a=p := he.1.symm
    have hePost : post=q::q::u := he.2.2.symm
    subst a; subst post
    cases k with
    | zero => simp [z,hp] at hk
    | succ k => simp [z,hq] at hk
  | cons x xs =>
    have hx : x=p := by
      have hh := congrArg List.head? he
      simpa [w] using hh.symm
    subst x
    cases k with
    | zero => simp [z,hpq] at hk
    | succ k => simp [z,hp] at hk

private theorem split_drop (w : List ℕ) (i j : ℕ) (hij : i≤j) :
    w.drop i=(w.drop i).take (j-i)++w.drop j := by
  have h := List.take_append_drop (j-i) (w.drop i)
  rw [List.drop_drop,show i+(j-i)=j by omega] at h
  exact h.symm

/-- Exchanging two disjoint adjacent pairs changes at most four positions. -/
private theorem exchange_ham_le {w z : List ℕ} {a b : ℕ} (ha : a∈w) (hb : b∈w)
    (hAdj : AdjacentAll w) (hm : z∈exchangeIntervals w a b) : ham w z≤4 := by
  let i := intervalStart w a
  let j := intervalStop w a
  let k := intervalStart w b
  let l := intervalStop w b
  by_cases hvalid : i<k ∧ j≤k
  · have he : z = w.take i ++ block w b ++ (w.drop j).take (k-j) ++ block w a ++ w.drop l := by
      change z∈(if i<k ∧ j≤k then [w.take i++block w b++(w.drop j).take (k-j)++block w a++w.drop l] else []) at hm
      simpa [hvalid] using hm
    obtain ⟨preA,postA,hwa,hi,hj,hblockA,hrestA⟩ := interval_adjacent w a ha hAdj
    obtain ⟨preB,postB,hwb,hk,hl,hblockB,hrestB⟩ := interval_adjacent w b hb hAdj
    have hij : i≤j := by dsimp [i,j]; omega
    have hkl : k≤l := by dsimp [k,l]; omega
    have hw : w=w.take i++block w a++(w.drop j).take (k-j)++block w b++w.drop l := by
      calc
        w=w.take i++w.drop i := (List.take_append_drop i w).symm
        _=w.take i++((w.drop i).take (j-i)++w.drop j) := by rw [← split_drop w i j hij]
        _=w.take i++((w.drop i).take (j-i)++((w.drop j).take (k-j)++w.drop k)) := by rw [← split_drop w j k hvalid.2]
        _=w.take i++((w.drop i).take (j-i)++((w.drop j).take (k-j)++((w.drop k).take (l-k)++w.drop l))) := by rw [← split_drop w k l hkl]
        _=_ := by simp [block,i,j,k,l,List.append_assoc]
    rw [hblockA,hblockB] at he hw
    have hHam : ham w z =
        ham (w.take i++[a,a]++(w.drop j).take (k-j)++[b,b]++w.drop l)
            (w.take i++[b,b]++(w.drop j).take (k-j)++[a,a]++w.drop l) :=
      congrArg₂ ham hw he
    rw [hHam]
    simp only [List.append_assoc]
    rw [ham_append rfl,ham_self,ham_append (by rfl),ham_append rfl,ham_self,
      ham_append (by rfl),ham_self]
    have h1 := ham_le [a,a] [b,b]
    have h2 := ham_le [b,b] [a,a]
    simp at h1 h2
    omega
  · change z∈(if i<k ∧ j≤k then _ else []) at hm
    simp [hvalid] at hm

private theorem pairs_front (p m : ℕ) (hm : 2≤m) :
    ∃ t, pairs p m=p::p::(p-1)::(p-1)::t := by
  have he : m=(m-2)+1+1 := by omega
  refine ⟨pairs (p-1-1) (m-2),?_⟩
  conv_lhs => rw [he]
  rfl

private theorem A_front (m : ℕ) (hm : 2≤m) :
    ∃ t, wordA m=(3*m)::(3*m)::(3*m-1)::(3*m-1)::t := by
  obtain ⟨t,he⟩ := pairs_front (3*m) m hm
  exact ⟨t++pairs m m++pairs (2*m) m,by simp [wordA,he]⟩

private theorem B_front (m : ℕ) (hm : 2≤m) :
    ∃ t, wordB m=m::m::(m-1)::(m-1)::t := by
  obtain ⟨t,he⟩ := pairs_front m m hm
  exact ⟨t++pairs (3*m) m++pairs (2*m) m,by simp [wordB,he]⟩

private theorem stirling_mem {n : ℕ} {w : List ℕ} (h : IsStirling n w)
    {a : ℕ} (ha : a∈List.range' 1 n) : a∈w := by
  obtain ⟨i,hi,he⟩ := List.mem_range'.mp ha
  have hc := h.2.1 a
  rw [ite_eq_left (by omega : 1≤a ∧ a≤n)] at hc
  exact List.count_pos_iff.mp (by omega)

private theorem no_raw_general (m : ℕ) (hm : 2≤m)
    (w z : List ℕ) (hw : IsStirling (3*m) w) (hAdj : AdjacentAll w)
    (hHam : ham w z=4*m)
    (hrel : ∀ a∈w,z∉relocateInterval w a) : z∉rawMoves (3*m) w := by
  intro h
  simp only [rawMoves,List.mem_append,List.mem_flatMap,List.mem_map] at h
  rcases h with (⟨a,ha,b,hb,he⟩ | ⟨a,ha,he⟩) | ⟨a,ha,b,hb,he⟩
  · have hh := ham_swap w a b
    rw [he,hHam,hw.2.1 a,hw.2.1 b] at hh
    split_ifs at hh <;> omega
  · exact hrel a (stirling_mem hw ha) he
  · have hh := exchange_ham_le (stirling_mem hw ha) (stirling_mem hw hb) hAdj he
    omega

/-- No directed natural raw move joins the two displayed actual words. -/
theorem no_natural_cross (m : ℕ) (hm : 2≤m) :
    wordB m∉rawMoves (3*m) (wordA m) ∧ wordA m∉rawMoves (3*m) (wordB m) := by
  obtain ⟨u,hu⟩ := A_front m hm
  obtain ⟨v,hv⟩ := B_front m hm
  have hAB : ham (wordA m) (wordB m)=4*m := word_hamming m hm
  have hBA : ham (wordB m) (wordA m)=4*m := by rw [ham_symm,hAB]
  constructor
  · apply no_raw_general m hm _ _ (wordA_stirling m hm) (A_adjacent m) hAB
    intro a ha
    have hAdj := A_adjacent m
    rw [hu,hv] at *
    exact no_relocation_heads (3*m) (3*m-1) m (m-1) a u v (by omega) (by omega) (by omega) ha hAdj
  · apply no_raw_general m hm _ _ (wordB_stirling m hm) (B_adjacent m) hBA
    intro a ha
    have hAdj := B_adjacent m
    rw [hu,hv] at *
    exact no_relocation_heads m (m-1) (3*m) (3*m-1) a v u (by omega) (by omega) (by omega) ha hAdj

end D5.S3.Combinatorics.Parking.StirlingUnboundedSpanRigidity

namespace D5.S3.Combinatorics.Parking.StirlingUnboundedSpanRigidity
open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum
open D5.S3.Combinatorics.Parking.StirlingOrbitSeed
open D5.S3.Combinatorics.Parking.StirlingUnboundedSpanFamily
open D5.S3.Combinatorics.Parking.StirlingUnboundedSpanInverse

/-- A fibre edge allows either orientation of a natural generator or any change
of at most K positions, a class even larger than a capped contiguous substitution. -/
def SpanEdge (m K : ℕ) (u v : List ℕ) : Prop :=
  (IsStirling (3*m) u ∧ dis u=spanDis m) ∧
  (IsStirling (3*m) v ∧ dis v=spanDis m) ∧
  (v∈rawMoves (3*m) u ∨ u∈rawMoves (3*m) v ∨
    (List.zipWith (fun a b => a != b) u v).count true≤K)

/-- Every natural or bounded-position edge in the exact fibre is a loop for K<4m. -/
theorem span_edge_rigid (m K : ℕ) (hm : 2≤m) (hK : K<4*m)
    {u v : List ℕ} (h : SpanEdge m K u v) : u=v := by
  obtain ⟨hu,hv,he⟩ := h
  rcases (span_fibre_exact m hm u).mp hu with rfl|rfl <;>
    rcases (span_fibre_exact m hm v).mp hv with rfl|rfl
  · rfl
  · rcases he with he|he|he
    · exact False.elim ((no_natural_cross m hm).1 he)
    · exact False.elim ((no_natural_cross m hm).2 he)
    · rw [word_hamming m hm] at he
      omega
  · rcases he with he|he|he
    · exact False.elim ((no_natural_cross m hm).2 he)
    · exact False.elim ((no_natural_cross m hm).1 he)
    · change ham (wordB m) (wordA m)≤K at he
      rw [ham_symm] at he
      change (List.zipWith (fun a b => a != b) (wordA m) (wordB m)).count true≤K at he
      rw [word_hamming m hm] at he
      omega
  · rfl

/-- Every finite path in this fibre under the expanded bounded-position move
class is constant. -/
theorem span_path_rigid (m K : ℕ) (hm : 2≤m) (hK : K<4*m)
    {u v : List ℕ} (h : Relation.ReflTransGen (SpanEdge m K) u v) : u=v := by
  induction h with
  | refl => rfl
  | tail h he ih => exact ih.trans (span_edge_rigid m K hm hK he)

/-- Every contiguous capped substitution is included in the larger position-cap graph. -/
theorem span_move_edge (m K : ℕ) {u v : List ℕ}
    (hu : IsStirling (3*m) u ∧ dis u=spanDis m)
    (hv : IsStirling (3*m) v ∧ dis v=spanDis m)
    (h : SpanMove K u v) : SpanEdge m K u v :=
  ⟨hu,hv,Or.inr (Or.inr (span_hamming_bound h))⟩

/-- Exact infinite family of disconnected actual fibres for every strict
bounded-position cap, even with the three natural move families added. -/
theorem every_span_cap_disconnected (m K : ℕ) (hm : 2≤m) (hK : K<4*m) :
    (IsStirling (3*m) (wordA m) ∧ dis (wordA m)=spanDis m) ∧
    (IsStirling (3*m) (wordB m) ∧ dis (wordB m)=spanDis m) ∧
    ¬ Relation.ReflTransGen (SpanEdge m K) (wordA m) (wordB m) := by
  refine ⟨⟨wordA_stirling m hm,wordA_dis m hm⟩,⟨wordB_stirling m hm,wordB_dis m hm⟩,?_⟩
  intro h
  have he := span_path_rigid m K hm hK h
  have hh := word_hamming m hm
  rw [he] at hh
  change ham (wordB m) (wordB m)=4*m at hh
  rw [ham_self] at hh
  omega

/-- No fixed position cap can generate all actual Stirling displacement fibres. -/
theorem no_uniform_span_cap (K : ℕ) :
    ∃ m, 2≤m ∧ K<4*m ∧
      (IsStirling (3*m) (wordA m) ∧ dis (wordA m)=spanDis m) ∧
      (IsStirling (3*m) (wordB m) ∧ dis (wordB m)=spanDis m) ∧
      ¬ Relation.ReflTransGen (SpanEdge m K) (wordA m) (wordB m) := by
  refine ⟨K+2,by omega,by omega,?_⟩
  exact every_span_cap_disconnected (K+2) K (by omega) (by omega)

end D5.S3.Combinatorics.Parking.StirlingUnboundedSpanRigidity
