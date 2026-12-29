/- GID: D5/S3/Combinatorics/Parking/StirlingAlphabetDiameterInverse
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Parking/StirlingAlphabetDiameterInverse
   mirror-E: none(waiver:exact-displacement-fibre)
   anchors: []
   utility: none
   digest: Exact all-order inverse for growing-alphabet two-word Stirling displacement fibres. -/
import D5.S3.Combinatorics.Parking.StirlingAlphabetDiameter

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Parking.StirlingAlphabetDiameterInverse
open D5.S3.Combinatorics.Parking.StirlingAlphabetDiameter
open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum

open D5.S3.Combinatorics.Parking.StirlingOrbitSeed

private theorem firstFree_exact (occ : List ℕ) (p s : ℕ)
    (hps : p ≤ s) (hfree : s ∉ occ)
    (hcover : ∀ j, p ≤ j → j < s → j ∈ occ) :
    firstFree occ p = s := by
  obtain ⟨hl,hf,hs⟩ := firstFree_least occ p
  apply le_antisymm
  · by_contra! hh
    exact hfree (hs s hps hh)
  · by_contra! hh
    exact hf (hcover _ hl hh)

private theorem bounded_pref {n : ℕ} {w : List ℕ}
    (h : IsStirling n w) (p : ℕ) (hp : p∈w) : 1≤p ∧ p≤n := by
  have hc : 0 < w.count p := List.count_pos_iff.mpr hp
  rw [h.2.1 p] at hc
  by_contra hh
  simp [hh] at hc

private theorem wordA_split (n : ℕ) (hn : 5≤n) :
    wordA n =
      ([1,2,2,3,n,n] ++ List.range' 4 (n-5)) ++
      ((n-1)::(n-1)::((List.range' 4 (n-5)).reverse ++ [3,1])) := by
  unfold wordA commonTail
  have hlen : n-4=(n-5)+1 := by omega
  rw [hlen,List.range'_concat]
  have hlast : 4+1*(n-5)=n-1 := by omega
  rw [hlast]
  simp [List.reverse_append,List.append_assoc]

def isBridge (n a : ℕ) : Bool := a != 2 && a != n

private theorem bridge_mem_suffix (n a : ℕ) (hn : 5≤n)
    (ha : a=1 ∨ 3≤a ∧ a≤n-2) :
    a ∈ (n-1)::(n-1)::((List.range' 4 (n-5)).reverse++[3,1]) := by
  simp only [List.mem_cons,List.mem_append,List.mem_reverse,List.not_mem_nil,or_false]
  rcases ha with rfl | ha
  · simp
  · by_cases h3 : a=3
    · simp [h3]
    · have : a∈List.range' 4 (n-5) := by
        apply List.mem_range'.mpr
        exact ⟨a-4,by omega,by omega⟩
      tauto

private theorem range_sorted (s k : ℕ) : List.Pairwise (· < ·) (List.range' s k) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ,List.pairwise_cons]
    refine ⟨?_,ih _⟩
    intro a ha
    obtain ⟨i,hi,he⟩ := List.mem_range'.mp ha
    simp at he
    omega

/-- Removing the two wholly closed pairs leaves precisely the ascending bridge chain. -/
theorem diameter_bridge_projection (n : ℕ) (w : List ℕ)
    (hn : 5≤n) (hw : IsStirling n w) (hd : dis w=diameterDis n) :
    (w.take (n+1)).filter (isBridge n) = [1,3] ++ List.range' 4 (n-5) := by
  let u := w.take (n+1)
  let v := w.drop (n+1)
  let r := u.filter (isBridge n)
  let c : List ℕ := [1,3] ++ List.range' 4 (n-5)
  have hsplit : u++v=w := List.take_append_drop _ _
  have hv := diameter_forced_suffix n w hn hw hd
  have hp : u.Perm ([1,2,2,3,n,n] ++ List.range' 4 (n-5)) :=
    List.perm_iff_count.mpr (diameter_prefix_count n w hn hw hd)
  have hfilter : ([1,2,2,3,n,n] ++ List.range' 4 (n-5)).filter (isBridge n) = c := by
    have hR : (List.range' 4 (n-5)).filter (isBridge n) = List.range' 4 (n-5) := by
      apply List.filter_eq_self.mpr
      intro a ha
      obtain ⟨i,hi,he⟩ := List.mem_range'.mp ha
      simp at he
      simp [isBridge]
      omega
    rw [List.filter_append,hR]
    simp [isBridge,c,List.filter_cons,show 1≠n by omega,show 3≠n by omega]
  have hperm : r.Perm c := by
    have h := hp.filter (isBridge n)
    rw [hfilter] at h
    exact h
  have hr : ∀ a∈r,a∈v := by
    intro a ha
    have hb : a∈c := hperm.mem_iff.mp ha
    change a∈[1,3]++List.range' 4 (n-5) at hb
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hb
    change a∈w.drop (n+1)
    rw [hv]
    apply bridge_mem_suffix n a hn
    rcases hb with (rfl | rfl) | h
    · simp
    · omega
    · obtain ⟨i,hi,he⟩ := List.mem_range'.mp h
      simp at he
      omega
  have hrs : List.Pairwise (· < ·) r := by
    apply bridge_tail_sorted n (u:=u) (v:=v)
    · simpa [hsplit] using hw
    · exact List.filter_sublist
    · exact hr
  have hcs : List.Pairwise (· < ·) c := by
    dsimp [c]
    simp only [List.cons_append,List.pairwise_cons]
    refine ⟨?_,?_,range_sorted 4 (n-5)⟩
    · intro a ha
      simp only [List.mem_cons] at ha
      rcases ha with rfl | h
      · decide
      · obtain ⟨i,hi,he⟩ := List.mem_range'.mp h
        simp at he
        omega
    · intro a ha
      obtain ⟨i,hi,he⟩ := List.mem_range'.mp ha
      simp at he
      omega
  exact hperm.eq_of_pairwise (fun a b _ _ h1 h2 => by omega) hrs hcs

end D5.S3.Combinatorics.Parking.StirlingAlphabetDiameterInverse

namespace D5.S3.Combinatorics.Parking.StirlingAlphabetDiameterInverse
open D5.S3.Combinatorics.Parking.StirlingAlphabetDiameter
open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum
open D5.S3.Combinatorics.Parking.StirlingOrbitSeed

private theorem noBad_sublist {u v : List ℕ} (h : NoBad v) (hs : u.Sublist v) :
    NoBad u := fun a b hab hsub => h a b hab (hsub.trans hs)

private theorem noBad_tail {x : ℕ} {r : List ℕ} (h : NoBad (x::r)) : NoBad r :=
  noBad_sublist h ((List.Sublist.refl r).cons x)

private theorem head_bridge_cases (n x b : ℕ) (r t : List ℕ)
    (h : (x::r).filter (isBridge n) = b::t) : x=2 ∨ x=n ∨ x=b := by
  by_cases h2 : x=2
  · exact Or.inl h2
  by_cases hn : x=n
  · exact Or.inr (Or.inl hn)
  right; right
  simpa [List.filter_cons,isBridge,h2,hn] using congrArg List.head? h

private theorem max_head_pair (n : ℕ) (r : List ℕ)
    (hb : ∀ x∈r,x≤n) (h : NoBad (n::r)) (hm : n∈r) :
    ∃ t, r=n::t := by
  cases r with
  | nil => simp at hm
  | cons a t =>
    by_cases he : a=n
    · subst a; exact ⟨t,rfl⟩
    · have hmem : n∈t := by simpa [he,Ne.symm he] using hm
      have hsub := (List.singleton_sublist.mpr hmem).cons_cons a |>.cons_cons n
      exact False.elim (h n a (hb a (by simp)) hsub)

private theorem two_head_next (n : ℕ) (r v : List ℕ)
    (h : NoBad (2::r))
    (hp : List.Pairwise (fun a b => a∈v → a<b) r)
    (hm : 2∈r)
    (hb : ∀ x∈r,x≠2 → x≠n → x∈v) :
    ∃ a t, r=a::t ∧ (a=2∨a=n) := by
  cases r with
  | nil => simp at hm
  | cons a t =>
    refine ⟨a,t,rfl,?_⟩
    by_contra! he
    have hmem : 2∈t := by simpa [he.1,Ne.symm he.1] using hm
    have hlt : a<2 := (List.pairwise_cons.mp hp).1 2 hmem (hb a (by simp) he.1 he.2)
    exact h 2 a (by omega) ((List.singleton_sublist.mpr hmem).cons_cons a |>.cons_cons 2)

private theorem prefix_bridge_rest (n : ℕ) (r : List ℕ) (b : ℕ) (t : List ℕ)
    (h : r.filter (isBridge n) = b::t) :
    ∃ x xs, r=x::xs ∧ (x=2∨x=n∨x=b) := by
  cases r with
  | nil => simp at h
  | cons x xs => exact ⟨x,xs,rfl,head_bridge_cases n x b xs t h⟩

private theorem not_mem_count_zero {a : ℕ} {r : List ℕ} (h : r.count a=0) :
    a∉r := List.count_eq_zero.mp h

private theorem filter_all_bridges (n : ℕ) (r : List ℕ)
    (h2 : r.count 2=0) (hn : r.count n=0) : r.filter (isBridge n)=r := by
  apply List.filter_eq_self.mpr
  intro a ha
  have h2' : a≠2 := by intro he; subst a; exact (not_mem_count_zero h2) ha
  have hn' : a≠n := by intro he; subst a; exact (not_mem_count_zero hn) ha
  simp [isBridge,h2',hn']

end D5.S3.Combinatorics.Parking.StirlingAlphabetDiameterInverse

namespace D5.S3.Combinatorics.Parking.StirlingAlphabetDiameterInverse
open D5.S3.Combinatorics.Parking.StirlingAlphabetDiameter
open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum
open D5.S3.Combinatorics.Parking.StirlingOrbitSeed

private theorem firstFree_here (occ : List ℕ) (p : ℕ) (h : p∉occ) : firstFree occ p=p :=
  firstFree_exact occ p p le_rfl h (by omega)

private theorem firstFree_twice (occ : List ℕ) (p : ℕ)
    (h : p∈occ) (h' : p+1∉occ) : firstFree occ p=p+1 :=
  firstFree_exact occ p (p+1) (by omega) h' (by
    intro j hj hj'
    have : j=p := by omega
    simpa [this] using h)

private theorem prefix_head_dis_classification (n : ℕ) (hn : 5≤n)
    (u v ds : List ℕ)
    (hNo : NoBad u)
    (hRec : List.Pairwise (fun a b => a∈v → a<b) u)
    (hBound : ∀ a∈u, a≤n)
    (hBridge : ∀ a∈u,a≠2 → a≠n → a∈v)
    (hc2 : u.count 2=2) (hcn : u.count n=2)
    (hf : u.filter (isBridge n)=[1,3]++List.range' 4 (n-5))
    (hd : disAux u []=[0,0,1,1,0,1]++ds) :
    u=[1,2,2,3,n,n]++List.range' 4 (n-5) ∨
      u=[2,n,n,2,1,3]++List.range' 4 (n-5) := by
  have hn2 : n≠2 := by omega
  have h2n : 2≠n := by omega
  have hA1 : firstFree [] 1 = 1 := by decide
  have hA2 : firstFree [1] 2 = 2 := by decide
  have hA3 : firstFree [2,1] 2 = 3 := by decide
  have hA4 : firstFree [3,2,1] 3 = 4 := by decide
  have hA5 : firstFree [4,3,2,1] 4 = 5 := by decide
  have hB1 : firstFree [] 2 = 2 := by decide
  have hB2 : firstFree [2] 2 = 3 := by decide
  obtain ⟨a,r,rfl,ha⟩ := prefix_bridge_rest n u 1 (3::List.range' 4 (n-5)) hf
  rcases ha with ha | ha | ha <;> subst a
  · -- First label 2.
    have hc2r : r.count 2=1 := by
      simp [List.count_cons] at hc2
      omega
    have h2mem : 2∈r := List.count_pos_iff.mp (by omega)
    obtain ⟨b,t,rfl,hb⟩ := two_head_next n r v hNo hRec.tail h2mem (by
      intro x hx h2 hxN
      exact hBridge x (by simp [hx]) h2 hxN)
    rcases hb with hb | hb <;> subst b
    · simp [disAux,hA1,hA2,hA3,hA4,hA5,hB1,hB2] at hd
    · -- 2,n; n must have adjacent second occurrence.
      have hcnt : t.count n=1 := by
        simp [List.count_cons,h2n] at hcn
        omega
      obtain ⟨q,rfl⟩ := max_head_pair n t (by
        intro x hx
        exact hBound x (by simp [hx])) (noBad_tail hNo)
        (List.count_pos_iff.mp (by omega))
      have hfq : q.filter (isBridge n)=1::3::List.range' 4 (n-5) := by
        simpa [isBridge,List.filter_cons,h2n] using hf
      have hc2q : q.count 2=1 := by
        simp [List.count_cons,hn2] at hc2
        omega
      have hcnq : q.count n=0 := by
        simp [List.count_cons,h2n] at hcn
        omega
      obtain ⟨c,z,rfl,hc⟩ := prefix_bridge_rest n q 1 (3::List.range' 4 (n-5)) hfq
      rcases hc with hc | hc | hc <;> subst c
      · right
        have hc2z : z.count 2=0 := by
          simp [List.count_cons] at hc2q
          omega
        have hcnz : z.count n=0 := by
          simp [List.count_cons,h2n] at hcnq
          omega
        have hfz : z.filter (isBridge n)=1::3::List.range' 4 (n-5) := by
          simpa [List.filter_cons,isBridge,h2n] using hfq
        rw [filter_all_bridges n z hc2z hcnz] at hfz
        simp [hfz]
      · simp [List.count_cons] at hcnq
      · have hm : 2∈z := List.count_pos_iff.mp (by
          simp [List.count_cons] at hc2q
          omega)
        have hs := (List.singleton_sublist.mpr hm).cons_cons 1 |>.cons  n |>.cons n |>.cons_cons 2
        exact False.elim (hNo 2 1 (by decide) hs)
  · -- First label n: adjacency contradicts the second zero.
    have hcnt : r.count n=1 := by
      simp [List.count_cons] at hcn
      omega
    obtain ⟨t,rfl⟩ := max_head_pair n r (by
      intro x hx
      exact hBound x (by simp [hx])) hNo (List.count_pos_iff.mp (by omega))
    have h0 : firstFree [] n=n := firstFree_here _ _ (by simp)
    have h1 : firstFree [n] n=n+1 := firstFree_twice _ _ (by simp) (by simp)
    simp [disAux,h0,h1] at hd
  · -- First label 1.
    have hf' : r.filter (isBridge n)=3::List.range' 4 (n-5) := by
      simpa [List.filter_cons,isBridge,show 1≠n by omega] using hf
    obtain ⟨b,t,rfl,hb⟩ := prefix_bridge_rest n r 3 (List.range' 4 (n-5)) hf'
    rcases hb with hb | hb | hb <;> subst b
    · -- 1,2; next is 2 or n.
      have h2t : t.count 2=1 := by
        simp [List.count_cons] at hc2
        omega
      obtain ⟨c,q,rfl,hc⟩ := two_head_next n t v (noBad_tail hNo)
        hRec.tail.tail (List.count_pos_iff.mp (by omega)) (by
          intro x hx h2 hxN
          exact hBridge x (by simp [hx]) h2 hxN)
      rcases hc with hc | hc <;> subst c
      · -- 1,2,2. Fourth must be 3, not n.
        have hc2q : q.count 2=0 := by
          simp [List.count_cons] at hc2
          omega
        have hfq : q.filter (isBridge n)=3::List.range' 4 (n-5) := by
          simpa [List.filter_cons,isBridge,h2n] using hf'
        obtain ⟨d,z,rfl,hd'⟩ := prefix_bridge_rest n q 3 (List.range' 4 (n-5)) hfq
        rcases hd' with he | he | he <;> subst d
        · simp [List.count_cons] at hc2q
        · have hN : firstFree [3,2,1] n=n :=
            firstFree_here _ _ (by simp; omega)
          simp [disAux,hA1,hA2,hA3,hA4,hN] at hd
        · -- 1,2,2,3. Fifth must be n.
          have hc2z : z.count 2=0 := by
            simp [List.count_cons] at hc2q
            omega
          have hcnz : z.count n=2 := by
            simpa [List.count_cons,show 1≠n by omega,h2n,show 3≠n by omega] using hcn
          have hfz : z.filter (isBridge n)=List.range' 4 (n-5) := by
            simpa [List.filter_cons,isBridge,show 3≠n by omega] using hfq
          cases z with
          | nil => simp at hcnz
          | cons e y =>
            by_cases hen : e=n
            · subst e
              have hny : y.count n=1 := by
                simp [List.count_cons] at hcnz
                omega
              obtain ⟨l,rfl⟩ := max_head_pair n y (by
                intro x hx
                exact hBound x (by simp [hx]))
                (noBad_tail (noBad_tail (noBad_tail (noBad_tail hNo))))
                (List.count_pos_iff.mp (by omega))
              have h2l : l.count 2=0 := by
                simp [List.count_cons,hn2] at hc2z
                omega
              have hnl : l.count n=0 := by
                simp [List.count_cons] at hcnz
                omega
              have hfl : l.filter (isBridge n)=List.range' 4 (n-5) := by
                simpa [List.filter_cons,isBridge,hn2] using hfz
              rw [filter_all_bridges n l h2l hnl] at hfl
              left
              simp [hfl]
            · have he2 : e≠2 := by
                intro h; subst e; simp [List.count_cons] at hc2z
              have hfilter : e::y.filter (isBridge n)=List.range' 4 (n-5) := by
                simpa [List.filter_cons,isBridge,he2,hen] using hfz
              have he4 : e=4 := by
                cases hlen : n-5 with
                | zero => simp [hlen] at hfilter
                | succ k => simp [hlen,List.range'_succ] at hfilter; exact hfilter.1
              subst e
              simp [disAux,hA1,hA2,hA3,hA4,hA5,hB1,hB2] at hd
      · -- 1,2,n gives a zero third displacement instead of one.
        have hN : firstFree [2,1] n=n :=
          firstFree_here _ _ (by simp; omega)
        simp [disAux,hA1,hA2,hA3,hA4,hN] at hd
    · -- 1,n; adjacency forces n third, then 2 fourth.
      have ht : t.count n=1 := by
        simp [List.count_cons,show 1≠n by omega] at hcn
        omega
      obtain ⟨q,rfl⟩ := max_head_pair n t (by
        intro x hx
        exact hBound x (by simp [hx])) (noBad_tail hNo)
        (List.count_pos_iff.mp (by omega))
      have hc2q : q.count 2=2 := by
        simpa [List.count_cons,hn2] using hc2
      have hcnq : q.count n=0 := by
        simp [List.count_cons,show 1≠n by omega] at hcn
        omega
      have hfq : q.filter (isBridge n)=3::List.range' 4 (n-5) := by
        simpa [List.filter_cons,isBridge,hn2] using hf'
      obtain ⟨d,z,rfl,hd'⟩ := prefix_bridge_rest n q 3 (List.range' 4 (n-5)) hfq
      rcases hd' with he | he | he <;> subst d
      · have h1 : firstFree [1] n=n := firstFree_here _ _ (by simp; omega)
        have h2 : firstFree [n,1] n=n+1 := firstFree_twice _ _ (by simp) (by simp; omega)
        have h3 : firstFree [n+1,n,1] 2=2 := firstFree_here _ _ (by simp; omega)
        simp [disAux,hA1,h1,h2,h3] at hd
      · simp [List.count_cons] at hcnq
      · have h2m : 2∈z := List.count_pos_iff.mp (by
          simp at hc2q
          omega)
        have hv3 := hBridge 3 (by simp) (by decide) (by omega)
        have hbad := (List.pairwise_cons.mp hRec.tail.tail.tail).1 2 h2m hv3
        omega
    · -- 1,3 cannot precede still-unread 2.
      have h2m : 2∈t := List.count_pos_iff.mp (by simp at hc2; omega)
      have hv3 := hBridge 3 (by simp) (by decide) (by omega)
      have hbad := (List.pairwise_cons.mp hRec.tail).1 2 h2m hv3
      omega

end D5.S3.Combinatorics.Parking.StirlingAlphabetDiameterInverse

namespace D5.S3.Combinatorics.Parking.StirlingAlphabetDiameterInverse
open D5.S3.Combinatorics.Parking.StirlingAlphabetDiameter
open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum
open D5.S3.Combinatorics.Parking.StirlingOrbitSeed
open D5.S3.Combinatorics.Parking.StirlingPrefixSaturation

private theorem wordB_split (n : ℕ) (hn : 5≤n) :
    wordB n =
      ([2,n,n,2,1,3] ++ List.range' 4 (n-5)) ++
      ((n-1)::(n-1)::((List.range' 4 (n-5)).reverse ++ [3,1])) := by
  unfold wordB commonTail
  have hlen : n-4=(n-5)+1 := by omega
  rw [hlen,List.range'_concat]
  have hlast : 4+1*(n-5)=n-1 := by omega
  rw [hlast]
  simp [List.reverse_append,List.append_assoc]

/-- The exact complete displacement fibre contains precisely the two parametric
words at every order n≥5. This is the all-order inverse, not finite testing. -/
theorem diameter_fibre_exact (n : ℕ) (hn : 5≤n) (w : List ℕ) :
    IsStirling n w ∧ dis w=diameterDis n ↔ w=wordA n ∨ w=wordB n := by
  constructor
  · rintro ⟨hw,hd⟩
    let u := w.take (n+1)
    let v := w.drop (n+1)
    have hsplit : u++v=w := List.take_append_drop _ _
    have hLen : u.length=n+1 := by
      dsimp [u]
      rw [List.length_take,hw.1,min_eq_left]
      omega
    have hv := diameter_forced_suffix n w hn hw hd
    have hNo : NoBad u := by
      intro a b hab hsub
      apply hw.2.2 a b hab
      rw [← hsplit]
      simpa using hsub.append (List.nil_sublist (l:=v))
    have hRec : List.Pairwise (fun a b => a∈v → a<b) u :=
      bridge_prefix_pairwise n (by rw [hsplit]; exact hw)
    have hp : u.Perm ([1,2,2,3,n,n]++List.range' 4 (n-5)) :=
      List.perm_iff_count.mpr (diameter_prefix_count n w hn hw hd)
    have hBound : ∀ a∈u,a≤n := by
      intro a ha
      exact (bounded_pref hw a ((List.take_sublist _ _).subset ha)).2
    have hBridge : ∀ a∈u,a≠2 → a≠n → a∈v := by
      intro a ha h2 hN
      have hm := hp.mem_iff.mp ha
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hm
      change a∈w.drop (n+1)
      rw [hv]
      apply bridge_mem_suffix n a hn
      rcases hm with h | h
      · omega
      · obtain ⟨i,hi,he⟩ := List.mem_range'.mp h
        simp at he
        omega
    have hR2 : 2 ∉ List.range' 4 (n-5) := by
      intro h
      obtain ⟨i,hi,he⟩ := List.mem_range'.mp h
      omega
    have hRN : n ∉ List.range' 4 (n-5) := by
      intro h
      obtain ⟨i,hi,he⟩ := List.mem_range'.mp h
      omega
    have hc2 : u.count 2=2 := by
      rw [hp.count_eq 2,List.count_append,List.count_eq_zero_of_not_mem hR2]
      simp [show n≠2 by omega]
    have hcn : u.count n=2 := by
      rw [hp.count_eq n,List.count_append,List.count_eq_zero_of_not_mem hRN]
      simp [show 1≠n by omega,show 2≠n by omega,show 3≠n by omega]
    have hf : u.filter (isBridge n)=[1,3]++List.range' 4 (n-5) :=
      diameter_bridge_projection n w hn hw hd
    have hdiv : disAux u []=[0,0,1,1,0,1]++List.replicate (n-5) 1 := by
      rw [disAux_empty,dis_prefix u v,hsplit,hd,hLen]
      have ht : ([0,0,1,1,0]++List.replicate (n-4) 1).length=n+1 := by
        simp
        omega
      unfold diameterDis
      rw [← ht,List.append_assoc,List.append_assoc,List.take_left]
      have hlen : n-4=(n-5)+1 := by omega
      rw [hlen,List.replicate_succ]
      rfl
    rcases prefix_head_dis_classification n hn u v (List.replicate (n-5) 1)
      hNo hRec hBound hBridge hc2 hcn hf hdiv with hA | hB
    · left
      rw [← hsplit,hA, show v=(n-1)::(n-1)::((List.range' 4 (n-5)).reverse++[3,1]) from hv,
        wordA_split n hn]
    · right
      rw [← hsplit,hB, show v=(n-1)::(n-1)::((List.range' 4 (n-5)).reverse++[3,1]) from hv,
        wordB_split n hn]
  · rintro (rfl|rfl)
    · exact ⟨wordA_stirling n hn,wordA_dis n hn⟩
    · exact ⟨wordB_stirling n hn,wordB_dis n hn⟩

end D5.S3.Combinatorics.Parking.StirlingAlphabetDiameterInverse
