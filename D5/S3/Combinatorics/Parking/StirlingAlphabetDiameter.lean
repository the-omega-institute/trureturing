/- GID: D5/S3/Combinatorics/Parking/StirlingAlphabetDiameter
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Parking/StirlingAlphabetDiameter
   mirror-E: none(waiver:exact-displacement-fibre)
   anchors: []
   utility: none
   digest: Contiguous multiset substitutions between parametric Stirling candidates require unbounded alphabet diameter. -/
import D5.S3.Combinatorics.Parking.StirlingPrefixSaturation

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Parking.StirlingAlphabetDiameter

open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum

/-- Positive rising and falling mountain from 4 to n−1. -/
def commonTail (n : ℕ) : List ℕ :=
  let r := List.range' 4 (n-4)
  r ++ r.reverse ++ [3,1]

def wordA (n : ℕ) : List ℕ := [1,2,2,3,n,n] ++ commonTail n
def wordB (n : ℕ) : List ℕ := [2,n,n,2,1,3] ++ commonTail n

/-- No bound on length or guard: just a shared context, conserved multiset, and
a bound on alphabet diameter in the substituted block. -/
def AlphabetMove (K : ℕ) (w v : List ℕ) : Prop :=
  ∃ pre x y post : List ℕ,
    w = pre ++ x ++ post ∧ v = pre ++ y ++ post ∧
    x.Perm y ∧ ∀ a ∈ x, ∀ b ∈ x, b ≤ a+K

/-- Permutation of equal singletons forces equal entries. -/
private theorem perm_singleton_right {a : ℕ} {y : List ℕ}
    (h : [a].Perm y) : y = [a] := by
  cases y with
  | nil => have := h.length_eq; simp at this
  | cons b ys =>
    have hz : ys = [] := by
      have := h.length_eq
      simpa using this
    subst ys
    have hb : b ∈ [a] := h.mem_iff.mpr (by simp)
    simpa using hb

/-- The two leading coordinates detect the alphabet diameter directly:
the source begins 1,2 while the target begins 2,n, and a shared-context
block conserving the multiset cannot avoid either 1 or n. -/
theorem leading_diameter {n K : ℕ} {a b : List ℕ} (_hn : 3 ≤ n)
    (h : AlphabetMove K (1::2::a) (2::n::b)) :
    n ≤ 1+K := by
  obtain ⟨pre,x,y,post,hx,hy,hperm,hdiam⟩ := h
  have hp : pre = [] := by
    cases pre with
    | nil => rfl
    | cons p ps =>
      simp only [List.cons_append,List.cons.injEq] at hx hy
      omega
  subst pre
  simp only [List.nil_append] at hx hy
  cases x with
  | nil =>
    have he : y = [] := List.length_eq_zero_iff.mp (by simpa using hperm.length_eq.symm)
    subst y
    have heq : 1::2::a = 2::n::b := hx.trans hy.symm
    simp at heq
  | cons p ps =>
    cases ps with
    | nil =>
      have he := perm_singleton_right hperm
      subst y
      have heq : 1::2::a = 2::n::b := hx.trans hy.symm
      simp at heq
    | cons q qs =>
      have h1 : 1 ∈ p::q::qs := by
        simp only [List.cons_append,List.cons.injEq] at hx
        simp [← hx.1]
      have hylen : 2 ≤ y.length := by
        have := hperm.length_eq
        simp at this
        omega
      cases y with
      | nil => simp at hylen
      | cons r rs =>
        cases rs with
        | nil => simp at hylen
        | cons t ts =>
          have ht : n = t := by
            simp only [List.cons_append,List.cons.injEq] at hy
            exact hy.2.1
          have hnmem : n ∈ p::q::qs := hperm.mem_iff.mpr (by simp [ht])
          exact hdiam 1 h1 n hnmem

/-- The order-n pair cannot be connected by any alphabet-capped contiguous
substitution when n−1 exceeds the cap. -/
theorem word_move_diameter (n K : ℕ) (hn : 5 ≤ n)
    (h : AlphabetMove K (wordA n) (wordB n)) : n ≤ K+1 := by
  unfold wordA wordB at h
  have hh : n ≤ 1+K := leading_diameter (by omega : 3 ≤ n) h
  omega

end D5.S3.Combinatorics.Parking.StirlingAlphabetDiameter

namespace D5.S3.Combinatorics.Parking.StirlingAlphabetDiameter
def NoBad (w : List ℕ) : Prop :=
  ∀ v u : ℕ, u ≤ v → ¬ List.Sublist [v,u,v] w

private theorem noBad_nil : NoBad [] := by
  intro v u _ hs
  have := hs.length_le
  simp at this

private theorem sublist_snoc_iff {l w : List ℕ} {a : ℕ} :
    l.Sublist (w++[a]) ↔ l.Sublist w ∨ ∃ z, l = z++[a] ∧ z.Sublist w := by
  rw [List.sublist_append_iff]
  constructor
  · rintro ⟨x,y,rfl,hx,hy⟩
    rcases List.sublist_singleton.mp hy with rfl | rfl
    · simpa using Or.inl hx
    · exact Or.inr ⟨x,rfl,hx⟩
  · rintro (h | ⟨z,rfl,h⟩)
    · exact ⟨l,[],by simp,h,by simp⟩
    · exact ⟨z,[a],rfl,h,List.Sublist.refl _⟩

private theorem sublist_last_eq {z : List ℕ} {a v u : ℕ}
    (h : [v,u,v] = z++[a]) : v=a ∧ z=[v,u] := by
  have hr := congrArg List.reverse h
  simp at hr
  obtain ⟨hv,hz⟩ := hr
  refine ⟨hv,?_⟩
  have hzr := congrArg List.reverse hz
  simpa using hzr.symm

private theorem noBad_wrap (a : ℕ) (w : List ℕ)
    (h : NoBad w) (hb : ∀ x ∈ w, a < x) : NoBad (a::(w++[a])) := by
  intro v u huv hs
  rcases List.sublist_cons_iff.mp hs with hs | ⟨r,he,hs⟩
  · rcases sublist_snoc_iff.mp hs with hh | ⟨z,hz,hh⟩
    · exact h v u huv hh
    · obtain ⟨rfl,rfl⟩ := sublist_last_eq hz
      have ha := hb v (hh.subset (by simp))
      omega
  · have hv : v=a := by simpa using congrArg List.head? he
    subst v
    have hr : r=[u,a] := by simpa using (List.cons.inj he).2.symm
    subst r
    rcases sublist_snoc_iff.mp hs with hh | ⟨z,hz,hh⟩
    · have ha := hb u (hh.subset (by simp))
      omega
    · have hz' : z=[u] := by
        have hp := congrArg List.reverse hz
        simp at hp
        simpa using congrArg List.reverse hp.symm
      subst z
      have hu := hb u (hh.subset (by simp))
      omega

private theorem noBad_append (w v : List ℕ) (h : NoBad w) (hv : NoBad v)
    (hdis : ∀ a ∈ w, a ∉ v) : NoBad (w++v) := by
  intro a b hba hs
  obtain ⟨x,y,he,hx,hy⟩ := List.sublist_append_iff.mp hs
  cases x with
  | nil =>
    simp at he
    subst y
    exact hv a b hba hy
  | cons p ps =>
    simp only [List.cons_append,List.cons.injEq] at he
    obtain ⟨rfl,he⟩ := he
    cases y with
    | nil =>
      simp at he
      subst ps
      exact h a b hba hx
    | cons q qs =>
      have ham : a ∈ w := hx.subset (by simp)
      have hav : a ∈ q::qs := by
        cases ps with
        | nil => simpa using congrArg (fun z => a ∈ z) he
        | cons r rs =>
          simp only [List.cons_append,List.cons.injEq] at he
          have ht := he.2
          cases rs with
          | nil => simpa using congrArg (fun z => a ∈ z) ht
          | cons s ss =>
            simp only [List.cons_append,List.cons.injEq] at ht
            simp at ht
      exact hdis a ham (hy.subset hav)

private theorem noBad_pair (a : ℕ) : NoBad [a,a] := by
  simpa using noBad_wrap a [] noBad_nil (by simp)

private theorem mountain_bounds (a m : ℕ) (x : ℕ)
    (hx : x ∈ List.range' a m ++ (List.range' a m).reverse) : a ≤ x ∧ x < a+m := by
  have hh : x ∈ List.range' a m := by simpa using hx
  obtain ⟨i,hi,he⟩ := List.mem_range'.mp hh
  simp at he
  omega

private theorem mountain_noBad (a m : ℕ) :
    NoBad (List.range' a m ++ (List.range' a m).reverse) := by
  induction m generalizing a with
  | zero => simpa using noBad_nil
  | succ m ih =>
    simp only [List.range'_succ,List.reverse_cons,List.cons_append]
    rw [← List.append_assoc]
    apply noBad_wrap a
    · exact ih (a+1)
    · intro x hx
      have := mountain_bounds (a+1) m x hx
      omega

end D5.S3.Combinatorics.Parking.StirlingAlphabetDiameter

namespace D5.S3.Combinatorics.Parking.StirlingAlphabetDiameter
open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum

private def mountain (n : ℕ) := List.range' 4 (n-4) ++ (List.range' 4 (n-4)).reverse

private theorem mountain_mem {n x : ℕ} (hn : 5 ≤ n) (hx : x ∈ mountain n) :
    4 ≤ x ∧ x < n := by
  have h := mountain_bounds 4 (n-4) x hx
  omega

private theorem a_noBad (n : ℕ) (hn : 5 ≤ n) : NoBad (wordA n) := by
  have hm := mountain_noBad 4 (n-4)
  have hnm : NoBad ([n,n] ++ mountain n) :=
    noBad_append _ _ (noBad_pair n) hm (by
      intro a ha hmem
      simp at ha
      subst a
      have := mountain_mem hn hmem
      omega)
  have h3 : NoBad (3 :: (([n,n] ++ mountain n) ++ [3])) :=
    noBad_wrap 3 _ hnm (by
      intro a ha
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at ha
      rcases ha with rfl | rfl | h
      · omega
      · omega
      · have := mountain_mem hn h
        omega)
  have h2 : NoBad ([2,2] ++ (3 :: (([n,n] ++ mountain n) ++ [3]))) := by
    apply noBad_append _ _ (noBad_pair 2) h3
    intro a ha hb
    simp at ha
    subst a
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false,or_assoc] at hb
    rcases hb with h | h | h | h | h
    · omega
    · omega
    · omega
    · have := mountain_mem hn h
      omega
    · omega
  have h1 : NoBad (1 :: (([2,2] ++ (3 :: (([n,n] ++ mountain n) ++ [3]))) ++ [1])) := by
    apply noBad_wrap 1 _ h2
    intro a ha
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | h | rfl <;>
      first | omega | (have := mountain_mem hn h; omega)
  simpa [wordA,commonTail,mountain,List.append_assoc] using h1

private theorem b_noBad (n : ℕ) (hn : 5 ≤ n) : NoBad (wordB n) := by
  have h2 : NoBad (2 :: ([n,n] ++ [2])) := noBad_wrap 2 _ (noBad_pair n) (by
    intro a ha
    simp at ha
    omega)
  have h3 : NoBad (3 :: (mountain n ++ [3])) := noBad_wrap 3 _ (mountain_noBad 4 (n-4)) (by
    intro a ha
    have := mountain_mem hn ha
    omega)
  have h1 : NoBad (1 :: ((3 :: (mountain n ++ [3])) ++ [1])) := noBad_wrap 1 _ h3 (by
    intro a ha
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false,or_assoc] at ha
    rcases ha with rfl | h | rfl
    · omega
    · have := mountain_mem hn h
      omega
    · omega)
  have h := noBad_append _ _ h2 h1 (by
    intro a ha hb
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at ha
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false,or_assoc] at hb
    rcases ha with rfl | (rfl|rfl) | rfl <;>
      rcases hb with h | h | h | h <;>
      first | omega | (have := mountain_mem hn h; omega))
  simpa [wordB,commonTail,mountain,List.append_assoc] using h

private theorem rangeCount4 (n x : ℕ) (hn : 5 ≤ n) :
    (List.range' 4 (n-4)).count x = if 4 ≤ x ∧ x < n then 1 else 0 := by
  rw [List.count_range']
  have hh : (∃ i < n-4, x = 4+i) ↔ 4 ≤ x ∧ x < n := by
    constructor
    · rintro ⟨i,hi,he⟩
      omega
    · intro h
      exact ⟨x-4,by omega,by omega⟩
  simp [hh]

/-- The first parametric word is an actual Stirling permutation at every n≥5. -/
theorem wordA_stirling (n : ℕ) (hn : 5 ≤ n) : IsStirling n (wordA n) := by
  refine ⟨?_,?_,a_noBad n hn⟩
  · simp [wordA,commonTail]
    omega
  · intro x
    simp only [wordA,commonTail,List.count_append,List.count_reverse,rangeCount4 n x hn,
      List.count_cons,List.count_nil,beq_iff_eq]
    split_ifs <;> omega

/-- The second parametric word is an actual Stirling permutation at every n≥5. -/
theorem wordB_stirling (n : ℕ) (hn : 5 ≤ n) : IsStirling n (wordB n) := by
  refine ⟨?_,?_,b_noBad n hn⟩
  · simp [wordB,commonTail]
    omega
  · intro x
    simp only [wordB,commonTail,List.count_append,List.count_reverse,rangeCount4 n x hn,
      List.count_cons,List.count_nil,beq_iff_eq]
    split_ifs <;> omega

end D5.S3.Combinatorics.Parking.StirlingAlphabetDiameter

namespace D5.S3.Combinatorics.Parking.StirlingAlphabetDiameter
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

private theorem a_prefix (n : ℕ) (hn : 5 ≤ n) :
    disAux (wordA n) [] = [0,0,1,1,0,1] ++
      disAux (commonTail n) [n+1,n,4,3,2,1] := by
  have h1 : firstFree [] 1 = 1 := by decide
  have h2 : firstFree [1] 2 = 2 := by decide
  have h3 : firstFree [2,1] 2 = 3 := by decide
  have h4 : firstFree [3,2,1] 3 = 4 := by decide
  have h5 : firstFree [4,3,2,1] n = n := by
    apply firstFree_exact
    · omega
    · simp; omega
    · intro j h1 h2; omega
  have h6 : firstFree [n,4,3,2,1] n = n+1 := by
    apply firstFree_exact
    · omega
    · simp; omega
    · intro j h1 h2
      simp
      omega
  simp only [wordA,List.cons_append,disAux,h1,h2,h3,h4,h5,h6]
  have he : n+1-n=1 := by omega
  simp [he]

private theorem b_prefix (n : ℕ) (hn : 5 ≤ n) :
    disAux (wordB n) [] = [0,0,1,1,0,1] ++
      disAux (commonTail n) [4,1,3,n+1,n,2] := by
  have h1 : firstFree [] 2 = 2 := by decide
  have h2 : firstFree [2] n = n := by
    apply firstFree_exact
    · omega
    · simp; omega
    · intro j h1 h2; omega
  have h3 : firstFree [n,2] n = n+1 := by
    apply firstFree_exact
    · omega
    · simp; omega
    · intro j h1 h2; simp; omega
  have h4 : firstFree [n+1,n,2] 2 = 3 := by
    apply firstFree_exact
    · omega
    · simp; omega
    · intro j h1 h2; simp; omega
  have h5 : firstFree [3,n+1,n,2] 1 = 1 := by
    apply firstFree_exact
    · omega
    · simp; omega
    · intro j h1 h2; omega
  have h6 : firstFree [1,3,n+1,n,2] 3 = 4 := by
    apply firstFree_exact
    · omega
    · simp; omega
    · intro j h1 h2; simp; omega
  simp only [wordB,List.cons_append,disAux,h1,h2,h3,h4,h5,h6]
  have he : n+1-n=1 := by omega
  simp [he]

/-- Both literal all-order Stirling words have exactly the same displacement vector. -/
theorem words_same_dis (n : ℕ) (hn : 5 ≤ n) :
    dis (wordA n) = dis (wordB n) := by
  rw [← disAux_empty,← disAux_empty,a_prefix n hn,b_prefix n hn]
  congr 1
  apply disAux_mem_congr
  intro x
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  tauto

end D5.S3.Combinatorics.Parking.StirlingAlphabetDiameter

namespace D5.S3.Combinatorics.Parking.StirlingAlphabetDiameter
open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum
open D5.S3.Combinatorics.Parking.StirlingOrbitSeed
open D5.S3.Combinatorics.Parking.StirlingPrefixSaturation

/-- Explicit all-order displacement sequence for the growing-alphabet fibre. -/
def diameterDis (n : ℕ) : List ℕ :=
  [0,0,1,1,0] ++ List.replicate (n-4) 1 ++ [3] ++ List.range' 4 (n-3) 2 ++ [2*n-1]

private theorem ascend_prefix (n p k : ℕ) (v occ : List ℕ)
    (hp : 1 ≤ p) (hbound : p+k+1 ≤ n)
    (hocc : ∀ s, s ∈ occ ↔ (1 ≤ s ∧ s ≤ p) ∨ s=n ∨ s=n+1) :
    ∃ occ', (∀ s, s ∈ occ' ↔ (1 ≤ s ∧ s ≤ p+k) ∨ s=n ∨ s=n+1) ∧
      disAux (List.range' p k ++ v) occ = List.replicate k 1 ++ disAux v occ' := by
  induction k generalizing p occ with
  | zero =>
    exact ⟨occ,by simpa using hocc,by simp⟩
  | succ k ih =>
    have hfirst : firstFree occ p = p+1 := by
      apply firstFree_exact
      · omega
      · intro h
        have := (hocc _).mp h
        omega
      · intro j hj hj'
        apply (hocc _).mpr
        omega
    have hnew : ∀ s, s ∈ (p+1)::occ ↔ (1 ≤ s ∧ s ≤ p+1) ∨ s=n ∨ s=n+1 := by
      intro s
      rw [List.mem_cons,hocc]
      omega
    obtain ⟨occ',ho,hd⟩ := ih (p+1) ((p+1)::occ) (by omega) (by omega) hnew
    refine ⟨occ',?_,?_⟩
    · intro s; simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ho s
    · simp only [List.range'_succ,List.cons_append,disAux,hfirst,List.replicate_succ]
      rw [hd]
      have he : p+1-p=1 := by omega
      simp [he]

private theorem zip_descending_range (start base k : ℕ)
    (hb : base+k ≤ start+1) :
    List.zipWith (fun s p => s-p) (List.range' start k) (List.range' base k).reverse =
      List.range' (start-(base+k-1)) k 2 := by
  induction k generalizing start with
  | zero => simp
  | succ k ih =>
    rw [List.range'_concat (s:=base) (n:=k) (step:=1)]
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.singleton_append,List.range'_succ,List.zipWith_cons_cons,Nat.one_mul]
    have htail := ih (start+1) (by omega)
    rw [htail]
    congr 1
    cases k with
    | zero => rfl
    | succ k =>
      congr 1
      omega

private theorem tail_fill (n : ℕ) (hn : 5 ≤ n) (occ : List ℕ)
    (ho : ∀ s, s ∈ occ ↔ 1 ≤ s ∧ s ≤ n+1) :
    disAux ((n-1)::(n-1)::((List.range' 4 (n-5)).reverse ++ [3,1])) occ =
      [3] ++ List.range' 4 (n-3) 2 ++ [2*n-1] := by
  let v := (n-1)::(n-1)::((List.range' 4 (n-5)).reverse ++ [3,1])
  have hb : ∀ p ∈ v, 1 ≤ p ∧ p ≤ n+2 := by
    intro p hp
    simp only [v,List.mem_cons,List.mem_append,List.mem_reverse,List.not_mem_nil,or_false,or_assoc] at hp
    rcases hp with rfl | rfl | h | rfl | rfl
    · omega
    · omega
    · obtain ⟨i,hi,he⟩ := List.mem_range'.mp h
      simp at he
      omega
    · omega
    · omega
  have hvlen : v.length = n-1 := by
    simp [v]
    omega
  have hfill := parkAux_filled v occ (n+1) ho hb
  rw [disAux_zip,hfill,hvlen]
  change List.zipWith (fun s p => s-p) (List.range' (n+2) (n-1)) v = _
  have hN : n-1 = (n-5)+4 := by omega
  have hR : List.range' (n+2) (n-1) =
      [n+2,n+3] ++ List.range' (n+4) (n-5) ++ [2*n-1,2*n] := by
    rw [hN]
    have hC : (n-5)+4 = 2+((n-5)+2) := by omega
    rw [hC,← List.range'_append]
    have hD : (n-5)+2 = (n-5)+2 := rfl
    rw [← List.range'_append (m:=n-5) (n:=2)]
    simp [List.range'_succ]
    congr <;> omega
  rw [hR]
  dsimp [v]
  rw [List.zipWith_append (by simp)]
  have hzip := zip_descending_range (n+4) 4 (n-5) (by omega)
  rw [hzip]
  have hhead : n+2-(n-1)=3 := by omega
  have hhead2 : n+3-(n-1)=4 := by omega
  have hbase : n+4-(4+(n-5)-1)=6 := by omega
  have hlast : 2*n-1-3=2*n-4 := by omega
  have hlast2 : 2*n-1=2*n-1 := rfl
  simp [hhead,hhead2,hbase,hlast,hlast2]
  have hlen : n-3=(n-5)+2 := by omega
  rw [hlen]
  have hh : (n-5)+2 = ((n-5)+1)+1 := by omega
  rw [hh,List.range'_succ,List.range'_concat]
  simp
  congr <;> omega

end D5.S3.Combinatorics.Parking.StirlingAlphabetDiameter

namespace D5.S3.Combinatorics.Parking.StirlingAlphabetDiameter
open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum
open D5.S3.Combinatorics.Parking.StirlingOrbitSeed

/-- Actual closed displacement formula for the complete first parametric word. -/
theorem wordA_dis (n : ℕ) (hn : 5 ≤ n) : dis (wordA n) = diameterDis n := by
  let v := (n-1)::(n-1)::((List.range' 4 (n-5)).reverse ++ [3,1])
  have htail : commonTail n = List.range' 4 (n-5) ++ v := by
    have hlen : n-4=(n-5)+1 := by omega
    unfold commonTail
    rw [hlen,List.range'_concat]
    have hlast : 4+1*(n-5)=n-1 := by omega
    rw [hlast]
    simp [v,List.reverse_append,List.append_assoc]
  have ho : ∀ s : ℕ, s ∈ [n+1,n,4,3,2,1] ↔
      (1 ≤ s ∧ s ≤ 4) ∨ s=n ∨ s=n+1 := by
    intro s
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  obtain ⟨occ,hocc,hd⟩ := ascend_prefix n 4 (n-5) v [n+1,n,4,3,2,1] (by omega) (by omega) ho
  have hfill : ∀ s, s∈occ ↔ 1≤s ∧ s≤n+1 := by
    intro s
    rw [hocc]
    omega
  rw [← disAux_empty,a_prefix n hn,htail,hd]
  change [0,0,1,1,0,1] ++ (List.replicate (n-5) 1 ++ disAux v occ) = diameterDis n
  rw [tail_fill n hn occ hfill]
  unfold diameterDis
  have hlen : n-4=(n-5)+1 := by omega
  rw [hlen,List.replicate_succ]
  simp [List.append_assoc]

/-- The second parametric word has the same exact closed displacement formula. -/
theorem wordB_dis (n : ℕ) (hn : 5 ≤ n) : dis (wordB n) = diameterDis n := by
  rw [← words_same_dis n hn,wordA_dis n hn]

end D5.S3.Combinatorics.Parking.StirlingAlphabetDiameter

namespace D5.S3.Combinatorics.Parking.StirlingAlphabetDiameter
open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum
open D5.S3.Combinatorics.Parking.StirlingOrbitSeed
open D5.S3.Combinatorics.Parking.StirlingPrefixSaturation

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

/-- Exact forced suffix of every actual word in the all-order displacement fibre.
No enumeration or bounded-order hypothesis is used. -/
theorem diameter_forced_suffix (n : ℕ) (w : List ℕ)
    (hn : 5≤n) (hw : IsStirling n w) (hd : dis w = diameterDis n) :
    w.drop (n+1) =
      (n-1)::(n-1)::((List.range' 4 (n-5)).reverse ++ [3,1]) := by
  let u := w.take (n+1)
  let v := w.drop (n+1)
  let ua := [1,2,2,3,n,n] ++ List.range' 4 (n-5)
  let va := (n-1)::(n-1)::((List.range' 4 (n-5)).reverse ++ [3,1])
  have huw : u++v=w := List.take_append_drop _ _
  have ha : ua++va=wordA n := (wordA_split n hn).symm
  have hLen : u.length=n+1 := by
    dsimp [u]
    rw [List.length_take,hw.1,min_eq_left]
    omega
  have hLen' : ua.length=n+1 := by
    simp [ua]
    omega
  have hTail : v.length=va.length := by
    simp [v,va,hw.1]
    omega
  have hu : ∀ p∈u, 1≤p ∧ p≤n := by
    intro p hp
    exact bounded_pref hw p ((List.take_sublist _ _).subset hp)
  have hv : ∀ p∈v, 1≤p ∧ p≤n := by
    intro p hp
    exact bounded_pref hw p ((List.drop_sublist _ _).subset hp)
  have hA := wordA_stirling n hn
  have hua : ∀ p∈ua, 1≤p ∧ p≤n := by
    intro p hp
    apply bounded_pref hA p
    rw [← ha]
    simp [hp]
  have hva : ∀ p∈va, 1≤p ∧ p≤n := by
    intro p hp
    apply bounded_pref hA p
    rw [← ha]
    simp [hp]
  have hde : dis (u++v) = dis (ua++va) := by rw [huw,ha,hd,wordA_dis n hn]
  have hsmall : ∀ d∈dis u, d≤1 := by
    rw [dis_prefix u v,huw,hd,hLen]
    have htake : (diameterDis n).take (n+1) =
        [0,0,1,1,0] ++ List.replicate (n-4) 1 := by
      have he : ([0,0,1,1,0]++List.replicate (n-4) 1).length = n+1 := by
        simp
        omega
      unfold diameterDis
      rw [← he, List.append_assoc, List.append_assoc]
      exact List.take_left
    rw [htake]
    intro d hm
    simp at hm
    omega
  exact saturated_equal_suffix n u v ua va hLen hLen' hTail hu hv hua hva hsmall hde

end D5.S3.Combinatorics.Parking.StirlingAlphabetDiameter

namespace D5.S3.Combinatorics.Parking.StirlingAlphabetDiameter
open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum

/-- An early occurrence with its mate in the suffix forces every intervening
prefix label to be strictly larger (the literal forbidden three-subsequence). -/
theorem bridge_record {u v : List ℕ} {a b : ℕ} (n : ℕ)
    (hw : IsStirling n (u++v)) (hab : [a,b].Sublist u) (ha : a∈v) : a<b := by
  by_contra! h
  exact hw.2.2 a b h (hab.append (List.singleton_sublist.mpr ha))

private theorem pairwise_of_sublist_pairs {R : ℕ → ℕ → Prop} (u : List ℕ)
    (h : ∀ a b, [a,b].Sublist u → R a b) : List.Pairwise R u := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    rw [List.pairwise_cons]
    refine ⟨?_,?_⟩
    · intro y hy
      exact h x y ((List.singleton_sublist.mpr hy).cons₂ x)
    · apply ih
      intro a b hab
      exact h a b (hab.cons x)

/-- Record order imposed by every bridge to the unread suffix. -/
theorem bridge_prefix_pairwise {u v : List ℕ} (n : ℕ)
    (hw : IsStirling n (u++v)) :
    List.Pairwise (fun a b => a∈v → a<b) u :=
  pairwise_of_sublist_pairs u (fun a b hab ha => bridge_record n hw hab ha)

/-- When every label of a remaining prefix has its partner in the suffix,
the remaining prefix is literally increasing. -/
theorem bridge_tail_sorted {u v r : List ℕ} (n : ℕ)
    (hw : IsStirling n (u++v)) (hr : r.Sublist u) (hb : ∀ a∈r,a∈v) :
    List.Pairwise (· < ·) r := by
  apply pairwise_of_sublist_pairs
  intro a b h
  exact bridge_record n hw (h.trans hr) (hb a (h.subset (by simp)))

end D5.S3.Combinatorics.Parking.StirlingAlphabetDiameter

namespace D5.S3.Combinatorics.Parking.StirlingAlphabetDiameter
open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum

/-- Every fibre word has the same actual prefix multiset as the displayed word. -/
theorem diameter_prefix_count (n : ℕ) (w : List ℕ)
    (hn : 5≤n) (hw : IsStirling n w) (hd : dis w=diameterDis n) (a : ℕ) :
    (w.take (n+1)).count a =
      ([1,2,2,3,n,n] ++ List.range' 4 (n-5)).count a := by
  let u := w.take (n+1)
  let v := w.drop (n+1)
  let ua := [1,2,2,3,n,n] ++ List.range' 4 (n-5)
  let va := (n-1)::(n-1)::((List.range' 4 (n-5)).reverse ++ [3,1])
  have hsplit : u++v=w := List.take_append_drop _ _
  have hs : v=va := diameter_forced_suffix n w hn hw hd
  have he : w.count a=(wordA n).count a := by rw [hw.2.1, (wordA_stirling n hn).2.1]
  rw [← hsplit,wordA_split n hn,List.count_append,List.count_append,hs] at he
  change u.count a + va.count a = ua.count a + va.count a at he
  change u.count a = ua.count a
  omega

end D5.S3.Combinatorics.Parking.StirlingAlphabetDiameter
