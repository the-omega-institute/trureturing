/- GID: D5/S3/Combinatorics/Parking/StirlingUnboundedSpanFamily
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Parking/StirlingUnboundedSpanFamily
   mirror-E: none(waiver:exact-displacement-fibre)
   anchors: []
   utility: none
   digest: Literal descending-pair interval growth and an all-order equal displacement family with unbounded span. -/
import D5.S3.Combinatorics.Parking.StirlingForcedShell

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Parking.StirlingUnboundedSpanFamily

open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum
open D5.S3.Combinatorics.Parking.StirlingOrbitSeed
open D5.S3.Combinatorics.Parking.StirlingForcedShell

/-- Descending consecutive adjacent pairs, starting at p. -/
def pairs (p : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => p::p::pairs (p-1) k

/-- Readout when j successive descending pairs have already parked. -/
def pairRead (j : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => 0::(2*j+1)::pairRead (j+1) k

/-- Readout of paired descending preferences after complete initial saturation. -/
def tailRead (d : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => d::(d+1)::tailRead (d+3) k

def wordA (m : ℕ) : List ℕ := pairs (3*m) m ++ pairs m m ++ pairs (2*m) m
def wordB (m : ℕ) : List ℕ := pairs m m ++ pairs (3*m) m ++ pairs (2*m) m
def spanDis (m : ℕ) : List ℕ :=
  pairRead 0 m ++ pairRead 0 m ++ tailRead (2*m+1) m

private theorem firstFree_exact (occ : List ℕ) (p s : ℕ)
    (hps : p≤s) (hfree : s∉occ)
    (hc : ∀ i, p ≤ i → i < s → i ∈ occ) : firstFree occ p=s := by
  obtain ⟨hl,hf,hs⟩ := firstFree_least occ p
  apply le_antisymm
  · by_contra! hh
    exact hfree (hs s hps hh)
  · by_contra! hh
    exact hf (hc _ hl hh)

/-- Exact interval membership and individual displacements of a descending
adjacent-pair block, in the presence of arbitrary background occupancy avoiding
the full expansion interval. -/
theorem descending_pair_growth (p j k : ℕ) (occ bg : List ℕ)
    (hp : k≤p)
    (hOcc : ∀ s, s∈occ ↔ s∈bg ∨ (p+1≤s ∧ s≤p+2*j))
    (hBg : ∀ s∈bg, s<p-k+1 ∨ p+2*j+k<s) :
    (∀ s, s∈afterParking (pairs p k) occ ↔
      s∈bg ∨ (p-k+1≤s ∧ s≤p+2*j+k)) ∧
      disAux (pairs p k) occ = pairRead j k := by
  induction k generalizing p j occ with
  | zero => exact ⟨by simpa [pairs,afterParking] using hOcc,rfl⟩
  | succ k ih =>
    have hfirst : firstFree occ p=p := by
      apply firstFree_exact
      · omega
      · intro hs
        rcases (hOcc _).mp hs with hs | hs
        · have := hBg _ hs
          omega
        · omega
      · intro i hi hi'; omega
    have hsecond : firstFree (p::occ) p=p+2*j+1 := by
      apply firstFree_exact
      · omega
      · intro hs
        simp only [List.mem_cons,hOcc] at hs
        rcases hs with hs | hs | hs
        · omega
        · have := hBg _ hs
          omega
        · omega
      · intro i hi hi'
        simp only [List.mem_cons,hOcc]
        omega
    have hNext : ∀ s, s∈(p+2*j+1)::p::occ ↔
        s∈bg ∨ (p-1+1≤s ∧ s≤p-1+2*(j+1)) := by
      intro s
      simp only [List.mem_cons,hOcc]
      have hl : p-1+1=p := by omega
      have hr : p-1+2*(j+1)=p+2*j+1 := by omega
      rw [hl,hr]
      by_cases hbg : s∈bg <;> simp [hbg] <;> omega
    have hBgnext : ∀ s∈bg, s<(p-1)-k+1 ∨ (p-1)+2*(j+1)+k<s := by
      intro s hs
      have := hBg s hs
      omega
    obtain ⟨hM,hD⟩ := ih (p-1) (j+1) ((p+2*j+1)::p::occ) (by omega) hNext hBgnext
    constructor
    · intro s
      simp only [pairs,afterParking,hfirst,hsecond]
      rw [hM]
      have hl : p-1-k+1=p-(k+1)+1 := by omega
      have hr : p-1+2*(j+1)+k=p+2*j+(k+1) := by omega
      rw [hl,hr]
    · simp only [pairs,disAux,hfirst,hsecond,pairRead,hD]
      have hsub : p+2*j+1-p=2*j+1 := by omega
      simp [hsub]

/-- After an initial occupied interval fills all possible preferences, descending
pairs have explicitly increasing readout increments. -/
theorem saturated_descending_read (p b k : ℕ) (occ : List ℕ)
    (hp : k≤p) (hpb : p≤b) (hOcc : ∀ s, s∈occ ↔ 1≤s ∧ s≤b) :
    disAux (pairs p k) occ = tailRead (b+1-p) k := by
  induction k generalizing p b occ with
  | zero => rfl
  | succ k ih =>
    have hfirst : firstFree occ p=b+1 := by
      apply firstFree_exact
      · omega
      · rw [hOcc]; omega
      · intro s hs hs'
        apply (hOcc _).mpr
        omega
    have hsecond : firstFree ((b+1)::occ) p=b+2 := by
      apply firstFree_exact
      · omega
      · simp [hOcc]
      · intro s hs hs'
        simp only [List.mem_cons,hOcc]
        omega
    have hNext : ∀ s, s∈(b+2)::(b+1)::occ ↔ 1≤s ∧ s≤b+2 := by
      intro s
      simp only [List.mem_cons,hOcc]
      omega
    have hD := ih (p-1) (b+2) ((b+2)::(b+1)::occ) (by omega) (by omega) hNext
    simp only [pairs,disAux,hfirst,hsecond,tailRead,hD]
    have h1 : b+2-p=b+1-p+1 := by omega
    have h2 : b+2+1-(p-1)=b+1-p+3 := by omega
    rw [h1,h2]

end D5.S3.Combinatorics.Parking.StirlingUnboundedSpanFamily

namespace D5.S3.Combinatorics.Parking.StirlingUnboundedSpanFamily

open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum
open D5.S3.Combinatorics.Parking.StirlingOrbitSeed
open D5.S3.Combinatorics.Parking.StirlingForcedShell

private theorem empty_growth (p k : ℕ) (hp : k≤p) :
    (∀ s, s∈afterParking (pairs p k) [] ↔ p-k+1≤s ∧ s≤p+k) ∧
      disAux (pairs p k) [] = pairRead 0 k := by
  have h := descending_pair_growth p 0 k [] [] hp (by simp) (by simp)
  simpa using h

/-- The first actual word has the specified repeated E readout and middle tail. -/
theorem wordA_dis (m : ℕ) (hm : 2≤m) :
    dis (wordA m)=spanDis m := by
  let occH := afterParking (pairs (3*m) m) []
  let occHL := afterParking (pairs m m) occH
  obtain ⟨hH,hDH⟩ := empty_growth (3*m) m (by omega)
  have hOccH : ∀ s, s∈occH ↔ 2*m+1≤s ∧ s≤4*m := by
    intro s
    change s∈afterParking (pairs (3*m) m) [] ↔ _
    rw [hH]
    omega
  obtain ⟨hHL,hDL⟩ := descending_pair_growth m 0 m occH occH le_rfl
    (by intro s; simp)
    (by intro s hs; have := (hOccH s).mp hs; omega)
  have hOccHL : ∀ s, s∈occHL ↔ 1≤s ∧ s≤4*m := by
    intro s
    change s∈afterParking (pairs m m) occH ↔ _
    rw [hHL,hOccH]
    omega
  have hDM := saturated_descending_read (2*m) (4*m) m occHL (by omega) (by omega) hOccHL
  rw [← disAux_empty,wordA, List.append_assoc,disAux_append,disAux_append,hDH]
  change pairRead 0 m ++ (disAux (pairs m m) occH ++ disAux (pairs (2*m) m) occHL)=_
  rw [hDL,hDM]
  unfold spanDis
  have he : 4*m+1-2*m=2*m+1 := by omega
  simp [he,List.append_assoc]

/-- Swapping the two whole disjoint parking blocks leaves the same literal readout. -/
theorem wordB_dis (m : ℕ) (hm : 2≤m) :
    dis (wordB m)=spanDis m := by
  let occL := afterParking (pairs m m) []
  let occLH := afterParking (pairs (3*m) m) occL
  obtain ⟨hL,hDL⟩ := empty_growth m m le_rfl
  have hOccL : ∀ s, s∈occL ↔ 1≤s ∧ s≤2*m := by
    intro s
    change s∈afterParking (pairs m m) [] ↔ _
    rw [hL]
    omega
  obtain ⟨hLH,hDH⟩ := descending_pair_growth (3*m) 0 m occL occL (by omega)
    (by intro s; simp)
    (by intro s hs; have := (hOccL s).mp hs; omega)
  have hOccLH : ∀ s, s∈occLH ↔ 1≤s ∧ s≤4*m := by
    intro s
    change s∈afterParking (pairs (3*m) m) occL ↔ _
    rw [hLH,hOccL]
    omega
  have hDM := saturated_descending_read (2*m) (4*m) m occLH (by omega) (by omega) hOccLH
  rw [← disAux_empty,wordB, List.append_assoc,disAux_append,disAux_append,hDL]
  change pairRead 0 m ++ (disAux (pairs (3*m) m) occL ++ disAux (pairs (2*m) m) occLH)=_
  rw [hDH,hDM]
  unfold spanDis
  have he : 4*m+1-2*m=2*m+1 := by omega
  simp [he,List.append_assoc]

end D5.S3.Combinatorics.Parking.StirlingUnboundedSpanFamily

namespace D5.S3.Combinatorics.Parking.StirlingUnboundedSpanFamily
open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum

private def NoBad (w : List ℕ) : Prop :=
  ∀ v u : ℕ, u ≤ v → ¬ List.Sublist [v,u,v] w

private theorem noBad_nil : NoBad [] := by
  intro v u _ hs
  have := hs.length_le
  simp at this

private theorem noBad_pair (a : ℕ) : NoBad [a,a] := by
  intro v u _ hs
  have := hs.length_le
  simp at this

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


private theorem pairs_length (p k : ℕ) : (pairs p k).length=2*k := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    simp [pairs,ih]
    omega

/-- Exact supported preference interval of a descending adjacent-pair word. -/
theorem pairs_mem (p k x : ℕ) (hp : k≤p) :
    x∈pairs p k ↔ p-k+1≤x ∧ x≤p := by
  induction k generalizing p with
  | zero => simp [pairs]
  | succ k ih =>
    simp only [pairs,List.mem_cons,ih (p-1) (by omega)]
    omega

/-- Every preference in the descending interval occurs twice, all others zero. -/
theorem pairs_count (p k x : ℕ) (hp : k≤p) :
    (pairs p k).count x = if p-k+1≤x ∧ x≤p then 2 else 0 := by
  induction k generalizing p with
  | zero => simp [pairs]
  | succ k ih =>
    simp only [pairs,List.count_cons,ih (p-1) (by omega),beq_iff_eq]
    split_ifs <;> omega

private theorem pairs_noBad (p k : ℕ) (hp : k≤p) : NoBad (pairs p k) := by
  induction k generalizing p with
  | zero => exact noBad_nil
  | succ k ih =>
    change NoBad ([p,p]++pairs (p-1) k)
    apply noBad_append _ _ (noBad_pair p) (ih _ (by omega))
    intro a ha hb
    simp at ha
    subst a
    have := (pairs_mem (p-1) k p (by omega)).mp hb
    omega

private theorem pair_blocks_disjoint (p q k : ℕ)
    (hp : k≤p) (hq : k≤q) (h : p<q-k+1 ∨ q<p-k+1) :
    ∀ a∈pairs p k,a∉pairs q k := by
  intro a ha hb
  have := (pairs_mem p k a hp).mp ha
  have := (pairs_mem q k a hq).mp hb
  omega

/-- First word is an actual order-3m Stirling permutation. -/
theorem wordA_stirling (m : ℕ) (hm : 2≤m) : IsStirling (3*m) (wordA m) := by
  refine ⟨?_,?_,?_⟩
  · simp [wordA,pairs_length]
    omega
  · intro x
    simp only [wordA,List.count_append]
    rw [pairs_count (3*m) m x (by omega), pairs_count m m x le_rfl,pairs_count (2*m) m x (by omega)]
    split_ifs <;> omega
  · unfold wordA
    apply noBad_append
    · apply noBad_append _ _ (pairs_noBad (3*m) m (by omega)) (pairs_noBad m m le_rfl)
      exact pair_blocks_disjoint _ _ _ (by omega) le_rfl (by omega)
    · exact pairs_noBad (2*m) m (by omega)
    · intro a ha hb
      simp only [List.mem_append] at ha
      rcases ha with ha|ha
      · exact pair_blocks_disjoint _ _ _ (by omega) (by omega) (by omega) a ha hb
      · exact pair_blocks_disjoint _ _ _ le_rfl (by omega) (by omega) a ha hb

/-- Second word is an actual order-3m Stirling permutation. -/
theorem wordB_stirling (m : ℕ) (hm : 2≤m) : IsStirling (3*m) (wordB m) := by
  refine ⟨?_,?_,?_⟩
  · simp [wordB,pairs_length]
    omega
  · intro x
    simp only [wordB,List.count_append]
    rw [pairs_count (3*m) m x (by omega), pairs_count m m x le_rfl,pairs_count (2*m) m x (by omega)]
    split_ifs <;> omega
  · unfold wordB
    apply noBad_append
    · apply noBad_append _ _ (pairs_noBad m m le_rfl) (pairs_noBad (3*m) m (by omega))
      exact pair_blocks_disjoint _ _ _ le_rfl (by omega) (by omega)
    · exact pairs_noBad (2*m) m (by omega)
    · intro a ha hb
      simp only [List.mem_append] at ha
      rcases ha with ha|ha
      · exact pair_blocks_disjoint _ _ _ le_rfl (by omega) (by omega) a ha hb
      · exact pair_blocks_disjoint _ _ _ (by omega) (by omega) (by omega) a ha hb

end D5.S3.Combinatorics.Parking.StirlingUnboundedSpanFamily

namespace D5.S3.Combinatorics.Parking.StirlingUnboundedSpanFamily

private theorem pairs_zip_mismatch (p q k : ℕ) (hp : k≤p) (hq : k≤q) (hn : p≠q) :
    List.zipWith (fun a b => a != b) (pairs p k) (pairs q k) =
      List.replicate (2*k) true := by
  induction k generalizing p q with
  | zero => rfl
  | succ k ih =>
    have hd : p-1≠q-1 := by omega
    have hh := ih (p-1) (q-1) (by omega) (by omega) hd
    simp [pairs,hh,hn,List.replicate_succ,show 2*(k+1)=2*k+1+1 by omega]

private theorem zip_same (v : List ℕ) :
    List.zipWith (fun a b => a != b) v v=List.replicate v.length false := by
  induction v with
  | nil => rfl
  | cons x xs ih => simp [ih,List.replicate_succ]

/-- Exact position-by-position difference, not just a lower bound on the alphabet. -/
theorem word_mismatch (m : ℕ) (hm : 2≤m) :
    List.zipWith (fun a b => a != b) (wordA m) (wordB m) =
      List.replicate (4*m) true ++ List.replicate (2*m) false := by
  unfold wordA wordB
  rw [List.append_assoc,List.append_assoc]
  rw [List.zipWith_append (by simp [pairs_length]),List.zipWith_append (by simp [pairs_length])]
  rw [pairs_zip_mismatch (3*m) m m (by omega) le_rfl (by omega),
    pairs_zip_mismatch m (3*m) m le_rfl (by omega) (by omega),zip_same,pairs_length]
  rw [← List.append_assoc,← List.replicate_add]
  rw [show 2*m+2*m=4*m by omega]

/-- The actual Hamming distance is 4m. -/
theorem word_hamming (m : ℕ) (hm : 2≤m) :
    (List.zipWith (fun a b => a != b) (wordA m) (wordB m)).count true=4*m := by
  rw [word_mismatch m hm,List.count_append]
  simp [List.count_replicate]

/-- A contiguous multiset-conserving replacement with span cap K. -/
def SpanMove (K : ℕ) (u v : List ℕ) : Prop :=
  ∃ pre x y post : List ℕ, u=pre++x++post ∧ v=pre++y++post ∧
    x.Perm y ∧ x.length≤K

/-- Any shared-context equal-length substitution changes at most its span. -/
theorem span_hamming_bound {K : ℕ} {u v : List ℕ} (h : SpanMove K u v) :
    (List.zipWith (fun a b => a != b) u v).count true≤K := by
  obtain ⟨pre,x,y,post,hu,hv,hp,hK⟩ := h
  rw [hu,hv,List.append_assoc,List.append_assoc,List.zipWith_append rfl,
    List.zipWith_append hp.length_eq,zip_same,zip_same]
  simp [List.count_append,List.count_replicate]
  have hlen : (List.zipWith (fun a b => a != b) x y).length=x.length := by
    rw [List.length_zipWith,← hp.length_eq,min_self]
  have hc := List.count_le_length (a:=true) (l:=List.zipWith (fun a b => a != b) x y)
  omega

/-- For the exact displayed words any local substitution needs span at least 4m. -/
theorem word_span_lower (m K : ℕ) (hm : 2≤m) (h : SpanMove K (wordA m) (wordB m)) :
    4*m≤K := by
  have hh := span_hamming_bound h
  rw [word_hamming m hm] at hh
  exact hh

/-- This sharp span is attained by exchanging the two whole pair groups. -/
theorem word_span_attain (m : ℕ) : SpanMove (4*m) (wordA m) (wordB m) := by
  refine ⟨[],pairs (3*m) m++pairs m m,pairs m m++pairs (3*m) m,pairs (2*m) m,?_,?_,?_,?_⟩
  · simp [wordA]
  · simp [wordB]
  · exact List.perm_append_comm
  · simp [pairs_length]
    omega

end D5.S3.Combinatorics.Parking.StirlingUnboundedSpanFamily
