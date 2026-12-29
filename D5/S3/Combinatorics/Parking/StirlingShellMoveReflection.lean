/- GID: D5/S3/Combinatorics/Parking/StirlingShellMoveReflection
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Parking/StirlingShellMoveReflection
   mirror-E: none(waiver:exact-symbolic-shell-move)
   anchors: []
   utility: none
   digest: All nontrivial shell-preserving raw moves reflect to actual interior raw moves. -/
import D5.S3.Combinatorics.Parking.StirlingOrbitSeed

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Parking.StirlingShellMoveReflection
open D5.S3.Combinatorics.Parking.StirlingOrbitSeed
open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum

private theorem shell_inj {u v : List ℕ} (h : shell u = shell v) : u = v := by
  change 1 :: (u.map (fun x => x+1) ++ [1]) =
    1 :: (v.map (fun x => x+1) ++ [1]) at h
  have hm := List.append_cancel_right (List.cons.inj h).2
  have h' := congrArg (List.map (fun x : ℕ => x-1)) hm
  simpa [List.map_map,Function.comp_def] using h'

private theorem swap_self (a : ℕ) (u : List ℕ) : swapLabels a a u = u := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    change (if x=a then a else if x=a then a else x) :: swapLabels a a xs = x :: xs
    rw [ih]
    by_cases hx : x=a <;> simp [hx]

private theorem label_range (s m a : ℕ) : a ∈ List.range' s m ↔ s ≤ a ∧ a < s+m := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    rw [show List.range' s (m+1) = s :: List.range' (s+1) m from rfl]
    simp only [List.mem_cons,ih]
    omega

private theorem swap_shift (a b : ℕ) (u : List ℕ) (ha : 1<a) (hb : 1<b) :
    swapLabels a b (shell u) = shell (swapLabels (a-1) (b-1) u) := by
  have he :
      List.map (fun x : ℕ => if x+1=a then b else if x+1=b then a else x+1) u =
      List.map (fun x : ℕ => (if x=a-1 then b-1 else if x=b-1 then a-1 else x)+1) u := by
    apply List.map_congr_left
    intro x _
    have hxa : x+1=a ↔ x=a-1 := by omega
    have hxb : x+1=b ↔ x=b-1 := by omega
    simp only [hxa,hxb]
    by_cases h1 : x=a-1
    · simp only [ite_eq_left h1]
      omega
    · by_cases h2 : x=b-1
      · simp only [ite_eq_right h1,ite_eq_left h2]
        omega
      · simp only [ite_eq_right h1,ite_eq_right h2]
  simpa only [shell,swapLabels,List.map_cons,List.map_append,List.map_nil,List.map_map,
    Function.comp_def,ite_eq_right (by omega : 1≠a),ite_eq_right (by omega : 1≠b)] using
    congrArg (fun w : List ℕ => 1 :: (w ++ [1])) he

/-- Every nontrivial raw label transposition that preserves the smallest-label
shell is an actual raw move of the interior. In particular moving the outer
label by a transposition cannot produce a different shell. -/
theorem shell_swap_reflect (n : ℕ) (u v : List ℕ) (a b : ℕ)
    (ha : a ∈ List.range' 1 (n+1)) (hb : b ∈ List.range' 1 (n+1))
    (hne : u≠v) (hm : swapLabels a b (shell u) = shell v) :
    v ∈ rawMoves n u := by
  have hab : a≠b := by
    intro h
    subst b
    rw [swap_self] at hm
    exact hne (shell_inj hm)
  have ha' := (label_range 1 (n+1) a).mp ha
  have hb' := (label_range 1 (n+1) b).mp hb
  have hh : (if 1=a then b else if 1=b then a else 1)=1 := by
    have h := congrArg List.head? hm
    simpa [shell,swapLabels] using h
  have haa : 1<a := by
    by_contra! h
    have h1 : a=1 := by omega
    subst a
    simp at hh
    exact hab hh.symm
  have hbb : 1<b := by
    by_contra! h
    have h1 : b=1 := by omega
    subst b
    simp [show 1≠a by omega] at hh
    omega
  have hv : swapLabels (a-1) (b-1) u = v := shell_inj ((swap_shift a b u haa hbb).symm.trans hm)
  have hma : a-1 ∈ List.range' 1 n := (label_range 1 n _).mpr (by omega)
  have hmb : b-1 ∈ List.range' 1 n := (label_range 1 n _).mpr (by omega)
  unfold rawMoves
  simp only [List.mem_append,List.mem_flatMap,List.mem_map]
  exact Or.inl (Or.inl ⟨a-1,hma,b-1,hmb,hv⟩)

private theorem idx_shift (w : List ℕ) (a : ℕ) :
    (w.map (fun x => x+1)).idxOf (a+1) = w.idxOf a := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.idxOf_cons]
    by_cases hx : x=a
    · subst x
      simp
    · simp [hx,ih]

private theorem reverse_shell (w : List ℕ) : (shell w).reverse = shell w.reverse := by
  simp [shell,List.reverse_append,← List.map_reverse]

private theorem shell_start (w : List ℕ) (a : ℕ) (ha : a∈w) (hp : 0<a) :
    intervalStart (shell w) (a+1) = intervalStart w a + 1 := by
  have hm : a+1∈w.map (fun x => x+1) := List.mem_map.mpr ⟨a,ha,rfl⟩
  simp [intervalStart,shell,
    show a≠0 by omega,List.idxOf_append_of_mem hm,idx_shift]

private theorem shell_stop (w : List ℕ) (a : ℕ) (ha : a∈w) (hp : 0<a) :
    intervalStop (shell w) (a+1) = intervalStop w a + 1 := by
  have hm : a∈w.reverse := by simpa using ha
  have hi := shell_start w.reverse a hm hp
  have hlen := List.idxOf_lt_length_of_mem hm
  unfold intervalStart at hi
  unfold intervalStop
  rw [reverse_shell,hi]
  simp only [shell,List.length_cons,List.length_append,List.length_map,List.length_nil]
  simp only [List.length_reverse] at hlen
  omega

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

private theorem shell_take (w : List ℕ) (i : ℕ) (hi : i≤w.length) :
    (shell w).take (i+1) = 1 :: ((w.take i).map (fun x => x+1)) := by
  change 1 :: ((w.map (fun x => x+1) ++ [1]).take i) = _
  rw [List.take_append_of_le_length (by simpa using hi),← List.map_take]

private theorem shell_drop (w : List ℕ) (i : ℕ) (hi : i≤w.length) :
    (shell w).drop (i+1) = ((w.drop i).map (fun x => x+1)) ++ [1] := by
  change (w.map (fun x => x+1) ++ [1]).drop i = _
  rw [List.drop_append_of_le_length (by simpa using hi),← List.map_drop]

private theorem shell_segment (w : List ℕ) (i k : ℕ) (h : i+k≤w.length) :
    ((shell w).drop (i+1)).take k = ((w.drop i).take k).map (fun x => x+1) := by
  rw [shell_drop w i (by omega),List.take_append_of_le_length (by
    simp only [List.length_map,List.length_drop]; omega),← List.map_take]

private theorem shell_start_one (w : List ℕ) : intervalStart (shell w) 1=0 := by
  simp [shell,intervalStart]

private theorem shell_stop_one (w : List ℕ) :
    intervalStop (shell w) 1=(shell w).length := by
  unfold intervalStop
  rw [reverse_shell]
  have h := shell_start_one w.reverse
  unfold intervalStart at h
  rw [h,Nat.sub_zero]

/-- The designated smallest outer interval is the whole word, so relocating
it gives only the unchanged shell. -/
private theorem outer_reloc (u : List ℕ) : relocateInterval (shell u) 1=[shell u] := by
  simp [relocateInterval,shell_start_one,shell_stop_one]

private theorem no_one_shift (w : List ℕ) (hw : ∀ x∈w,0<x) :
    1∉w.map (fun x => x+1) := by
  intro h
  obtain ⟨x,hx,h⟩ := List.mem_map.mp h
  have hp := hw x hx
  omega

/-- An actual relocated inner block of a shell, when the endpoint is again
a shell, reflects to the corresponding entire-interval relocation inside. -/
theorem shell_reloc_inner (u v : List ℕ) (a : ℕ)
    (ha : a∈u) (hp : 0<a) (hpos : ∀ x∈u,0<x)
    (hm : shell v∈relocateInterval (shell u) (a+1)) :
    v∈relocateInterval u a := by
  let i := intervalStart u a
  let j := intervalStop u a
  let B := (u.drop i).take (j-i)
  let R := u.take i ++ u.drop j
  have hij : i<j ∧ j≤u.length := interval_bound u a ha
  have hi := shell_start u a ha hp
  have hj := shell_stop u a ha hp
  change intervalStart (shell u) (a+1)=i+1 at hi
  change intervalStop (shell u) (a+1)=j+1 at hj
  have hB : B.length>0 := by
    dsimp [B]
    simp only [List.length_take,List.length_drop]
    omega
  have hBpos : ∀ x∈B,0<x := by
    intro x hx
    exact hpos x (((List.take_sublist (j-i) (u.drop i)).trans (List.drop_sublist i u)).subset hx)
  have hBno := no_one_shift B hBpos
  have hBlock :
      ((shell u).drop (i+1)).take (j+1-(i+1)) = B.map (fun x => x+1) := by
    rw [show j+1-(i+1)=j-i by omega]
    exact shell_segment u i (j-i) (by omega)
  have hRest : (shell u).take (i+1) ++ (shell u).drop (j+1) = shell R := by
    rw [shell_take u i (by omega),shell_drop u j hij.2]
    simp [shell,R,List.map_append,List.append_assoc]
  unfold relocateInterval at hm
  rw [hi,hj] at hm
  dsimp only at hm
  rw [hBlock,hRest] at hm
  obtain ⟨k,hk,he⟩ := List.mem_map.mp hm
  have hk' := List.mem_range.mp hk
  have hlen : (shell R).length = R.length+2 := by simp [shell]
  have h0 : k≠0 := by
    intro hz
    subst k
    simp only [List.take_zero,List.drop_zero,List.nil_append] at he
    have hh := congrArg (List.idxOf 1) he
    have hR0 : (shell R).idxOf 1=0 := shell_start_one R
    have hv0 : (shell v).idxOf 1=0 := shell_start_one v
    simp only [List.idxOf_append_of_notMem hBno,List.length_map,hR0,hv0,
      Nat.add_zero] at hh
    omega
  have hlast : k≠(shell R).length := by
    intro hz
    rw [hz,List.take_length,List.drop_length,List.append_nil] at he
    have hh := congrArg (fun w : List ℕ => w.reverse.idxOf 1) he
    have hn : 1∉(B.map (fun x => x+1)).reverse := by simpa using hBno
    have hR0 : (shell R.reverse).idxOf 1=0 := shell_start_one R.reverse
    have hv0 : (shell v.reverse).idxOf 1=0 := shell_start_one v.reverse
    simp only [List.reverse_append,reverse_shell,List.idxOf_append_of_notMem hn,
      List.length_reverse,List.length_map,hR0,hv0,Nat.add_zero] at hh
    omega
  have hkint : k-1≤R.length := by omega
  rw [show k=(k-1)+1 by omega,shell_take R (k-1) hkint,
    shell_drop R (k-1) hkint] at he
  have hr : shell (R.take (k-1) ++ B ++ R.drop (k-1))=shell v := by
    simpa [shell,List.map_append,List.append_assoc] using he
  have he' := shell_inj hr
  unfold relocateInterval
  change v∈(List.range (R.length+1)).map (fun q => R.take q ++ B ++ R.drop q)
  exact List.mem_map.mpr ⟨k-1,List.mem_range.mpr (by omega),he'⟩

/-- Disjoint designated inner intervals of a shell reflect an actual entire
interval exchange, with the left-to-right index inequalities retained. -/
theorem shell_exchange_inner (u v : List ℕ) (a b : ℕ)
    (ha : a∈u) (hb : b∈u) (hpa : 0<a) (hpb : 0<b)
    (hm : shell v∈exchangeIntervals (shell u) (a+1) (b+1)) :
    v∈exchangeIntervals u a b := by
  let i := intervalStart u a
  let j := intervalStop u a
  let k := intervalStart u b
  let l := intervalStop u b
  have hi : intervalStart (shell u) (a+1)=i+1 := shell_start u a ha hpa
  have hj : intervalStop (shell u) (a+1)=j+1 := shell_stop u a ha hpa
  have hk : intervalStart (shell u) (b+1)=k+1 := shell_start u b hb hpb
  have hl : intervalStop (shell u) (b+1)=l+1 := shell_stop u b hb hpb
  have hij : i<j ∧ j≤u.length := interval_bound u a ha
  have hkl : k<l ∧ l≤u.length := interval_bound u b hb
  unfold exchangeIntervals at hm
  rw [hi,hj,hk,hl] at hm
  by_cases h : i<k ∧ j≤k
  · have h' : i+1<k+1 ∧ j+1≤k+1 := by omega
    rw [ite_eq_left h'] at hm
    have he := List.mem_singleton.mp hm
    rw [show l+1-(k+1)=l-k by omega,show k+1-(j+1)=k-j by omega,
      show j+1-(i+1)=j-i by omega,
      shell_take u i (by omega),shell_drop u l hkl.2,
      shell_segment u k (l-k) (by omega),shell_segment u j (k-j) (by omega),
      shell_segment u i (j-i) (by omega)] at he
    have hShell : shell v= shell (u.take i ++ (u.drop k).take (l-k) ++
       (u.drop j).take (k-j) ++ (u.drop i).take (j-i) ++ u.drop l) := by
      simpa [shell,List.map_append,List.append_assoc] using he
    unfold exchangeIntervals
    change v∈(if i<k ∧ j≤k then [u.take i ++ (u.drop k).take (l-k) ++
      (u.drop j).take (k-j) ++ (u.drop i).take (j-i) ++ u.drop l] else [])
    rw [ite_eq_left h]
    exact List.mem_singleton.mpr (shell_inj hShell)
  · have h' : ¬ (i+1<k+1 ∧ j+1≤k+1) := by omega
    rw [ite_eq_right h'] at hm
    simp at hm


private theorem stirling_support {n : ℕ} {u : List ℕ} (hu : IsStirling n u) :
    (∀ x∈u,0<x) ∧ (∀ a : ℕ, 1≤a → a≤n → a∈u) := by
  constructor
  · intro x hx
    have h := List.count_pos_iff.mpr hx
    rw [hu.2.1 x] at h
    by_contra! hn
    simp [show ¬ (1≤x ∧ x≤n) by omega] at h
  · intro a ha hb
    have h := hu.2.1 a
    rw [ite_eq_left ⟨ha,hb⟩] at h
    exact List.count_pos_iff.mp (by omega)

private theorem lifted_label_mem (n : ℕ) (u : List ℕ) (a : ℕ)
    (hu : ∀ x : ℕ, 1≤x → x≤n → x∈u)
    (ha : a∈List.range' 1 (n+1)) :
    a∈shell u := by
  have har := (label_range 1 (n+1) a).mp ha
  by_cases h : a=1
  · subst a
    simp [shell]
  · have h1 : a-1∈u := hu _ (by omega) (by omega)
    have h2 : a∈u.map (fun x => x+1) := List.mem_map.mpr ⟨a-1,h1,by omega⟩
    simp [shell,h2]

private theorem exchange_outer_left (u : List ℕ) (b : ℕ)
    (hb : b∈shell u) : exchangeIntervals (shell u) 1 b=[] := by
  have h := List.idxOf_lt_length_of_mem hb
  unfold exchangeIntervals
  rw [shell_start_one,shell_stop_one]
  exact ite_eq_right (by intro h'; unfold intervalStart at h'; omega)

private theorem exchange_outer_right (u : List ℕ) (a : ℕ) :
    exchangeIntervals (shell u) a 1=[] := by
  unfold exchangeIntervals
  rw [shell_start_one]
  simp

/-- Complete one-step raw move reflection for actual Stirling interiors.
The endpoint need not itself be assumed Stirling: distinctness and literal
shell equality already force the reflected move. -/
theorem shell_raw_move_reflect (n : ℕ) (u v : List ℕ)
    (hu : IsStirling n u) (hne : u≠v)
    (hm : shell v∈rawMoves (n+1) (shell u)) :
    v∈rawMoves n u := by
  obtain ⟨hpos,hcontains⟩ := stirling_support hu
  simp only [rawMoves,List.mem_append,List.mem_flatMap,List.mem_map,or_assoc] at hm
  rcases hm with ⟨a,ha,b,hb,he⟩ | ⟨a,ha,hr⟩ | ⟨a,ha,b,hb,hr⟩
  · exact shell_swap_reflect n u v a b ha hb hne he
  · have har := (label_range 1 (n+1) a).mp ha
    by_cases h : a=1
    · subst a
      rw [outer_reloc] at hr
      exact (hne (shell_inj (List.mem_singleton.mp hr).symm)).elim
    · have hm1 : a-1∈u := hcontains _ (by omega) (by omega)
      have hma : a-1∈List.range' 1 n := (label_range 1 n _).mpr (by omega)
      have heq : (a-1)+1=a := by omega
      have hr' : shell v∈relocateInterval (shell u) ((a-1)+1) := by rwa [heq]
      have hv := shell_reloc_inner u v (a-1) hm1 (by omega) hpos hr'
      simp only [rawMoves,List.mem_append,List.mem_flatMap,or_assoc]
      exact Or.inr (Or.inl ⟨a-1,hma,hv⟩)
  · have har := (label_range 1 (n+1) a).mp ha
    have hbr := (label_range 1 (n+1) b).mp hb
    by_cases h1 : a=1
    · subst a
      rw [exchange_outer_left u b (lifted_label_mem n u b hcontains hb)] at hr
      simp at hr
    by_cases h2 : b=1
    · subst b
      rw [exchange_outer_right] at hr
      simp at hr
    have hm1 : a-1∈u := hcontains _ (by omega) (by omega)
    have hm2 : b-1∈u := hcontains _ (by omega) (by omega)
    have hma : a-1∈List.range' 1 n := (label_range 1 n _).mpr (by omega)
    have hmb : b-1∈List.range' 1 n := (label_range 1 n _).mpr (by omega)
    have hea : (a-1)+1=a := by omega
    have heb : (b-1)+1=b := by omega
    have hr' : shell v∈exchangeIntervals (shell u) ((a-1)+1) ((b-1)+1) := by
      rwa [hea,heb]
    have hv := shell_exchange_inner u v (a-1) (b-1) hm1 hm2 (by omega) (by omega) hr'
    simp only [rawMoves,List.mem_append,List.mem_flatMap,or_assoc]
    exact Or.inr (Or.inr ⟨a-1,hma,b-1,hmb,hv⟩)

#print axioms shell_swap_reflect
#print axioms shell_reloc_inner
#print axioms shell_exchange_inner
#print axioms shell_raw_move_reflect
end D5.S3.Combinatorics.Parking.StirlingShellMoveReflection
