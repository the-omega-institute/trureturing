/- GID: D5/S3/Combinatorics/Parking/StirlingForcedShell
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Parking/StirlingForcedShell
   mirror-E: none(waiver:forced-minimum-shell)
   anchors: []
   utility: none
   digest: Actual forced smallest-label wrapper inverse on Stirling displacement fibres. -/
import D5.S3.Combinatorics.Parking.StirlingOrbitSeed
import D5.S3.Combinatorics.Parking.StirlingOccupiedRange

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Parking.StirlingForcedShell

open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum
open StirlingOrbitSeed StirlingOccupiedRange

/-- No positive displacement precedes two subsequent zeros. -/
def NoLateDoubleZero (D : List ℕ) : Prop :=
  ∀ x : ℕ, 0 < x → ¬ List.Sublist [x,0,0] D

theorem seed_zero_pattern : NoLateDoubleZero seedDisplacement := by
  intro x hx hs
  have hm : x ∈ seedDisplacement := hs.subset (by simp)
  have hb : x ≤ 9 := by simp [seedDisplacement] at hm; omega
  have hfin : ∀ y : Fin 10, 0 < y.val → ¬ List.Sublist [y.val,0,0] seedDisplacement := by decide
  exact hfin ⟨x, by omega⟩ hx hs

/-- The zero-pattern condition is preserved by the displacement shell. -/
theorem zero_pattern_wrap {D : List ℕ} {v : ℕ}
    (h : NoLateDoubleZero D) (hv : 0 < v) :
    NoLateDoubleZero (0 :: (D ++ [v])) := by
  intro x hx hs
  have ht : List.Sublist [x,0,0] (D ++ [v]) := by
    rcases List.sublist_cons_iff.mp hs with ht | ⟨l, he, _⟩
    · exact ht
    · have hh := (List.cons.inj he).1
      omega
  have hr : List.Sublist [0,0,x] (v :: D.reverse) := by
    simpa using ht.reverse
  have hrt : List.Sublist [0,0,x] D.reverse := by
    rcases List.sublist_cons_iff.mp hr with hh | ⟨l, he, _⟩
    · exact hh
    · have hh := (List.cons.inj he).1
      omega
  exact h x hx (by simpa using hrt.reverse)

/-- Occupancy after an actual list of parking preferences. -/
def afterParking : List ℕ → List ℕ → List ℕ
  | [], occ => occ
  | p :: ps, occ => afterParking ps (firstFree occ p :: occ)

theorem disAux_append (u v occ : List ℕ) :
    disAux (u ++ v) occ = disAux u occ ++ disAux v (afterParking u occ) := by
  induction u generalizing occ with
  | nil => rfl
  | cons p ps ih => simp [disAux, afterParking, ih]

theorem parkAux_append (u v occ : List ℕ) :
    parkAux (u ++ v) occ = parkAux u occ ++ parkAux v (afterParking u occ) := by
  induction u generalizing occ with
  | nil => rfl
  | cons p ps ih => simp [parkAux, afterParking, ih]

theorem disAux_length (w occ : List ℕ) : (disAux w occ).length = w.length := by
  induction w generalizing occ with
  | nil => rfl
  | cons p ps ih => simp [disAux, ih]

theorem dis_length (w : List ℕ) : (dis w).length = w.length := by
  rw [← disAux_empty, disAux_length]

private theorem firstFree_self (occ : List ℕ) (p : ℕ) (h : p ∉ occ) :
    firstFree occ p = p := by
  obtain ⟨hl, _, hs⟩ := firstFree_least occ p
  apply le_antisymm ?_ hl
  by_contra! hn
  exact h (hs p le_rfl hn)

/-- Higher preferences cannot fill a previously vacant smaller spot. -/
theorem afterParking_avoid (w occ : List ℕ) (q : ℕ)
    (hp : ∀ x ∈ w, q < x) (hq : q ∉ occ) :
    q ∉ afterParking w occ := by
  induction w generalizing occ with
  | nil => exact hq
  | cons p ps ih =>
    apply ih
    · intro x hx
      exact hp x (by simp [hx])
    · have hh := (firstFree_least occ p).1
      have hn : q ≠ firstFree occ p := by
        have := hp p (by simp)
        omega
      simp [hn, hq]

/-- A completely zero-displacement prefix uses no preference twice, and no preference
    that was already occupied before it began. -/
theorem zero_displacements_distinct (w occ : List ℕ)
    (hzero : ∀ x ∈ disAux w occ, x = 0) :
    (∀ x ∈ w, x ∉ occ) ∧ ∀ x, w.count x ≤ 1 := by
  induction w generalizing occ with
  | nil => simp
  | cons p ps ih =>
    have hz := hzero (firstFree occ p - p) (by simp [disAux])
    obtain ⟨hl,hv,_⟩ := firstFree_least occ p
    have he : firstFree occ p = p := by omega
    have hp : p ∉ occ := by simpa [he] using hv
    have htail : ∀ x ∈ disAux ps (p :: occ), x = 0 := by
      intro x hx
      apply hzero x
      simp [disAux, he, hx]
    obtain ⟨hdis,hcnt⟩ := ih (p :: occ) htail
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hp
      · intro ho
        exact hdis x hx (by simp [ho])
    · intro x
      by_cases hh : x = p
      · subst x
        have hn : p ∉ ps := by
          intro hm
          exact hdis p hm (by simp)
        have hc : ps.count p = 0 := List.count_eq_zero.mpr hn
        simp [hc]
      · simpa [List.count_cons, hh, Ne.symm hh] using hcnt x

private theorem bounded {m : ℕ} {w : List ℕ} (h : IsStirling m w) :
    ∀ x ∈ w, 1 ≤ x ∧ x ≤ m := by
  intro x hx
  have hc : 0 < w.count x := List.count_pos_iff.mpr hx
  rw [h.2.1 x] at hc
  by_contra hn
  simp [hn] at hc

private theorem split_last_two {w : List ℕ} (h : 2 ≤ w.length) :
    ∃ pre a b, w = pre ++ [a,b] := by
  cases he : w.reverse with
  | nil =>
    have hempty : w = [] := by simpa using congrArg List.reverse he
    simp [hempty] at h
  | cons b rest =>
    cases hr : rest with
    | nil =>
      have hl := congrArg List.length he
      simp [hr] at hl
      omega
    | cons a t =>
      refine ⟨t.reverse,a,b,?_⟩
      have hh := congrArg List.reverse he
      simpa [hr, List.reverse_cons, List.append_assoc] using hh

/-- The last two prescribed large displacements force final preferences 2,1.
    The actual occupied-range and distinctness properties are explicit premises. -/
theorem forced_tail {m : ℕ} {w D : List ℕ} (hm : 6 ≤ m)
    (hw : IsStirling m w) (hbound : ∀ s ∈ spots w, s ≤ 2*m)
    (hnd : (spots w).Nodup)
    (hd : dis w = D ++ [2*m-3,2*m-1]) :
    ∃ pre, w = pre ++ [2,1] := by
  obtain ⟨pre,a,b,he⟩ := split_last_two (w := w) (by rw [hw.1]; omega)
  let occ := afterParking pre []
  let x := firstFree occ a
  let y := firstFree (x :: occ) b
  have hspots : spots w = parkAux pre [] ++ [x,y] := by
    rw [he]
    simp [spots, parkAux_append, parkAux, x, y, occ]
  have hread : dis w = disAux pre [] ++ [x-a,y-b] := by
    rw [← disAux_empty, he, disAux_append]
    simp [disAux, x, y, occ]
  have tailEq := congrArg (fun L : List ℕ => L.reverse.take 2) (hread.symm.trans hd)
  have hxy : y-b = 2*m-1 ∧ x-a = 2*m-3 := by
    simpa [List.reverse_append] using tailEq
  have hx := hbound x (by rw [hspots]; simp)
  have hy := hbound y (by rw [hspots]; simp)
  have ha := bounded hw a (by rw [he]; simp)
  have hb := bounded hw b (by rw [he]; simp)
  have hba : b = 1 ∧ y = 2*m := by omega
  obtain ⟨rfl,hyEq⟩ := hba
  have hne : x ≠ y := by
    intro hEq
    rw [hspots] at hnd
    have hsub : List.Sublist [x,y] (parkAux pre [] ++ [x,y]) := by
      simp
    have hh : ([x,y] : List ℕ).Nodup := hnd.sublist hsub
    simp [hEq] at hh
  have ha2 : a = 1 ∨ a = 2 := by omega
  rcases ha2 with rfl | rfl
  · have hc := hw.2.1 1
    rw [he] at hc
    simp [List.count_append, show 1 ≤ m by omega] at hc
    have hn : 1 ∉ pre := List.count_eq_zero.mp (by omega)
    have hpa : ∀ p ∈ pre, 1 < p := by
      intro p hp
      have h1 := bounded hw p (by rw [he]; simp [hp])
      have hne' : p ≠ 1 := fun heq => hn (heq ▸ hp)
      omega
    have hocc : 1 ∉ afterParking pre [] := afterParking_avoid pre [] 1 hpa (by simp)
    have hxEq : x = 1 := firstFree_self _ _ hocc
    omega
  · exact ⟨pre,he⟩

/-- Actual count and forbidden-pattern inverse for a smallest-label shell. -/
theorem stirling_unshell {n : ℕ} {u : List ℕ}
    (h : IsStirling (n+1) (shell u)) : IsStirling n u := by
  refine ⟨?_, ?_, ?_⟩
  · have hl := h.1
    simp [shell] at hl
    omega
  · intro v
    have hc := h.2.1 (v+1)
    have hmap : (u.map (fun x => x+1)).count (v+1) = u.count v :=
      List.count_map_of_injective u _ (by intro a b hab; omega) v
    by_cases hv : v = 0
    · subst v
      simp [shell, List.count_append, hmap] at hc ⊢
      omega
    · have hv1 : v+1 ≠ 1 := by omega
      calc
        u.count v = (u.map (fun x => x+1)).count (v+1) := hmap.symm
        _ = (shell u).count (v+1) := by
          simp [shell, List.count_append, hv]
        _ = (if 1 ≤ v+1 ∧ v+1 ≤ n+1 then 2 else 0) := hc
        _ = (if 1 ≤ v ∧ v ≤ n then 2 else 0) := by
          by_cases hb : 1 ≤ v ∧ v ≤ n
          · have hcond : 1 ≤ v+1 ∧ v+1 ≤ n+1 := by omega
            rw [ite_eq_left hcond, ite_eq_left hb]
          · have hcond : ¬ (1 ≤ v+1 ∧ v+1 ≤ n+1) := by omega
            rw [ite_eq_right hcond, ite_eq_right hb]
  · intro v x hx hs
    have hmap := hs.map (fun a => a+1)
    have hsub : List.Sublist [v+1,x+1,v+1] (shell u) := by
      have hh := (hmap.append (List.nil_sublist [1])).cons 1
      simpa [shell] using hh
    exact h.2.2 (v+1) (x+1) (by omega) hsub

/-- Forced shell inverse at the word level, with explicit actual occupied-range premises.
    The target shape only requires the two final large displacements and excludes a
    positive displacement before two later zeros. -/
theorem forced_shell {m : ℕ} {w D : List ℕ} (hm : 6 ≤ m)
    (hw : IsStirling m w) (hbound : ∀ s ∈ spots w, s ≤ 2*m)
    (hnd : (spots w).Nodup)
    (hd : dis w = D ++ [2*m-3,2*m-1])
    (hz : NoLateDoubleZero (dis w)) :
    ∃ u, w = shell u ∧ IsStirling (m-1) u := by
  obtain ⟨pre,he⟩ := forced_tail hm hw hbound hnd hd
  have c1 : pre.count 1 = 1 := by
    have hc := hw.2.1 1
    rw [he] at hc
    simp [List.count_append, show 1 ≤ m by omega] at hc
    omega
  have c2 : pre.count 2 = 1 := by
    have hc := hw.2.1 2
    rw [he] at hc
    simp [List.count_append, show 2 ≤ m by omega] at hc
    omega
  have hm1 : 1 ∈ pre := List.count_pos_iff.mp (by omega)
  obtain ⟨A,R,hpre⟩ := List.mem_iff_append.mp hm1
  have hA1 : 1 ∉ A := by
    rw [hpre] at c1
    simp only [List.count_append,List.count_cons,beq_self_eq_true,ite_true] at c1
    apply List.count_eq_zero.mp
    omega
  have hR1 : 1 ∉ R := by
    rw [hpre] at c1
    simp only [List.count_append,List.count_cons,beq_self_eq_true,ite_true] at c1
    apply List.count_eq_zero.mp
    omega
  have hA2 : 2 ∉ A := by
    intro ha
    have hsub : List.Sublist [2,1,2] w := by
      rw [he,hpre]
      have htail : List.Sublist [2] (R ++ [2,1]) := List.singleton_sublist.mpr (by simp)
      have hh := (List.singleton_sublist.mpr ha).append (htail.cons_cons 1)
      simpa [List.append_assoc] using hh
    exact hw.2.2 2 1 (by omega) hsub
  have hR2 : 2 ∈ R := by
    rw [hpre,List.count_append,List.count_cons] at c2
    have ha := List.count_eq_zero.mpr hA2
    simp [ha] at c2
    exact List.count_pos_iff.mp (by omega)
  obtain ⟨B,C,hr⟩ := List.mem_iff_append.mp hR2
  have hform : w = A ++ 1 :: (B ++ 2 :: (C ++ [2,1])) := by
    rw [he,hpre,hr]
    simp [List.append_assoc]
  have hB1 : 1 ∉ B := by intro h; exact hR1 (by rw [hr]; simp [h])
  have hB2 : 2 ∉ B := by
    rw [hpre,List.count_append,List.count_cons] at c2
    have ha := List.count_eq_zero.mpr hA2
    simp [ha,hr,List.count_append] at c2
    apply List.count_eq_zero.mp
    omega
  have hApos : ∀ x ∈ A, 2 < x := by
    intro x hx
    have hb := bounded hw x (by rw [hform]; simp [hx])
    have h1 : x ≠ 1 := fun heq => hA1 (heq ▸ hx)
    have h2 : x ≠ 2 := fun heq => hA2 (heq ▸ hx)
    omega
  have hBpos : ∀ x ∈ B, 2 < x := by
    intro x hx
    have hb := bounded hw x (by rw [hform]; simp [hx])
    have h1 : x ≠ 1 := fun heq => hB1 (heq ▸ hx)
    have h2 : x ≠ 2 := fun heq => hB2 (heq ▸ hx)
    omega
  let occ := afterParking A []
  have ho1 : 1 ∉ occ := afterParking_avoid A [] 1 (fun x hx => by have := hApos x hx; omega) (by simp)
  have ho2 : 2 ∉ occ := afterParking_avoid A [] 2 hApos (by simp)
  have hf1 : firstFree occ 1 = 1 := firstFree_self _ _ ho1
  let occ' := afterParking B (1 :: occ)
  have hp2 : 2 ∉ occ' := afterParking_avoid B (1 :: occ) 2 hBpos (by simp [ho2])
  have hf2 : firstFree occ' 2 = 2 := firstFree_self _ _ hp2
  have hread : dis w = disAux A [] ++ 0 ::
      (disAux B (1 :: occ) ++ 0 :: disAux (C ++ [2,1]) (2 :: occ')) := by
    rw [← disAux_empty,hform,disAux_append]
    change disAux A [] ++ disAux (1 :: (B ++ 2 :: (C ++ [2,1]))) occ = _
    rw [disAux,hf1,Nat.sub_self,disAux_append]
    change disAux A [] ++ 0 :: (disAux B (1 :: occ) ++
      disAux (2 :: (C ++ [2,1])) occ') = _
    rw [disAux,hf2,Nat.sub_self]
  have hzero : ∀ x ∈ disAux A [], x = 0 := by
    intro x hx
    by_contra hn
    have htail : List.Sublist [0] (disAux B (1 :: occ) ++ 0 :: disAux (C ++ [2,1]) (2 :: occ')) :=
      List.singleton_sublist.mpr (by simp)
    have hsub : List.Sublist [x,0,0] (dis w) := by
      rw [hread]
      exact (List.singleton_sublist.mpr hx).append (htail.cons_cons 0)
    exact hz x (Nat.pos_of_ne_zero hn) hsub
  have hAcnt := (zero_displacements_distinct A [] hzero).2
  have hAnil : A = [] := by
    by_contra hn
    obtain ⟨x,xs,hrA⟩ := List.exists_cons_of_ne_nil hn
    have hx : x ∈ A := by rw [hrA]; simp
    have hxp := hApos x hx
    have hxb := bounded hw x (by rw [hform]; simp [hx])
    have hc := hw.2.1 x
    rw [ite_eq_left hxb,he,hpre] at hc
    have hn1 : 1 ≠ x := by omega
    have hn2 : 2 ≠ x := by omega
    simp [List.count_append,hn1,hn2] at hc
    have hrc : 0 < (R ++ [2,1]).count x := by
      have hca := hAcnt x
      have hrest : (R ++ [2,1]).count x = R.count x := by
        simp [List.count_append,hn1,hn2]
      rw [hrest]
      omega
    have hxrest : x ∈ R ++ [2,1] := List.count_pos_iff.mp hrc
    have hsub : List.Sublist [x,1,x] w := by
      rw [he,hpre]
      have hh := (List.singleton_sublist.mpr hx).append
        ((List.singleton_sublist.mpr hxrest).cons_cons 1)
      simpa [List.append_assoc] using hh
    exact hw.2.2 x 1 (by omega) hsub
  -- The complete inner word is B ++ 2 :: C ++ [2], with no 1 and all labels positive.
  let mid := B ++ 2 :: (C ++ [2])
  have outer : w = 1 :: (mid ++ [1]) := by
    rw [hform,hAnil]
    simp [mid,List.append_assoc]
  have hmid : ∀ x ∈ mid, 1 < x := by
    intro x hx
    have hb := bounded hw x (by rw [outer]; simp [hx])
    have hn : x ≠ 1 := by
      intro heq
      subst x
      have hc := hw.2.1 1
      rw [outer] at hc
      simp [List.count_append,show 1 ≤ m by omega] at hc
      have hh : 0 < mid.count 1 := List.count_pos_iff.mpr hx
      omega
    omega
  let u := mid.map (fun x => x-1)
  have hmap_inv (v : List ℕ) (hp : ∀ x ∈ v, 1 < x) :
      (v.map (fun x => x-1)).map (fun x => x+1) = v := by
    induction v with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons]
      have hx := hp x (by simp)
      have hxs : ∀ y ∈ xs, 1 < y := fun y hy => hp y (by simp [hy])
      rw [ih hxs]
      congr 1
      omega
  have hu : u.map (fun x => x+1) = mid := hmap_inv mid hmid
  have hs : w = shell u := by simpa [shell,hu] using outer
  refine ⟨u,hs,?_⟩
  have hmEq : m = (m-1)+1 := by omega
  rw [hmEq,hs] at hw
  exact stirling_unshell hw

/-- Exact inverse on the displacement fibre when the inner vector is prescribed. -/
theorem forced_shell_dis {m : ℕ} {w D P : List ℕ}
    (hm : 6 ≤ m) (hw : IsStirling m w)
    (hbound : ∀ s ∈ spots w, s ≤ 2*m) (hnd : (spots w).Nodup)
    (hinner : D = P ++ [2*m-3])
    (hd : dis w = 0 :: (D ++ [2*m-1]))
    (hz : NoLateDoubleZero (dis w)) :
    ∃ u, w = shell u ∧ IsStirling (m-1) u ∧ dis u = D := by
  have htail : dis w = (0 :: P) ++ [2*m-3,2*m-1] := by
    rw [hd,hinner]
    simp [List.append_assoc]
  obtain ⟨u,hs,hu⟩ := forced_shell hm hw hbound hnd htail hz
  have hpos : ∀ x ∈ u, 0 < x := by
    intro x hx
    have := bounded hu x hx
    omega
  have hp := shell_dis_prefix u hpos
  rw [← hs,hd] at hp
  have hlen : D.length = u.length := by
    have h₁ := congrArg List.length hd
    have h₂ := hw.1
    have h₃ := hu.1
    rw [dis_length] at h₁
    simp at h₁
    omega
  have hp' : (0 :: (D ++ [2*m-1])).take (u.length+1) = 0 :: D := by
    rw [← hlen]
    simp
  rw [hp'] at hp
  exact ⟨u,hs,hu,(List.cons.inj hp).2.symm⟩

/-- Forward Stirling membership under the actual smallest-label shell. -/
theorem stirling_shell {n : ℕ} {u : List ℕ} (h : IsStirling n u) :
    IsStirling (n+1) (shell u) := by
  have hn1 : 1 ∉ u.map (fun x => x+1) := by
    intro hm
    obtain ⟨x,hx,he⟩ := List.mem_map.mp hm
    have := bounded h x hx
    omega
  have hc1 : (shell u).count 1 = 2 := by
    have hc := List.count_eq_zero.mpr hn1
    simp [shell,List.count_append,hc]
  refine ⟨?_, ?_, ?_⟩
  · simp [shell,h.1]
    omega
  · intro v
    by_cases h0 : v = 0
    · subst v
      rw [ite_eq_right (by omega : ¬ (1 ≤ (0:ℕ) ∧ 0 ≤ n+1))]
      apply List.count_eq_zero.mpr
      intro hs
      simp [shell] at hs
    · by_cases h1 : v = 1
      · subst v
        rw [ite_eq_left (by omega : 1 ≤ (1:ℕ) ∧ 1 ≤ n+1)]
        exact hc1
      · have hv : 1 < v := by omega
        have hm : (u.map (fun x => x+1)).count (v-1+1) = u.count (v-1) :=
          List.count_map_of_injective u _ (by intro a b he; omega) (v-1)
        have he : v-1+1 = v := by omega
        rw [he] at hm
        have hc : (shell u).count v = u.count (v-1) := by
          simp [shell,List.count_append,Ne.symm h1,hm]
        rw [hc,h.2.1 (v-1)]
        by_cases hb : 1 ≤ v ∧ v ≤ n+1
        · have hb' : 1 ≤ v-1 ∧ v-1 ≤ n := by omega
          rw [ite_eq_left hb',ite_eq_left hb]
        · have hb' : ¬ (1 ≤ v-1 ∧ v-1 ≤ n) := by omega
          rw [ite_eq_right hb',ite_eq_right hb]
  · intro v x hx hs
    have hv : v ∈ shell u := hs.subset (by simp)
    have hxm : x ∈ shell u := hs.subset (by simp)
    have pos (a : ℕ) (ha : a ∈ shell u) : 0 < a := by
      simp [shell] at ha
      rcases ha with rfl | hm | rfl
      · omega
      · obtain ⟨b,hb,rfl⟩ := hm
        omega
      · omega
    have hposv := pos v hv
    have hposx := pos x hxm
    by_cases h1 : v = 1
    · have he : x = 1 := by omega
      subst v
      subst x
      have hh := hs.count_le 1
      rw [hc1] at hh
      simp at hh
    · have ht : List.Sublist [v,x,v] (u.map (fun a => a+1) ++ [1]) := by
        rcases List.sublist_cons_iff.mp hs with hh | ⟨l,he,_⟩
        · exact hh
        · exact False.elim (h1 ((List.cons.inj he).1))
      have hr : List.Sublist [v,x,v] (1 :: (u.map (fun a => a+1)).reverse) := by
        simpa using ht.reverse
      have hrt : List.Sublist [v,x,v] (u.map (fun a => a+1)).reverse := by
        rcases List.sublist_cons_iff.mp hr with hh | ⟨l,he,_⟩
        · exact hh
        · exact False.elim (h1 ((List.cons.inj he).1))
      have hin : List.Sublist [v,x,v] (u.map (fun a => a+1)) := by simpa using hrt.reverse
      have hd := hin.map (fun a => a-1)
      have hmap_aux (l : List ℕ) :
          (l.map (fun a => a+1)).map (fun a => a-1) = l := by
        induction l with
        | nil => rfl
        | cons a l ih =>
          simp only [List.map_cons]
          rw [ih]
          simp
      rw [hmap_aux u] at hd
      exact h.2.2 (v-1) (x-1) (by omega) hd

/-- The actual parking spot list is insensitive to the order of occupied spots. -/
theorem parkAux_mem_congr (w occ occ' : List ℕ)
    (h : ∀ x, x ∈ occ ↔ x ∈ occ') : parkAux w occ = parkAux w occ' := by
  induction w generalizing occ occ' with
  | nil => rfl
  | cons p ps ih =>
    simp only [parkAux]
    rw [firstFree_mem_congr occ occ' p h]
    congr 1
    apply ih
    intro x
    simp [h x]

/-- Actual translated spots, not only their displacements. -/
theorem parkAux_shift (w occ : List ℕ) (hpos : ∀ x ∈ w, 0 < x) :
    parkAux (w.map (fun x => x+1)) (shiftOcc occ) =
      (parkAux w occ).map (fun x => x+1) := by
  induction w generalizing occ with
  | nil => rfl
  | cons p ps ih =>
    have hp := hpos p (by simp)
    have hps : ∀ x ∈ ps, 0 < x := fun x hx => hpos x (by simp [hx])
    simp only [List.map_cons,parkAux]
    rw [firstFree_shift occ p hp]
    have hocc : ∀ x, x ∈ (firstFree occ p+1) :: shiftOcc occ ↔
        x ∈ shiftOcc (firstFree occ p :: occ) := by
      intro x
      simp [shiftOcc, or_left_comm]
    rw [parkAux_mem_congr _ _ _ hocc, ih _ hps]

/-- The final occupied set contains precisely the prior spots and the actual new spots. -/
theorem afterParking_mem (w occ : List ℕ) (s : ℕ) :
    s ∈ afterParking w occ ↔ s ∈ occ ∨ s ∈ parkAux w occ := by
  induction w generalizing occ with
  | nil => simp [afterParking,parkAux]
  | cons p ps ih =>
    simp only [afterParking,parkAux,ih,List.mem_cons]
    tauto

/-- Exact full displacement of the shell, consuming the actual occupied range theorem. -/
theorem shell_dis_full {n : ℕ} {u : List ℕ} (h : IsStirling n u) :
    dis (shell u) = 0 :: (dis u ++ [2*n+1]) := by
  have hpos : ∀ x ∈ u, 0 < x := by
    intro x hx
    have := bounded h x hx
    omega
  have htrans := parkAux_shift u [] hpos
  change parkAux (u.map (fun x => x+1)) [1] =
    (spots u).map (fun x => x+1) at htrans
  let occ := afterParking (u.map (fun x => x+1)) [1]
  have hocc (s : ℕ) : s ∈ occ ↔ 1 ≤ s ∧ s ≤ 2*n+1 := by
    change s ∈ afterParking (u.map (fun x => x+1)) [1] ↔ _
    rw [afterParking_mem,htrans]
    simp only [List.mem_singleton,List.mem_map]
    constructor
    · rintro (rfl | ⟨x,hx,rfl⟩)
      · omega
      · have hxr := (stirling_spots_mem_iff h x).mp hx
        omega
    · intro hs
      by_cases he : s = 1
      · exact Or.inl he
      · refine Or.inr ⟨s-1,?_,by omega⟩
        exact (stirling_spots_mem_iff h (s-1)).mpr (by omega)
  have hlast : firstFree occ 1 = 2*n+2 := by
    obtain ⟨hl,hv,hs⟩ := firstFree_least occ 1
    apply le_antisymm
    · by_contra! hn
      have hbad := hs (2*n+2) (by omega) hn
      have := (hocc (2*n+2)).mp hbad
      omega
    · by_contra! hn
      exact hv ((hocc (firstFree occ 1)).mpr (by omega))
  rw [← disAux_empty, ← disAux_empty]
  have hfirst : firstFree [] 1 = 1 := rfl
  change disAux (1 :: (u.map (fun x => x+1) ++ [1])) [] = _
  rw [disAux,hfirst,Nat.sub_self,disAux_append]
  change 0 :: (disAux (u.map (fun x => x+1)) (shiftOcc []) ++
    disAux [1] occ) = 0 :: (disAux u [] ++ [2*n+1])
  rw [disAux_shift u [] hpos]
  simp [disAux,hlast]

/-- Unified actual inverse with the proven occupied range and distinctness supplier. -/
theorem forced_shell_dis_actual {m : ℕ} {w D P : List ℕ}
    (hm : 6 ≤ m) (hw : IsStirling m w)
    (hinner : D = P ++ [2*m-3])
    (hd : dis w = 0 :: (D ++ [2*m-1]))
    (hz : NoLateDoubleZero (dis w)) :
    ∃ u, w = shell u ∧ IsStirling (m-1) u ∧ dis u = D := by
  apply forced_shell_dis hm hw
  · intro s hs
    exact ((stirling_spots_mem_iff hw s).mp hs).2
  · exact stirling_spots_nodup hw
  · exact hinner
  · exact hd
  · exact hz

/-- Exact fibre bijection by the smallest-label shell for the wrapped-target shape. -/
theorem shell_fibre_iff {n : ℕ} {w D P : List ℕ}
    (hn : 5 ≤ n) (ht : D = P ++ [2*n-1])
    (hz : NoLateDoubleZero D) :
    (IsStirling (n+1) w ∧ dis w = 0 :: (D ++ [2*n+1])) ↔
      ∃ u, IsStirling n u ∧ dis u = D ∧ w = shell u := by
  constructor
  · rintro ⟨hw,hd⟩
    have hshape : D = P ++ [2*(n+1)-3] := by
      rw [show 2*(n+1)-3 = 2*n-1 by omega]
      exact ht
    have hd' : dis w = 0 :: (D ++ [2*(n+1)-1]) := by
      rw [show 2*(n+1)-1 = 2*n+1 by omega]
      exact hd
    have hz' : NoLateDoubleZero (dis w) := by
      rw [hd]
      exact zero_pattern_wrap hz (by omega)
    obtain ⟨u,hs,hu,hdU⟩ := forced_shell_dis_actual (m := n+1) (by omega)
      hw hshape hd' hz'
    exact ⟨u,by simpa using hu,hdU,hs⟩
  · rintro ⟨u,hu,hD,rfl⟩
    exact ⟨stirling_shell hu,by rw [shell_dis_full hu,hD]⟩

#print axioms seed_zero_pattern
#print axioms zero_pattern_wrap
#print axioms disAux_append
#print axioms parkAux_append
#print axioms disAux_length
#print axioms dis_length
#print axioms afterParking_avoid
#print axioms zero_displacements_distinct
#print axioms forced_tail
#print axioms stirling_unshell
#print axioms forced_shell
#print axioms forced_shell_dis
#print axioms stirling_shell
#print axioms parkAux_mem_congr
#print axioms parkAux_shift
#print axioms afterParking_mem
#print axioms shell_dis_full
#print axioms forced_shell_dis_actual
#print axioms shell_fibre_iff

end D5.S3.Combinatorics.Parking.StirlingForcedShell
