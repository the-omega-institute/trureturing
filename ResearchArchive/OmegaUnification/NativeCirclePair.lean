import NativeDyadic

namespace NativeCirclePair
open NativeWords

theorem centered (x : ℝ) : ∃ m : ℤ, circular x = |x-256*(m:ℝ)| ∧ |x-256*(m:ℝ)| ≤ 128 := by
  let m := ⌊x/256+1/2⌋
  have h : |x-256*(m:ℝ)| ≤ 128 := by
    unfold m
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (x/256+1/2),Int.lt_floor_add_one (x/256+1/2)]
  have he := circular_shift (x-256*(m:ℝ)) m
  rw [sub_add_cancel,circular_small _ h] at he
  exact ⟨m,he,h⟩

theorem reverse_circle (x : ℝ) : circular (-x) = circular x := by
  obtain ⟨m,he,h⟩ := centered x
  have hn := circular_shift (-(x-256*(m:ℝ))) (-m)
  rw [Int.cast_neg,show -(x-256*(m:ℝ))+256*(-(m:ℝ)) = -x by ring,
    circular_small (-(x-256*(m:ℝ))) (by rwa [abs_neg]),abs_neg] at hn
  exact hn.trans he.symm

theorem single_iff (x y : ℝ) :
    circular x = circular y ↔
      (∃ m : ℤ, x-y = 256*(m:ℝ)) ∨ (∃ m : ℤ, x+y = 256*(m:ℝ)) := by
  constructor
  · intro h
    obtain ⟨m,hm,_⟩ := centered x
    obtain ⟨n,hn,_⟩ := centered y
    rw [hm,hn] at h
    rcases abs_eq_abs.mp h with h | h
    · left; exact ⟨m-n,by rw [Int.cast_sub]; linarith⟩
    · right; exact ⟨m+n,by rw [Int.cast_add]; linarith⟩
  · rintro (⟨m,hm⟩ | ⟨m,hm⟩)
    · rw [show x = y+256*(m:ℝ) by linarith,circular_shift]
    · rw [show x = -y+256*(m:ℝ) by linarith,circular_shift,reverse_circle]

noncomputable def readPair (a x : ℝ) := (circular x,circular (x+a))

theorem pair_iff (a x y : ℝ) (ha : ∀ m : ℤ, 2*a ≠ 256*(m:ℝ)) :
    readPair a x = readPair a y ↔ ∃ m : ℤ, x-y = 256*(m:ℝ) := by
  simp only [readPair,Prod.mk.injEq,single_iff]
  constructor
  · rintro ⟨h,g⟩
    rcases h with h | ⟨m,hm⟩
    · exact h
    rcases g with ⟨n,hn⟩ | ⟨n,hn⟩
    · exact ⟨n,by linarith⟩
    · exact False.elim (ha (n-m) (by rw [Int.cast_sub]; linarith))
  · rintro ⟨m,hm⟩
    exact ⟨Or.inl ⟨m,hm⟩,Or.inl ⟨m,by linarith⟩⟩

theorem quarter (x y : ℝ) :
    readPair 64 x = readPair 64 y ↔ ∃ m : ℤ, x-y = 256*(m:ℝ) := by
  apply pair_iff
  intro m h
  rcases le_or_gt m 0 with h' | h'
  · linarith [show (m:ℝ) ≤ 0 by exact_mod_cast h']
  · linarith [show (1:ℝ) ≤ m by exact_mod_cast (show 1 ≤ m by omega)]

#print axioms single_iff
#print axioms pair_iff
#print axioms quarter
theorem separation_iff (a : ℝ) :
    (∀ x y : ℝ, readPair a x = readPair a y → ∃ m : ℤ, x-y = 256*(m:ℝ)) ↔
      ∀ m : ℤ, 2*a ≠ 256*(m:ℝ) := by
  constructor
  · intro h m hm
    have he : readPair a 1 = readPair a (-1) := by
      unfold readPair
      apply Prod.ext
      · exact (reverse_circle 1).symm
      · exact (single_iff (1+a) (-1+a)).mpr (Or.inr ⟨m,by linarith⟩)
    obtain ⟨n,hn⟩ := h 1 (-1) he
    rcases le_or_gt n 0 with h' | h'
    · linarith [show (n:ℝ) ≤ 0 by exact_mod_cast h']
    · linarith [show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega)]
  · exact fun ha x y => (pair_iff a x y ha).mp

#print axioms separation_iff
theorem circle_le (x : ℝ) (m : ℤ) : circular x ≤ |x-256*(m:ℝ)| := by
  unfold circular
  exact ciInf_le ⟨0,by rintro _ ⟨i,rfl⟩; exact abs_nonneg _⟩ m

theorem folded_bound (x y : ℝ) :
    circular (x-y) ≤ |circular x-circular y| ∨
      circular (x+y) ≤ |circular x-circular y| := by
  obtain ⟨m,hx,_⟩ := centered x
  obtain ⟨n,hy,_⟩ := centered y
  rw [hx,hy]
  have h (u v : ℝ) : |u-v| = abs (|u|-|v|) ∨ |u+v| = abs (|u|-|v|) := by
    rcases le_total 0 u with hu|hu <;> rcases le_total 0 v with hv|hv
    · left; rw [abs_of_nonneg hu,abs_of_nonneg hv]
    · right; rw [abs_of_nonneg hu,abs_of_nonpos hv,sub_neg_eq_add]
    · right; rw [abs_of_nonpos hu,abs_of_nonneg hv,show -u-v = -(u+v) by ring,abs_neg]
    · left; rw [abs_of_nonpos hu,abs_of_nonpos hv,neg_sub_neg,abs_sub_comm]
  rcases h (x-256*(m:ℝ)) (y-256*(n:ℝ)) with h|h
  · left
    refine (circle_le _ (m-n)).trans_eq ?_
    rw [← h,Int.cast_sub]
    congr 1
    ring
  · right
    refine (circle_le _ (m+n)).trans_eq ?_
    rw [← h,Int.cast_add]
    congr 1
    ring

#print axioms folded_bound
theorem triangle (x y : ℝ) : circular (x-y) ≤ circular x + circular y := by
  obtain ⟨m,hm,_⟩ := centered x
  obtain ⟨n,hn,_⟩ := centered y
  refine (circle_le _ (m-n)).trans ?_
  rw [Int.cast_sub,hm,hn,show x-y-256*((m:ℝ)-n) = (x-256*m)-(y-256*n) by ring]
  exact abs_sub _ _

noncomputable def discrepancy (x y : ℝ) :=
  max |circular x-circular y| |circular (x+64)-circular (y+64)|

theorem quarter_bound (x y : ℝ) :
    circular (x-y) ≤ discrepancy x y ∨ 64 ≤ discrepancy x y := by
  have h₁ : |circular x-circular y| ≤ discrepancy x y := le_max_left _ _
  have h₂ : |circular (x+64)-circular (y+64)| ≤ discrepancy x y := le_max_right _ _
  rcases folded_bound x y with h|h
  · exact Or.inl (h.trans h₁)
  rcases folded_bound (x+64) (y+64) with g|g
  · rw [add_sub_add_right_eq_sub] at g
    exact Or.inl (g.trans h₂)
  have ht := triangle (x+64+(y+64)) (x+y)
  rw [show x+64+(y+64)-(x+y) = 128 by ring,circular_small 128 (by norm_num),
    abs_of_pos (by norm_num : (0:ℝ) < 128)] at ht
  exact Or.inr (by linarith)

theorem quarter_stable (x y : ℝ) : circular (x-y) ≤ 2*discrepancy x y := by
  rcases quarter_bound x y with h|h
  · have hn : 0 ≤ discrepancy x y := (abs_nonneg _).trans (le_max_left _ _)
    linarith
  obtain ⟨m,he,hm⟩ := centered (x-y)
  exact he.le.trans (hm.trans (by linarith))

#print axioms triangle
#print axioms quarter_stable
theorem nonexpanding (x y : ℝ) : |circular x-circular y| ≤ circular (x-y) := by
  have h := triangle x (x-y)
  rw [sub_sub_cancel] at h
  have g := triangle y (y-x)
  rw [sub_sub_cancel,← neg_sub x y,reverse_circle] at g
  rw [abs_le]
  constructor <;> linarith

theorem local_isometry (x y : ℝ) (h : discrepancy x y < 64) :
    circular (x-y) = discrepancy x y := by
  apply le_antisymm ((quarter_bound x y).resolve_right h.not_ge)
  apply max_le (nonexpanding x y)
  simpa only [add_sub_add_right_eq_sub] using nonexpanding (x+64) (y+64)

theorem sharp_example : discrepancy 32 160 = 64 ∧ circular (32-160) = 128 := by
  have h (x : ℝ) (hx : |x-256| ≤ 128) : circular x = |x-256| := by
    have e := circular_shift (x-256) 1
    rw [Int.cast_one,mul_one,sub_add_cancel,circular_small _ hx] at e
    exact e
  unfold discrepancy
  rw [h 160 (by norm_num),h (160+64) (by norm_num),
    circular_small 32 (by norm_num),circular_small (32+64) (by norm_num),
    circular_small (32-160) (by norm_num)]
  norm_num

theorem optimal_factor (K : ℝ) (h : ∀ x y, circular (x-y) ≤ K*discrepancy x y) : 2 ≤ K := by
  have he := h 32 160
  rw [sharp_example.1,sharp_example.2] at he
  linarith

#print axioms local_isometry
#print axioms optimal_factor
noncomputable def separation (a x y : ℝ) :=
  max |circular x-circular y| |circular (x+a)-circular (y+a)|

theorem alternative (a x y : ℝ) :
    circular (x-y) ≤ separation a x y ∨ circular (2*a) ≤ 2*separation a x y := by
  have h₁ : |circular x-circular y| ≤ separation a x y := le_max_left _ _
  have h₂ : |circular (x+a)-circular (y+a)| ≤ separation a x y := le_max_right _ _
  rcases folded_bound x y with h|h
  · exact Or.inl (h.trans h₁)
  rcases folded_bound (x+a) (y+a) with g|g
  · rw [add_sub_add_right_eq_sub] at g
    exact Or.inl (g.trans h₂)
  have ht := triangle (x+a+(y+a)) (x+y)
  rw [show x+a+(y+a)-(x+y) = 2*a by ring] at ht
  exact Or.inr (by linarith)

theorem antipodes (a : ℝ) :
    ∃ x y, circular (x-y) = 128 ∧ 2*separation a x y ≤ circular (2*a) := by
  obtain ⟨m,hm,_⟩ := centered (2*a)
  let b := a-128*(m:ℝ)
  have he : circular (2*a) = 2*|b| := by
    rw [hm,show 2*a-256*(m:ℝ) = 2*b by unfold b; ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  let x := 64-b/2
  let y := -64-b/2
  refine ⟨x,y,?_,?_⟩
  · rw [show x-y = 128 by unfold x y; ring,circular_small _ (by norm_num)]
    norm_num
  have h (u v : ℝ) (k : ℤ) : |circular u-circular v| ≤ |u+v-256*(k:ℝ)| := by
    have hg := nonexpanding u (-v)
    rw [reverse_circle,sub_neg_eq_add] at hg
    exact hg.trans (circle_le _ k)
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply max_le
  · apply (h x y 0).trans_eq
    rw [show x+y-256*((0:ℤ):ℝ) = -b by unfold x y; push_cast; ring,abs_neg]
  · apply (h (x+a) (y+a) m).trans_eq
    congr 1
    unfold x y b
    ring

#print axioms alternative
#print axioms antipodes
theorem factor_iff (a K : ℝ) (hk : 0 ≤ K) :
    (∀ x y, circular (x-y) ≤ K*separation a x y) ↔ 256 ≤ K*circular (2*a) := by
  constructor
  · intro h
    obtain ⟨x,y,he,hu⟩ := antipodes a
    linarith only [he,h x y,mul_le_mul_of_nonneg_left hu hk]
  · intro h x y
    obtain ⟨m,hm,hb⟩ := centered (2*a)
    have hk' : 1 ≤ K := by
      linarith [mul_le_mul_of_nonneg_left (hm.le.trans hb) hk]
    rcases alternative a x y with hu|hu
    · have hp : 0 ≤ separation a x y := (abs_nonneg _).trans (le_max_left _ _)
      exact hu.trans (le_mul_of_one_le_left hp hk')
    obtain ⟨n,hn,hc⟩ := centered (x-y)
    linarith only [h,hn,hc,mul_le_mul_of_nonneg_left hu hk]

theorem minimizers (a : ℝ) :
    (∀ x y, circular (x-y) ≤ 2*separation a x y) ↔
      ∃ k : ℤ, a = 64+128*(k:ℝ) := by
  rw [factor_iff a 2 (by norm_num)]
  constructor
  · intro h
    obtain ⟨m,he,hm⟩ := centered (2*a)
    have ha : |2*a-256*(m:ℝ)| = 128 := by linarith
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 128)).mp ha with g|g
    · exact ⟨m,by linarith⟩
    · exact ⟨m-1,by push_cast; linarith⟩
  · rintro ⟨k,rfl⟩
    rw [show 2*(64+128*(k:ℝ)) = 128+256*(k:ℝ) by ring,circular_shift,
      circular_small _ (by norm_num)]
    norm_num

#print axioms factor_iff
#print axioms minimizers
def fits (a ε x : ℝ) (z : ℝ × ℝ) : Prop :=
  |z.1-circular x| ≤ ε ∧ |z.2-circular (x+a)| ≤ ε

def shared (a ε x y : ℝ) : Prop := ∃ z, fits a ε x z ∧ fits a ε y z

theorem shared_iff (a ε x y : ℝ) : shared a ε x y ↔ separation a x y ≤ 2*ε := by
  have bound (u v z : ℝ) (h : |z-u| ≤ ε) (g : |z-v| ≤ ε) : |u-v| ≤ 2*ε := by
    rw [abs_le] at h g ⊢
    constructor <;> linarith
  have mid (u v : ℝ) (h : |u-v| ≤ 2*ε) :
      |(u+v)/2-u| ≤ ε ∧ |(u+v)/2-v| ≤ ε := by
    rw [abs_le] at h
    rw [abs_le,abs_le]
    constructor <;> constructor <;> linarith
  constructor
  · rintro ⟨z,⟨hx,hx'⟩,hy,hy'⟩
    exact max_le (bound _ _ _ hx hy) (bound _ _ _ hx' hy')
  · intro h
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
    obtain ⟨hx,hy⟩ := mid _ _ h₁
    obtain ⟨hx',hy'⟩ := mid _ _ h₂
    exact ⟨((circular x+circular y)/2,(circular (x+a)+circular (y+a))/2),
      ⟨hx,hx'⟩,hy,hy'⟩

theorem antipodal_threshold (a ε : ℝ) :
    (∃ x y, circular (x-y) = 128 ∧ shared a ε x y) ↔ circular (2*a) ≤ 4*ε := by
  constructor
  · rintro ⟨x,y,he,h⟩
    have hs := (shared_iff a ε x y).mp h
    obtain ⟨m,hm,hb⟩ := centered (2*a)
    rcases alternative a x y with h|h <;> linarith
  · intro h
    obtain ⟨x,y,he,hu⟩ := antipodes a
    exact ⟨x,y,he,(shared_iff a ε x y).mpr (by linarith)⟩

#print axioms shared_iff
#print axioms antipodal_threshold
theorem ambiguity_diameter (a ε : ℝ) (he : 0 ≤ ε) :
    IsGreatest {d | ∃ x y, circular (x-y) = d ∧ shared a ε x y}
      (if circular (2*a) ≤ 4*ε then 128 else 2*ε) := by
  obtain ⟨m,hm,hb⟩ := centered (2*a)
  split
  next h =>
    refine ⟨(antipodal_threshold a ε).mpr h,?_⟩
    rintro _ ⟨x,y,rfl,_⟩
    obtain ⟨_,hu,hv⟩ := centered (x-y)
    exact hu.le.trans hv
  next h =>
    have hs : circular (2*ε-0) = 2*ε := by
      rw [sub_zero,circular_small _ (by rw [abs_of_nonneg (by positivity)]; linarith),
        abs_of_nonneg (by positivity)]
    refine ⟨⟨2*ε,0,hs,(shared_iff _ _ _ _).mpr ?_⟩,?_⟩
    · apply max_le ((nonexpanding _ _).trans_eq hs)
      have hu := nonexpanding (2*ε+a) (0+a)
      rw [add_sub_add_right_eq_sub,hs] at hu
      exact hu
    · rintro _ ⟨x,y,rfl,hxy⟩
      have hu := (shared_iff _ _ _ _).mp hxy
      rcases alternative a x y with g|g
      · exact g.trans hu
      · exfalso; apply h; linarith

theorem quarter_diameter (ε : ℝ) (he : 0 ≤ ε) :
    IsGreatest {d | ∃ x y, circular (x-y) = d ∧ shared 64 ε x y}
      (if ε < 32 then 2*ε else 128) := by
  have h := ambiguity_diameter 64 ε he
  rw [circular_small _ (by norm_num),abs_of_pos (by norm_num : (0:ℝ) < 2*64)] at h
  split_ifs at h ⊢ <;> first | exact h | exfalso; linarith

#print axioms ambiguity_diameter
#print axioms quarter_diameter
noncomputable def label (g : Fin 64) : ℝ := 4*(g.val:ℝ)+2

theorem reverse_label (g : Fin 64) :
    label ⟨63-g.val,by omega⟩ = 256-label g := by
  unfold label
  simp only [Nat.cast_sub (show g.val ≤ 63 by omega)]
  push_cast
  ring

theorem label_spacing (g h : Fin 64) (hne : g ≠ h) :
    4 ≤ circular (label g-label h) := by
  obtain ⟨m,he,_⟩ := centered (label g-label h)
  rw [he,le_abs]
  have hs : (g.val:ℤ)-h.val-64*m ≥ 1 ∨ (g.val:ℤ)-h.val-64*m ≤ -1 := by
    have hval : g.val ≠ h.val := fun e => hne (Fin.ext e)
    omega
  unfold label
  rcases hs with hp | hn
  · left
    have e : (1:ℝ) ≤ (g.val:ℝ)-(h.val:ℝ) - 64*(m:ℝ) := by exact_mod_cast hp
    linarith
  · right
    have e : (g.val:ℝ)-(h.val:ℝ) - 64*(m:ℝ) ≤ -1 := by exact_mod_cast hn
    linarith

#print axioms reverse_label
#print axioms label_spacing
theorem label_threshold (ε : ℝ) :
    (∀ g h : Fin 64, shared 64 ε (label g) (label h) → g = h) ↔ ε < 2 := by
  constructor
  · intro unique
    by_contra! he
    have hs : shared 64 ε (label 0) (label 1) := by
      apply (shared_iff _ _ _ _).mpr
      have h : circular (label 0-label 1) ≤ 2*ε := by
        rw [show label 0-label 1 = -4 by norm_num [label],circular_small _ (by norm_num)]
        norm_num
        linarith
      apply max_le ((nonexpanding _ _).trans h)
      have hu := nonexpanding (label 0+64) (label 1+64)
      rw [add_sub_add_right_eq_sub] at hu
      exact hu.trans h
    exact (by decide : (0 : Fin 64) ≠ 1) (unique 0 1 hs)
  · intro he g h hs
    by_contra hn
    have hu : discrepancy (label g) (label h) ≤ 2*ε := (shared_iff _ _ _ _).mp hs
    have hl := label_spacing g h hn
    rcases quarter_bound (label g) (label h) with hb|hb <;> linarith

theorem reverse_collision (g : Fin 64) :
    circular (label ⟨63-g.val,by omega⟩) = circular (label g) := by
  apply (single_iff _ _).mpr
  exact Or.inr ⟨1,by rw [reverse_label]; norm_num⟩

#print axioms label_threshold
#print axioms reverse_collision
end NativeCirclePair
