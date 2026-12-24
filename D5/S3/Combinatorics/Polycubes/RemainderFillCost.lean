/- GID: D5/S3/Combinatorics/Polycubes/RemainderFillCost
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/RemainderFillCost
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Residue windows compute the exact fixed-probe fill cost table in linearly many position visits. -/
import D5.S3.Combinatorics.Polycubes.MultiGapFill
import Mathlib.Data.Int.Order.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.RemainderFillCost

open D5.S3.Combinatorics.Polycubes.MultiGapFill

/-- A finite interval of positive-count choices with an affine cost, subject to a lower demand. -/
private def rowCandidate (V : ℕ → Option ℤ) (g t l u : ℕ) (s b z : ℤ) : Prop :=
  ∃ p y, l ≤ p ∧ p ≤ u ∧ V (t-g*p) = some y ∧ z = s*p+b+y

private def windowCandidate (V : ℕ → Option ℤ) (g k d l u : ℕ) (s b z : ℤ) : Prop :=
  ∃ q y, q+l ≤ k ∧ k ≤ q+u ∧ V (g*q+d) = some y ∧ z = s*k+b+(y-s*q)

private def saturatedMinimum (V : ℕ → Option ℤ) (k d l u : ℕ) (s b z : ℤ) : Prop :=
  let p₀ := max l (k+if d=0 then 0 else 1)
  p₀ ≤ u ∧ ∃ y, V 0 = some y ∧ z = s*p₀+b+y

private theorem saturation_iff {g k d p : ℕ} (hd : d < g) :
    g*k+d ≤ g*p ↔ k+(if d=0 then 0 else 1) ≤ p := by
  have hg : 0 < g := Nat.zero_lt_of_lt hd
  by_cases h₀ : d = 0
  · simp only [h₀, ite_true, Nat.add_zero]
    exact ⟨fun h => Nat.le_of_mul_le_mul_left h hg, Nat.mul_le_mul_left g⟩
  · simp only [h₀, ite_false]
    constructor
    · intro h
      by_contra hp
      have hkp : p ≤ k := by omega
      have hmul := Nat.mul_le_mul_left g hkp
      omega
    · intro hp
      have hmul := Nat.mul_le_mul_left g hp
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega

private theorem nonsaturated_iff (V : ℕ → Option ℤ) (g k d l u : ℕ)
    (s b z : ℤ) :
    (∃ p y, l ≤ p ∧ p ≤ u ∧ p ≤ k ∧ V ((g*k+d)-g*p) = some y ∧ z = s*p+b+y) ↔
      windowCandidate V g k d l u s b z := by
  constructor
  · rintro ⟨p,y,hl,hu,hk,hV,rfl⟩
    have hdecomp : g*k+d-g*p = g*(k-p)+d := by
      rw [Nat.mul_sub_left_distrib, Nat.add_comm (g*k) d, Nat.add_sub_assoc (Nat.mul_le_mul_left _ hk)]
      omega
    rw [hdecomp] at hV
    refine ⟨k-p,y,by omega,by omega,hV,?_⟩
    rw [Nat.cast_sub hk]
    ring
  · rintro ⟨q,y,hl,hu,hV,rfl⟩
    have hq : q ≤ k := by omega
    refine ⟨k-q,y,by omega,by omega,by omega,?_,?_⟩
    · have he : g*k+d-g*(k-q) = g*q+d := by
        have hm := Nat.mul_le_mul_left g (show k-q ≤ k by omega)
        rw [Nat.add_comm (g*k) d, Nat.add_sub_assoc hm, ← Nat.mul_sub_left_distrib]
        rw [show k-(k-q)=q by omega]
        omega
      simpa only [he] using hV
    · rw [Nat.cast_sub hq]
      ring

private theorem lower_bound_update (V : ℕ → Option ℤ) {g k d l u : ℕ} (hd : d < g)
    {s b z : ℤ} (hs : 0 ≤ s) :
    (∀ v, rowCandidate V g (g*k+d) l u s b v → z ≤ v) ↔
    (∀ v, windowCandidate V g k d l u s b v → z ≤ v) ∧
    (∀ v, saturatedMinimum V k d l u s b v → z ≤ v) := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro v hv
      obtain ⟨p,y,hl,hu,_,hV,he⟩ := (nonsaturated_iff V g k d l u s b v).mpr hv
      exact h _ ⟨p,y,hl,hu,hV,he⟩
    · rintro v ⟨hpu,y,hy,rfl⟩
      let p := max l (k+if d=0 then 0 else 1)
      have hp₁ : l ≤ p := le_max_left _ _
      have hp₂ := (saturation_iff hd).mpr (le_max_right l (k+if d=0 then 0 else 1))
      exact h _ ⟨p,y,hp₁,hpu,by rwa [Nat.sub_eq_zero_of_le hp₂],rfl⟩
  · rintro ⟨hwin,hsat⟩ v ⟨p,y,hl,hu,hV,rfl⟩
    by_cases hp : p ≤ k
    · exact hwin _ ((nonsaturated_iff V g k d l u s b _).mp ⟨p,y,hl,hu,hp,hV,rfl⟩)
    · have hb : k+(if d=0 then 0 else 1) ≤ p := by split <;> omega
      have h0 := (saturation_iff hd).mpr hb
      rw [Nat.sub_eq_zero_of_le h0] at hV
      let p₀ := max l (k+if d=0 then 0 else 1)
      have hle : p₀ ≤ p := max_le hl hb
      have h := hsat _ ⟨hle.trans hu,y,hV,rfl⟩
      change z ≤ s*p₀+b+y at h
      have hc : (p₀ : ℤ) ≤ p := by exact_mod_cast hle
      have hm := mul_le_mul_of_nonneg_left hc hs
      exact h.trans (by omega)

private def classCandidate (V : ℕ → Option ℤ) (g t m l : ℕ) (a z : ℤ) : Prop :=
  ∃ p y, p ≤ m ∧ V (t-g*p) = some y ∧ z = classCost a m l p + y

private theorem affine_low {m l p : ℕ} (a : ℤ) (hp : p ≤ l) :
    classCost a m l p = (2*a)*p + (-(m : ℤ)*a-2*(m-l : ℕ)) := by
  rw [classCost, Nat.sub_eq_zero_of_le hp]
  push_cast
  ring

private theorem affine_high {m l p : ℕ} (a : ℤ) (hp : l ≤ p) :
    classCost a m l p = (2*a+4)*p + (-(m : ℤ)*a-2*(m-l : ℕ)-4*l) := by
  rw [classCost, Nat.cast_sub hp]
  ring

private theorem class_lower_bound_update (V : ℕ → Option ℤ) {g k d m l : ℕ}
    (hd : d < g) (hl : l ≤ m) {a z : ℤ} (ha : 0 ≤ a) :
    let b : ℤ := -(m : ℤ)*a-2*(m-l : ℕ)
    (∀ v, classCandidate V g (g*k+d) m l a v → z ≤ v) ↔
    ((∀ v, windowCandidate V g k d 0 l (2*a) b v → z ≤ v) ∧
      (∀ v, saturatedMinimum V k d 0 l (2*a) b v → z ≤ v)) ∧
    ((∀ v, windowCandidate V g k d (l+1) m (2*a+4) (b-4*l) v → z ≤ v) ∧
      (∀ v, saturatedMinimum V k d (l+1) m (2*a+4) (b-4*l) v → z ≤ v)) := by
  intro b
  have hs₀ : 0 ≤ 2*a := by omega
  have hs₁ : 0 ≤ 2*a+4 := by omega
  rw [← lower_bound_update V hd hs₀, ← lower_bound_update V hd hs₁]
  constructor
  · intro h
    constructor
    · rintro v ⟨p,y,_,hp,hV,rfl⟩
      apply h
      exact ⟨p,y,hp.trans hl,hV,by rw [affine_low a hp]⟩
    · rintro v ⟨p,y,hp,hm,hV,rfl⟩
      apply h
      exact ⟨p,y,hm,hV,by rw [affine_high a (by omega)]⟩
  · rintro ⟨hlo,hhi⟩ v ⟨p,y,hp,hV,rfl⟩
    by_cases hp₀ : p ≤ l
    · apply hlo
      exact ⟨p,y,Nat.zero_le _,hp₀,hV,by rw [affine_low a hp₀]⟩
    · apply hhi
      exact ⟨p,y,by omega,hp,hV,by rw [affine_high a (by omega)]⟩

private theorem zero_gap_lower_bound (V : ℕ → Option ℤ) (t m l : ℕ) {a z : ℤ} (ha : 0 ≤ a) :
    (∀ v, classCandidate V 0 t m l a v → z ≤ v) ↔
      ∀ y, V t = some y → z ≤ classCost a m l 0 + y := by
  constructor
  · intro h y hy
    exact h _ ⟨0,y,Nat.zero_le _,by simpa using hy,rfl⟩
  · intro h v
    rintro ⟨p,y,_,hy,rfl⟩
    have hcost : classCost a m l 0 ≤ classCost a m l p := by
      have hnonneg : 0 ≤ (p : ℤ)*a := mul_nonneg (by omega) ha
      simp only [classCost, Nat.cast_zero, mul_zero, zero_sub, Nat.zero_sub, add_zero]
      have h : 0 ≤ ((p-l : ℕ) : ℤ) := Int.natCast_nonneg _
      nlinarith only [hnonneg, h]
    exact (h y (by simpa using hy)).trans (by omega)

/-- A missing candidate imposes no score bound. -/
private def Bounds (z : ℤ) (v : Option ℤ) : Prop :=
  ∀ y, v = some y → z ≤ y

private theorem bounds_min (scores : List ℤ) (z : ℤ) :
    Bounds z scores.min? ↔ ∀ y ∈ scores, z ≤ y := by
  constructor
  · intro h y hy
    cases hmin : scores.min? with
    | none => simp [List.min?_eq_none_iff.mp hmin] at hy
    | some v => exact (h _ hmin).trans ((List.min?_eq_some_iff.mp hmin).2 y hy)
  · intro h y hy
    exact h _ (List.min?_mem hy)

private theorem bounds_identify {x y : Option ℤ} (h : ∀ z, Bounds z x ↔ Bounds z y) :
    x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some v =>
      have hh := (h (v+1)).mp (by simp [Bounds])
      exact False.elim (by have := hh v rfl; omega)
  | some u =>
    cases y with
    | none =>
      have hh := (h (u+1)).mpr (by simp [Bounds])
      exact False.elim (by have := hh u rfl; omega)
    | some v =>
      have huv := (h u).mp (by simp [Bounds]) v rfl
      have hvu := (h v).mpr (by simp [Bounds]) u rfl
      rw [le_antisymm huv hvu]

private def originalRow (V : ℕ → Option ℤ) (g t m l : ℕ) (a : ℤ) : Option ℤ :=
  ((List.range (m+1)).filterMap fun p => (V (t-g*p)).map (classCost a m l p + ·)).min?

private def saturatedValue (V : ℕ → Option ℤ) (k d l u : ℕ) (s b : ℤ) : Option ℤ :=
  let q := max l (k+if d=0 then 0 else 1)
  if q ≤ u then (V 0).map (s*q+b+·) else none

private theorem mem_original (V : ℕ → Option ℤ) (g t m l : ℕ) (a z : ℤ) :
    z ∈ (List.range (m+1)).filterMap (fun p => (V (t-g*p)).map (classCost a m l p + ·)) ↔
    classCandidate V g t m l a z := by
  simp only [List.mem_filterMap, List.mem_range, Nat.lt_succ_iff, classCandidate]
  constructor
  · rintro ⟨p,hp,hz⟩
    cases h : V (t-g*p) with
    | none => simp [h] at hz
    | some y => exact ⟨p,y,hp,h,by simpa [h, eq_comm] using hz⟩
  · rintro ⟨p,y,hp,hV,rfl⟩
    exact ⟨p,hp,by simp [hV]⟩

private theorem mem_saturated (V : ℕ → Option ℤ) (k d l u : ℕ) (s b z : ℤ) :
    z ∈ (saturatedValue V k d l u s b).toList ↔ saturatedMinimum V k d l u s b z := by
  let p := max l (k+if d=0 then 0 else 1)
  change z ∈ (if p ≤ u then (V 0).map (s*p+b+·) else none).toList ↔
    p ≤ u ∧ ∃ y, V 0 = some y ∧ z = s*p+b+y
  by_cases h : p ≤ u
  · rw [ite_eq_left h]
    simp only [h, true_and]
    cases hv : V 0 with
    | none => simp
    | some y => simp
  · rw [ite_eq_right h]
    simp [h]

private theorem originalRow_zero (V : ℕ → Option ℤ) {a : ℤ} (ha : 0 ≤ a) (t m l : ℕ) :
    originalRow V 0 t m l a = (V t).map (classCost a m l 0 + ·) := by
  apply bounds_identify
  intro z
  simp only [originalRow, bounds_min, mem_original, zero_gap_lower_bound V t m l ha]
  cases V t <;> simp [Bounds]

private def minOption (x y : Option ℤ) : Option ℤ :=
  match x, y with
  | none, _ => y
  | _, none => x
  | some a, some b => some (min a b)

private theorem minOption_bounds (z : ℤ) (x y : Option ℤ) :
    Bounds z (minOption x y) ↔ Bounds z x ∧ Bounds z y := by
  cases x <;> cases y <;> simp [Bounds,minOption]

/-- Append the minimum of the current block prefix. -/
private def prefixBlocks (w : ℕ) (x : ℕ → Option ℤ) : ℕ → Array (Option ℤ)
  | 0 => #[]
  | n+1 =>
    let prev := prefixBlocks w x n
    let v := if n%w=0 then x n else minOption ((prev[n-1]?).join) (x n)
    prev.push v

private theorem prefixBlocks_size (w n : ℕ) (x : ℕ → Option ℤ) :
    (prefixBlocks w x n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [prefixBlocks, Array.size_push, ih]

private theorem mod_succ_ne_zero {w n : ℕ} (hpos : 0 < w) (h : (n+1)%w ≠ 0) :
    (n+1)/w = n/w := by
  have hm := Nat.mod_lt n hpos
  have hdiv := Nat.mod_add_div n w
  have hstep : n % w+1 < w := by
    by_contra h'
    have hh : n+1 = w*(n/w+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [hh, Nat.mul_mod_right] at h
    exact h rfl
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm]
    omega
  · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n/w)]
    omega

private theorem prefixBlocks_bounds {w : ℕ} (hw : 0 < w) (x : ℕ → Option ℤ)
    (n i : ℕ) (hi : i < n) (z : ℤ) :
    Bounds z ((prefixBlocks w x n)[i]?).join ↔
      ∀ j : ℕ, w*(i/w) ≤ j → j ≤ i → Bounds z (x j) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    by_cases hin : i < n
    · have hp : i < (prefixBlocks w x n).size := by rwa [prefixBlocks_size]
      rw [prefixBlocks, Array.getElem?_push_lt hp]
      simpa only [Array.getElem?_eq_getElem hp] using ih i hin
    · have hi' : i = n := by omega
      subst i
      have hsize := prefixBlocks_size w n x
      let prev := prefixBlocks w x n
      let v := if n%w=0 then x n else minOption ((prev[n-1]?).join) (x n)
      rw [prefixBlocks]
      have hread : (prev.push v)[n]? = some v := by
        have hh : (prev.push v)[prev.size]? = some v := Array.getElem?_push_size
        simpa only [prev, hsize] using hh
      change Bounds z ((prev.push v)[n]?).join ↔ _
      rw [hread]
      simp only [Option.join_some, v, prev]
      by_cases hmod : n%w=0
      · rw [ite_eq_left hmod]
        have hn : w*(n/w)=n := by have := Nat.mod_add_div n w; omega
        rw [hn]
        constructor
        · intro hx j hj hk
          have : j=n := by omega
          simpa only [this] using hx
        · intro hx
          exact hx n (Nat.le_refl n) (Nat.le_refl n)
      · have hn : 0 < n := Nat.pos_of_ne_zero (by intro he; simp [he] at hmod)
        have hp : n-1 < n := by omega
        have hdiv : n/w = (n-1)/w := by
          have he : n-1+1=n := by omega
          exact (he ▸ (show (n-1+1)/w = (n-1)/w from mod_succ_ne_zero hw (by rwa [he])))
        rw [ite_eq_right hmod, minOption_bounds, ih (n-1) hp, hdiv]
        constructor
        · rintro ⟨hx, hn'⟩ j hj hje
          by_cases h : j=n
          · exact h ▸ hn'
          · exact hx j hj (by omega)
        · intro hx
          exact ⟨fun j hj hj' => hx j hj (by omega), hx n (by have h := Nat.mod_add_div (n-1) w; omega)
            (Nat.le_refl _)⟩

/-- Read the row backwards, clipping the final block at the last input position. -/
private def suffixBlocks (w n : ℕ) (x : ℕ → Option ℤ) : ℕ → Array (Option ℤ)
  | 0 => #[]
  | k+1 =>
    let prev := suffixBlocks w n x k
    let i := n-(k+1)
    let v := if k=0 ∨ i%w+1=w then x i else minOption ((prev[k-1]?).join) (x i)
    prev.push v

private theorem suffixBlocks_size (w n k : ℕ) (x : ℕ → Option ℤ) :
    (suffixBlocks w n x k).size = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [suffixBlocks, Array.size_push, ih]

private theorem suffixBlocks_bounds {w : ℕ} (hw : 0 < w) (x : ℕ → Option ℤ)
    (n k i : ℕ) (hk : k ≤ n) (hi : i < k) (z : ℤ) :
    let a := n-(i+1)
    Bounds z ((suffixBlocks w n x k)[i]?).join ↔
      ∀ j : ℕ, a ≤ j → j < n → j < w*(a/w+1) → Bounds z (x j) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    by_cases hin : i < k
    · have hp : i < (suffixBlocks w n x k).size := by rwa [suffixBlocks_size]
      rw [suffixBlocks, Array.getElem?_push_lt hp]
      simpa only [Array.getElem?_eq_getElem hp] using ih i (by omega) hin
    · have hi' : i = k := by omega
      subst i
      let a := n-(k+1)
      let prev := suffixBlocks w n x k
      let v := if k=0 ∨ a%w+1=w then x a else minOption ((prev[k-1]?).join) (x a)
      have hsize := suffixBlocks_size w n k x
      have hread : (prev.push v)[k]? = some v := by
        have hh : (prev.push v)[prev.size]? = some v := Array.getElem?_push_size
        simpa only [prev, hsize] using hh
      change Bounds z ((prev.push v)[k]?).join ↔
        ∀ j : ℕ, a ≤ j → j < n → j < w*(a/w+1) → Bounds z (x j)
      rw [hread]
      simp only [Option.join_some,v,prev]
      have ha : a < n := by dsimp [a]; omega
      have hmul := Nat.mod_add_div a w
      have hmod := Nat.mod_lt a hw
      have hablock : a < w*(a/w+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      by_cases h : k=0 ∨ a%w+1=w
      · rw [ite_eq_left h]
        have hsingle : ∀ j, a ≤ j → j < n → j < w*(a/w+1) → j=a := by
          intro j h₁ h₂ h₃
          rcases h with h₀ | hm
          · dsimp [a] at h₁ ⊢
            omega
          · rw [Nat.mul_add, Nat.mul_one] at h₃
            omega
        constructor
        · intro hx j h₁ h₂ h₃
          simpa only [hsingle j h₁ h₂ h₃] using hx
        · intro hx
          exact hx a (Nat.le_refl _) ha hablock
      · have hk₀ : 0 < k := by omega
        have hnew : n-(k-1+1)=a+1 := by dsimp [a]; omega
        have hinside : a%w+1 < w := by omega
        have hm : (a+1)%w ≠ 0 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < w), Nat.mod_eq_of_lt hinside]
          omega
        have hdiv : (a+1)/w=a/w := mod_succ_ne_zero hw hm
        have hb := ih (k-1) (by omega : k ≤ n) (by omega : k-1 < k)
        dsimp only at hb
        rw [hnew,hdiv] at hb
        rw [ite_eq_right h, minOption_bounds, hb]
        constructor
        · rintro ⟨hx, hx₀⟩ j h₁ h₂ h₃
          by_cases he : j=a
          · exact he ▸ hx₀
          · exact hx j (by omega) h₂ h₃
        · intro hx
          exact ⟨fun j h₁ h₂ h₃ => hx j (by omega) h₂ h₃,
            hx a (Nat.le_refl _) ha hablock⟩

private def blockStart (w i : ℕ) : ℕ := w*(i/w)

private def blockEnd (w i : ℕ) : ℕ := w*(i/w+1)-1

private theorem blockBounds {w : ℕ} (hw : 0 < w) (i : ℕ) :
    blockStart w i ≤ i ∧ i ≤ blockEnd w i := by
  have hm := Nat.mod_lt i hw
  have h := Nat.mod_add_div i w
  unfold blockStart blockEnd
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem blockWidth {w : ℕ} (hw : 0 < w) (i : ℕ) :
    blockEnd w i + 1 = blockStart w i + w := by
  simp only [blockEnd, blockStart, Nat.mul_add, Nat.mul_one]
  omega

private theorem sameBlock {w i j : ℕ} (hw : 0 < w)
    (h₁ : blockStart w i ≤ j) (h₂ : j ≤ blockEnd w i) : j/w = i/w := by
  apply Nat.div_eq_of_lt_le
  · have he:=blockWidth hw i
    change w*(i/w) ≤ j at h₁
    simpa [Nat.mul_comm] using h₁
  · have he:=blockWidth hw i
    change j < (i/w+1)*w
    rw [Nat.mul_comm, Nat.mul_add, Nat.mul_one]
    unfold blockStart at he
    omega

private theorem clipped_window_cover {w : ℕ} (hw : 0 < w) (e i : ℕ) :
    let s := e+1-w
    (s ≤ i ∧ i ≤ e) ↔
      (blockStart w e ≤ i ∧ i ≤ e) ∨
        (e/w ≠ s/w ∧ s ≤ i ∧ i ≤ blockEnd w s) := by
  intro s
  have hs : s ≤ e := by dsimp [s]; omega
  have he := blockBounds hw e
  have hstart : s ≤ blockStart w e := by
    have h := blockWidth hw e
    dsimp [s]
    omega
  by_cases hsame : e/w = s/w
  · have hblock : blockStart w s = blockStart w e := by simp [blockStart, hsame]
    have hx : blockStart w s ≤ s := (blockBounds hw s).1
    have H : s = blockStart w e := by omega
    simp [hsame, H]
  · have hwidth : e < s+w := by dsimp [s]; omega
    have hb := blockWidth hw s
    have hstartEq : (s/w+1)*w = blockEnd w s+1 := by
      rw [Nat.mul_comm, Nat.mul_add, Nat.mul_one, hb]
      rfl
    have hbase : blockEnd w s < e := by
      by_contra h
      have hx := sameBlock hw (Nat.le_trans (blockBounds hw s).1 hs) (by omega : e ≤ blockEnd w s)
      exact hsame hx
    have hnext : e/w = s/w+1 := by
      apply Nat.div_eq_of_lt_le
      · rw [hstartEq]
        omega
      · rw [Nat.add_mul (s/w+1) 1 w, Nat.one_mul, hstartEq]
        have hi := (blockBounds hw s).2
        omega
    have hcut : blockStart w e = blockEnd w s+1 := by
      rw [blockStart, hnext, Nat.mul_comm, hstartEq]
    constructor
    · intro h
      by_cases hip : blockStart w e ≤ i
      · exact Or.inl ⟨hip,h.2⟩
      · exact Or.inr ⟨hsame,h.1,by omega⟩
    · rintro (⟨hi,hie⟩ | ⟨_,hi,hie⟩)
      · exact ⟨Nat.le_trans hstart hi,hie⟩
      · exact ⟨hi,Nat.le_trans hie (Nat.le_of_lt hbase)⟩

/-- All clipped trailing window minima, with one forward and one backward scan. -/
private def clippedWindow (w n : ℕ) (x : ℕ → Option ℤ) : Array (Option ℤ) :=
  let pre := prefixBlocks w x n
  let suf := suffixBlocks w n x n
  Array.ofFn fun pos : Fin n =>
    let e := pos.val
    let a := e+1-w
    let rightMin := (pre[e]?).join
    let leftMin := if e/w=a/w then none else (suf[n-(a+1)]?).join
    minOption rightMin leftMin

private theorem clippedWindow_size (w n : ℕ) (x : ℕ → Option ℤ) :
    (clippedWindow w n x).size = n := by
  simp [clippedWindow]

private theorem clippedWindow_bounds {w : ℕ} (hw : 0 < w) (x : ℕ → Option ℤ)
    (n e : ℕ) (he : e < n) (z : ℤ) :
    Bounds z ((clippedWindow w n x)[e]?).join ↔
      ∀ i : ℕ, e+1-w ≤ i → i ≤ e → Bounds z (x i) := by
  let a := e+1-w
  have ha : a ≤ e := by dsimp [a]; omega
  have hi : n-(a+1) < n := by omega
  have hindex : n-(n-(a+1)+1) = a := by omega
  have hsize : e < (clippedWindow w n x).size := by simpa [clippedWindow_size] using he
  rw [Array.getElem?_eq_getElem hsize, Option.join_some]
  simp only [clippedWindow, Array.getElem_ofFn]
  rw [minOption_bounds, prefixBlocks_bounds hw x n e he z]
  change (_ ∧ Bounds z (if e/w=a/w then none else ((suffixBlocks w n x n)[n-(a+1)]?).join)) ↔ _
  have covering (i : ℕ) :
      (a ≤ i ∧ i ≤ e) ↔ (blockStart w e ≤ i ∧ i ≤ e) ∨ (e/w ≠ a/w ∧ a ≤ i ∧ i ≤ blockEnd w a) :=
    clipped_window_cover hw e i
  by_cases heq : e/w=a/w
  · rw [ite_eq_left heq]
    have hnone : Bounds z none := by simp [Bounds]
    simp only [hnone,and_true]
    constructor
    · intro h i ha' he'
      rcases (covering i).mp ⟨ha',he'⟩ with ⟨hb,hj⟩ | ⟨hbad,_⟩
      · exact h i hb hj
      · exact False.elim (hbad heq)
    · intro h i h₁ h₂
      exact h i ((covering i).mpr (Or.inl ⟨h₁,h₂⟩)).1 h₂
  · rw [ite_eq_right heq]
    have hs := suffixBlocks_bounds hw x n n (n-(a+1)) (Nat.le_refl _) hi z
    dsimp only at hs
    rw [hindex] at hs
    rw [hs]
    constructor
    · rintro ⟨hpre,hsuf⟩ i h₁ h₂
      rcases (covering i).mp ⟨h₁,h₂⟩ with ⟨hb,hj⟩ | ⟨_,hlo,hhi⟩
      · exact hpre i hb hj
      · have endEq := blockWidth hw a
        unfold blockStart at endEq
        have hx : 0 < w*(a/w+1) := Nat.mul_pos hw (Nat.succ_pos _)
        exact hsuf i hlo (by omega) (by unfold blockEnd at hhi; omega)
    · intro h
      constructor
      · intro i h₁ h₂
        exact h i ((covering i).mpr (Or.inl ⟨h₁,h₂⟩)).1 h₂
      · intro i h₁ h₂ h₃
        have hi' : i ≤ blockEnd w a := by unfold blockEnd; omega
        exact h i h₁ ((covering i).mpr (Or.inr ⟨heq,h₁,hi'⟩)).2

private def affineResidue (V : ℕ → Option ℤ) (g d n l u : ℕ) (s b : ℤ) : Array (Option ℤ) :=
  if l ≤ u then
    let x (q : ℕ) := (V (g*q+d)).map (·-s*q)
    let W := clippedWindow (u+1-l) n x
    Array.ofFn fun k : Fin n =>
      let wind := if l ≤ k.val then (W[k.val-l]?).join else none
      minOption (wind.map (s*k.val+b+·)) (saturatedValue V k.val d l u s b)
  else
    Array.replicate n none

private theorem rowsize (V : ℕ → Option ℤ) (g d n l u : ℕ) (s b : ℤ) :
    (affineResidue V g d n l u s b).size = n := by
  unfold affineResidue
  split <;> simp

private theorem shiftBounds (z b : ℤ) (x : Option ℤ) :
    Bounds z (x.map (b+·)) ↔ Bounds (z-b) x := by
  cases x <;> simp [Bounds, Int.add_comm b]

private theorem affineResidue_bounds (V : ℕ → Option ℤ) (g d n l u : ℕ) (s b z : ℤ)
    (k : ℕ) (hk : k < n) :
    Bounds z ((affineResidue V g d n l u s b)[k]?).join ↔
      (∀ v, windowCandidate V g k d l u s b v → z ≤ v) ∧
      (∀ v, saturatedMinimum V k d l u s b v → z ≤ v) := by
  have hsize : k < (affineResidue V g d n l u s b).size := by simpa [rowsize] using hk
  rw [Array.getElem?_eq_getElem hsize, Option.join_some]
  by_cases hlu : l ≤ u
  · simp only [affineResidue, ite_eq_left hlu, Array.getElem_ofFn, minOption_bounds]
    have hs : Bounds z (saturatedValue V k d l u s b) ↔
        ∀ v, saturatedMinimum V k d l u s b v → z ≤ v := by
      unfold Bounds
      simp_rw [← (mem_saturated V k d l u s b _), Option.mem_toList]
    rw [hs]
    apply and_congr_left_iff.mpr
    intro _
    by_cases hlk : l ≤ k
    · simp only [ite_eq_left hlk, shiftBounds]
      rw [clippedWindow_bounds (by omega : 0 < u+1-l) _ n (k-l) (by omega)]
      constructor
      · rintro H v ⟨q,y,hlo,hhi,hy,rfl⟩
        have h := H q (by omega) (by omega)
        have hm : (V (g*q+d)).map (·-s*q) = some (y-s*q) := by simp [hy]
        have hbound := h _ hm
        omega
      · intro H q h₁ h₂ y hy
        cases he : V (g*q+d) with
        | none => simp [he] at hy
        | some x =>
          have heq : x-s*q = y := by simpa [he] using hy
          have h : z ≤ s*k+b+(x-s*q) := H _ ⟨q,x,by omega,by omega,he,rfl⟩
          omega
    · simp only [ite_eq_right hlk, Option.map_none]
      constructor
      · rintro _ v ⟨q,y,hlo,_,_,_⟩
        omega
      · intro _
        simp [Bounds]
  · simp only [affineResidue, ite_eq_right hlu, Array.getElem_replicate]
    constructor
    · intro _
      constructor
      · rintro v ⟨q,y,h₀,h₁,_,_⟩
        omega
      · rintro v ⟨hp,_⟩
        exact False.elim (hlu ((le_max_left _ _).trans hp))
    · intro _
      simp [Bounds]

open scoped BigOperators

private def rowLength (T g b : ℕ) : ℕ := (T-b)/g+1

private def residueCount (T g : ℕ) : ℕ := min g (T+1)

private def residue (T : ℕ) {g : ℕ} (hg : 0 < g) (x : Fin (T+1)) : Fin (residueCount T g) :=
  ⟨x.val % g, lt_min (Nat.mod_lt _ hg) ((Nat.mod_le _ _).trans_lt x.isLt)⟩

private def residuePartition {T g : ℕ} (hg : 0 < g) :
    Fin (T+1) ≃ (Σ b : Fin (residueCount T g), Fin (rowLength T g b)) where
  toFun t := ⟨residue T hg t, ⟨t.val/g, by
    rw [rowLength, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hg]
    have he := Nat.mod_add_div t.val g
    change t.val/g*g ≤ T-t.val%g
    rw [Nat.mul_comm (t.val/g)]
    have ht := t.isLt
    omega⟩⟩
  invFun p := ⟨g*p.2.val+p.1.val, by
    obtain ⟨b,x⟩ := p
    have hb := b.isLt
    have hx := x.isLt
    change x.val < (T-b.val)/g+1 at hx
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hg, Nat.mul_comm x.val] at hx
    change g*x.val+b.val < T+1
    unfold residueCount at hb
    omega⟩
  left_inv t := Fin.ext (Nat.div_add_mod ..)
  right_inv := by
    rintro ⟨b, q⟩
    have hb := lt_of_lt_of_le b.isLt (min_le_left g (T+1))
    have rem : (g*q.val+b.val)%g=b.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    have quo : (g*q.val+b.val)/g=q.val := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hg, Nat.div_eq_of_lt hb, Nat.zero_add]
    apply Sigma.ext
    · exact Fin.ext rem
    · have hres : residue T hg ⟨g*q.val+b.val, by
          have hq := q.isLt
          change q.val < (T-b.val)/g+1 at hq
          rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hg, Nat.mul_comm q.val] at hq
          have hbt := lt_of_lt_of_le b.isLt (min_le_right g (T+1))
          omega⟩ = b := Fin.ext rem
      exact (Fin.heq_ext_iff (congrArg (fun b : Fin (residueCount T g) => rowLength T g b) hres)).mpr quo

private theorem sum_rowLengths {T g : ℕ} (hg : 0 < g) :
    (∑ b : Fin (residueCount T g), rowLength T g b) = T+1 := by
  simpa using (Fintype.card_congr (residuePartition (T:=T) hg)).symm

private def fastRow (V : ℕ → Option ℤ) (T g m l : ℕ) (a : ℤ) : Array (Option ℤ) :=
  if hg : 0 < g then
    let b : ℤ := -(m : ℤ)*a-2*(m-l : ℕ)
    let rows := Array.ofFn fun d : Fin (residueCount T g) =>
      let n := rowLength T g d.val
      (affineResidue V g d.val n 0 l (2*a) b,
       affineResidue V g d.val n (l+1) m (2*a+4) (b-4*l))
    Array.ofFn fun t : Fin (T+1) =>
      let i := residue T hg t
      let k := t.val/g
      match rows[i.val]? with
      | none => none
      | some (left,right) => minOption ((left[k]?).join) ((right[k]?).join)
  else Array.ofFn fun t : Fin (T+1) => (V t.val).map (classCost a m l 0 + ·)

private theorem fastRow_size (V : ℕ → Option ℤ) (T g m l : ℕ) (a : ℤ) :
    (fastRow V T g m l a).size = T+1 := by
  unfold fastRow
  split <;> simp

private theorem fastRow_eq (V : ℕ → Option ℤ) (T g m l : ℕ) {a : ℤ} (ha : 0 ≤ a) (hl : l ≤ m)
    (t : ℕ) (ht : t ≤ T) :
    ((fastRow V T g m l a)[t]?).join = originalRow V g t m l a := by
  apply bounds_identify
  intro z
  have hsize : t < (fastRow V T g m l a).size := by rw [fastRow_size]; omega
  rw [Array.getElem?_eq_getElem hsize, Option.join_some]
  by_cases hg : 0 < g
  · simp only [fastRow, dite_eq_left hg, Array.getElem_ofFn]
    let i := residue T hg (⟨t,by omega⟩ : Fin (T+1))
    let k := t/g
    let d := t%g
    let b : ℤ := -(m : ℤ)*a-2*(m-l : ℕ)
    let rows := Array.ofFn fun j : Fin (residueCount T g) =>
      let n := rowLength T g j.val
      (affineResidue V g j.val n 0 l (2*a) b,
       affineResidue V g j.val n (l+1) m (2*a+4) (b-4*l))
    change Bounds z (match rows[i.val]? with
      | none => none
      | some (left,right) => minOption ((left[k]?).join) ((right[k]?).join)) ↔ _
    have hi : i.val < rows.size := by simp [rows]
    rw [Array.getElem?_eq_getElem hi]
    simp only [rows, Array.getElem_ofFn, minOption_bounds]
    change (Bounds z ((affineResidue V g d (rowLength T g d) 0 l (2*a) b)[k]?).join ∧
      Bounds z ((affineResidue V g d (rowLength T g d) (l+1) m (2*a+4) (b-4*l))[k]?).join) ↔ _
    have hkd : g*k+d=t := Nat.div_add_mod _ _
    have hk : k < rowLength T g d := by
      rw [rowLength, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hg, Nat.mul_comm]
      omega
    rw [affineResidue_bounds V g d _ _ _ _ _ z k hk, affineResidue_bounds V g d _ _ _ _ _ z k hk]
    rw [← hkd]
    change _ ↔ Bounds z (originalRow V g (g*k+d) m l a)
    simp only [originalRow, bounds_min, mem_original]
    have h := class_lower_bound_update V (k:=k) (d:=d) (g:=g) (m:=m) (l:=l)
        (Nat.mod_lt _ hg) hl (z:=z) ha
    exact h.symm
  · have hg0 : g=0 := by omega
    subst g
    simp only [fastRow, dite_eq_right (Nat.lt_irrefl 0), Array.getElem_ofFn, originalRow_zero V ha]

/-- Exact fixed-profile costs for all natural demands through the input upper bound. -/
def fastCosts : {n : ℕ} → (Fin n → GapClass) → (T : ℕ) → Array (Option ℤ)
  | 0, _, T => Array.ofFn fun t : Fin (T+1) => if t.val=0 then some 0 else none
  | n+1, cs, T =>
    let tail := fastCosts (fun i : Fin n => cs i.succ) T
    let c := cs 0
    fastRow (fun t => (tail[t]?).join) T c.weight c.size c.lowCount c.lower

private theorem fastCosts_eq {n : ℕ} (cs : Fin n → GapClass)
    (hc : ∀ j, (cs j).lowCount ≤ (cs j).size ∧ 0 ≤ (cs j).lower)
    (T t : ℕ) (ht : t ≤ T) :
    ((fastCosts cs T)[t]?).join = minCost cs t := by
  induction n generalizing t with
  | zero =>
    have hsize : t < (fastCosts cs T).size := by simp [fastCosts]; omega
    rw [Array.getElem?_eq_getElem hsize, Option.join_some]
    simp only [fastCosts, Array.getElem_ofFn, minCost]
  | succ n ih =>
    let tail (i : Fin n) := cs i.succ
    let V (t : ℕ) := ((fastCosts tail T)[t]?).join
    let c := cs 0
    change ((fastRow V T c.weight c.size c.lowCount c.lower)[t]?).join = _
    rw [fastRow_eq V T c.weight c.size c.lowCount (hc 0).2 (hc 0).1 t ht]
    unfold originalRow minCost
    apply congrArg List.min?
    apply List.filterMap_congr
    intro p _
    change (V (t-c.weight*p)).map (classCost c.lower c.size c.lowCount p + ·) =
      (minCost tail (t-c.weight*p)).map (classCost c.lower c.size c.lowCount p + ·)
    unfold V
    rw [ih tail (fun j => hc j.succ) _ ((Nat.sub_le _ _).trans ht)]

/-- Count visits to array positions. A nonempty affine interval runs a forward scan,
a backward scan, window combination and saturation comparison. -/
private def affineVisits (n l u : ℕ) : ℕ :=
  if l ≤ u then n+n+n+n else n

private theorem affineVisits_bound (n l u : ℕ) : affineVisits n l u ≤ 4*n := by
  unfold affineVisits
  split <;> omega

/-- Two affine intervals require at most eight visits per residue position. The last pass
combines the interval values at each original demand. A zero gap uses one pass. -/
private def rowVisits (T g m l : ℕ) : ℕ :=
  if 0 < g then
    (∑ d : Fin (residueCount T g),
      (affineVisits (rowLength T g d.val) 0 l +
      affineVisits (rowLength T g d.val) (l+1) m)) + (T+1)
  else T+1

private theorem rowVisits_bound (T g m l : ℕ) : rowVisits T g m l ≤ 9*(T+1) := by
  unfold rowVisits
  split
  · rename_i hg
    have hsum : (∑ d : Fin (residueCount T g),
      (affineVisits (rowLength T g d.val) 0 l + affineVisits (rowLength T g d.val) (l+1) m)) ≤
        ∑ d : Fin (residueCount T g), 8*rowLength T g d.val := by
      apply Finset.sum_le_sum
      intro d _
      have h₀ := affineVisits_bound (rowLength T g d.val) 0 l
      have h₁ := affineVisits_bound (rowLength T g d.val) (l+1) m
      omega
    rw [← Finset.mul_sum, sum_rowLengths hg] at hsum
    omega
  · omega

/-- One position visit initializes each demand at the empty tail. -/
def costVisits : {n : ℕ} → (Fin n → GapClass) → ℕ → ℕ
  | 0, _, T => T+1
  | n+1, cs, T => rowVisits T (cs 0).weight (cs 0).size (cs 0).lowCount +
    costVisits (fun j : Fin n => cs j.succ) T

private theorem fastCosts_size {n : ℕ} (cs : Fin n → GapClass) (T : ℕ) :
    (fastCosts cs T).size = T+1 := by
  cases n with
  | zero => simp [fastCosts]
  | succ n => exact fastRow_size _ _ _ _ _ _

/-- The two block scans per affine interval preserve every recurrence value, including
unreachable states, with an in-range slot at each demand and an evaluation-count bound for the table passes. -/
theorem fastCosts_spec {n : ℕ} (cs : Fin n → GapClass)
    (hc : ∀ j, (cs j).lowCount ≤ (cs j).size ∧ 0 ≤ (cs j).lower) (T : ℕ) :
    (∀ t ≤ T, (fastCosts cs T)[t]? = some (minCost cs t)) ∧
    costVisits cs T ≤ (9*n+1)*(T+1) := by
  constructor
  · intro t ht
    have hsize : t < (fastCosts cs T).size := by rw [fastCosts_size]; omega
    have hval := fastCosts_eq cs hc T t ht
    rw [Array.getElem?_eq_getElem hsize, Option.join_some] at hval
    rw [Array.getElem?_eq_getElem hsize, hval]
  clear hc
  induction n with
  | zero => simp [costVisits]
  | succ n ih =>
    have ht := ih (fun j : Fin n => cs j.succ)
    have h0 := rowVisits_bound T (cs 0).weight (cs 0).size (cs 0).lowCount
    simp only [costVisits]
    calc
      _ ≤ 9*(T+1)+(9*n+1)*(T+1) := Nat.add_le_add h0 ht
      _ = _ := by ring

#print axioms fastCosts_spec

end D5.S3.Combinatorics.Polycubes.RemainderFillCost
