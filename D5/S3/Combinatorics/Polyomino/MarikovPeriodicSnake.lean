/- GID: D5/S3/Combinatorics/Polyomino/MarikovPeriodicSnake
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polyomino/MarikovPeriodicSnake
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two copies of a nonempty square-grid move word form a snake exactly when its infinite repetition does. -/

import Std

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Polyomino.MarikovPeriodicSnake

abbrev Point := Int × Int

def add (p q : Point) : Point := (p.1 + q.1, p.2 + q.2)
def sub (p q : Point) : Point := (p.1 - q.1, p.2 - q.2)
def scale (k : Int) (p : Point) : Point := (k * p.1, k * p.2)
def origin : Point := (0, 0)

/-- Stationary steps are allowed in auxiliary walks. -/
def Step (p q : Point) : Prop :=
  (p.1 = q.1 ∧ p.2 ≤ q.2 + 1 ∧ q.2 ≤ p.2 + 1) ∨
    (p.2 = q.2 ∧ p.1 ≤ q.1 + 1 ∧ q.1 ≤ p.1 + 1)

def Adj (p q : Point) : Prop := Step p q ∧ p ≠ q

private theorem step_symm {p q : Point} (h : Step p q) : Step q p := by
  unfold Step at *
  omega

private theorem sub_step_left {p q : Point} (h : Step p q) (z : Point) :
    Step (sub p z) (sub q z) := by
  unfold Step at *
  simp only [sub] at *
  omega

private theorem sub_step_right {p q : Point} (h : Step p q) (z : Point) :
    Step (sub z p) (sub z q) := by
  unfold Step at *
  simp only [sub] at *
  omega

/-- Number the half-open octants counterclockwise, starting at the positive x-axis. -/
def sector (p : Point) : Int :=
  if 0 < p.1 ∧ 0 ≤ p.2 then
    if p.2 < p.1 then 0 else 1
  else if p.1 ≤ 0 ∧ 0 < p.2 then
    if -p.1 < p.2 then 2 else 3
  else if p.1 < 0 ∧ p.2 ≤ 0 then
    if p.1 < p.2 then 4 else 5
  else if p.1 < -p.2 then 6 else 7

private theorem point_nonzero {p : Point} (h : p ≠ origin) : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
  rcases p with ⟨x, y⟩
  simp [origin] at *
  omega

private theorem sector_bounds (p : Point) : 0 ≤ sector p ∧ sector p ≤ 7 := by
  unfold sector
  repeat' split <;> omega

private theorem sector_step {p q : Point} (hp : p ≠ origin) (hq : q ≠ origin)
    (hs : Step p q) :
    -1 ≤ sector q - sector p ∧ sector q - sector p ≤ 1 ∨
    sector q - sector p = 7 ∨ sector q - sector p = -7 := by
  have hp' := point_nonzero hp
  have hq' := point_nonzero hq
  unfold Step at hs
  unfold sector
  repeat' split <;> omega

def turn (p q : Point) : Int :=
  let diff := sector q - sector p
  if diff = 7 then -1 else if diff = -7 then 1 else diff

private theorem turn_bounds {p q : Point} (hp : p ≠ origin) (hq : q ≠ origin)
    (hs : Step p q) : -1 ≤ turn p q ∧ turn p q ≤ 1 := by
  have h := sector_step hp hq hs
  simp only [turn]
  split <;> first | omega | (split <;> omega)

private theorem turn_residue (p q : Point) : (turn p q - (sector q - sector p)) % 8 = 0 := by
  simp only [turn]
  split <;> first | omega | (split <;> omega)

private theorem turn_square {p q r s : Point}
    (hp : p ≠ origin) (hq : q ≠ origin) (hr : r ≠ origin) (hs : s ≠ origin)
    (hpq : Step p q) (hqs : Step q s) (hpr : Step p r) (hrs : Step r s) :
    turn p q + turn q s = turn p r + turn r s := by
  have b1 := turn_bounds hp hq hpq
  have b2 := turn_bounds hq hs hqs
  have b3 := turn_bounds hp hr hpr
  have b4 := turn_bounds hr hs hrs
  have m1 := turn_residue p q
  have m2 := turn_residue q s
  have m3 := turn_residue p r
  have m4 := turn_residue r s
  omega

def height (d p : Point) : Int := d.1 * p.2 - d.2 * p.1

private theorem height_sub (d p q : Point) : height d (sub p q) = height d p - height d q := by
  simp only [height, sub, Int.mul_sub]
  omega

private theorem height_add_scale (d p : Point) (k : Int) :
    height d (add p (scale k d)) = height d p := by
  simp only [height, add, scale, Int.mul_add]
  have eq : d.1 * (k * d.2) = d.2 * (k * d.1) := by ac_rfl
  omega

private theorem sector_three {p : Point} (h : sector p = 3) : p.1 < 0 ∧ 0 < p.2 := by
  unfold sector at h
  repeat' split at h <;> omega

private theorem sector_seven {p : Point} (hp : p ≠ origin) (h : sector p = 7) :
    0 < p.1 ∧ p.2 < 0 := by
  have h' := point_nonzero hp
  unfold sector at h
  repeat' split at h <;> omega

private theorem product_difference_pos {a b x y : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 < a ∨ 0 < b) (hx : x < 0) (hy : 0 < y) :
    0 < a * y - b * x := by
  have hy' : 0 ≤ a * y := Int.mul_nonneg ha (by omega)
  have hx' : b * x ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hb (by omega)
  rcases hd with ha' | hb'
  · have h := Int.mul_pos ha' hy
    omega
  · have h := Int.mul_neg_of_pos_of_neg hb' hx
    omega

private theorem upper_avoids_seven {d p : Point} (ha : 0 ≤ d.1) (hb : 0 ≤ d.2)
    (hd : d ≠ origin) (hp : p ≠ origin) (h : 0 ≤ height d p) : sector p ≠ 7 := by
  intro h7
  obtain ⟨hx, hy⟩ := sector_seven hp h7
  have hd' := point_nonzero hd
  have hpos := product_difference_pos ha hb (by omega) (show -p.1 < 0 by omega)
    (show 0 < -p.2 by omega)
  simp only [Int.mul_neg] at hpos
  unfold height at h
  omega

private theorem lower_avoids_three {d p : Point} (ha : 0 ≤ d.1) (hb : 0 ≤ d.2)
    (hd : d ≠ origin) (h : height d p ≤ 0) : sector p ≠ 3 := by
  intro h3
  obtain ⟨hx, hy⟩ := sector_three h3
  have hd' := point_nonzero hd
  have hpos := product_difference_pos ha hb (by omega) hx hy
  unfold height at h
  omega

def lowerAngle (p : Point) : Int :=
  if sector p ≤ 2 then sector p + 8 else sector p

private theorem turn_upper {p q : Point} (h7p : sector p ≠ 7) (h7q : sector q ≠ 7) :
    turn p q = sector q - sector p := by
  have bp := sector_bounds p
  have bq := sector_bounds q
  simp only [turn]
  split <;> first | omega | (split <;> omega)

private theorem turn_lower {p q : Point} (hp : p ≠ origin) (hq : q ≠ origin)
    (hs : Step p q) (h3p : sector p ≠ 3) (h3q : sector q ≠ 3) :
    turn p q = lowerAngle q - lowerAngle p := by
  have bp := sector_bounds p
  have bq := sector_bounds q
  have h := sector_step hp hq hs
  simp only [turn, lowerAngle]
  repeat' split <;> omega

private theorem positive_sector {p : Point} (hx : 0 ≤ p.1) (hy : 0 ≤ p.2)
    (hp : p ≠ origin) : sector p ≤ 2 := by
  have hn := point_nonzero hp
  unfold sector
  repeat' split <;> omega

private theorem negative_sector {p : Point} (hx : p.1 ≤ 0) (hy : p.2 ≤ 0)
    (hp : p ≠ origin) : 2 < sector p := by
  have hn := point_nonzero hp
  unfold sector
  repeat' split <;> omega

def Walk (p : Nat → Point) (n : Nat) : Prop :=
  ∀ i < n, Step (p i) (p (i + 1))

private def total (a : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => total a n + a n

private theorem total_diff (a w : Nat → Int) {n : Nat}
    (h : ∀ i < n, w i = a (i + 1) - a i) : total w n = a n - a 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, h n (by omega), ih (fun i hi => h i (by omega))]
    omega

private theorem strip_sum (r s c : Nat → Int) {m : Nat}
    (h : ∀ j < m, r j + c (j + 1) = c j + s j) :
    total r m + c m = c 0 + total s m := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    have h0 := ih (fun j hj => h j (by omega))
    have h1 := h m (by omega)
    simp only [total]
    omega

private theorem rectangle_sum (r c : Nat → Nat → Int) (n m : Nat)
    (h : ∀ i < n, ∀ j < m, r i j + c i (j + 1) = c i j + r (i + 1) j) :
    total (r 0) m + total (fun i => c i m) n =
      total (fun i => c i 0) n + total (r n) m := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have h0 := ih (fun i hi j hj => h i (by omega) j hj)
    have h1 := strip_sum (r n) (r (n + 1)) (c n) (h n (by omega))
    simp only [total]
    omega

private theorem sub_nonzero {p q : Point} (h : p ≠ q) : sub p q ≠ origin := by
  intro hz
  apply h
  apply Prod.ext
  · have hh := congrArg Prod.fst hz
    simp [sub, origin] at hh
    omega
  · have hh := congrArg Prod.snd hz
    simp [sub, origin] at hh
    omega

/-- A walk across a strip meets every walk in the strip joining opposite sides of its
    starting point on the lower boundary. -/
private theorem cross_strip {d : Point} (ha : 0 ≤ d.1) (hb : 0 ≤ d.2)
    (hd : d ≠ origin) {b a : Nat → Point} {n m : Nat}
    (hwB : Walk b n) (hwA : Walk a m)
    (hA : ∀ j ≤ m, height d (b 0) ≤ height d (a j) ∧ height d (a j) ≤ height d (b n))
    (hB : ∀ i ≤ n, height d (b 0) ≤ height d (b i))
    (h0 : height d (a 0) = height d (b 0))
    (hm : height d (a m) = height d (b 0))
    (hleft : 0 ≤ (sub (b 0) (a 0)).1 ∧ 0 ≤ (sub (b 0) (a 0)).2)
    (hright : (sub (b 0) (a m)).1 ≤ 0 ∧ (sub (b 0) (a m)).2 ≤ 0) :
    ∃ i ≤ n, ∃ j ≤ m, b i = a j := by
  classical
  apply Classical.byContradiction
  intro hbad
  have hn (i : Nat) (hi : i ≤ n) (j : Nat) (hj : j ≤ m) : b i ≠ a j :=
    fun he => hbad ⟨i, hi, j, hj, he⟩
  let f := fun i j => sub (b i) (a j)
  have nz (i j : Nat) (hi : i ≤ n) (hj : j ≤ m) : f i j ≠ origin :=
    sub_nonzero (hn i hi j hj)
  have rowStep (i j : Nat) (hj : j < m) : Step (f i j) (f i (j + 1)) :=
    sub_step_right (hwA j hj) (b i)
  have colStep (i j : Nat) (hi : i < n) : Step (f i j) (f (i + 1) j) :=
    sub_step_left (hwB i hi) (a j)
  let r := fun i j => turn (f i j) (f i (j + 1))
  let c := fun i j => turn (f i j) (f (i + 1) j)
  have rect := rectangle_sum r c n m (by
    intro i hi j hj
    exact turn_square (nz i j (by omega) (by omega))
      (nz i (j + 1) (by omega) (by omega))
      (nz (i + 1) j (by omega) (by omega))
      (nz (i + 1) (j + 1) (by omega) (by omega))
      (rowStep i j hj) (colStep i (j + 1) hi) (colStep i j hi) (rowStep (i + 1) j hj))
  have lower (j : Nat) (hj : j ≤ m) : sector (f 0 j) ≠ 3 := by
    apply lower_avoids_three ha hb hd
    simp only [f, height_sub]
    have h := (hA j hj).1
    omega
  have upperRow (j : Nat) (hj : j ≤ m) : sector (f n j) ≠ 7 := by
    apply upper_avoids_seven ha hb hd (nz n j (by omega) hj)
    simp only [f, height_sub]
    have h := (hA j hj).2
    omega
  have upperCol (i j : Nat) (hi : i ≤ n) (hj : j ≤ m)
      (he : height d (a j) = height d (b 0)) : sector (f i j) ≠ 7 := by
    apply upper_avoids_seven ha hb hd (nz i j hi hj)
    simp only [f, height_sub, he]
    have h := hB i hi
    omega
  have bottom : total (r 0) m = lowerAngle (f 0 m) - lowerAngle (f 0 0) := by
    apply total_diff
    intro j hj
    exact turn_lower (nz 0 j (by omega) (by omega))
      (nz 0 (j + 1) (by omega) (by omega)) (rowStep 0 j hj)
      (lower j (by omega)) (lower (j + 1) (by omega))
  have top : total (r n) m = sector (f n m) - sector (f n 0) := by
    apply total_diff
    intro j hj
    exact turn_upper (upperRow j (by omega)) (upperRow (j + 1) (by omega))
  have side (j : Nat) (hj : j ≤ m) (he : height d (a j) = height d (b 0)) :
      total (fun i => c i j) n = sector (f n j) - sector (f 0 j) := by
    apply total_diff
    intro i hi
    exact turn_upper (upperCol i j (by omega) hj he)
      (upperCol (i + 1) j (by omega) hj he)
  have s0 := side 0 (by omega) h0
  have sm := side m (by omega) hm
  have hp : sector (f 0 0) ≤ 2 := positive_sector hleft.1 hleft.2 (nz 0 0 (by omega) (by omega))
  have hq : ¬ sector (f 0 m) ≤ 2 := by
    have ht : 2 < sector (f 0 m) := negative_sector hright.1 hright.2 (nz 0 m (by omega) (by omega))
    omega
  simp only [lowerAngle, ite_eq_left hp, ite_eq_right hq] at bottom
  omega

private theorem add_step (z : Point) {p q : Point} (h : Step p q) : Step (add p z) (add q z) := by
  unfold Step at *
  simp only [add]
  omega

private theorem add_eq_iff (z : Point) (p q : Point) : add p z = add q z ↔ p = q := by
  constructor
  · intro h
    apply Prod.ext
    · have hx := congrArg Prod.fst h
      simp only [add] at hx
      omega
    · have hy := congrArg Prod.snd h
      simp only [add] at hy
      omega
  · intro h
    rw [h]

private theorem add_scale_comp (p d : Point) (i j : Int) :
    add (add p (scale i d)) (scale j d) = add p (scale (i + j) d) := by
  apply Prod.ext <;> simp only [add, scale, Int.add_mul] <;> omega

private theorem scale_one (d : Point) : scale 1 d = d := by
  cases d
  simp [scale]

private theorem scale_zero (d : Point) : scale 0 d = origin := by
  simp [scale, origin]

private theorem add_origin (p : Point) : add p origin = p := by
  cases p
  simp [add, origin]

def WalkIn (S : Point → Prop) (x y : Point) : Prop :=
  ∃ (n : Nat) (p : Nat → Point), p 0 = x ∧ p n = y ∧ Walk p n ∧ ∀ i ≤ n, S (p i)

def Connected (S : Point → Prop) : Prop :=
  ∀ x y, S x → S y → WalkIn S x y

def shifted (S : Point → Prop) (z : Point) (x : Point) : Prop :=
  ∃ y, S y ∧ add y z = x

private theorem walkIn_mono {S T : Point → Prop} {x y : Point}
    (h : WalkIn S x y) (hm : ∀ p, S p → T p) : WalkIn T x y := by
  obtain ⟨n, p, h0, hn, hw, hp⟩ := h
  exact ⟨n, p, h0, hn, hw, fun i hi => hm _ (hp i hi)⟩

private theorem walkIn_shift {S : Point → Prop} {x y : Point}
    (h : WalkIn S x y) (z : Point) : WalkIn (shifted S z) (add x z) (add y z) := by
  obtain ⟨n, p, h0, hn, hw, hp⟩ := h
  exact ⟨n, fun i => add (p i) z, congrArg (fun v => add v z) h0, congrArg (fun v => add v z) hn,
    fun i hi => add_step z (hw i hi), fun i hi => ⟨p i, hp i hi, rfl⟩⟩

private theorem walkIn_append {S : Point → Prop} {x y z : Point}
    (hxy : WalkIn S x y) (hyz : WalkIn S y z) : WalkIn S x z := by
  obtain ⟨n, p, hp0, hpn, hp, hpS⟩ := hxy
  obtain ⟨m, q, hq0, hqm, hq, hqS⟩ := hyz
  let r := fun i => if i < n then p i else q (i - n)
  have left (i : Nat) (hi : i ≤ n) : r i = p i := by
    by_cases hj : i < n
    · simp [r, hj]
    · have he : i = n := by omega
      subst i
      simp [r, hpn, hq0]
  have right (i : Nat) (hi : n ≤ i) : r i = q (i - n) := by
    simp [r, show ¬ i < n by omega]
  refine ⟨n + m, r, ?_, ?_, ?_, ?_⟩
  · rw [left 0 (by omega), hp0]
  · rw [right (n + m) (by omega), show n + m - n = m by omega, hqm]
  · intro i hi
    by_cases h : i < n
    · rw [left i (by omega), left (i + 1) (by omega)]
      exact hp i h
    · rw [right i (by omega), right (i + 1) (by omega), show i + 1 - n = i - n + 1 by omega]
      exact hq (i - n) (by omega)
  · intro i hi
    by_cases h : i ≤ n
    · rw [left i h]
      exact hpS i h
    · rw [right i (by omega)]
      exact hqS (i - n) (by omega)

def image (p : Nat → Point) (n : Nat) (x : Point) : Prop :=
  ∃ i ≤ n, p i = x

private theorem image_connected {p : Nat → Point} {n : Nat} (h : Walk p n) :
    Connected (image p n) := by
  intro x y hx hy
  obtain ⟨i, hi, rfl⟩ := hx
  obtain ⟨j, hj, rfl⟩ := hy
  by_cases horder : i ≤ j
  · refine ⟨j - i, fun t => p (i + t), by simp, ?_, ?_, ?_⟩
    · simp [show i + (j - i) = j by omega]
    · intro t ht
      exact h (i + t) (by omega)
    · intro t ht
      exact ⟨i + t, by omega, rfl⟩
  · refine ⟨i - j, fun t => p (i - t), by simp, ?_, ?_, ?_⟩
    · simp [show i - (i - j) = j by omega]
    · intro t ht
      change Step (p (i - t)) (p (i - (t + 1)))
      rw [show i - t = (i - (t + 1)) + 1 by omega]
      exact step_symm (h (i - (t + 1)) (by omega))
    · intro t ht
      exact ⟨i - t, by omega, rfl⟩

private theorem min_index (f : Nat → Int) (n : Nat) :
    ∃ i ≤ n, ∀ j ≤ n, f i ≤ f j := by
  induction n with
  | zero => exact ⟨0, by omega, fun j hj => by simp [show j = 0 by omega]⟩
  | succ n ih =>
    obtain ⟨i, hi, hmin⟩ := ih
    by_cases h : f (n + 1) ≤ f i
    · refine ⟨n + 1, by omega, fun j hj => ?_⟩
      by_cases h' : j ≤ n
      · exact Int.le_trans h (hmin j h')
      · simp [show j = n + 1 by omega]
    · refine ⟨i, by omega, fun j hj => ?_⟩
      by_cases h' : j ≤ n
      · exact hmin j h'
      · rw [show j = n + 1 by omega]
        omega

private theorem height_extrema (d : Point) (p : Nat → Point) (n : Nat) :
    ∃ lo hi, image p n lo ∧ image p n hi ∧
      ∀ x, image p n x → height d lo ≤ height d x ∧ height d x ≤ height d hi := by
  obtain ⟨i, hi, hmin⟩ := min_index (fun j => height d (p j)) n
  obtain ⟨j, hj, hmax⟩ := min_index (fun i => -height d (p i)) n
  refine ⟨p i, p j, ⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩, ?_⟩
  intro x hx
  obtain ⟨k, hk, rfl⟩ := hx
  exact ⟨hmin k hk, by have h := hmax k hk; omega⟩

private theorem offset_sub (p d : Point) (i j : Int) :
    sub (add p (scale i d)) (add p (scale j d)) = scale (i - j) d := by
  apply Prod.ext <;> simp only [sub, add, scale, Int.sub_mul] <;> omega

/-- A connected finite lattice walk disjoint from its first translate is disjoint
    from every positive translate by the same vector. -/
private theorem separate_first_quadrant {d : Point} (ha : 0 ≤ d.1) (hb : 0 ≤ d.2)
    (hd : d ≠ origin) {p : Nat → Point} {n : Nat} (hw : Walk p n)
    (h1 : ∀ x y, image p n x → image p n y → x ≠ add y d) :
    ∀ k : Nat, 0 < k → ∀ x y, image p n x → image p n y → x ≠ add y (scale k d) := by
  let S := image p n
  have hc : Connected S := image_connected hw
  obtain ⟨lo, hi, hlo, hhi, hheight⟩ := height_extrema d p n
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk x y hx hy
    by_cases hk1 : k = 1
    · subst k
      exact fun he => h1 x y hx hy (by simpa [scale_one] using he)
    · intro hxy
      have hprev := ih (k - 1) (by omega) (by omega)
      let T := fun v => S v ∨ shifted S (scale k d) v
      have hleft : WalkIn T lo x := walkIn_mono (hc lo x hlo hx) (fun _ => Or.inl)
      have hright : WalkIn T x (add lo (scale k d)) := by
        rw [hxy]
        exact walkIn_mono (walkIn_shift (hc y lo hy hlo) _) (fun _ => Or.inr)
      obtain ⟨m, a, ha0, ham, hwa, haT⟩ := walkIn_append hleft hright
      obtain ⟨l, b, hb0, hbl, hwb, hbS⟩ := walkIn_shift (hc lo hi hlo hhi) (scale 1 d)
      have bounds (v : Point) (hv : T v) : height d lo ≤ height d v ∧ height d v ≤ height d hi := by
        rcases hv with hv | ⟨z, hz, rfl⟩
        · exact hheight v hv
        · rw [height_add_scale]
          exact hheight z hz
      have leftHeight : height d (a 0) = height d (b 0) := by
        rw [ha0, hb0, height_add_scale]
      have rightHeight : height d (a m) = height d (b 0) := by
        rw [ham, hb0, height_add_scale, height_add_scale]
      have leftDiff : sub (b 0) (a 0) = d := by
        rw [ha0, hb0, scale_one]
        apply Prod.ext <;> simp only [sub, add] <;> omega
      have rightDiff : sub (b 0) (a m) = scale (1 - (k : Int)) d := by
        rw [ham, hb0, offset_sub]
      obtain ⟨i, hil, j, hjm, hij⟩ := cross_strip ha hb hd hwb hwa
        (fun j hj => by
          rw [hb0, hbl, height_add_scale, height_add_scale]
          exact bounds (a j) (haT j hj))
        (fun i hi' => by
          obtain ⟨z, hz, he⟩ := hbS i hi'
          rw [hb0, ← he, height_add_scale, height_add_scale]
          exact (hheight z hz).1)
        leftHeight rightHeight (by rw [leftDiff]; exact ⟨ha, hb⟩)
        (by
          rw [rightDiff]
          exact ⟨Int.mul_nonpos_of_nonpos_of_nonneg (by omega) ha,
                 Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hb⟩)
      obtain ⟨z, hz, hzB⟩ := hbS i hil
      rcases haT j hjm with hv | ⟨w, hw', hwA⟩
      · exact h1 (a j) z hv hz (by rw [← hij, ← hzB, scale_one])
      · have he : (↑(k - 1) : Int) + 1 = (k : Int) := by omega
        have hEq := (add_eq_iff (scale 1 d) z (add w (scale (↑(k - 1)) d))).mp (by
          rw [hzB, hij, add_scale_comp, he, hwA])
        exact hprev z w hz hw' hEq

private def flip (neg : Bool) (x : Int) : Int := if neg then -x else x
private def reflect (a b : Bool) (p : Point) : Point := (flip a p.1, flip b p.2)

private theorem reflect_twice (a b : Bool) (p : Point) :
    reflect a b (reflect a b p) = p := by
  cases a <;> cases b <;> cases p <;> simp [reflect, flip]

private theorem reflect_injective (a b : Bool) {p q : Point}
    (h : reflect a b p = reflect a b q) : p = q := by
  simpa only [reflect_twice] using congrArg (reflect a b) h

private theorem reflect_origin (a b : Bool) : reflect a b origin = origin := by
  cases a <;> cases b <;> simp [reflect, flip, origin]

private theorem reflect_step (a b : Bool) {p q : Point} (h : Step p q) :
    Step (reflect a b p) (reflect a b q) := by
  unfold Step at *
  cases a <;> cases b <;> simp only [reflect, flip, Bool.false_eq_true, ite_false, ite_true] <;> omega

private theorem reflect_add (a b : Bool) (p q : Point) :
    reflect a b (add p q) = add (reflect a b p) (reflect a b q) := by
  cases a <;> cases b <;> simp [reflect, flip, add, Int.neg_add]

private theorem reflect_scale (a b : Bool) (k : Int) (p : Point) :
    reflect a b (scale k p) = scale k (reflect a b p) := by
  cases a <;> cases b <;> simp [reflect, flip, scale, Int.mul_neg]

private theorem separate_translates {d : Point} (hd : d ≠ origin)
    {p : Nat → Point} {n : Nat} (hw : Walk p n)
    (h1 : ∀ x y, image p n x → image p n y → x ≠ add y d)
    (k : Nat) (hk : 0 < k) (x y : Point) (hx : image p n x) (hy : image p n y) :
    x ≠ add y (scale k d) := by
  let a : Bool := decide (d.1 < 0)
  let b : Bool := decide (d.2 < 0)
  let F := reflect a b
  have hF (u : Point) (hu : image p n u) : image (F ∘ p) n (F u) := by
    obtain ⟨i, hi, rfl⟩ := hu
    exact ⟨i, hi, rfl⟩
  have ha : 0 ≤ (F d).1 := by
    change 0 ≤ flip (decide (d.1 < 0)) d.1
    by_cases h : d.1 < 0 <;> simp [flip, h] <;> omega
  have hb : 0 ≤ (F d).2 := by
    change 0 ≤ flip (decide (d.2 < 0)) d.2
    by_cases h : d.2 < 0 <;> simp [flip, h] <;> omega
  have hd' : F d ≠ origin := by
    intro h
    apply hd
    apply reflect_injective a b
    rw [reflect_origin]
    exact h
  have hf : Walk (F ∘ p) n := fun i hi => reflect_step a b (hw i hi)
  have h1' (u v : Point) (hu : image (F ∘ p) n u) (hv : image (F ∘ p) n v) :
      u ≠ add v (F d) := by
    obtain ⟨i, hi, rfl⟩ := hu
    obtain ⟨j, hj, rfl⟩ := hv
    intro h
    change F (p i) = add (F (p j)) (F d) at h
    exact h1 (p i) (p j) ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
      (reflect_injective a b (by simpa only [reflect_add] using h))
  intro he
  apply separate_first_quadrant ha hb hd' hf h1' k hk (F x) (F y) (hF x hx) (hF y hy)
  have h := congrArg F he
  simpa only [F, reflect_add, reflect_scale] using h

/-- Lattice form of Chen et al., Corollary 3.5. The input may revisit vertices. -/
private theorem translation_lemma {d : Point} (hd : d ≠ origin)
    {p : Nat → Point} {n : Nat} (hw : Walk p n)
    {k : Nat} (hk : 0 < k) (he : p n = add (p 0) (scale k d)) :
    ∃ i ≤ n, ∃ j ≤ n, p i = add (p j) d := by
  classical
  apply Classical.byContradiction
  intro h
  have h1 (x y : Point) (hx : image p n x) (hy : image p n y) : x ≠ add y d := by
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨j, hj, rfl⟩ := hy
    exact fun hxy => h ⟨i, hi, j, hj, hxy⟩
  exact separate_translates hd hw h1 k hk (p n) (p 0) ⟨n, by omega, rfl⟩
    ⟨0, by omega, rfl⟩ he

private theorem add_assoc (p q r : Point) : add (add p q) r = add p (add q r) := by
  apply Prod.ext <;> simp only [add] <;> omega

private theorem add_comm (p q : Point) : add p q = add q p := by
  apply Prod.ext <;> simp only [add] <;> omega

private theorem scale_succ (d : Point) (k : Nat) :
    scale ((k : Int) + 1) d = add (scale k d) d := by
  apply Prod.ext <;> simp [scale, add, Int.add_mul]

private theorem add_ne_self {p d : Point} (hd : d ≠ origin) : add p d ≠ p := by
  intro h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only [add] at hx hy
  apply hd
  apply Prod.ext <;> simp only [origin] <;> omega

private theorem walkIn_edge {S : Point → Prop} {p q : Point}
    (hp : S p) (hq : S q) (hs : Step p q) : WalkIn S p q := by
  refine ⟨1, fun i => if i = 0 then p else q, by simp, by simp, ?_, ?_⟩
  · intro i hi
    have h : i = 0 := by omega
    subst i
    simpa using hs
  · intro i _
    by_cases h : i = 0
    · simpa [h] using hp
    · simpa [h] using hq

/-- A contact with period k ≥ 2 would give a walk to y + k d by appending its edge. -/
private theorem no_distant_side {d : Point} (hd : d ≠ origin)
    {p : Nat → Point} {n : Nat} (hw : Walk p n)
    (h1 : ∀ x y, image p n x → image p n y → x ≠ add y d)
    (k : Nat) (hk : 2 ≤ k) (x y : Point) (hx : image p n x) (hy : image p n y) :
    ¬ Adj x (add y (scale k d)) := by
  intro hcontact
  let S := image p n
  let z := add y (scale k d)
  let T := fun v => S v ∨ v = z
  have segment : WalkIn T y x := walkIn_mono (image_connected hw y x hy hx) (fun _ => Or.inl)
  have edge : WalkIn T x z := walkIn_edge (Or.inl hx) (Or.inr rfl) hcontact.1
  obtain ⟨m, q, hq0, hqm, hq, hqT⟩ := walkIn_append segment edge
  have he : q m = add (q 0) (scale k d) := by rw [hq0, hqm]
  obtain ⟨i, hi, j, hj, hij⟩ := translation_lemma hd hq (by omega) he
  rcases hqT i hi with hiS | hiz <;> rcases hqT j hj with hjS | hjz
  · exact h1 (q i) (q j) hiS hjS hij
  · have hk' : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    apply separate_translates hd hw h1 (k + 1) (by omega) (q i) y hiS hy
    rw [hk', scale_succ]
    change q i = add y (add (scale (↑k) d) d)
    have h := hij.trans (congrArg (fun v => add v d) hjz)
    apply h.trans
    apply Prod.ext <;> simp only [add, z] <;> omega
  · have hk' : (↑(k - 1) : Int) + 1 = (k : Int) := by omega
    apply separate_translates hd hw h1 (k - 1) (by omega) (q j) y hjS hy
    apply (add_eq_iff d _ _).mp
    calc
      add (q j) d = q i := hij.symm
      _ = z := hiz
      _ = add (add y (scale (↑(k - 1)) d)) d := by
        rw [add_assoc, ← scale_succ, hk']
  · rw [hiz, hjz] at hij
    exact add_ne_self hd hij.symm

inductive Move
  | east | north | west | south
  deriving DecidableEq

def Move.vector : Move → Point
  | .east => (1, 0)
  | .north => (0, 1)
  | .west => (-1, 0)
  | .south => (0, -1)

def trace (word : Nat → Move) : Nat → Point
  | 0 => origin
  | i + 1 => add (trace word i) (word i).vector

def atMove (Q : List Move) (i : Nat) : Move := Q[i]?.getD .east

def repeatMoves (Q : List Move) (hQ : 0 < Q.length) (i : Nat) : Move :=
  Q[i % Q.length]'(Nat.mod_lt i hQ)

/-- The first n moves, including their final vertex at index n. -/
def SnakeThrough (p : Nat → Point) (n : Nat) : Prop :=
  (∀ i < n, Adj (p i) (p (i + 1))) ∧
  ∀ i j, i < j → j ≤ n → p i ≠ p j ∧ (i + 1 < j → ¬ Adj (p i) (p j))

def SnakeWord (Q : List Move) : Prop :=
  SnakeThrough (trace (atMove Q)) Q.length

def InfiniteSnake (word : Nat → Move) : Prop :=
  (∀ i, Adj (trace word i) (trace word (i + 1))) ∧
  ∀ i j, i < j → trace word i ≠ trace word j ∧
    (i + 1 < j → ¬ Adj (trace word i) (trace word j))

private theorem trace_adj (w : Nat → Move) (i : Nat) : Adj (trace w i) (trace w (i + 1)) := by
  rw [trace]
  constructor
  · generalize h : w i = a
    cases a <;> simp only [Step, add, Move.vector] <;> omega
  · intro h
    apply add_ne_self (p := trace w i) (d := (w i).vector) _ h.symm
    cases w i <;> simp [Move.vector, origin]

private theorem add_ne_iff (p q z : Point) :
    add p z ≠ add q z ↔ p ≠ q := not_congr (add_eq_iff z p q)

private theorem adj_add_iff (p q z : Point) :
    Adj (add p z) (add q z) ↔ Adj p q := by
  have hstep : Step (add p z) (add q z) ↔ Step p q := by
    simp only [Step, add]
    omega
  exact and_congr hstep (add_ne_iff p q z)

private theorem trace_prefix {w v : Nat → Move} {n : Nat}
    (h : ∀ i < n, w i = v i) : trace w n = trace v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [trace, h n (by omega), ih (fun i hi => h i (by omega))]

private theorem two_copy_moves (Q : List Move) (hQ : 0 < Q.length) {i : Nat}
    (hi : i < Q.length + Q.length) : atMove (Q ++ Q) i = repeatMoves Q hQ i := by
  have hget : atMove Q (i % Q.length) = repeatMoves Q hQ i := by
    simp [atMove, repeatMoves, List.getElem?_eq_getElem (Nat.mod_lt i hQ)]
  rw [← hget]
  unfold atMove
  by_cases h : i < Q.length
  · rw [List.getElem?_append_left h, Nat.mod_eq_of_lt h]
  · rw [List.getElem?_append_right (by omega), Nat.mod_eq_sub_mod (by omega : Q.length ≤ i),
      Nat.mod_eq_of_lt (by omega : i - Q.length < Q.length)]

private theorem two_copy_trace (Q : List Move) (hQ : 0 < Q.length) {i : Nat}
    (hi : i ≤ Q.length + Q.length) :
    trace (atMove (Q ++ Q)) i = trace (repeatMoves Q hQ) i :=
  trace_prefix (fun _ hj => two_copy_moves Q hQ (by omega))

private theorem repeat_at_period (Q : List Move) (hQ : 0 < Q.length) (i : Nat) :
    repeatMoves Q hQ (Q.length + i) = repeatMoves Q hQ i := by
  simp [repeatMoves]

private theorem trace_next_period (Q : List Move) (hQ : 0 < Q.length) (i : Nat) :
    trace (repeatMoves Q hQ) (Q.length + i) =
    add (trace (repeatMoves Q hQ) i) (trace (repeatMoves Q hQ) Q.length) := by
  induction i with
  | zero => simp [trace, add_comm origin, add_origin]
  | succ i ih =>
    rw [show Q.length + (i + 1) = (Q.length + i) + 1 by omega]
    simp only [trace, repeat_at_period, ih]
    rw [add_assoc, add_assoc, add_comm (trace (repeatMoves Q hQ) Q.length)]

private theorem trace_period (Q : List Move) (hQ : 0 < Q.length) (k r : Nat) :
    trace (repeatMoves Q hQ) (k * Q.length + r) =
      add (trace (repeatMoves Q hQ) r) (scale k (trace (repeatMoves Q hQ) Q.length)) := by
  induction k with
  | zero => simp [scale_zero, add_origin]
  | succ k ih =>
    rw [Nat.succ_mul, show k * Q.length + Q.length + r = Q.length + (k * Q.length + r) by omega,
      trace_next_period, ih]
    rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, scale_succ, add_assoc]

private theorem finite_copy_iff (Q : List Move) (hQ : 0 < Q.length) :
    SnakeWord (Q ++ Q) ↔ SnakeThrough (trace (repeatMoves Q hQ)) (Q.length + Q.length) := by
  simp only [SnakeWord, List.length_append, SnakeThrough]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i j hij hj => ?_⟩
    · rw [← two_copy_trace Q hQ (by omega : i ≤ Q.length + Q.length),
        ← two_copy_trace Q hQ (by omega : i + 1 ≤ Q.length + Q.length)]
      exact h.1 i hi
    · rw [← two_copy_trace Q hQ (by omega : i ≤ Q.length + Q.length),
        ← two_copy_trace Q hQ hj]
      exact h.2 i j hij hj
  · intro h
    refine ⟨fun i hi => ?_, fun i j hij hj => ?_⟩
    · rw [two_copy_trace Q hQ (by omega : i ≤ Q.length + Q.length),
        two_copy_trace Q hQ (by omega : i + 1 ≤ Q.length + Q.length)]
      exact h.1 i hi
    · rw [two_copy_trace Q hQ (by omega : i ≤ Q.length + Q.length),
        two_copy_trace Q hQ hj]
      exact h.2 i j hij hj

/-- Marikov, arXiv:2612.24925v1, §8(4). -/
theorem marikov_8_4 (Q : List Move) (hQ : 0 < Q.length)
    (h : SnakeWord (Q ++ Q)) : InfiniteSnake (repeatMoves Q hQ) := by
  let n := Q.length
  let p := trace (repeatMoves Q hQ)
  let d := p n
  have hn : 0 < n := hQ
  have hFin : SnakeThrough p (n + n) := (finite_copy_iff Q hQ).mp h
  have hd : d ≠ origin := fun he => (hFin.2 0 n hn (by omega)).1 he.symm
  have hw : Walk p (n - 1) := fun i _ => (trace_adj _ i).1
  have form (k r : Nat) : p (k * n + r) = add (p r) (scale k d) :=
    trace_period Q hQ k r
  have next (r : Nat) : p (n + r) = add (p r) d := trace_next_period Q hQ r
  have h1 (x y : Point) (hx : image p (n - 1) x) (hy : image p (n - 1) y) :
      x ≠ add y d := by
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨j, hj, rfl⟩ := hy
    rw [← next]
    exact (hFin.2 i (n + j) (by omega) (by omega)).1
  refine ⟨trace_adj _, ?_⟩
  intro i j hij
  let k := i / n
  let a := i % n
  let b := j % n
  let gap := j / n - k
  have hka : i = k * n + a := by
    dsimp [k, a]
    rw [Nat.mul_comm (i / n) n, Nat.div_add_mod]
  have hkb : j = k * n + (gap * n + b) := by
    have hjk : k ≤ j / n := Nat.div_le_div_right (by omega)
    have he : (j / n) = k + gap := by dsimp [gap]; omega
    calc
      j = (j / n) * n + b := by
        dsimp [b]
        rw [Nat.mul_comm (j / n) n, Nat.div_add_mod]
      _ = (k + gap) * n + b := by rw [← he]
      _ = k * n + (gap * n + b) := by rw [Nat.add_mul, Nat.add_assoc]
  have ha : a < n := Nat.mod_lt i hn
  have hb : b < n := Nat.mod_lt j hn
  have hpa : p i = add (p a) (scale k d) := by rw [hka, form]
  have hpb : p j = add (p (gap * n + b)) (scale k d) := by rw [hkb, form]
  have hab : a < gap * n + b := by omega
  have suffix (hij' : i + 1 < j) : a + 1 < gap * n + b := by omega
  change p i ≠ p j ∧ (i + 1 < j → ¬ Adj (p i) (p j))
  rw [hpa, hpb, add_ne_iff, adj_add_iff]
  by_cases hg : gap ≤ 1
  · have bound : gap * n + b ≤ n + n := by
      have he : gap = 0 ∨ gap = 1 := by omega
      rcases he with he | he
      · rw [he, Nat.zero_mul, Nat.zero_add]
        omega
      · rw [he, Nat.one_mul]
        omega
    exact ⟨(hFin.2 _ _ hab bound).1, fun h' => (hFin.2 _ _ hab bound).2 (suffix h')⟩
  · have hga : image p (n - 1) (p a) := ⟨a, by omega, rfl⟩
    have hgb : image p (n - 1) (p b) := ⟨b, by omega, rfl⟩
    rw [form]
    exact ⟨separate_translates hd hw h1 gap (by omega) _ _ hga hgb,
      fun _ => no_distant_side hd hw h1 gap (by omega) _ _ hga hgb⟩

theorem marikov_8_4_iff (Q : List Move) (hQ : 0 < Q.length) :
    SnakeWord (Q ++ Q) ↔ InfiniteSnake (repeatMoves Q hQ) := by
  constructor
  · exact marikov_8_4 Q hQ
  · intro h
    apply (finite_copy_iff Q hQ).mpr
    exact ⟨fun i _ => h.1 i, fun i j hij _ => h.2 i j hij⟩

end D5.S3.Combinatorics.Polyomino.MarikovPeriodicSnake
