/- GID: D5/S3/Geometry/AngularReadouts/IntervalTape
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/IntervalTape
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compiled numeric interval tests on concatenated frame records split into old tests, two bridge checks and endpoint pins. -/
import D5.S3.Geometry.AngularReadouts.IntervalRayColoring

namespace D5.S3.Geometry.AngularReadouts.IntervalTape
open IntervalRayColoring RetainedRayFrames
set_option autoImplicit false

structure Window where
  first : ℕ
  last : ℕ
  color : Fin 3
  deriving DecidableEq

def pref (xs : List Bool) (i : ℕ) := count (xs.take i)

/-- The target color is encoded as the observed residue 1, 4 or 7. -/
def Pass (xs : List Bool) (w : Window) : Prop :=
  residue ((xs.drop w.first).take (w.last-w.first)) = obs w.color

def Fits (n : ℕ) (w : Window) := w.first ≤ w.last ∧ w.last ≤ n

theorem pass_iff (xs : List Bool) (w : Window) (h : w.first ≤ w.last) :
    Pass xs w ↔ pref xs w.last - pref xs w.first = w.color := by
  have join : xs.take w.first ++ (xs.drop w.first).take (w.last-w.first) = xs.take w.last := by
    have eq := List.take_append_drop w.first (xs.take w.last)
    simpa [List.take_take, Nat.min_eq_left h, Nat.min_eq_right h, List.drop_take] using eq
  unfold Pass
  rw [interval (xs.take w.first),join]
  exact (show Function.Injective obs by decide).eq_iff

theorem prefix_old (xs ys : List Bool) {k : ℕ} (h : k ≤ xs.length) :
    pref (xs++ys) k = pref xs k := by simp [pref,List.take_append,h]

theorem prefix_new (xs ys : List Bool) (k : ℕ) :
    pref (xs++ys) (xs.length+k) = count xs + pref ys k := by
  unfold pref
  rw [List.take_append, List.take_of_length_le (by omega)]
  simp [count]

theorem keep (xs ys : List Bool) (w : Window) (h : Fits xs.length w) :
    Pass (xs++ys) w ↔ Pass xs w := by
  rw [pass_iff _ _ h.1, pass_iff _ _ h.1, prefix_old _ _ h.2,
    prefix_old _ _ (h.1.trans h.2)]

abbrev Six := Fin 6 → Bool
def bridge (i : ℕ) : List Window := [⟨i,i+4,1⟩,⟨i+2,i+6,0⟩]
def passes (ws : List Window) (xs : List Bool) := ∀ w ∈ ws, Pass xs w

theorem passes_append (u v : List Window) (xs : List Bool) :
    passes (u++v) xs ↔ passes u xs ∧ passes v xs := by
  simp only [passes,List.mem_append,or_imp,forall_and]

private theorem local_test : ∀ (x : Six),
    ((count ((List.ofFn x).take 4) = 1 ∧
      count (List.ofFn x) - count ((List.ofFn x).take 2) = 0) ∧
      ∀ d : Fin 3, count (List.ofFn x) = d ↔ bridgeOK x d) ∨
    (¬(count ((List.ofFn x).take 4) = 1 ∧
      count (List.ofFn x) - count ((List.ofFn x).take 2) = 0) ∧
      ∀ d : Fin 3, ¬bridgeOK x d) := by
  unfold bridgeOK
  decide

theorem bridge_spec (xs : List Bool) (x : Six) (d : Fin 3) :
    passes (bridge xs.length) (xs++List.ofFn x) ∧ count (List.ofFn x) = d ↔ bridgeOK x d := by
  have get (i j : ℕ) (h : i ≤ j) (c : Fin 3) :
      Pass (xs++List.ofFn x) ⟨xs.length+i,xs.length+j,c⟩ ↔
      pref (List.ofFn x) j - pref (List.ofFn x) i = c := by
    rw [pass_iff _ _ (by dsimp; omega)]
    simp [prefix_new]
  have h0 := get 0 4 (by decide) 1
  have h2 := get 2 6 (by decide) 0
  simp only [Nat.add_zero] at h0
  simp [passes,bridge,pref,count] at *
  rcases local_test x with h | h <;> unfold count at h <;> aesop

theorem pass_pin (xs ys : List Bool) {u : ℕ} (hu : u ≤ xs.length) (d : Fin 3) :
    Pass (xs++ys) ⟨u,xs.length+ys.length,d⟩ ↔
      count xs + count ys = pref xs u + d := by
  rw [pass_iff _ _ (by dsimp; omega)]
  change pref (xs++ys) (xs.length+ys.length) - pref (xs++ys) u = d ↔ _
  rw [prefix_new, prefix_old _ _ hu, show pref ys ys.length = count ys by simp [pref]]
  exact (show ∀ a b c : Fin 3, a-b=c ↔ a=b+c by decide) _ _ _

def edgeChecks (n u v : ℕ) (banned : Fin 3) :=
  bridge n ++ [⟨u,n+6,0⟩,⟨v,n+7,2-banned⟩]

theorem passes_keep (xs ys : List Bool) (ws : List Window) (hw : ∀ w ∈ ws, Fits xs.length w) :
    passes ws (xs++ys) ↔ passes ws xs :=
  forall_congr' fun w => forall_congr' fun h => keep xs ys w (hw w h)

theorem bridge_fits (n : ℕ) : ∀ w ∈ bridge n, Fits (n+6) w := by
  simp [bridge,Fits]

theorem edge_fits (n u v : ℕ) (hu : u ≤ n) (hv : v ≤ n) (ban : Fin 3) :
    ∀ w ∈ edgeChecks n u v ban, Fits (n+7) w := by
  simp [edgeChecks,bridge,Fits]
  omega

theorem edge_spec (xs : List Bool) (x : Six) (b : Bool) {u v : ℕ}
    (hu : u ≤ xs.length) (hv : v ≤ xs.length) (ban : Fin 3) :
    passes (edgeChecks xs.length u v ban) ((xs++List.ofFn x)++[b]) ↔
      bridgeOK x (pref xs u - count xs) ∧ pref xs u + bit b = pref xs v + (2-ban) := by
  let ys := List.ofFn x
  have hy : ys.length = 6 := List.length_ofFn
  have hb := passes_keep (xs++ys) [b] (bridge xs.length) (by simpa [hy] using bridge_fits xs.length)
  have hpin := pass_pin xs ys hu 0
  have hkeep := keep (xs++ys) [b] ⟨u,xs.length+6,0⟩ (by simp [Fits,hy]; omega)
  have hfinal := pass_pin xs (ys++[b]) hv (2-ban)
  have heq : passes (edgeChecks xs.length u v ban) ((xs++ys)++[b]) ↔
      (passes (bridge xs.length) (xs++ys) ∧ count ys = pref xs u - count xs) ∧
      count xs + count ys + bit b = pref xs v + (2-ban) := by
    rw [edgeChecks,passes_append,hb]
    simp only [passes,List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_eq,forall_and]
    rw [hkeep]
    rw [hy] at hpin
    rw [hpin,List.append_assoc]
    simp only [List.length_append,hy,List.length_singleton] at hfinal
    rw [hfinal]
    have addBit : count (ys++[b]) = count ys + bit b := by simp [count]
    rw [addBit, ← add_assoc, add_zero]
    have conv : ∀ a b c : Fin 3, a+b=c ↔ b=c-a := by decide
    rw [conv (count xs)]
    tauto
  rw [heq, bridge_spec]
  by_cases ok : bridgeOK x (pref xs u - count xs)
  · have eq := ((bridge_spec xs x _).mpr ok).2
    change count ys = _ at eq
    simp [ok,eq]
  · simp [ok]

end D5.S3.Geometry.AngularReadouts.IntervalTape
