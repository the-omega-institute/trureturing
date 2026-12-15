import NativeSlotCosine
import Mathlib.Data.List.Permutation
namespace NativeSlotPerm
open NativeSlotOrbit NativeSlotCosine
noncomputable section

def group5 (p n : ℕ) :=
  (histories 5).filter fun d => d.count 1 == p && d.count (-1) == n
def rep (p n : ℕ) : List ℤ :=
  List.replicate p 1 ++ List.replicate n (-1) ++ List.replicate (5-p-n) 0
def copies (p n : ℕ) := Nat.factorial p * Nat.factorial n * Nat.factorial (5-p-n)

set_option maxHeartbeats 8000000 in
theorem counts : ∀ p ∈ List.range 6, ∀ n ∈ List.range (6-p),
    (rep p n).permutations'.Perm (List.replicate (copies p n) (group5 p n)).flatten ∧
    copies p n * (group5 p n).length = 120 := by decide +kernel

theorem classes : ∀ d ∈ histories 5, d.count 1 ∈ List.range 6 ∧
    d.count (-1) ∈ List.range (6-d.count 1) ∧
    d.Perm (rep (d.count 1) (d.count (-1))) := by decide +kernel

theorem repeated (l : List (List ℤ)) (f : List ℤ → ℝ) (m : ℕ) :
    ((List.replicate m l).flatten.map f).sum = m * (l.map f).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ,List.flatten_cons,List.map_append,List.sum_append,ih]
    push_cast
    ring

theorem mean (d : List ℤ) (hd : d ∈ histories 5) (z : ℤ) (f : List ℤ → ℝ) :
    (d.permutations.map fun a => f (a ++ [z])).sum / 120 =
      ((orbit (d.count 1) (d.count (-1)) z).map f).sum /
        (orbit (d.count 1) (d.count (-1)) z).length := by
  obtain ⟨hp,hn,e⟩ := classes d hd
  obtain ⟨a,b⟩ := counts _ hp _ hn
  have t := e.permutations.trans ((List.permutations_perm_permutations' _).trans a)
  rw [(t.map (fun l => f (l ++ [z]))).sum_eq,repeated]
  let g := group5 (d.count 1) (d.count (-1))
  have pos : g.length ≠ 0 := by
    intro h
    change _ * g.length = 120 at b
    rw [h,mul_zero] at b
    contradiction
  unfold orbit
  rw [List.map_map,List.length_map]
  apply (div_eq_div_iff (by norm_num) (Nat.cast_ne_zero.mpr pos)).mpr
  have b' := congrArg (Nat.cast : ℕ → ℝ) b
  push_cast at b'
  simp only [Function.comp_def]
  unfold group5 at *
  rw [← b']
  ring

theorem permTransfer (d : List ℤ) (hd : d ∈ histories 5) (z : ℤ)
    (hz : z ∈ ([-1,0,1] : List ℤ)) :
    ((columns.zip coeff).map fun kc => ev kc.2 / 30 *
      ((d.permutations.map fun a => wave kc.1 (a ++ [z])).sum / 120)).sum = 0 := by
  obtain ⟨hp,hn,_⟩ := classes d hd
  rw [← average _ _ _ hp hn hz]
  congr 2
  funext kc
  rw [mean d hd z (wave kc.1)]

#print axioms permTransfer
#print axioms counts
#print axioms classes
end
end NativeSlotPerm
