/- GID: D5/S3/Quantum/FourierCircuit/JointKernelHexagon
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/JointKernelHexagon
   mirror-E: none(waiver:finite-orthogonal-sector-kernel-certificate)
   anchors: []
   utility: none
   digest: A sharp edge hexagon yields a joint dual screen for physical sector kernels; three individually admissible dense kernels fail this joint screen. -/
import D5.S3.Quantum.FourierCircuit.NearHadamardBell
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.FourierCircuit.JointKernelHexagon
open Matrix

def spread (x y z : ℝ) : ℝ := max x (max y z) - min x (min y z)

private theorem ordered (x y z a b c R : ℝ) (xy : x≤y) (yz : y≤z)
    (ha : -R≤a) (hc : c≤R) (hs : a+b+c=0) :
    x*a+y*b+z*c≤R*(z-x) := by
  have h1 := mul_nonneg (show 0≤y-x by linarith) (show 0≤a+R by linarith)
  have h2 := mul_nonneg (show 0≤z-y by linarith) (show 0≤R-c by linarith)
  have h3 : y*(a+b+c)=0 := by rw [hs,mul_zero]
  nlinarith only [h1,h2,h3]

theorem edge_hexagon_support (x y z a b c R : ℝ)
    (ha : |a|≤R) (hb : |b|≤R) (hc : |c|≤R) (hs : a+b+c=0) :
    x*a+y*b+z*c≤R*spread x y z := by
  obtain ⟨al,au⟩ := abs_le.mp ha
  obtain ⟨bl,bu⟩ := abs_le.mp hb
  obtain ⟨cl,cu⟩ := abs_le.mp hc
  unfold spread
  rcases le_total x y with xy|yx
  · rcases le_total y z with yz|zy
    · rw [max_eq_right yz,max_eq_right (le_trans xy yz),min_eq_left yz,min_eq_left xy]
      exact ordered x y z a b c R xy yz al cu hs
    · rcases le_total x z with xz|zx
      · rw [max_eq_left zy,max_eq_right xy,min_eq_right zy,min_eq_left xz]
        have h := ordered x z y a c b R xz zy al bu (by linarith only [hs])
        linarith only [h]
      · rw [max_eq_left zy,max_eq_right xy,min_eq_right zy,min_eq_right zx]
        have h := ordered z x y c a b R zx xy cl bu (by linarith only [hs])
        linarith only [h]
  · rcases le_total x z with xz|zx
    · rw [max_eq_right (le_trans yx xz),max_eq_right xz,min_eq_left (le_trans yx xz),min_eq_right yx]
      have h := ordered y x z b a c R yx xz bl cu (by linarith only [hs])
      linarith only [h]
    · rcases le_total y z with yz|zy
      · rw [max_eq_right yz,max_eq_left zx,min_eq_left yz,min_eq_right yx]
        have h := ordered y z x b c a R yz zx bl au (by linarith only [hs])
        linarith only [h]
      · rw [max_eq_left zy,max_eq_left yx,min_eq_right zy,min_eq_right zx]
        have h := ordered z y x c b a R zy yx cl au (by linarith only [hs])
        linarith only [h]

/-- The three site correlations at the ordered edge (one for each sector). -/
def Edge (R a b c : ℝ) : Prop := |a|≤R ∧ |b|≤R ∧ |c|≤R ∧ a+b+c=0

/-- Six raw off-diagonal entries of one unit-diagonal symmetric Gram
and its literal kernel equations in the original site coordinates. -/
def Kills (a b c d e f x y z w : ℝ) : Prop :=
  x+a*y+b*z+c*w=0 ∧ a*x+y+d*z+e*w=0 ∧
  b*x+d*y+z+f*w=0 ∧ c*x+e*y+f*z+w=0

theorem weighted_kernel_equation (a b c d e f x y z w s t u v : ℝ)
    (h : Kills a b c d e f x y z w) :
    (s*y+t*x)*a+(s*z+u*x)*b+(s*w+v*x)*c+
    (t*z+u*y)*d+(t*w+v*y)*e+(u*w+v*z)*f =
    -(s*x+t*y+u*z+v*w) := by
  obtain ⟨h0,h1,h2,h3⟩ := h
  linear_combination s*h0+t*h1+u*h2+v*h3

open scoped BigOperators

/-- Strong dual certificate for six raw edges. The coefficient vectors
are obtained by contracting the three literal kernel equations separately. -/
theorem joint_dual_bound (a b c x y z : Fin 6 → ℝ) (R : ℝ)
    (h : ∀ i, Edge R (a i) (b i) (c i)) :
    (∑ i, (x i*a i+y i*b i+z i*c i)) ≤ R*(∑ i, spread (x i) (y i) (z i)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨ha,hb,hc,hs⟩ := h i
  exact edge_hexagon_support _ _ _ _ _ _ _ ha hb hc hs

def KillsFamily (a : Fin 6 → ℝ) (x y z w : ℝ) : Prop :=
  Kills (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) x y z w

private def row : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
private def col : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

def rawEdges (G : Matrix (Fin 4) (Fin 4) ℝ) : Fin 6 → ℝ :=
  fun e => G (row e) (col e)

private theorem killsFamily_of_mulVec
    (G : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 4 → ℝ)
    (hs : PairedHeronKernelParity.IsSymmetric G)
    (hu : PairedHeronKernelParity.unitDiagonal G) (hk : G *ᵥ k = 0) :
    KillsFamily (rawEdges G) (k 0) (k 1) (k 2) (k 3) := by
  have eq (i : Fin 4) := congrFun hk i
  unfold KillsFamily Kills
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [rawEdges, row, col, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hu 0,
      add_assoc] using eq 0
  · simpa [rawEdges, row, col, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hu 1,
      hs 1 0, add_assoc] using eq 1
  · simpa [rawEdges, row, col, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hu 2,
      hs 2 0, hs 2 1, add_assoc] using eq 2
  · simpa [rawEdges, row, col, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hu 3,
      hs 3 0, hs 3 1, hs 3 2, add_assoc] using eq 3

def dualEdge (k w : Fin 4 → ℝ) (e : Fin 6) : ℝ :=
  w (row e) * k (col e) + w (col e) * k (row e)

private theorem summed_kernel_equation (a : Fin 6 → ℝ) (k w : Fin 4 → ℝ)
    (hk : KillsFamily a (k 0) (k 1) (k 2) (k 3)) :
    (∑ e, dualEdge k w e * a e) = -(w ⬝ᵥ k) := by
  simpa [dualEdge, row, col, dotProduct, Fin.sum_univ_succ, add_assoc] using
    weighted_kernel_equation _ _ _ _ _ _ _ _ _ _ (w 0) (w 1) (w 2) (w 3) hk

theorem joint_kernel_dual_bound (a b c : Fin 6 → ℝ) (R : ℝ)
    (k w : Fin 3 → Fin 4 → ℝ)
    (ha : KillsFamily a (k 0 0) (k 0 1) (k 0 2) (k 0 3))
    (hb : KillsFamily b (k 1 0) (k 1 1) (k 1 2) (k 1 3))
    (hc : KillsFamily c (k 2 0) (k 2 1) (k 2 2) (k 2 3))
    (hEdge : ∀ e, Edge R (a e) (b e) (c e)) :
    -((w 0 ⬝ᵥ k 0) + (w 1 ⬝ᵥ k 1) + (w 2 ⬝ᵥ k 2)) ≤
      R * (∑ e, spread (dualEdge (k 0) (w 0) e)
        (dualEdge (k 1) (w 1) e) (dualEdge (k 2) (w 2) e)) := by
  have bound := joint_dual_bound a b c
    (dualEdge (k 0) (w 0)) (dualEdge (k 1) (w 1)) (dualEdge (k 2) (w 2)) R hEdge
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, summed_kernel_equation a _ _ ha,
    summed_kernel_equation b _ _ hb, summed_kernel_equation c _ _ hc] at bound
  linarith only [bound]

private theorem edge_of_Heron (x y z : ℝ) (h : PairedHeronKernelParity.PairHeron x y z) :
    Edge (11/16) x y z := by
  have hr (x y z : ℝ) (h : PairedHeronKernelParity.PairHeron x y z) :
      PairedHeronKernelParity.PairHeron y z x := by
    simpa only [PairedHeronKernelParity.PairHeron, add_comm, add_left_comm, add_assoc,
      mul_comm, mul_left_comm] using h
  exact ⟨(NearHadamardBell.paired_heron_abs_lt x y z h).le,
    (NearHadamardBell.paired_heron_abs_lt y z x (hr x y z h)).le,
    (NearHadamardBell.paired_heron_abs_lt z x y (hr y z x (hr x y z h))).le, h.1⟩

/-- The literal matrix kernels impose one dual inequality when all six
off-diagonal triples satisfy the paired-Heron conditions. -/
theorem actual_heron_kernel_dual_bound (G : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ)
    (k w : Fin 3 → Fin 4 → ℝ)
    (hs : ∀ i, PairedHeronKernelParity.IsSymmetric (G i))
    (hu : ∀ i, PairedHeronKernelParity.unitDiagonal (G i))
    (hk : ∀ i, G i *ᵥ k i = 0)
    (hh : ∀ e, PairedHeronKernelParity.PairHeron
      (rawEdges (G 0) e) (rawEdges (G 1) e) (rawEdges (G 2) e)) :
    -((w 0 ⬝ᵥ k 0) + (w 1 ⬝ᵥ k 1) + (w 2 ⬝ᵥ k 2)) ≤
      (11/16) * (∑ e, spread (dualEdge (k 0) (w 0) e)
        (dualEdge (k 1) (w 1) e) (dualEdge (k 2) (w 2) e)) := by
  have h (i : Fin 3) := killsFamily_of_mulVec (G i) (k i) (hs i) (hu i) (hk i)
  exact joint_kernel_dual_bound _ _ _ _ k w (h 0) (h 1) (h 2)
    (fun e => edge_of_Heron _ _ _ (hh e))

/-- These three dense directions are the first three columns of an
orthogonal matrix, after dividing their coordinates by 171. The exact
rational dual excludes them already in the convex hexagon relaxation. -/
theorem dense_orthogonal_kernel_gap (a b c : Fin 6 → ℝ)
    (ka : KillsFamily a 95 38 (-76) (-114))
    (kb : KillsFamily b 94 106 40 87)
    (kc : KillsFamily c 92 (-100) 101 (-24))
    (h : ∀ i, Edge (11/16) (a i) (b i) (c i)) : False := by
  let k : Fin 3 → Fin 4 → ℝ :=
    ![![95, 38, -76, -114], ![94, 106, 40, 87], ![92, -100, 101, -24]]
  let w : Fin 3 → Fin 4 → ℝ :=
    ![![-3, 2, -29, 64], ![-17, 20, -20, 4], ![-19, -19, -7, -17]]
  have gap := joint_kernel_dual_bound a b c (11/16) k w ka kb kc h
  norm_num [k, w, dualEdge, row, col, spread, dotProduct, Fin.sum_univ_succ] at gap

end D5.S3.Quantum.FourierCircuit.JointKernelHexagon
