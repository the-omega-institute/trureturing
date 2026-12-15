import NativePrimeDelay
namespace NativePrimeTolerance
open NativePrimeDelay NativePrimeReach NativeWords Real Filter Finset
open scoped Topology
noncomputable section

def fits (r i : ℕ) (ε x y : ℝ) :=
  |D i - x| ≤ ε ∧ |D (i+r) - y| ≤ ε

def gap (r i j : ℕ) :=
  max |D i - D j| |D (i+r) - D (j+r)|

theorem overlap (r i j : ℕ) (ε : ℝ) :
    (∃ x y, fits r i ε x y ∧ fits r j ε x y) ↔ gap r i j ≤ 2*ε := by
  unfold fits gap
  simp only [abs_le,max_le_iff]
  constructor
  · rintro ⟨x,y,⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨g,h⟩⟩⟩
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
    refine ⟨(D i+D j)/2,(D (i+r)+D (j+r))/2,?_⟩
    repeat' first | constructor | linarith

theorem positive (r i j : ℕ) (hr : 0 < r) (hi : 0 < i) (hj : 0 < j) (ne : i ≠ j) :
    0 < gap r i j := by
  by_contra! h
  obtain ⟨a,b⟩ := max_le_iff.mp h
  exact ne ((delay i j r hi hj hr).mp ⟨sub_eq_zero.mp (abs_nonpos_iff.mp a),
    sub_eq_zero.mp (abs_nonpos_iff.mp b)⟩)

def unique (S : Finset ℕ) (r : ℕ) (ε : ℝ) :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ x y, fits r i ε x y → fits r j ε x y → i = j

theorem threshold (S : Finset ℕ) (hs : ∀ i ∈ S, 0 < i) (h : S.offDiag.Nonempty)
    (r : ℕ) (hr : 0 < r) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ 0 < gap r i j ∧
      ∀ ε : ℝ, unique S r ε ↔ ε < gap r i j / 2 := by
  obtain ⟨⟨i,j⟩,a,b⟩ := exists_min_image S.offDiag (fun z => gap r z.1 z.2) h
  obtain ⟨hi,hj,ne⟩ := mem_offDiag.mp a
  refine ⟨i,hi,j,hj,ne,positive _ _ _ hr (hs i hi) (hs j hj) ne,fun ε => ?_⟩
  constructor
  · intro u
    by_contra! e
    obtain ⟨x,y,c,d⟩ := (overlap r i j ε).mpr (by linarith)
    exact ne (u i hi j hj x y c d)
  · intro e k hk l hl x y c d
    by_contra n
    have t : gap r i j ≤ gap r k l := b (k,l) (mem_offDiag.mpr ⟨hk,hl,n⟩)
    linarith [(overlap r k l ε).mp ⟨x,y,c,d⟩]

theorem collapse (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ r : ℕ, fits r i ε 0 0 := by
  have t : Tendsto squareError atTop (𝓝 0) := by
    apply (square_converges ∅).congr'
    filter_upwards with n
    rw [square_identity ∅ n (by simp),sub_neg_eq_add]
    rfl
  have u : Tendsto D atTop (𝓝 0) := by
    unfold D
    simpa [Function.comp_def] using
      ((Real.continuous_sin.tendsto _).comp ((t.const_mul π).div_const 256)).pow 2
  obtain ⟨N,h⟩ := eventually_atTop.mp (u.abs.eventually
    (gt_mem_nhds (by simpa using he : |(0:ℝ)| < ε)))
  refine ⟨N,fun i hi r => ?_⟩
  simp only [fits,sub_zero]
  exact ⟨(h i hi).le,(h (i+r) (by omega)).le⟩

#print axioms collapse
#print axioms overlap
#print axioms threshold
end
end NativePrimeTolerance
