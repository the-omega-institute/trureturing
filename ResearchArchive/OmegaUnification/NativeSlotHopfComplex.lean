import NativeSlotHopfDefect
namespace NativeSlotHopfComplex
open NativeSlotLocalGap NativeSlotHorizontal NativeSlotHopfLoop NativeSlotHopfDefect
noncomputable section

abbrev Base := ℝ × ℝ × ℝ
def imag (p : ℕ → Base) (n : ℕ) :=
  -((J (chain p n ⟨1,0,0,0⟩)).a + (J (chain p n ⟨0,1,0,0⟩)).b +
    (J (chain p n ⟨0,0,1,0⟩)).c + (J (chain p n ⟨0,0,0,1⟩)).d)/2

def recoverC (p : ℕ → Base) (n : ℕ) : ℂ := ⟨decode p n,imag p n⟩

theorem recover (x : ℕ → H) (h : ∀ k, dot (x k) (x k) = 1) (n : ℕ) :
    recoverC (hopf ∘ x) n = amp x n * link (x 0) (x n) := by
  apply Complex.ext
  · exact traceFormula x h n
  change imag (hopf ∘ x) n = _
  simp only [imag,chainFormula x h n,span2,Complex.mul_re,Complex.mul_im,link,J,dot]
  ring

def edge (p q : Base) := (1+p.1*q.1+p.2.1*q.2.1+p.2.2*q.2.2)/2

theorem edgeFormula (x y : H) (p : dot x x = 1) (q : dot y y = 1) :
    ‖link x y‖^2 = edge (hopf x) (hopf y) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  have r : (1:ℝ) = dot x x * dot y y := by rw [p,q,mul_one]
  unfold edge
  rw [r]
  simp only [hopf,link,J,dot]
  ring

theorem magnitude (x : ℕ → H) (h : ∀ k, dot (x k) (x k) = 1) (n : ℕ) :
    ‖recoverC (hopf ∘ x) n‖^2 =
      (∏ k ∈ Finset.range n, edge (hopf (x (k+1))) (hopf (x k))) *
        edge (hopf (x 0)) (hopf (x n)) := by
  rw [recover x h n,norm_mul,mul_pow,edgeFormula _ _ (h _) (h _)]
  unfold amp
  rw [norm_prod,← Finset.prod_pow]
  simp only [edgeFormula _ _ (h _) (h _)]

#print axioms recover
#print axioms magnitude
end
end NativeSlotHopfComplex
