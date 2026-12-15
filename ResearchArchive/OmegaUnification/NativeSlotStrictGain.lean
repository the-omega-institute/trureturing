import NativeSlotDirectRadius
import NativeSlotScalarMargin
namespace NativeSlotStrictGain
open NativeSlotScalarMargin NativeSlotScalarCode NativeSlotDirectRadius
open NativeSlotRobustHit NativeSlotDecoder NativeSlotDirect
noncomputable section

theorem improve (B e : ℝ) (h : Reliable B e) :
    ∃ d : ℝ, e < d ∧ Reliable B d := by
  classical
  let f (m : Index B) := model (fun i => (m i).val)
  let gap (p : Index B × Index B) := ‖f p.1 - f p.2‖ - 2*e
  let w (p : Index B × Index B) := if 0 < gap p then gap p else 1
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  have pos : 0 < w k := by
    unfold w
    split
    · assumption
    · norm_num
  refine ⟨e+w k/4,by linarith,(criterion _ _).mpr ?_⟩
  intro y t z g a b i ne
  have strict := (criterion B e).mp h y t z g a b i ne
  obtain ⟨m,hm⟩ := bounded y t B a.2.1.le a.2.2
  obtain ⟨n,hn⟩ := bounded z g B b.2.1.le b.2.2
  rw [hm,hn] at strict ⊢
  have p : 0 < gap (m,n) := sub_pos.mpr strict
  have l := hk (m,n) (Finset.mem_univ _)
  rw [show w (m,n) = gap (m,n) from ite_eq_left p] at l
  change w k ≤ ‖f m-f n‖ - 2*e at l
  change 2*(e+w k/4) < ‖f m-f n‖
  linarith

theorem suboptimal (B : ℝ) (p : 0 < B) :
    ∃ d : ℝ, floorSignal B / 72 < d ∧ Reliable B d ∧ ¬Works B d := by
  have h := (exactRadius B (floorSignal B / 72) p).mpr (by linarith)
  obtain ⟨d,l,r⟩ := improve B (floorSignal B / 72) ⟨decode B,h⟩
  refine ⟨d,l,r,?_⟩
  intro w
  linarith [(exactRadius B d p).mp w]

#print axioms improve
#print axioms suboptimal
end
end NativeSlotStrictGain
