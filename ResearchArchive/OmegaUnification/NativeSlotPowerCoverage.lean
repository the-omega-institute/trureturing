import NativeSlotScanBridge
import Mathlib.Data.Nat.Prime.Basic
namespace NativeSlotPowerCoverage
open NativeSlotLargeModulus NativeSlotScanBridge NativeSlotThreeSamples

def table (p : Nat) (n : Nat) :=
  (p^n, (List.range (n-1)).map (fun k => p^(k+1)))

theorem finite : ∀ i : Fin 35, i.val.Prime →
    ∃ n : Fin 7, 34 < i.val^n.val ∧ table i.val n.val ∈ groups := by decide +kernel

theorem cover (p : Nat) (hp : p.Prime) :
    ∃ M qs, 34 < M ∧ ((M,qs) ∈ groups ∨ qs = []) ∧
      ∀ n : Nat, 0 < n → p^n ∈ qs ∨ M ∣ p^n := by
  by_cases h : p < 35
  · obtain ⟨i,hi,hg⟩ := finite ⟨p,h⟩ hp
    refine ⟨p^i.val,(table p i.val).2,hi,Or.inl hg,?_⟩
    intro n hn
    by_cases e : i.val ≤ n
    · exact Or.inr (pow_dvd_pow p e)
    left
    exact List.mem_map.mpr ⟨n-1,List.mem_range.mpr (by omega),by rw [Nat.sub_add_cancel hn]⟩
  exact ⟨p,[],by omega,Or.inr rfl,fun n hn => Or.inr (dvd_pow_self p (by omega))⟩

#print axioms finite
#print axioms cover
end NativeSlotPowerCoverage
