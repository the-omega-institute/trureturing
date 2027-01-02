/- GID: D5/S3/Combinatorics/Graph/ModularEdgeColoring/FiniteBipartiteIncidenceColoring
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/ModularEdgeColoring/FiniteBipartiteIncidenceColoring
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact finite bipartite incidence edge coloring from actual protected regular matching decomposition. -/
import D5.S3.Combinatorics.Graph.ModularEdgeColoring.RegularMatchings
import Mathlib.Tactic.Linarith

open scoped BigOperators
open Finset Matrix
namespace D5.S3.Combinatorics.Graph.ModularEdgeColoring.FiniteBipartiteIncidenceColoring
noncomputable section
set_option autoImplicit false
variable {R C:Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

def incidenceMatrix (I:Finset (R×C)) : Matrix R C ℤ :=
  fun i j=>if (i,j)∈I then 1 else 0

def rowDegree (I:Finset (R×C)) (i:R) : ℕ :=
  (univ.filter fun j=>(i,j)∈I).card

def colDegree (I:Finset (R×C)) (j:C) : ℕ :=
  (univ.filter fun i=>(i,j)∈I).card

omit [Fintype R] in
theorem incidence_row_sum (I:Finset (R×C)) (i:R) :
    ∑ j,incidenceMatrix I i j=(rowDegree I i:ℤ) := by
  simp [incidenceMatrix,rowDegree,sum_boole]

omit [Fintype C] in
theorem incidence_col_sum (I:Finset (R×C)) (j:C) :
    ∑ i,incidenceMatrix I i j=(colDegree I j:ℤ) := by
  simp [incidenceMatrix,colDegree,sum_boole]

theorem incidence_total (I:Finset (R×C)) :
    ∑ i,∑ j,incidenceMatrix I i j=(I.card:ℤ) := by
  calc
    _ = ∑ p:R×C,if p∈I then (1:ℤ) else 0 := by
      symm
      rw [Fintype.sum_prod_type]
      rfl
    _ = _ := by
      simp

def paddedIncidence (I:Finset (R×C)) (d:ℕ) : Matrix (Option R) (Option C) ℤ
  | some i,some j=>incidenceMatrix I i j
  | none,none=>(d-I.card%d:ℕ)
  | _,_=>0

omit [Fintype R] in
theorem padded_row (I:Finset (R×C)) (d:ℕ) (i:R) :
    ∑ j,paddedIncidence I d (some i) j=(rowDegree I i:ℤ) := by
  rw [Fintype.sum_option]
  simp [paddedIncidence,incidence_row_sum]

omit [Fintype C] in
theorem padded_col (I:Finset (R×C)) (d:ℕ) (j:C) :
    ∑ i,paddedIncidence I d i (some j)=(colDegree I j:ℤ) := by
  rw [Fintype.sum_option]
  simp [paddedIncidence,incidence_col_sum]

theorem padded_total (I:Finset (R×C)) (d:ℕ) (hd:0<d) :
    ∑ i,∑ j,paddedIncidence I d i j=(d:ℤ)*(I.card/d+1) := by
  rw [Fintype.sum_option]
  have hn:(∑ j,paddedIncidence I d none j)=(d-I.card%d:ℕ) := by
    rw [Fintype.sum_option]
    simp [paddedIncidence]
  rw [hn]
  simp_rw [padded_row,←incidence_row_sum]
  rw [incidence_total]
  have hm:=Nat.mod_lt I.card hd
  have he:=Nat.mod_add_div I.card d
  push_cast [Nat.cast_sub (Nat.le_of_lt hm)]
  have hc:((I.card:ℕ):ℤ)=(I.card%d:ℕ)+(d:ℤ)*(I.card/d:ℕ) := by exact_mod_cast he.symm
  linarith

theorem finite_bipartite_incidence_coloring (I:Finset (R×C)) (d:ℕ) (hd:0<d)
    (hr:∀ i,rowDegree I i≤d) (hc:∀ j,colDegree I j≤d) :
    ∃ f:{x:R×C//x∈I}→Fin d,∀ u v,u≠v→(u.val.1=v.val.1 ∨ u.val.2=v.val.2)→f u≠f v := by
  classical
  let M:=paddedIncidence I d
  have hn:∀ i j,0≤M i j := by
    intro i j
    cases i <;> cases j <;> simp [M,paddedIncidence,incidenceMatrix]; split <;> decide
  have hrow:∀ i,∑ j,M i j≤(d:ℤ) := by
    intro i
    cases i with
    | none =>
      rw [show (∑ j,M none j)=(d-I.card%d:ℕ) by rw [Fintype.sum_option]; simp [M,paddedIncidence]]
      exact_mod_cast Nat.sub_le d _
    | some i =>
      rw [show (∑ j,M (some i) j)=(rowDegree I i:ℤ) from padded_row I d i]
      exact_mod_cast hr i
  have hcol:∀ j,∑ i,M i j≤(d:ℤ) := by
    intro j
    cases j with
    | none =>
      rw [show (∑ i,M i none)=(d-I.card%d:ℕ) by rw [Fintype.sum_option]; simp [M,paddedIncidence]]
      exact_mod_cast Nat.sub_le d _
    | some j =>
      rw [show (∑ i,M i (some j))=(colDegree I j:ℤ) from padded_col I d j]
      exact_mod_cast hc j
  obtain ⟨E,_,hmatch,hcell,_,_⟩:=Matrix.RegularPadding.exists_projected_matchings M d (I.card/d+1)
    hn hrow hcol (padded_total I d hd)
  have hex (u:{x:R×C//x∈I}) : ∃ a:Fin d,(some u.val.1,some u.val.2)∈E a := by
    have he:=hcell (some u.val.1) (some u.val.2)
    have hu:u.val∈I:=u.property
    have hM:M (some u.val.1) (some u.val.2)=1 := by simp [M,paddedIncidence,incidenceMatrix,hu]
    rw [hM] at he
    have hp:0<(univ.filter fun a=>(some u.val.1,some u.val.2)∈E a).card := by omega
    obtain ⟨a,ha⟩:=Finset.card_pos.mp hp
    exact ⟨a,(Finset.mem_filter.mp ha).2⟩
  let f:=fun u=>Classical.choose (hex u)
  refine ⟨f,?_⟩
  intro u v hne hshare he
  have hu:(some u.val.1,some u.val.2)∈E (f u) := Classical.choose_spec (hex u)
  have hv:(some v.val.1,some v.val.2)∈E (f u) := he.symm ▸ Classical.choose_spec (hex v)
  have hpair:(some u.val.1,some u.val.2)=(some v.val.1,some v.val.2) := by
    rcases hshare with h|h
    · exact (hmatch (f u)).1 hu hv (congrArg some h)
    · exact (hmatch (f u)).2 hu hv (congrArg some h)
  exact hne (Subtype.ext (Prod.ext (Option.some.inj (congrArg Prod.fst hpair)) (Option.some.inj (congrArg Prod.snd hpair))))

end
end D5.S3.Combinatorics.Graph.ModularEdgeColoring.FiniteBipartiteIncidenceColoring
