/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallEdgeSieve
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallEdgeSieve
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The degree-n coefficient of the alternating sum of rectangle products over all vertex masks is the permanent: unused vertices cancel and an n-edge spanning support is a permutation. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallThreshold
import Mathlib.Data.Nat.Choose.Sum

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallEdgeSieve
set_option autoImplicit false

open Finset Equiv Polynomial KleinOctantSATBalancedCellPacking KleinOctantSATMatchingCutSignature
variable {n : ℕ}
abbrev Vert (n : ℕ) := Fin n ⊕ Fin n
abbrev Board (n : ℕ) := Matrix (Fin n) (Fin n) ℚ

def unused (E : Finset (Cell n)) : Finset (Vert n) :=
  univ.filter fun v => ∀ p∈E,v≠.inl p.1 ∧ v≠.inr p.2

def survives (D : Finset (Vert n)) : Finset (Cell n) :=
  univ.filter fun p => Sum.inl p.1∉D ∧ Sum.inr p.2∉D

private theorem sub (E : Finset (Cell n)) (D : Finset (Vert n)) : E⊆survives D ↔ D⊆unused E := by
  constructor
  · intro h v hv
    refine mem_filter.mpr ⟨mem_univ _,fun p hp => ?_⟩
    have yes := (mem_filter.mp (h hp)).2
    exact ⟨fun eq => yes.1 (eq ▸ hv),fun eq => yes.2 (eq ▸ hv)⟩
  · intro h p hp
    exact mem_filter.mpr ⟨mem_univ _,fun v => ((mem_filter.mp (h v)).2 p hp).1 rfl,
      fun v => ((mem_filter.mp (h v)).2 p hp).2 rfl⟩

private def mon (A : Board n) (E : Finset (Cell n)) : ℚ := ∏ p ∈ E,A p.1 p.2

noncomputable def maskProduct (A : Board n) (D : Finset (Vert n)) : ℚ[X] :=
  ∏ p ∈ survives D,(1+C (A p.1 p.2)*X)

private theorem expanded (A : Board n) (D : Finset (Vert n)) :
    maskProduct A D = ∑ E : Finset (Cell n), if D⊆unused E then C (mon A E)*X^E.card else 0 := by
  rw [maskProduct,prod_one_add]
  simp_rw [←sub]
  have sets : (survives D).powerset=univ.filter (fun E => E⊆survives D) := by ext E; simp
  rw [←sum_filter,←sets]
  apply sum_congr rfl
  intro E _
  simp [prod_mul_distrib,mon,map_prod]

private theorem alternate (E : Finset (Cell n)) :
    (∑ D : Finset (Vert n), if D⊆unused E then (-1:ℚ)^D.card else 0)=if unused E=∅ then 1 else 0 := by
  rw [←sum_filter]
  have eq : univ.filter (fun D => D⊆unused E)=(unused E).powerset := by ext; simp
  rw [eq]
  exact_mod_cast (sum_powerset_neg_one_pow_card (x:=unused E))

noncomputable def sieve (A : Board n) : ℚ[X] := ∑ D : Finset (Vert n),C ((-1:ℚ)^D.card)*maskProduct A D

theorem coefficient (A : Board n) : (sieve A).coeff n =
    ∑ E ∈ (univ.powersetCard n).filter (fun E => unused E=∅),mon A E := by
  classical
  simp only [sieve,expanded,mul_sum,finsetSum_coeff,coeff_C_mul]
  rw [sum_comm]
  rw [sum_filter,show (univ : Finset (Cell n)).powersetCard n=univ.filter (fun E => E.card=n) by ext; simp,
    sum_filter]
  apply sum_congr rfl
  intro E _
  have swap (D : Finset (Vert n)) :
      (-1:ℚ)^D.card*(if D⊆unused E then C (mon A E)*X^E.card else 0).coeff n =
      (if D⊆unused E then (-1:ℚ)^D.card else 0)*(if E.card=n then mon A E else 0) := by
    by_cases h : D⊆unused E <;> by_cases sz : E.card=n <;> simp_all [eq_comm]
  simp_rw [swap]
  rw [←sum_mul,alternate]
  by_cases h : unused E=∅ <;> by_cases sz : E.card=n <;> simp [h,sz]

private def graph (p : Permutation n) : Finset (Cell n) :=
  univ.map ⟨fun j => (p j,j),fun _ _ h => congrArg Prod.snd h⟩

private theorem graph_mem (p : Permutation n) (i j : Fin n) : (i,j)∈graph p ↔ p j=i := by
  rw [graph,mem_map]
  change (∃ a∈(univ : Finset (Fin n)),(p a,a)=(i,j)) ↔ _
  simp

private theorem cover (E : Finset (Cell n)) : unused E=∅ ↔
    Function.Surjective (fun p : ↥E => p.val.1) ∧ Function.Surjective (fun p : ↥E => p.val.2) := by
  rw [unused,filter_eq_empty_iff]
  simp only [mem_univ,true_implies]
  constructor
  · intro h
    constructor
    · intro i
      by_contra! miss
      exact @h (.inl i) (fun p hp => ⟨fun e => miss ⟨p,hp⟩ (Sum.inl.inj e).symm,Sum.inl_ne_inr⟩)
    · intro j
      by_contra! miss
      exact @h (.inr j) (fun p hp => ⟨Sum.inr_ne_inl,fun e => miss ⟨p,hp⟩ (Sum.inr.inj e).symm⟩)
  · rintro ⟨row,col⟩ (i|j) h
    · obtain ⟨p,eq⟩ := row i
      exact (h p p.property).1 (congrArg Sum.inl eq.symm)
    · obtain ⟨p,eq⟩ := col j
      exact (h p p.property).2 (congrArg Sum.inr eq.symm)

theorem permanent (A : Board n) : (sieve A).coeff n=A.permanent := by
  classical
  rw [coefficient,Matrix.permanent]
  symm
  apply sum_bij (fun p _ => graph p)
  · intro p _
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by simp [graph]⟩,(cover _).mpr ⟨?_,?_⟩⟩
    · intro i
      exact ⟨⟨(i,p.symm i),(graph_mem ..).mpr (p.apply_symm_apply _)⟩,rfl⟩
    · intro j
      exact ⟨⟨(p j,j),(graph_mem ..).mpr rfl⟩,rfl⟩
  · intro p _ q _ eq
    apply Equiv.ext
    intro j
    exact ((graph_mem q _ j).mp (eq ▸ (graph_mem p _ j).mpr rfl)).symm
  · intro E h
    obtain ⟨size,full⟩ := mem_filter.mp h
    have card : Fintype.card (↥E)=Fintype.card (Fin n) := by simpa using (mem_powersetCard.mp size).2
    obtain ⟨rs,cs⟩ := (cover E).mp full
    let r := Equiv.ofBijective _ ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨rs,card⟩)
    let c := Equiv.ofBijective _ ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨cs,card⟩)
    let p : Permutation n := c.symm.trans r
    refine ⟨p,mem_univ _,?_⟩
    ext ⟨i,j⟩
    rw [graph_mem]
    constructor
    · intro h
      have t := (c.symm j).property
      have row : (c.symm j).val.1=i := h
      have col : (c.symm j).val.2=j := c.apply_symm_apply j
      exact (Prod.ext row col : (c.symm j).val=(i,j)) ▸ t
    · intro h
      let t : ↥E := ⟨(i,j),h⟩
      have eq : c.symm j=t := c.symm_apply_eq.mpr rfl
      change r (c.symm j)=i
      rw [eq]; rfl
  · intro p _
    rw [mon,graph,prod_map]
    rfl


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallEdgeSieve
