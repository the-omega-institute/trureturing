/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSelectedFaceCutCertificate
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSelectedFaceCutCertificate
   mirror-E: none(waiver:selected-face-support-deficit)
   anchors: []
   utility: none
   digest: Actual selected-face co-incidence resources convert support defect into a rational cut certificate. -/
import D5.S3.Geometry.Hyperideal.ActualCornerTransport
import D5.S0.Certificates.RationalSTCutCertificate
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSelectedFaceCutCertificate
open D5.S3.Geometry.Hyperideal.ActualCornerTransport
open D5.S0.Certificates.RationalSTCutCertificate

variable {T : Type*} [Fintype T] (q : Pairing T) [Fintype (GlobalEdge q)]

/-- Actual unordered pairs of distinct uncovered owners occurring in one
literal tetrahedron. Duplicate occurrences collapse to one simple pair. -/
def coPairs (U : Finset (GlobalEdge q)) : Finset (Finset (GlobalEdge q)) :=
  ((Finset.univ : Finset (T × Fin 6 × Fin 6)).filter fun z =>
    P q (z.1,z.2.1) ∈ U ∧ P q (z.1,z.2.2) ∈ U ∧
      P q (z.1,z.2.1) ≠ P q (z.1,z.2.2)).image fun z =>
      {P q (z.1,z.2.1), P q (z.1,z.2.2)}

/-- Actual shared triangular faces with the same selected center on both
paired sides and all three face owners uncovered. -/
def selectedFaces (U : Finset (GlobalEdge q)) (marked : Occurrence T→Bool) :
    Finset (GlobalEdge q × Finset (GlobalEdge q)) :=
  ((Finset.univ : Finset (Slot T)).filter fun i =>
      marked (edge i)=true ∧ marked (edge (J q i))=true ∧
      (∀ k : Fin 3, P q (edge (i.1,k))∈U) ∧
      (∀ k : Fin 3, k≠i.2 → marked (edge (i.1,k))=false ∧
        marked (edge (J q (i.1,k)))=false)).image fun i =>
    (P q (edge i), ((Finset.univ : Finset (Fin 3)).erase i.2).image
      (fun k=>P q (edge (i.1,k))))

/-- Two ordinary co-incidence pairs allocated to a centered selected face. -/
def allocatedAt (z : GlobalEdge q × Finset (GlobalEdge q)) :
    Finset (Finset (GlobalEdge q)) :=
  z.2.image fun e=>{z.1,e}

def allocated (U : Finset (GlobalEdge q)) (marked : Occurrence T→Bool) :
    Finset (Finset (GlobalEdge q)) :=
  (selectedFaces q U marked).biUnion (allocatedAt q)

def residualPairs (U : Finset (GlobalEdge q)) (marked : Occurrence T→Bool) :
    Finset (Finset (GlobalEdge q)) :=
  coPairs q U \ allocated q U marked

/-- Checked finite resource hypotheses for the paper's simplicial selected-face
allocation: distinct triple owners, actual co-incidence allocation, disjoint
allocated pair sets. No geometric rigidity is asserted by this predicate. -/
def ResourceOK (U : Finset (GlobalEdge q)) (marked : Occurrence T→Bool) : Prop :=
  (∀ z∈selectedFaces q U marked, z.2.card=2 ∧ z.1∉z.2 ∧ z.1∈U ∧
    z.2⊆U ∧ allocatedAt q z⊆coPairs q U) ∧
  (∀ z∈selectedFaces q U marked, ∀ y∈selectedFaces q U marked, z≠y →
    Disjoint (allocatedAt q z) (allocatedAt q y))

omit [Fintype (GlobalEdge q)] in
private theorem coPairs_shape (U : Finset (GlobalEdge q)) (p : Finset (GlobalEdge q))
    (hp : p∈coPairs q U) :
    ∃ e f, e∈U ∧ f∈U ∧ e≠f ∧ p={e,f} := by
  rw [coPairs,Finset.mem_image] at hp
  obtain ⟨z,hz,rfl⟩ := hp
  have h := (Finset.mem_filter.mp hz).2
  exact ⟨_,_,h.1,h.2.1,h.2.2,rfl⟩

/-- Ordinary co-incidence contribution of a subset. -/
def pairReward (C p : Finset (GlobalEdge q)) : ℚ :=
  if p⊆C then 1 else 0

/-- Selected-face bonus: fixed center, both remaining owners in the support. -/
def faceBonus (C : Finset (GlobalEdge q))
    (z : GlobalEdge q × Finset (GlobalEdge q)) : ℚ :=
  if z.1∉C ∧ z.2⊆C then 1 else 0

/-- Cardinality reward on actual hyperedge members. -/
def reward (C A : Finset (GlobalEdge q)) : ℚ :=
  (∑ e∈A, (if e∈C then 1 else 0)) -
    (if ∃ e∈A, e∈C then 1 else 0)

omit [Fintype T] [Fintype (GlobalEdge q)] in
private theorem pair_reward_eq (C : Finset (GlobalEdge q)) (e f : GlobalEdge q)
    (h : e≠f) : pairReward q C {e,f}=reward q C {e,f} := by
  classical
  by_cases he : e∈C <;> by_cases hf : f∈C <;>
    norm_num [pairReward,reward,h,he,hf,Finset.insert_subset_iff]

omit [Fintype T] [Fintype (GlobalEdge q)] in
/-- Exact selected triple reward identity on its two allocated graph pairs
and centered face bonus. -/
theorem allocated_face_reward (C : Finset (GlobalEdge q))
    (z : GlobalEdge q × Finset (GlobalEdge q)) (hc : z.2.card=2)
    (hd : z.1∉z.2) :
    (∑ p∈allocatedAt q z, pairReward q C p)+faceBonus q C z =
      reward q C (insert z.1 z.2) := by
  classical
  obtain ⟨e,f,hef,hz⟩ := Finset.card_eq_two.mp hc
  rcases z with ⟨g,A⟩
  dsimp only at hz hd ⊢
  subst A
  have hge : g≠e := by simpa using (show g∉({e} : Finset (GlobalEdge q)) from fun hm=>hd (by simp_all))
  have hgf : g≠f := by
    intro h
    exact hd (by simp [h])
  have hp : ({g,e} : Finset (GlobalEdge q)) ≠ {g,f} := by
    intro h
    have hmem : e∈({g,f} : Finset (GlobalEdge q)) := by rw [←h]; simp
    simp [hge.symm,hef] at hmem
  have ha : allocatedAt q (g,{e,f}) = {{g,e},{g,f}} := by simp [allocatedAt]
  rw [ha,Finset.sum_insert (by simpa using hp),Finset.sum_singleton]
  by_cases hg : g∈C <;> by_cases he : e∈C <;> by_cases hf : f∈C <;>
    norm_num [pairReward,faceBonus,reward,hge,hgf,hef,hg,he,hf,Finset.insert_subset_iff]

omit [Fintype (GlobalEdge q)] in
/-- Actual co-incidence plus selected-face bonus exactly equals the sum of
the residual-pair and selected-triple hyperedge rewards. -/
theorem actual_reward_identity (U : Finset (GlobalEdge q))
    (marked : Occurrence T→Bool) (hOK : ResourceOK q U marked)
    (C : Finset (GlobalEdge q)) :
    (∑ p∈coPairs q U,pairReward q C p)+(∑ z∈selectedFaces q U marked,faceBonus q C z)=
      (∑ p∈residualPairs q U marked,reward q C p)+
        ∑ z∈selectedFaces q U marked,reward q C (insert z.1 z.2) := by
  classical
  have hsub : allocated q U marked⊆coPairs q U := by
    intro p hp
    obtain ⟨z,hz,hp⟩ := Finset.mem_biUnion.mp hp
    exact (hOK.1 z hz).2.2.2.2 hp
  have hdis : Disjoint (residualPairs q U marked) (allocated q U marked) :=
    Finset.disjoint_left.mpr fun p hp ha => (Finset.mem_sdiff.mp hp).2 ha
  have huni : residualPairs q U marked ∪ allocated q U marked =coPairs q U :=
    Finset.sdiff_union_of_subset hsub
  rw [←huni,Finset.sum_union hdis]
  have halloc : (∑ p∈allocated q U marked,pairReward q C p)=
      ∑ z∈selectedFaces q U marked,∑ p∈allocatedAt q z,pairReward q C p := by
    unfold allocated
    apply Finset.sum_biUnion
    intro z hz y hy hne
    exact hOK.2 z hz y hy hne
  rw [halloc,add_assoc,←Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro p hp
    have hp' : p∈coPairs q U := (Finset.mem_sdiff.mp hp).1
    obtain ⟨e,f,_,_,hne,rfl⟩ := coPairs_shape q U p hp'
    exact pair_reward_eq q C e f hne
  · apply Finset.sum_congr rfl
    intro z hz
    exact allocated_face_reward q C z (hOK.1 z hz).1 (hOK.1 z hz).2.1


/-- Actual residual pairs and eligible centered triples are separately
indexed, preserving their finite resource identities. -/
abbrev ResourceIndex (U : Finset (GlobalEdge q)) (marked : Occurrence T→Bool) :=
  Sum {p // p∈residualPairs q U marked} {z // z∈selectedFaces q U marked}

/-- Owner and auxiliary resource vertices of the actual cut network. -/
abbrev CutVertex (U : Finset (GlobalEdge q)) (marked : Occurrence T→Bool) :=
  Sum (GlobalEdge q) (ResourceIndex q U marked)

def members (U : Finset (GlobalEdge q)) (marked : Occurrence T→Bool)
    (h : ResourceIndex q U marked) : Finset (GlobalEdge q) :=
  match h with
  | .inl p=>p.1
  | .inr z=>insert z.1.1 z.1.2

/-- Actual support defect: co-incidence pairs plus selected face bonus, less
literal owner valence minus two, all on the actual quotient owner map. -/
def defect (U : Finset (GlobalEdge q)) (marked : Occurrence T→Bool)
    (C : Finset (GlobalEdge q)) : ℚ :=
  2*((∑ p∈coPairs q U,pairReward q C p)+(∑ z∈selectedFaces q U marked,faceBonus q C z))-
    ∑ e∈C,(M q (fun _=> (1:ℚ)) e-2)

/-- The maximum-closure objective weights use actual hyperedge incidence and
actual literal owner degree. Covered owner nodes are harmless zero vertices. -/
def weight (U : Finset (GlobalEdge q)) (marked : Occurrence T→Bool)
    (v : CutVertex q U marked) : ℚ :=
  match v with
  | .inl e => if e∈U then
      2*(∑ h : ResourceIndex q U marked, if e∈members q U marked h then 1 else 0)-
        (M q (fun _=> (1:ℚ)) e-2) else 0
  | .inr _ => -2

def sourceCap (U : Finset (GlobalEdge q)) (marked : Occurrence T→Bool)
    (v : CutVertex q U marked) : ℚ := max (weight q U marked v) 0

def sinkCap (U : Finset (GlobalEdge q)) (marked : Occurrence T→Bool)
    (v : CutVertex q U marked) : ℚ := max (-weight q U marked v) 0

def internalCap (U : Finset (GlobalEdge q)) (marked : Occurrence T→Bool) (L : ℚ)
    (u v : CutVertex q U marked) : ℚ :=
  match u,v with
  | .inl e,.inr h => if e∈members q U marked h then L else 0
  | _,_ => 0

def sourceBudget (U : Finset (GlobalEdge q)) (marked : Occurrence T→Bool) : ℚ :=
  ∑ v : CutVertex q U marked, sourceCap q U marked v

/-- Canonical closed side of the actual support: activate precisely those
auxiliary resources meeting the support. -/
def supportSide (U : Finset (GlobalEdge q)) (marked : Occurrence T→Bool)
    (C : Finset (GlobalEdge q)) (v : CutVertex q U marked) : Bool :=
  match v with
  | .inl e=>decide (e∈C)
  | .inr h=>decide (∃ e∈members q U marked h,e∈C)

omit [Fintype (GlobalEdge q)] in
private theorem support_arc_zero (U : Finset (GlobalEdge q))
    (marked : Occurrence T→Bool) (C : Finset (GlobalEdge q)) (L : ℚ)
    (u v : CutVertex q U marked) :
    (if supportSide q U marked C u=true ∧ supportSide q U marked C v=false
      then internalCap q U marked L u v else 0)=0 := by
  cases u <;> cases v
  all_goals simp only [internalCap,ite_self]
  rename_i e h
  by_cases he : e∈members q U marked h
  · by_cases hc : e∈C
    · have h : ∃ a∈members q U marked h,a∈C := ⟨e,he,hc⟩
      simp [supportSide,hc,h]
    · simp [supportSide,hc]
  · simp [he]

private theorem source_sink_weight (w : ℚ) (s : Bool) :
    (if s then max (-w) 0 else max w 0)=max w 0-(if s then w else 0) := by
  cases s <;> simp
  rcases le_total w 0 with h|h
  · rw [max_eq_right h,max_eq_left (by linarith : 0≤ -w)]
    ring
  · rw [max_eq_left h,max_eq_right (by linarith : -w≤0)]
    ring

omit [Fintype (GlobalEdge q)] in
private theorem sum_reward_resources (U : Finset (GlobalEdge q)) (marked : Occurrence T→Bool)
    (C : Finset (GlobalEdge q)) :
    (∑ h : ResourceIndex q U marked,reward q C (members q U marked h)) =
      (∑ p∈residualPairs q U marked,reward q C p)+
        ∑ z∈selectedFaces q U marked,reward q C (insert z.1 z.2) := by
  classical
  rw [Fintype.sum_sum_type]
  simp [members,Finset.univ_eq_attach,Finset.sum_attach]
  exact Finset.sum_attach (selectedFaces q U marked) (fun z=>reward q C (insert z.1 z.2))

omit [Fintype T] in
private theorem sum_indicator_univ (A C : Finset (GlobalEdge q)) :
    (∑ e : GlobalEdge q, if e∈C ∧ e∈A then (1:ℚ) else 0)=
       ∑ e∈A, if e∈C then 1 else 0 := by
  classical
  rw [←Finset.sum_subset (Finset.subset_univ A)]
  · apply Finset.sum_congr rfl
    intro e he
    simp [he]
  · intro e _ he
    simp [he]

private theorem selected_weight_eq (U : Finset (GlobalEdge q)) (marked : Occurrence T→Bool)
    (hOK : ResourceOK q U marked) (C : Finset (GlobalEdge q)) (hC : C⊆U) :
    (∑ v : CutVertex q U marked, if supportSide q U marked C v
      then weight q U marked v else 0)=defect q U marked C := by
  classical
  rw [Fintype.sum_sum_type]
  have hown : (∑ e : GlobalEdge q, if supportSide q U marked C (.inl e)
      then weight q U marked (.inl e) else 0)=
      2*(∑ h : ResourceIndex q U marked,∑ e∈members q U marked h, if e∈C then 1 else 0)-
        ∑ e∈C,(M q (fun _=> (1:ℚ)) e-2) := by
    calc
      _ = ∑ e : GlobalEdge q,
          (2*(∑ h : ResourceIndex q U marked, if e∈C ∧ e∈members q U marked h then 1 else 0)-
            (if e∈C then M q (fun _=> (1:ℚ)) e-2 else 0)) := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases he : e∈C
        · simp [supportSide,weight,he,hC he]
        · simp [supportSide,he]
      _ = _ := by
        rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_comm]
        simp_rw [sum_indicator_univ q]
        rw [←Finset.sum_filter]
        simp
  rw [hown]
  have haux : (∑ h : ResourceIndex q U marked,
      if supportSide q U marked C (.inr h) then weight q U marked (.inr h) else 0)=
        -2*∑ h : ResourceIndex q U marked, if ∃ e∈members q U marked h,e∈C then 1 else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    by_cases hh : ∃ e∈members q U marked h,e∈C <;> simp [supportSide,weight,hh]
  rw [haux]
  unfold defect
  rw [actual_reward_identity q U marked hOK C,←sum_reward_resources q U marked C]
  simp only [reward,Finset.sum_sub_distrib]
  ring

/-- The canonical actual support cut has exact cost source budget minus the
actual co-incidence/selected-face defect. -/
theorem support_cut_exact (U : Finset (GlobalEdge q)) (marked : Occurrence T→Bool)
    (hOK : ResourceOK q U marked) (C : Finset (GlobalEdge q)) (hC : C⊆U) (L : ℚ) :
    stCutValue (internalCap q U marked L) (sourceCap q U marked) (sinkCap q U marked)
      (supportSide q U marked C)=sourceBudget q U marked-defect q U marked C := by
  unfold stCutValue
  simp_rw [support_arc_zero q U marked C L]
  simp only [Finset.sum_const_zero,add_zero]
  unfold sourceCap sinkCap
  simp_rw [source_sink_weight]
  rw [Finset.sum_sub_distrib,selected_weight_eq q U marked hOK C hC]
  rfl

/-- A checked actual rational flow and cut with flow at least the source
budget certifies nonpositive actual support defect for every subset. -/
theorem checked_actual_support_defect_nonpos
    (U : Finset (GlobalEdge q)) (marked : Occurrence T→Bool) (L : ℚ)
    (hOK : ResourceOK q U marked)
    (cert : STCutCertificate (CutVertex q U marked))
    (hc : checkSTCutCertificate (internalCap q U marked L) (sourceCap q U marked)
      (sinkCap q U marked) cert=true)
    (hbudget : sourceBudget q U marked≤flowValue cert) :
    ∀ C⊆U, defect q U marked C≤0 := by
  intro C hC
  have h := (checkSTCutCertificate_sound (internalCap q U marked L) (sourceCap q U marked)
    (sinkCap q U marked) cert hc).2 (supportSide q U marked C)
  rw [support_cut_exact q U marked hOK C hC L] at h
  linarith


/-- Combined finite certificate check: actual selected-face resource validity,
checked rational flow/cut contact, and saturation of the source budget. -/
def checkActualSupportCertificate (U : Finset (GlobalEdge q)) (marked : Occurrence T→Bool)
    (L : ℚ) (cert : STCutCertificate (CutVertex q U marked)) : Bool :=
  decide (ResourceOK q U marked) &&
    checkSTCutCertificate (internalCap q U marked L) (sourceCap q U marked)
      (sinkCap q U marked) cert &&
    decide (sourceBudget q U marked≤flowValue cert)

/-- An accepted combined certificate proves all actual support defects
nonpositive, using the protected rational cut soundness theorem. -/
theorem checkActualSupportCertificate_sound (U : Finset (GlobalEdge q))
    (marked : Occurrence T→Bool) (L : ℚ)
    (cert : STCutCertificate (CutVertex q U marked))
    (h : checkActualSupportCertificate q U marked L cert=true) :
    ∀ C⊆U, defect q U marked C≤0 := by
  simp only [checkActualSupportCertificate,Bool.and_eq_true,decide_eq_true_eq] at h
  exact checked_actual_support_defect_nonpos q U marked L h.1.1 cert h.1.2 h.2

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSelectedFaceCutCertificate
