/- GID: D5/S3/Combinatorics/Probability/Topology/CubicalBlockQuantumRank
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/Topology/CubicalBlockQuantumRank
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Polar face reversal transports full-register quantum rank to actual nonsimplicial cube boundaries. -/
import D5.S3.Combinatorics.Probability.Topology.LiteralBlockRegisterEquivariance
import D5.S3.Combinatorics.Probability.Topology.CrossPolytopeBlockQuantumRank
import Mathlib.Tactic

open scoped BigOperators ComplexOrder
open Equiv Matrix Finset
namespace D5.S3.Combinatorics.Probability.Topology.CubicalBlockQuantumRank
open D5.S3.Combinatorics.Probability.Topology.LiteralFacetChainMask
open D5.S3.Combinatorics.Probability.Topology.LiteralFlagQuantumMarginal
open D5.S3.Combinatorics.Probability.Topology.LiteralFlagBlockMarginal
open D5.S3.Combinatorics.Probability.Topology.LiteralBlockRegisterEquivariance
open D5.S3.Combinatorics.Probability.Topology.CrossPolytopeSignedWord
open D5.S3.Combinatorics.Probability.Topology.CrossPolytopeFlagCarrier
open D5.S3.Combinatorics.Probability.Topology.CrossPolytopeBlockQuantumRank
noncomputable section
set_option autoImplicit false
variable {d:ℕ}

abbrev CubeFace (d:ℕ) := Fin d→Option Bool

def signedSet (f:CubeFace d) : Finset (SignedVertex d) :=
  univ.filter fun v=>f v.1=some v.2

def fromSigned (S:Finset (SignedVertex d)) : CubeFace d :=
  fun i=>if (i,false)∈S then some false else if (i,true)∈S then some true else none

theorem signed_set_inj (f:CubeFace d) :
    Set.InjOn Prod.fst (↑(signedSet f) : Set (SignedVertex d)) := by
  intro x hx y hy he
  have hx':f x.1=some x.2 := (Finset.mem_filter.mp hx).2
  have hy':f y.1=some y.2 := (Finset.mem_filter.mp hy).2
  exact Prod.ext he (Option.some.inj (hx'.symm.trans (he ▸ hy')))

theorem signed_set_from_signed (S:Finset (SignedVertex d))
    (h:Set.InjOn Prod.fst (↑S : Set (SignedVertex d))) : signedSet (fromSigned S)=S := by
  apply Finset.ext
  intro v
  rw [signedSet,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]
  rcases v with ⟨i,b⟩
  cases b
  · by_cases hf:(i,false)∈S <;> simp [fromSigned,hf]
  · by_cases hf:(i,false)∈S
    · have ht:(i,true)∉S := by
        intro ht
        have he:=h hf ht rfl
        exact Bool.noConfusion (congrArg Prod.snd he)
      simp [fromSigned,hf,ht]
    · by_cases ht:(i,true)∈S <;> simp [fromSigned,hf,ht]

theorem from_signed_signed_set (f:CubeFace d) : fromSigned (signedSet f)=f := by
  funext i
  cases h:f i with
  | none => simp [fromSigned,signedSet,h]
  | some b => cases b <;> simp [fromSigned,signedSet,h]

def freeCount (f:CubeFace d) : ℕ := (univ.filter fun i=>f i=none).card

theorem signed_set_card (f:CubeFace d) : (signedSet f).card+freeCount f=d := by
  have he : (signedSet f).image Prod.fst=univ.filter (fun i=>f i≠none) := by
    ext i
    simp only [signedSet,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨j,b⟩,hb,rfl⟩
      simp [hb]
    · intro h
      cases hi:f i with
      | none => exact (h hi).elim
      | some b => exact ⟨(i,b),hi,rfl⟩
  have hc:((signedSet f).image Prod.fst).card=(signedSet f).card :=
    Finset.card_image_of_injOn (signed_set_inj f)
  have hh:=Finset.card_filter_add_card_filter_not (s:=(univ:Finset (Fin d))) (fun i=>f i=none)
  rw [Finset.card_univ,Fintype.card_fin] at hh
  rw [he] at hc
  unfold freeCount
  rw [←hc]
  simpa only [Nat.add_comm] using hh

def endpoint (b:Bool) : ℝ := if b then -1 else 1

def cubePoints (f:CubeFace d) : Set (Fin d→ℝ) :=
  {x| (∀ i,-1≤x i ∧ x i≤1) ∧ ∀ i b,f i=some b→x i=endpoint b}

def canonicalPoint (f:CubeFace d) : Fin d→ℝ :=
  fun i=>match f i with | none=>0 | some b=>endpoint b

theorem canonical_point_mem (f:CubeFace d) : canonicalPoint f∈cubePoints f := by
  constructor
  · intro i
    cases hi:f i with
    | none => simp [canonicalPoint,hi]
    | some b => cases b <;> norm_num [canonicalPoint,hi,endpoint]
  · intro i b hi; simp [canonicalPoint,hi]

theorem cube_points_inclusion (f g:CubeFace d) :
    cubePoints f⊆cubePoints g↔signedSet g⊆signedSet f := by
  constructor
  · intro h v hv
    have hvg:g v.1=some v.2 := (Finset.mem_filter.mp hv).2
    have he:canonicalPoint f v.1=endpoint v.2 := (h (canonical_point_mem f)).2 _ _ hvg
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    cases hf:f v.1 with
    | none =>
      cases hb:v.2 <;> norm_num [canonicalPoint,hf,endpoint,hb] at he
    | some b =>
      cases b <;> cases hb:v.2 <;> simp_all [canonicalPoint,endpoint] <;> norm_num at he
  · intro h x hx
    refine ⟨hx.1,?_⟩
    intro i b hi
    have he:(i,b)∈signedSet g := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    exact hx.2 i b (Finset.mem_filter.mp (h he)).2

def coefficientMask (a:Fin d→ℝ) : CubeFace d :=
  fun i=>if 0<a i then some false else if a i<0 then some true else none

def maskCoefficient (f:CubeFace d) : Fin d→ℝ :=
  fun i=>match f i with | none=>0 | some b=>endpoint b

theorem coefficient_mask_recover (f:CubeFace d) : coefficientMask (maskCoefficient f)=f := by
  funext i
  cases h:f i with
  | none=>simp [coefficientMask,maskCoefficient,h]
  | some b=>cases b <;> norm_num [coefficientMask,maskCoefficient,h,endpoint]

theorem scalar_gap_nonneg (a x:ℝ) (h₁:-1≤x) (h₂:x≤1) : 0≤|a|-a*x := by
  by_cases h:0≤a
  · rw [abs_of_nonneg h]; nlinarith
  · rw [abs_of_neg (lt_of_not_ge h)]; nlinarith

theorem scalar_gap_zero (a x:ℝ) (h₁:-1≤x) (h₂:x≤1) :
    |a|-a*x=0 ↔ (∀ b:Bool,(if 0<a then some false else if a<0 then some true else none)=some b→x=endpoint b) := by
  rcases lt_trichotomy a 0 with ha|ha|ha
  · have hn:¬0<a := by linarith
    rw [abs_of_neg ha]
    constructor
    · intro h b hb
      simp [ha,hn] at hb
      subst b
      have hm:a*(x+1)=0 := by linarith
      have hx: x+1=0 := (mul_eq_zero.mp hm).resolve_left ha.ne
      simp [endpoint]; linarith
    · intro h
      have hx:=h true (by simp [ha,hn])
      simp [endpoint] at hx
      rw [hx]; ring
  · subst a; simp
  · have hn:¬a<0 := by linarith
    rw [abs_of_pos ha]
    constructor
    · intro h b hb
      simp [ha] at hb
      subst b
      have hm:a*(1-x)=0 := by linarith
      have hx:1-x=0 := (mul_eq_zero.mp hm).resolve_left ha.ne'
      simp [endpoint]; linarith
    · intro h
      have hx:=h false (by simp [ha])
      simp [endpoint] at hx
      rw [hx]; ring

def exposedCubeFace (a:Fin d→ℝ) : Set (Fin d→ℝ) :=
  {x|(∀ i,-1≤x i ∧ x i≤1) ∧ (∑ i,a i*x i)=∑ i,|a i|}

theorem exposed_face_is_mask (a:Fin d→ℝ) :
    exposedCubeFace a=cubePoints (coefficientMask a) := by
  ext x
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    have hzero:(∑ i,(|a i|-a i*x i))=0 := by
      rw [Finset.sum_sub_distrib,h.2,sub_self]
    have hlocal:∀ i,(|a i|-a i*x i)=0 := by
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>scalar_gap_nonneg _ _ (h.1 j).1 (h.1 j).2)).1 hzero i (Finset.mem_univ _)
    intro i b hi
    exact (scalar_gap_zero _ _ (h.1 i).1 (h.1 i).2).1 (hlocal i) b hi
  · intro h
    refine ⟨h.1,?_⟩
    have hlocal:∀ i,(|a i|-a i*x i)=0 := fun i=>
      (scalar_gap_zero _ _ (h.1 i).1 (h.1 i).2).2 (h.2 i)
    have hzero:(∑ i,(|a i|-a i*x i))=0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact hlocal i
    rw [Finset.sum_sub_distrib] at hzero
    linarith

theorem every_mask_exposed (f:CubeFace d) : exposedCubeFace (maskCoefficient f)=cubePoints f := by
  rw [exposed_face_is_mask,coefficient_mask_recover]

abbrev CubeLabel (d:ℕ) (i:Fin d) := {f:CubeFace d//freeCount f=i.val}

abbrev CubeCell (d:ℕ) := Cell (CubeLabel d)

def cubeInclusion (i k:Fin d) (f:CubeLabel d i) (g:CubeLabel d k) : Prop :=
  cubePoints f.val⊆cubePoints g.val

def polarLabel (i:Fin d) : CX d i≃CubeLabel d (Fin.revPerm i) where
  toFun S:=⟨fromSigned S.val,by
    have hs:Set.InjOn Prod.fst (↑S.val:Set (SignedVertex d)) := by
      have he:=S.property.1
      simpa [crossComplex] using he
    have hc:=signed_set_card (fromSigned S.val)
    rw [signed_set_from_signed _ hs,S.property.2] at hc
    change _=i.rev.val
    simp only [Fin.val_rev]
    omega⟩
  invFun f:=⟨signedSet f.val,by
    refine ⟨?_,?_⟩
    · simp [crossComplex,signed_set_inj]
    · have hc:=signed_set_card f.val
      have hf:=f.property
      change freeCount f.val=i.rev.val at hf
      rw [hf,Fin.val_rev] at hc
      omega⟩
  left_inv S:=by
    apply Subtype.ext
    have hs:Set.InjOn Prod.fst (↑S.val:Set (SignedVertex d)) := by
      have he:=S.property.1
      simpa [crossComplex] using he
    exact signed_set_from_signed _ hs
  right_inv f:=Subtype.ext (from_signed_signed_set f.val)

theorem polar_inclusion (i k:Fin d) (f:CX d i) (g:CX d k) :
    cubeInclusion (Fin.revPerm k) (Fin.revPerm i) (polarLabel k g) (polarLabel i f) ↔ CR d i k f g := by
  unfold cubeInclusion
  rw [cube_points_inclusion]
  change signedSet (fromSigned f.val)⊆signedSet (fromSigned g.val) ↔ _
  have hf:Set.InjOn Prod.fst (↑f.val:Set (SignedVertex d)) := by
    have h:=f.property.1
    simpa [crossComplex] using h
  have hg:Set.InjOn Prod.fst (↑g.val:Set (SignedVertex d)) := by
    have h:=g.property.1
    simpa [crossComplex] using h
  rw [signed_set_from_signed _ hf,signed_set_from_signed _ hg]
  rfl

def polarCell : CC d≃CubeCell d := cellEquiv Fin.revPerm polarLabel

def polarFacet (j:Fin d) : Facet (CX d) j≃Facet (CubeLabel d) (Fin.revPerm j) :=
  facetEquiv Fin.revPerm polarLabel j

theorem polar_facet_chain (j:Fin d) (x:Facet (CX d) j) :
    FacetChain (cubeInclusion (d:=d)) (Fin.revPerm j) (polarFacet j x) ↔ FacetChain (CR d) j x := by
  constructor
  · intro h i k hik
    have hh: (deletedRankEquiv Fin.revPerm j k).val<(deletedRankEquiv Fin.revPerm j i).val := by
      change k.val.rev < i.val.rev
      exact Fin.rev_lt_rev.mpr hik
    have he:=h _ _ hh
    change cubeInclusion _ _ (polarFacet j x (deletedRankEquiv Fin.revPerm j k))
      (polarFacet j x (deletedRankEquiv Fin.revPerm j i)) at he
    rw [show polarFacet j x (deletedRankEquiv Fin.revPerm j k)=polarLabel k.val (x k) from
      facet_equiv_at Fin.revPerm polarLabel j x k,
      show polarFacet j x (deletedRankEquiv Fin.revPerm j i)=polarLabel i.val (x i) from
      facet_equiv_at Fin.revPerm polarLabel j x i] at he
    exact (polar_inclusion _ _ _ _).1 he
  · intro h i k hik
    obtain ⟨i,rfl⟩:=(deletedRankEquiv Fin.revPerm j).surjective i
    obtain ⟨k,rfl⟩:=(deletedRankEquiv Fin.revPerm j).surjective k
    have hh:k.val < i.val := Fin.rev_lt_rev.mp hik
    have he:=h k i hh
    change cubeInclusion _ _ (polarFacet j x (deletedRankEquiv Fin.revPerm j i))
      (polarFacet j x (deletedRankEquiv Fin.revPerm j k))
    rw [show polarFacet j x (deletedRankEquiv Fin.revPerm j i)=polarLabel i.val (x i) from
      facet_equiv_at Fin.revPerm polarLabel j x i,
      show polarFacet j x (deletedRankEquiv Fin.revPerm j k)=polarLabel k.val (x k) from
      facet_equiv_at Fin.revPerm polarLabel j x k]
    exact (polar_inclusion _ _ _ _).2 he

theorem polar_chain (x:CC d) :
    Chain (cubeInclusion (d:=d)) (polarCell x) ↔ Chain (CR d) x := by
  constructor
  · intro h i k hik
    have hh:k.rev < i.rev := Fin.rev_lt_rev.mpr hik
    have he:=h (Fin.revPerm k) (Fin.revPerm i) hh
    change cubeInclusion _ _ (polarCell x (Fin.revPerm k)) (polarCell x (Fin.revPerm i)) at he
    rw [show polarCell x (Fin.revPerm k)=polarLabel k (x k) from
      cell_equiv_at Fin.revPerm polarLabel x k,
      show polarCell x (Fin.revPerm i)=polarLabel i (x i) from
      cell_equiv_at Fin.revPerm polarLabel x i] at he
    exact (polar_inclusion _ _ _ _).1 he
  · intro h i k hik
    obtain ⟨i,rfl⟩:=Fin.revPerm.surjective i
    obtain ⟨k,rfl⟩:=Fin.revPerm.surjective k
    have hh:k < i := Fin.rev_lt_rev.mp hik
    change cubeInclusion _ _ (polarCell x (Fin.revPerm i)) (polarCell x (Fin.revPerm k))
    rw [show polarCell x (Fin.revPerm i)=polarLabel i (x i) from
      cell_equiv_at Fin.revPerm polarLabel x i,
      show polarCell x (Fin.revPerm k)=polarLabel k (x k) from
      cell_equiv_at Fin.revPerm polarLabel x k]
    exact (polar_inclusion _ _ _ _).2 (h k i hh)

def cubeFlag (w:SignedWord d) : CubeCell d := polarCell (wordCell w)

theorem cube_flag_chain (w:SignedWord d) : Chain (cubeInclusion (d:=d)) (cubeFlag w) :=
  (polar_chain (wordCell w)).2 (wordCell_chain w)

theorem cube_flag_injective : Function.Injective (cubeFlag (d:=d)) :=
  polarCell.injective.comp wordCell_injective

theorem every_cube_flag (x:CubeCell d) (hx:Chain (cubeInclusion (d:=d)) x) :
    ∃ w:SignedWord d,cubeFlag w=x := by
  obtain ⟨y,rfl⟩:=polarCell.surjective x
  have hy:Chain (CR d) y := (polar_chain y).1 hx
  exact ⟨chainWord y hy,congrArg polarCell (wordCell_chainWord y hy)⟩

theorem cube_delete_polar (j:Fin d) (x:CC d) :
    delete (Fin.revPerm j) (polarCell x)=polarFacet j (delete j x) :=
  delete_equiv Fin.revPerm polarLabel j x

theorem cube_row_two (p q:SignedWord d) (j:Fin d) :
    delete (Fin.revPerm j) (cubeFlag q)=delete (Fin.revPerm j) (cubeFlag p)↔
      q=p ∨ q=mate p j := by
  unfold cubeFlag
  rw [cube_delete_polar,cube_delete_polar,(polarFacet j).injective.eq_iff,delete_row_two]

theorem valid_cube_row_completion (j:Fin d) (y:Facet (CubeLabel d) j)
    (hy:FacetChain (cubeInclusion (d:=d)) j y) : ∃ w:SignedWord d,delete j (cubeFlag w)=y := by
  obtain ⟨j,rfl⟩:=Fin.revPerm.surjective j
  obtain ⟨x,rfl⟩:=(polarFacet j).surjective y
  have hx:FacetChain (CR d) j x := (polar_facet_chain j x).1 hy
  obtain ⟨w,hw⟩:=valid_partial_completion j x hx
  exact ⟨w,by rw [cubeFlag,cube_delete_polar,hw]⟩

variable {n:ℕ} {Q:Type*} [Fintype Q] [DecidableEq Q]

def cubeTarget (T:Matrix Q Q ℂ) (j:Fin (n+1)) (y:Facet (CubeLabel (n+1)) j) : Matrix Q Q ℂ := by
  classical
  exact if FacetChain (cubeInclusion (d:=n+1)) j y then T else 0

omit [Fintype Q] [DecidableEq Q] in
theorem cube_target_polar (T:Matrix Q Q ℂ) (j:Fin (n+1)) (x:Facet (CX (n+1)) j) :
    cubeTarget T (Fin.revPerm j) (polarFacet j x)=crossTarget T j x := by
  unfold cubeTarget crossTarget
  rw [polar_facet_chain]

def markedCubeFlag (d:ℕ) : CubeCell d := polarCell (wordCell (identityWord d))

theorem actual_cube_density_rank_iff (hn:2≤n) (A B:Matrix Q Q ℂ)
    (hA:A.PosSemidef) (hB:B.PosSemidef)
    (ht:((2^n*(n+1).factorial:ℕ):ℂ)*(A.trace+B.trace)=1) (r:ℕ) :
    (∃ M:FullDensity (CubeLabel (n+1)) Q,M.PosSemidef ∧ M.trace=1 ∧ M.rank≤r ∧
      (∀ j,traceBlock M j=LiteralFlagBlockMarginal.blockDiagonal (cubeTarget (A+B) j)) ∧
      blockAt M (markedCubeFlag (n+1)) (markedCubeFlag (n+1))=A)↔
      (2^(n-1)*n.factorial)*(A.rank+B.rank)≤r := by
  unfold markedCubeFlag polarCell
  rw [← full_rank_fibre_equivariant Fin.revPerm polarLabel (crossTarget (A+B))
    (cubeTarget (A+B)) (cube_target_polar _) (wordCell (identityWord (n+1))) A r 1]
  exact actual_cross_density_rank_iff hn A B hA hB ht r

theorem actual_cube_global_rank_iff (hn:2≤n) (T:Matrix Q Q ℂ) (hT:T.PosSemidef)
    (ht:((2^n*(n+1).factorial:ℕ):ℂ)*T.trace=1) (r:ℕ) :
    (∃ M:FullDensity (CubeLabel (n+1)) Q,M.PosSemidef ∧ M.trace=1 ∧ M.rank≤r ∧
      ∀ j,traceBlock M j=LiteralFlagBlockMarginal.blockDiagonal (cubeTarget T j))↔
      (2^(n-1)*n.factorial)*T.rank≤r := by
  rw [←global_rank_fibre_equivariant Fin.revPerm polarLabel (crossTarget T) (cubeTarget T)
    (cube_target_polar _) r 1]
  exact actual_cross_global_rank_iff hn T hT ht r

theorem actual_three_cube_density_rank_iff (A B:Matrix Q Q ℂ)
    (hA:A.PosSemidef) (hB:B.PosSemidef) (ht:24*(A.trace+B.trace)=1) (r:ℕ) :
    (∃ M:FullDensity (CubeLabel 3) Q,M.PosSemidef ∧ M.trace=1 ∧ M.rank≤r ∧
      (∀ j,traceBlock M j=LiteralFlagBlockMarginal.blockDiagonal (cubeTarget (n:=2) (A+B) j)) ∧
       blockAt M (markedCubeFlag 3) (markedCubeFlag 3)=A)↔4*(A.rank+B.rank)≤r := by
  simpa using actual_cube_density_rank_iff (n:=2) (by omega) A B hA hB (by norm_num at ht ⊢; exact ht) r

theorem actual_three_cube_global_rank_iff (T:Matrix Q Q ℂ) (hT:T.PosSemidef)
    (ht:24*T.trace=1) (r:ℕ) :
    (∃ M:FullDensity (CubeLabel 3) Q,M.PosSemidef ∧ M.trace=1 ∧ M.rank≤r ∧
      ∀ j,traceBlock M j=LiteralFlagBlockMarginal.blockDiagonal (cubeTarget (n:=2) T j))↔4*T.rank≤r := by
  simpa using actual_cube_global_rank_iff (n:=2) (by omega) T hT (by norm_num at ht ⊢; exact ht) r

end
end D5.S3.Combinatorics.Probability.Topology.CubicalBlockQuantumRank
