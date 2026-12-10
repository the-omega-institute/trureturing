/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisPermanentRank
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisPermanentRank
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Projected vertex-monomial weights realizing the generic permanent of order n+1 require four plus twice the total link excess to be at least n squared. A pair of permutation witnesses isolates each upper-left matrix coordinate. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisBranchSpan

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisPermanentRank

open Equiv Finset MvPolynomial KleinOctantSATSharedAxisFaces KleinOctantSATAxisFacePropagation
  KleinOctantSATAxisSurfaceSupport KleinOctantSATAxisLinkExcess KleinOctantSATAxisBranchSpan SharedSlotPermanentBarrier
set_option autoImplicit false
variable {V F I T : Type} {f : Faces V F}

def flag (x c : Axis) : ℚ := if x=c then 1 else 0

def difference (a b : I → Solution f) (v : V) (c : Axis) (i : I) :=
  flag ((a i).val v) c - flag ((b i).val v) c

theorem balanced (a b : I → Solution f) : Balanced f (difference a b) := by
  classical
  have col (z : Solution f) (s : F) (c : Axis) : ∑ i, flag (z.val (f s i)) c = 1 := by
    let p := Equiv.ofBijective (z.val ∘ f s) ⟨z.property s,Finite.surjective_of_injective (z.property s)⟩
    exact (p.sum_comp (fun u => flag u c)).trans (by simp [flag])
  constructor
  · intro v
    ext i
    simp [difference,flag,Finset.sum_apply,Finset.sum_sub_distrib]
  · intro s c
    ext i
    simp [difference,Finset.sum_apply,Finset.sum_sub_distrib,col]

theorem exponent_mem_of_rows [Fintype V] (e : V → Axis → T →₀ ℕ) (a b : I → Solution f) (x : T)
    (U : Submodule ℚ (I → ℚ)) (rows : ∀ v c, difference a b v c ∈ U) :
    (fun i => (∑ v, (e v ((a i).val v) x : ℚ)) - ∑ v, (e v ((b i).val v) x : ℚ)) ∈ U := by
  classical
  have member : (∑ v, ∑ c : Axis, (e v c x : ℚ) • difference a b v c) ∈ U :=
    U.sum_mem (fun v _ => U.sum_mem (fun c _ => U.smul_mem _ (rows v c)))
  convert member using 1
  ext i
  simp [difference,flag,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,mul_ite]

theorem exponent_mem [Fintype V] {k : V → ℕ} (sectors : Sectors f k) (seed : F)
    (connected : ∀ t, Relation.ReflTransGen (Meet f) seed t)
    (e : V → Axis → T →₀ ℕ) (a b : I → Solution f) (x : T) :
    (fun i => (∑ v, (e v ((a i).val v) x : ℚ)) - ∑ v, (e v ((b i).val v) x : ℚ)) ∈
      Submodule.span ℚ (Set.range (generators sectors seed (difference a b))) :=
  exponent_mem_of_rows e a b x _ (spans sectors seed connected _ (balanced a b))

abbrev Cell (n : ℕ) := Fin n × Fin n
def liftCell {n : ℕ} (p : Cell n) : Cell (n+1) := (p.1.castSucc,p.2.castSucc)

def chosen {n : ℕ} (p : Cell n) : Perm (Fin (n+1)) := swap p.2.castSucc p.1.castSucc
def switched {n : ℕ} (p : Cell n) := (swap p.2.castSucc (Fin.last n)).trans (chosen p)

theorem rectangle {n : ℕ} (p t : Cell n) :
    (matching (chosen p) (liftCell t) : ℚ) - (matching (switched p) (liftCell t) : ℚ) =
      if p=t then 1 else 0 := by
  obtain ⟨r,c⟩ := p
  obtain ⟨u,v⟩ := t
  simp only [liftCell,entry,chosen,switched,trans_apply,Prod.mk.injEq]
  by_cases cv : c = v
  · subst v
    simp [Fin.castSucc_ne_last,Equiv.swap_apply_of_ne_of_ne,eq_comm]
  · have diff : v.castSucc≠c.castSucc := by simpa using Ne.symm cv
    simp [Equiv.swap_apply_of_ne_of_ne diff (Fin.castSucc_ne_last v),cv]

private theorem witness [Fintype V] [Fintype F] {n : ℕ}
    (e : V → Axis → Cell n →₀ ℕ) (q : V → Axis → ℚ) (eq : weightSum f e q = Statement.perm ℚ n)
    (p : Perm (Fin n)) : ∃ a : Solution f, ∑ v, e v (a.val v) = matching p := by
  classical
  let : DecidableEq (Cell n) := Classical.decEq _
  have hit : matching p ∈ (weightSum f e q).support := by
    rw [eq,mem_support_iff,matching_coeff]
    exact one_ne_zero
  obtain ⟨a,_,ha⟩ := mem_image.mp (support_image f e q hit)
  exact ⟨a,ha⟩

theorem rank_of_generators [Fintype V] [Fintype F] {K : Type} [Fintype K] {n : ℕ}
    (e : V → Axis → Cell (n+1) →₀ ℕ) (q : V → Axis → ℚ)
    (eq : weightSum f e q = Statement.perm ℚ (n+1))
    (generate : ∀ a b : Cell n → Solution f, ∃ g : K → Cell n → ℚ,
      ∀ v t, difference a b v t ∈ Submodule.span ℚ (Set.range g)) : n^2 ≤ Fintype.card K := by
  classical
  choose take htake using witness e q eq
  let a := fun p : Cell n => take (chosen p)
  let b := fun p : Cell n => take (switched p)
  obtain ⟨g,rows⟩ := generate a b
  let U := Submodule.span ℚ (Set.range g)
  let unit (t p : Cell n) : ℚ := if p=t then 1 else 0
  have eval (π : Perm (Fin (n+1))) (x : Cell (n+1)) :
      (∑ v, (e v ((take π).val v) x : ℚ)) = matching π x := by
    exact_mod_cast (show ∑ v, e v ((take π).val v) x = matching π x by
      simpa only [Finsupp.finsetSum_apply] using congrArg (fun m => m x) (htake π))
  have inU (t : Cell n) : unit t ∈ U := by
    have h := exponent_mem_of_rows e a b (liftCell t) U rows
    simpa only [a,b,eval,rectangle,unit] using h
  have full : U = ⊤ := by
    apply top_unique
    intro y _
    have expand : y = ∑ t, y t • unit t := by
      funext p
      simp [unit,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
    rw [expand]
    exact U.sum_mem (fun t _ => U.smul_mem _ (inU t))
  have le := finrank_le_of_span_eq_top full
  simpa [Module.finrank_pi,Cell,pow_two] using le

theorem permanent_rank [Fintype V] [Fintype F] {k : V → ℕ} (sectors : Sectors f k) (seed : F)
    (connected : ∀ t, Relation.ReflTransGen (Meet f) seed t) {n : ℕ}
    (e : V → Axis → Cell (n+1) →₀ ℕ) (q : V → Axis → ℚ)
    (eq : weightSum f e q = Statement.perm ℚ (n+1)) : n^2 ≤ 4+2*(∑ v, k v) := by
  rw [←budget k]
  apply rank_of_generators e q eq
  intro a b
  exact ⟨_,spans sectors seed connected _ (balanced a b)⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisPermanentRank
