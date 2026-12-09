/- GID: D5/S3/Geometry/AngularReadouts/ExactOneBudgetChoice
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneBudgetChoice
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact search with any vertex budget. Branches that cannot lower the enumeration cost by adding their current vertex may omit it for every subsequent extension. -/
import D5.S3.Geometry.AngularReadouts.ExactOneVertexMarginal

namespace D5.S3.Geometry.AngularReadouts.ExactOneBudgetChoice
open ExactOneMatchingSupport ExactOneMatchingChordCode ExactOneVertexMarginal ExactOneSingleVertexChoice
open ExactOneMatchingWeights ExactOneJointChordSum SignedMatchingIsolation Finset
set_option autoImplicit false
variable {n : ℕ}

def search (H : Edges n) (p : Perm n) : List (Vertex n) → Finset (Vertex n) → ℕ → Finset (Vertex n)
  | [],S,_ => S
  | _::_,S,0 => S
  | v::vs,S,k+1 =>
    let skip := search H p vs S (k+1)
    if v∈S ∨ 2^dropRank H p S v≤degree H v then skip else
      let take := search H p vs (insert v S) k
      if cost H p take < cost H p skip then take else skip

private def Fits (S : Finset (Vertex n)) (vs : List (Vertex n)) (k : ℕ) (U : Finset (Vertex n)) :=
  S⊆U ∧ (∀ a∈U, a∈S ∨ a∈vs) ∧ U.card≤S.card+k

private theorem seed (S : Finset (Vertex n)) (vs : List (Vertex n)) (k : ℕ) : Fits S vs k S :=
  ⟨Subset.rfl,fun _ h => Or.inl h,Nat.le_add_right _ _⟩

private theorem skip_fits {S U : Finset (Vertex n)} {vs : List (Vertex n)} {k : ℕ} (v : Vertex n)
    (fit : Fits S vs k U) : Fits S (v::vs) k U :=
  ⟨fit.1,fun a h => (fit.2.1 a h).imp_right (List.mem_cons_of_mem _),fit.2.2⟩

private theorem take_fits {S U : Finset (Vertex n)} {vs : List (Vertex n)} {k : ℕ} {v : Vertex n}
    (fresh : v∉S) (fit : Fits (insert v S) vs k U) : Fits S (v::vs) (k+1) U := by
  refine ⟨(subset_insert _ _).trans fit.1,?_,?_⟩
  · intro a h
    have := fit.2.1 a h
    simp only [mem_insert] at this
    simp only [List.mem_cons]
    tauto
  · have h := fit.2.2
    rw [card_insert_of_notMem fresh] at h
    omega

private theorem without {S U : Finset (Vertex n)} {vs : List (Vertex n)} {k : ℕ} {v : Vertex n}
    (fit : Fits S (v::vs) k U) (no : v∉U ∨ v∈S) : Fits S vs k U := by
  refine ⟨fit.1,?_,fit.2.2⟩
  intro a h
  have inside := fit.2.1 a h
  simp only [List.mem_cons] at inside
  rcases inside with aS|rfl|tail
  · exact Or.inl aS
  · exact Or.inl (no.resolve_left (fun miss => miss h))
  · exact Or.inr tail

private theorem with_vertex {S U : Finset (Vertex n)} {vs : List (Vertex n)} {k : ℕ} {v : Vertex n}
    (fit : Fits S (v::vs) (k+1) U) (fresh : v∉S) (hv : v∈U) : Fits (insert v S) vs k U := by
  refine ⟨insert_subset hv fit.1,?_,?_⟩
  · intro a h
    have inside := fit.2.1 a h
    simp only [List.mem_cons] at inside
    simp only [mem_insert]
    tauto
  · have h := fit.2.2
    rw [card_insert_of_notMem fresh]
    omega

private theorem erased {S U : Finset (Vertex n)} {vs : List (Vertex n)} {k : ℕ} {v : Vertex n}
    (fit : Fits S (v::vs) k U) (fresh : v∉S) : Fits S vs k (U.erase v) := by
  refine ⟨fun a h => mem_erase.mpr ⟨fun eq => fresh (eq ▸ h),fit.1 h⟩,?_,
    (card_le_card (erase_subset _ _)).trans fit.2.2⟩
  intro a h
  have inside := fit.2.1 a (mem_of_mem_erase h)
  have ne := (mem_erase.mp h).1
  simp only [List.mem_cons] at inside
  tauto

private theorem search_spec (H : Edges n) (p : Perm n) (hp : Supported H p)
    (vs : List (Vertex n)) (S : Finset (Vertex n)) (k : ℕ) :
    let best := search H p vs S k
    Fits S vs k best ∧ ∀ U, Fits S vs k U → cost H p best≤cost H p U := by
  induction vs generalizing S k with
  | nil =>
    refine ⟨seed ..,fun U fit => ?_⟩
    have rev : U⊆S := fun a h => (fit.2.1 a h).resolve_right (List.not_mem_nil)
    rw [Subset.antisymm fit.1 rev]
    exact Nat.le_refl _
  | cons v vs ih =>
    cases k with
    | zero =>
      refine ⟨seed ..,fun U fit => ?_⟩
      have rev : S=U := eq_of_subset_of_card_le fit.1 (by simpa using fit.2.2)
      rw [rev]
      exact Nat.le_refl _
    | succ k =>
      let skip := search H p vs S (k+1)
      have hs := ih S (k+1)
      change Fits S vs (k+1) skip ∧ _ at hs
      simp only [search]
      split
      · rename_i stop
        refine ⟨skip_fits v hs.1,fun U fit => ?_⟩
        by_cases hv : v∈U
        · rcases stop with old|threshold
          · exact hs.2 _ (without fit (Or.inr old))
          · by_cases old : v∈S
            · exact hs.2 _ (without fit (Or.inr old))
            · have drop := erased fit old
              have safe := discard H p hp drop.1 (notMem_erase v U) threshold
              rw [insert_erase hv] at safe
              exact (hs.2 _ drop).trans safe
        · exact hs.2 _ (without fit (Or.inl hv))
      · rename_i keep
        have fresh : v∉S := fun h => keep (Or.inl h)
        let take := search H p vs (insert v S) k
        have ht := ih (insert v S) k
        change Fits (insert v S) vs k take ∧ _ at ht
        have best (U) (fit : Fits S (v::vs) (k+1) U) :
            min (cost H p take) (cost H p skip)≤cost H p U := by
          by_cases hv : v∈U
          · exact (min_le_left ..).trans (ht.2 _ (with_vertex fit fresh hv))
          · exact (min_le_right ..).trans (hs.2 _ (without fit (Or.inl hv)))
        split
        · rename_i lt
          exact ⟨take_fits fresh ht.1,fun U fit => (min_eq_left (Nat.le_of_lt lt)) ▸ best U fit⟩
        · rename_i ge
          exact ⟨skip_fits v hs.1,fun U fit => (min_eq_right (Nat.le_of_not_gt ge)) ▸ best U fit⟩

def selectBudget (H : Edges n) (p : Perm n) (k : ℕ) := search H p (vertices n) ∅ k

theorem optimal (H : Edges n) (p : Perm n) (hp : Supported H p) (k : ℕ) :
    let S := selectBudget H p k
    S.card≤k ∧ ∀ U : Finset (Vertex n), U.card≤k → cost H p S≤cost H p U := by
  have spec := search_spec H p hp (vertices n) ∅ k
  refine ⟨by simpa [selectBudget] using spec.1.2.2,?_⟩
  intro U bound
  apply spec.2
  refine ⟨empty_subset _,?_,by simpa using bound⟩
  intro a _
  right
  cases a <;> simp [vertices]

/-- All scores on an explicit n-by-n mask fit in at most 3n²+1 binary digits. -/
theorem score_bound (H : Edges n) (p : Perm n) (S : Finset (Vertex n)) :
    cost H p S≤2^(3*n^2) := by
  have size : S.card≤2*n := by
    simpa [Vertex,Fintype.card_sum,two_mul] using card_le_univ S
  have degrees (v : Vertex n) : degree H v≤n := by
    cases v with
    | inl i => simpa only [degree,Fintype.card_fin] using card_le_univ (univ.filter (fun j => H i j=true))
    | inr j => simpa only [degree,Fintype.card_fin] using card_le_univ (univ.filter (fun i => H i j=true))
  let K := graph H p S
  have rank_le : rank K≤n^2 := calc
    _ ≤ (cells K).length := (ForestChordExtension.chord_sublist src dst (cells K)).length_le
    _ = (cells K).toFinset.card := (List.toFinset_card_of_nodup (nodup K)).symm
    _ ≤ n^2 := by simpa [Cell,pow_two] using card_le_univ (cells K).toFinset
  have factor : (∏ v ∈ S, degree H v)≤(2^n)^S.card := calc
    _ ≤ ∏ _v ∈ S, (2^n : ℕ) := Finset.prod_le_prod (fun v _ => (degrees v).trans (Nat.le_of_lt Nat.lt_two_pow_self))
    _ = _ := by simp
  calc
    _ ≤ (2^n)^S.card*2^(n^2) := Nat.mul_le_mul factor (Nat.pow_le_pow_right (by decide) rank_le)
    _ = 2^(n*S.card+n^2) := by rw [←pow_mul,←pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.mul_le_mul_left n size])


/-- A proposed set witnesses that the given decoder-input threshold is attainable. -/
def verify (H : Edges n) (p : Perm n) (k limit : ℕ) (S : Finset (Vertex n)) :=
  decide (S.card≤k ∧ cost H p S≤limit)

def check (H : Edges n) (p : Perm n) (k limit : ℕ) := verify H p k limit (selectBudget H p k)

theorem check_iff (H : Edges n) (p : Perm n) (hp : Supported H p) (k limit : ℕ) :
    check H p k limit=true ↔ ∃ S, verify H p k limit S=true := by
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨S,ok⟩
    have pass : S.card≤k ∧ cost H p S≤limit := of_decide_eq_true ok
    have opt := optimal H p hp k
    exact decide_eq_true ⟨opt.1,(opt.2 S pass.1).trans pass.2⟩

def evaluateBudget {R : Type*} [CommSemiring R] (H : Edges n) (p : Perm n) (k : ℕ)
    (A : Matrix (Fin n) (Fin n) R) :=
  let S := selectBudget H p k
  evaluate H p (fun v : S => v.val) A

theorem evaluateBudget_eq {R : Type*} [CommSemiring R] (H : Edges n) (p : Perm n) (k : ℕ)
    (A : Matrix (Fin n) (Fin n) R) : evaluateBudget H p k A=total H A :=
  evaluate_eq H p _ A

end D5.S3.Geometry.AngularReadouts.ExactOneBudgetChoice
