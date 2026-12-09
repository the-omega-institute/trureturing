/- GID: D5/S3/Geometry/AngularReadouts/ExactOneCubicIncidence
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneCubicIncidence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cubic incidence masks have one supported permutation. Degree classification and incidence counting turn a residual cycle-rank identity into an independent-set characterization of the raw budget threshold. -/
import D5.S3.Geometry.AngularReadouts.ExactOneQuarticThreshold

namespace D5.S3.Geometry.AngularReadouts.ExactOneCubicIncidence
open ExactOneMatchingSupport ExactOneMatchingEdges ExactOneMatchingWeights ExactOneMatchingChordCode
open ExactOneSingleVertexChoice ExactOneVertexMarginal ExactOneBudgetChoice SignedMatchingIsolation Finset
set_option autoImplicit false
variable {n m : ℕ}

structure Input (n m : ℕ) where
  left : Fin m → Fin n
  right : Fin m → Fin n

def touches (G : Input n m) (i : Fin n) (e : Fin m) := i=G.left e ∨ i=G.right e

instance (G : Input n m) (i : Fin n) (e : Fin m) : Decidable (touches G i e) :=
  inferInstanceAs (Decidable (i=G.left e ∨ i=G.right e))

def independent (G : Input n m) (S : Finset (Fin n)) := ∀ e, G.left e∉S ∨ G.right e∉S

def selector (i : Fin n) : Vertex (2*n+m) := .inl ⟨n+i.val,by omega⟩

theorem selector_injective : Function.Injective (selector (m:=m) (n:=n)) := by
  intro a b eq
  simpa [selector,Fin.ext_iff] using eq

/-- In order: backbone copies, selectors, edge sinks. All off-diagonal transitions go forward. -/
def mask (G : Input n m) (i j : Fin (2*n+m)) :=
  decide (i=j ∨ (i.val<n ∧ j.val<n ∧ j.val=i.val+1) ∨ (i.val<n ∧ j.val=n+i.val) ∨
    ∃ e : Fin m, j.val=2*n+e.val ∧ (i.val=n+(G.left e).val ∨ i.val=n+(G.right e).val))

theorem supported (G : Input n m) : Supported (mask G) (Equiv.refl _) := by
  intro j; simp [mask]

theorem upper (G : Input n m) (i j) (yes : mask G i j=true) : i.val≤j.val := by
  rcases of_decide_eq_true yes with eq|h|h|⟨e,h,old|old⟩ <;> simp_all <;> omega

theorem unique (G : Input n m) (q : Perm (2*n+m)) (ok : Supported (mask G) q) : q=Equiv.refl _ := by
  apply Equiv.ext
  intro j
  apply Fin.ext
  change (q j).val=j.val
  have bound (i) := upper G _ _ (ok i)
  by_contra ne
  have lt := Finset.sum_lt_sum (s:=univ) (fun i _ => bound i) ⟨j,mem_univ _,lt_of_le_of_ne (bound j) ne⟩
  have eq := Equiv.sum_comp q (fun i => i.val)
  omega

theorem pruned (G : Input n m) : prune (mask G) (Equiv.refl _)=(fun i j => decide (i=j)) := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  rw [prune_iff _ _ (supported G),decide_eq_true_eq]
  constructor
  · rintro ⟨q,ok,eq⟩
    rw [unique G q ok] at eq
    exact eq.symm
  · rintro rfl
    exact ⟨_,supported G,rfl⟩

theorem weighted {R : Type*} [CommSemiring R] (G : Input n m)
    (A : Matrix (Fin (2*n+m)) (Fin (2*n+m)) R) : total (mask G) A=∏ i, A i i := by
  classical
  let z : {q : Perm (2*n+m) // Supported (mask G) q} := ⟨Equiv.refl _,supported G⟩
  rw [terms]
  apply (Finset.sum_eq_single z ?_ ?_).trans rfl
  · intro q _ ne
    exact False.elim (ne (Subtype.ext (unique G q.val q.property)))
  · simp

/-- Naturals avoid a truncated negative exponent, including when all vertices are selected. -/
def internal (G : Input n m) (S : Finset (Fin n)) :=
  (univ.filter (fun e => G.left e∈S ∧ G.right e∈S)).card

theorem independent_iff (G : Input n m) (S : Finset (Fin n)) : independent G S ↔ internal G S=0 := by
  simp [independent,internal,Finset.filter_eq_empty_iff]
  exact ⟨fun h e hl => (h e).resolve_left (not_not.mpr hl),fun h e => by by_cases hl : G.left e∈S; exact Or.inr (h hl); exact Or.inl hl⟩

def selected (S : Finset (Fin n)) : Finset (Vertex (2*n+m)) := S.image selector

theorem selected_card (S : Finset (Fin n)) : (selected (m:=m) S).card=S.card :=
  card_image_of_injective _ selector_injective

private theorem count_codes {N : ℕ} (L : Finset (Fin N)) (A : Finset ℕ)
    (h : ∀ j∈L, j.val∈A) : L.card ≤ A.card := by
  rw [← card_image_of_injective L Fin.val_injective]
  exact card_le_card (image_subset_iff.mpr h)

private theorem three (a b c : ℕ) : ({a,b,c} : Finset ℕ).card ≤ 3 :=
  (card_insert_le _ _).trans (by have := card_insert_le b ({c} : Finset ℕ); simp at *; omega)

private theorem row_other (G : Input n m) (i : Fin (2*n+m))
    (outside : i.val < n ∨ 2*n ≤ i.val) : degree (mask G) (.inl i) ≤ 3 := by
  apply le_trans (count_codes _ {i.val,i.val+1,n+i.val} ?_) (three _ _ _)
  intro j hj
  have yes := (mem_filter.mp hj).2
  rcases of_decide_eq_true yes with eq|h|h|⟨e,_,old⟩
  · simp [eq]
  · simp [h.2.2]
  · simp [h.2]
  · rcases old with h|h <;> omega

private theorem column (G : Input n m) (j : Fin (2*n+m)) : degree (mask G) (.inr j) ≤ 3 := by
  by_cases low : j.val < 2*n
  · apply le_trans (count_codes _ {j.val,j.val-1,j.val-n} ?_) (three _ _ _)
    intro i hi
    have yes := (mem_filter.mp hi).2
    rcases of_decide_eq_true yes with eq|h|h|⟨e,he,_⟩
    · simp [eq]
    · have hh : i.val=j.val-1 := by omega
      simp [hh]
    · have hh : i.val=j.val-n := by omega
      simp [hh]
    · omega
  · let e : Fin m := ⟨j.val-2*n,by omega⟩
    apply le_trans (count_codes _ {j.val,n+(G.left e).val,n+(G.right e).val} ?_) (three _ _ _)
    intro i hi
    have yes := (mem_filter.mp hi).2
    rcases of_decide_eq_true yes with eq|h|h|⟨f,hf,old⟩
    · simp [eq]
    · omega
    · omega
    · have eq : f=e := Fin.ext (by dsimp [e]; omega)
      subst f
      rcases old with h|h <;> simp [h]

theorem selector_degree (G : Input n m) (u : Fin n) :
    degree (mask G) (selector u) = 1 + (univ.filter (touches G u)).card := by
  let row : Fin (2*n+m) := ⟨n+u.val,by omega⟩
  let sink (e : Fin m) : Fin (2*n+m) := ⟨2*n+e.val,by omega⟩
  let incident := univ.filter (touches G u)
  have which : univ.filter (fun j => mask G row j=true) = insert row (incident.image sink) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_image]
    constructor
    · intro yes
      rcases of_decide_eq_true yes with eq|h|h|⟨e,he,old⟩
      · exact Or.inl eq.symm
      · dsimp [row] at h; omega
      · dsimp [row] at h; omega
      · right
        refine ⟨e,mem_filter.mpr ⟨mem_univ _,?_⟩,Fin.ext he.symm⟩
        dsimp [row] at old
        simpa [touches,Fin.ext_iff] using old
    · rintro (rfl|⟨e,hit,rfl⟩)
      · exact supported G _
      · apply decide_eq_true
        right; right; right
        refine ⟨e,rfl,?_⟩
        have hit' := (mem_filter.mp hit).2
        simpa [row,touches,Fin.ext_iff] using hit'
  have inj : Function.Injective sink := by intro a b eq; simpa [sink,Fin.ext_iff] using eq
  have fresh : row∉incident.image sink := by
    rintro h
    obtain ⟨e,_,eq⟩ := mem_image.mp h
    have := congrArg Fin.val eq
    dsimp [sink,row] at this
    omega
  change (univ.filter (fun j => mask G row j=true)).card=_
  rw [which,card_insert_of_notMem fresh,card_image_of_injective _ inj,Nat.add_comm]

theorem classify (G : Input n m) (cubic : ∀ i, (univ.filter (touches G i)).card=3) :
    (∀ v, degree (mask G) v ≤ 4) ∧ (∀ v, degree (mask G) v=4 → ∃ i : Fin n, selector i=v) := by
  suffices h : ∀ v, degree (mask G) v ≤ 3 ∨ (degree (mask G) v=4 ∧ ∃ i : Fin n, selector i=v) by
    exact ⟨fun v => by rcases h v with small|⟨eq,_⟩ <;> omega,
      fun v hv => by rcases h v with small|⟨_,hit⟩; omega; exact hit⟩
  rintro (i|j)
  · by_cases outside : i.val < n ∨ 2*n ≤ i.val
    · exact Or.inl (row_other G i outside)
    · let u : Fin n := ⟨i.val-n,by omega⟩
      have eq : selector (m:=m) u = Sum.inl i := congrArg Sum.inl (Fin.ext (by dsimp [u]; omega))
      exact Or.inr ⟨by rw [← eq,selector_degree,cubic],⟨u,eq⟩⟩
  · exact Or.inl (column G j)

/-- Count the sinks which still have both incidence edges. -/
def surviving (G : Input n m) (S : Finset (Fin n)) :=
  (univ.filter (fun e => G.left e∉S ∧ G.right e∉S)).card

theorem incidence_count (G : Input n m) (loopless : ∀ e, G.left e ≠ G.right e)
    (cubic : ∀ i, (univ.filter (touches G i)).card=3) (S : Finset (Fin n)) :
    surviving G S + 3*S.card = m + internal G S := by
  let hit (e : Fin m) := (if G.left e∈S then 1 else 0 : ℕ) + (if G.right e∈S then 1 else 0)
  have ends (e : Fin m) : ∑ i ∈ S, (if touches G i e then 1 else 0 : ℕ) = hit e := by
    have split (i : Fin n) : (if touches G i e then 1 else 0 : ℕ) =
        (if G.left e=i then 1 else 0) + (if G.right e=i then 1 else 0) := by
      by_cases hl : G.left e=i <;> by_cases hr : G.right e=i <;> simp_all [touches,eq_comm,loopless e]
    simp only [split,sum_add_distrib]
    simp [hit]
  have totalHits : (∑ e, hit e) = 3*S.card := by
    calc
      _ = ∑ e, ∑ i ∈ S, (if touches G i e then 1 else 0 : ℕ) := by simp_rw [ends]
      _ = ∑ i ∈ S, ∑ e, (if touches G i e then 1 else 0 : ℕ) := sum_comm
      _ = _ := by simp [sum_boole,cubic,Nat.mul_comm]
  have perEdge (e : Fin m) :
      (if G.left e∉S ∧ G.right e∉S then 1 else 0 : ℕ) + hit e =
      1 + (if G.left e∈S ∧ G.right e∈S then 1 else 0 : ℕ) := by
    by_cases hl : G.left e∈S <;> by_cases hr : G.right e∈S <;> simp [hl,hr,hit]
  have sum := sum_congr (s₁:=univ) rfl (fun e _ => perEdge e)
  simpa only [sum_add_distrib,sum_boole,totalHits,surviving,internal,Nat.cast_id,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using sum

theorem score_of_rank (G : Input n m) (loopless : ∀ e, G.left e ≠ G.right e)
    (cubic : ∀ i, (univ.filter (touches G i)).card=3) (S : Finset (Fin n))
    (hr : rank (graph (mask G) (Equiv.refl _) (selected S))=surviving G S) :
    cost (mask G) (Equiv.refl _) (selected S)*2^S.card=2^(m+internal G S) := by
  have factor : (∏ v ∈ selected (m:=m) S, degree (mask G) v) = 4^S.card := by
    unfold selected
    rw [prod_image (fun _ _ _ _ h => selector_injective h)]
    simp [selector_degree,cubic]
  have count := incidence_count G loopless cubic S
  rw [cost,factor,hr,show 4=(2:ℕ)^2 by decide,← pow_mul,← pow_add,← pow_add]
  congr 1
  omega

/-- For loopless cubic inputs the residual graph rank identity suffices for the raw budget reduction. -/
theorem threshold (G : Input n m) (k : ℕ) (hk : k ≤ m)
    (cubic : ∀ i, (univ.filter (touches G i)).card=3)
    (loopless : ∀ e, G.left e ≠ G.right e)
    (residual : ∀ S : Finset (Fin n), rank (graph (mask G) (Equiv.refl _) (selected S))=surviving G S) :
    check (mask G) (Equiv.refl _) k (2^(m-k))=true ↔
      ∃ S : Finset (Fin n), S.card=k ∧ independent G S := by
  have score (S) := score_of_rank G loopless cubic S (residual S)
  obtain ⟨cap,quartic⟩ := classify G cubic
  let H := mask G
  let p : Perm (2*n+m) := Equiv.refl _
  have base : cost H p ∅=2^m := by simpa [selected,internal] using score ∅
  have target : 2^k*2^(m-k)=2^m := by rw [←pow_add,Nat.add_sub_of_le hk]
  rw [check_iff _ _ (supported G)]
  constructor
  · rintro ⟨T,hT⟩
    have pass : T.card≤k ∧ cost H p T≤2^(m-k) := of_decide_eq_true hT
    have force := ExactOneQuarticThreshold.budget_forces H p (supported G) cap T k pass.1
      ((Nat.mul_le_mul_left (2^k) pass.2).trans_eq (target.trans base.symm))
    let S := univ.filter (fun i : Fin n => selector (m:=m) i∈T)
    have lift : selected S=T := by
      ext v
      constructor
      · intro hv
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
        exact (mem_filter.mp hi).2
      · intro hv
        obtain ⟨i,rfl⟩ := quartic v (force.2 v hv)
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩
    have size : S.card=k := (selected_card (m:=m) S).symm.trans ((congrArg card lift).trans force.1)
    refine ⟨S,size,(independent_iff G S).mpr ?_⟩
    have eq := score S
    rw [lift,size,Nat.mul_comm] at eq
    have le : 2^(m+internal G S)≤2^m := eq ▸ (Nat.mul_le_mul_left (2^k) pass.2).trans_eq target
    by_contra nz
    have lt := Nat.pow_lt_pow_right (by decide : 1<2) (show m < m + internal G S by omega)
    omega
  · rintro ⟨S,size,ind⟩
    have eq := score S
    rw [size,(independent_iff G S).mp ind,Nat.add_zero,Nat.mul_comm,←target] at eq
    have hit := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^k) eq
    exact ⟨selected S,decide_eq_true ⟨(selected_card (m:=m) S).trans_le size.le,hit.le⟩⟩

end D5.S3.Geometry.AngularReadouts.ExactOneCubicIncidence
