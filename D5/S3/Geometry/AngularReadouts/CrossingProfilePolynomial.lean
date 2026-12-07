/- GID: D5/S3/Geometry/AngularReadouts/CrossingProfilePolynomial
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/CrossingProfilePolynomial
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Inclusion-exclusion on joint attainable residues factors the visible polynomial into signed products across a cut, with 511 products for one crossing window. -/
import D5.S3.Geometry.AngularReadouts.CrossingSlotProfiles

namespace D5.S3.Geometry.AngularReadouts.CrossingProfilePolynomial
open CrossingSlotProfiles IntervalTape FreeSlotPolynomial PartialSlotFeasibility MvPolynomial
set_option autoImplicit false
variable {α A B R : Type} [DecidableEq α] [Fintype α] [Fintype A] [Fintype B] [CommRing R]

/-- Each channel asks which visible records realize every listed vector. Different vectors may use different witnesses. -/
def channels (α : Type) [DecidableEq α] [Fintype α] : Finset (Finset α) := Finset.univ.erase ∅

def moment (key : A → Finset α) (v : A → R) (s : Finset α) :=
  ∑ a, if s ⊆ key a then v a else 0

private def sign (s : Finset α) : R := -((-1 : R)^s.card)

omit [Fintype α] in
private theorem alternating (x : Finset α) :
    (∑ s ∈ x.powerset.erase ∅, sign (R:=R) s) = if x.Nonempty then 1 else 0 := by
  have h := Finset.sum_erase_add x.powerset (fun s => (-1 : ℤ)^s.card)
    (Finset.empty_mem_powerset x)
  rw [Finset.sum_powerset_neg_one_pow_card] at h
  have z : (∑ s ∈ x.powerset.erase ∅, -((-1 : ℤ)^s.card)) = if x.Nonempty then 1 else 0 := by
    rw [Finset.sum_neg_distrib]
    by_cases ne : x.Nonempty
    · simpa [ne,ne.ne_empty] using congrArg (fun a : ℤ => 1-a) h
    · simp [Finset.not_nonempty_iff_eq_empty.mp ne]
  simpa [sign,apply_ite (Int.castRingHom R)] using congrArg (Int.castRingHom R) z

private theorem sliced (u v : Finset α) :
    ((channels α).filter (fun s => s ⊆ u ∧ s ⊆ v))=(u ∩ v).powerset.erase ∅ := by
  ext s
  simp [channels,Finset.subset_inter_iff]

private theorem pair_weight (u v : Finset α) (a b : R) :
    (if (u∩v).Nonempty then a*b else 0) =
      ∑ s ∈ channels α, sign s * (if s⊆u then a else 0) * (if s⊆v then b else 0) := by
  have h := congrArg (fun x : R => x*a*b) (alternating (R:=R) (u∩v)).symm
  simp only [← sliced,Finset.sum_filter,Finset.sum_mul] at h
  calc
    _ = (if (u∩v).Nonempty then (1:R) else 0)*a*b := by split <;> simp
    _ = _ := h.trans (Finset.sum_congr rfl (fun s _ => by
      by_cases l : s⊆u <;> by_cases r : s⊆v <;> simp [l,r]))

theorem factor (p : A → Finset α) (q : B → Finset α) (v : A → R) (w : B → R) :
    (∑ a, ∑ b, if (p a ∩ q b).Nonempty then v a*w b else 0) =
      ∑ s ∈ channels α, sign s * moment p v s * moment q w s := by
  simp_rw [pair_weight]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  simp only [moment,Finset.mul_sum,Finset.sum_mul]

def reflect {k : ℕ} (t : Vector k) (v : Finset (Vector k)) := v.image (fun x => t-x)

private theorem hit {k : ℕ} (t : Vector k) (u v : Finset (Vector k)) :
    compatibleProfiles t u v=true ↔ (u∩reflect t v).Nonempty := by
  simp only [compatibleProfiles,decide_eq_true_eq,Finset.Nonempty,Finset.mem_inter,reflect,Finset.mem_image]
  constructor
  · rintro ⟨x,hx,hv⟩; exact ⟨x,hx,t-x,hv,by abel⟩
  · rintro ⟨x,hx,y,hy,rfl⟩; exact ⟨_,hx,by simpa using hy⟩

def leftKey {c : ℕ} (ws : List Window) (s : Fin c → Name) :=
  profile (fun i => some (s i)) 0 (SeparatedSlotWindows.left c ws) (bridges c ws).get

def rightKey {n : ℕ} (c : ℕ) (ws : List Window) (s : Fin n → Name) :=
  let p := (bridges c ws).get
  reflect (targets p) (profile (fun i => some (s i)) c (far c ws) p)

def joinWeight (c n : ℕ) (ws : List Window) (v : Fin (c+n) → Name → R) : R :=
  ∑ t ∈ channels (Vector (bridges c ws).length), sign t *
    moment (leftKey ws) (fun s : Fin c → Name => ∏ i, v (Fin.castAdd n i) (s i)) t *
    moment (rightKey c ws) (fun s : Fin n → Name => ∏ i, v (Fin.natAdd c i) (s i)) t

theorem polynomial (c n : ℕ) (ws : List Window) :
    unrestricted (c+n) ws = joinWeight c n ws (fun i s => X (i,s)) := by
  let testWord (s : Fin (c+n) → Name) :=
    test ws (fun i => some (s (Fin.castAdd n i))) (fun i => some (s (Fin.natAdd c i)))
  have spec (s : Fin (c+n) → Name) : testWord s=true ↔ feasible (fun i => some (s i)) ws := by
    exact (join ..).trans (by rw [Fin.append_castAdd_natAdd (f:=fun i => some (s i))])
  rw [LaminarSlotPolynomial.visible_of_test _ _ testWord spec,joinWeight,← factor,
    ← Fintype.sum_prod_type (fun p : (Fin c → Name) × (Fin n → Name) =>
      if (leftKey ws p.1 ∩ rightKey c ws p.2).Nonempty then
        (∏ i, X (Fin.castAdd n i,p.1 i))*(∏ i, X (Fin.natAdd c i,p.2 i))
      else 0 : _ → MvPolynomial _ ℚ)]
  apply Fintype.sum_equiv (Fin.appendEquiv c n).symm
  intro s
  obtain ⟨⟨l,r⟩,rfl⟩ := (Fin.appendEquiv c n (α:=Name)).surjective s
  simp only [Equiv.symm_apply_apply]
  change (if testWord (Fin.append l r) then _ else 0) = _
  simp [testWord,test,hit,leftKey,rightKey,Fin.prod_univ_add,Fin.appendEquiv]
  congr 1

theorem channel_count (k : ℕ) : (channels (Vector k)).card=2^(9^k)-1 := by
  rw [channels,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,interface_count]

end D5.S3.Geometry.AngularReadouts.CrossingProfilePolynomial
