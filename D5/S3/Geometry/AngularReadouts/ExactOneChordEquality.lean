/- GID: D5/S3/Geometry/AngularReadouts/ExactOneChordEquality
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneChordEquality
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The cycle-rank bound on perfect matchings is tight on the used mask exactly when every vertex has degree at most two. Three matchings that use distinct edges at one vertex explicitly exhibit a rejected code. -/
import D5.S3.Geometry.AngularReadouts.ExactOneChordParity
import D5.S3.Geometry.AngularReadouts.ExactOneChordDecoder

namespace D5.S3.Geometry.AngularReadouts.ExactOneChordEquality
open ExactOneChordParity ExactOneMatchingChordCode ExactOneMatchingSupport ExactOneMatchingEdges
open SignedMatchingIsolation ForestChordExtension Finset
set_option autoImplicit false
variable {n : ℕ}

def cellAt (q : Perm n) : Vertex n → Cell n
  | .inl i => (i,q.symm i)
  | .inr j => (q j,j)

private theorem on_star (q : Perm n) (v : Vertex n) (e : Cell n) (inc : incident v e=true) :
    (weight q e : FieldBit)=(if e=cellAt q v then 1 else 0) := by
  obtain ⟨i,j⟩ := e
  cases v with
  | inl k =>
    have eq : i=k := by simpa [incident,src,dst] using inc
    subst k
    simp [weight,cellAt,Equiv.eq_symm_apply]
  | inr k =>
    have eq : j=k := by simpa [incident,src,dst] using inc
    subst k
    simp [weight,cellAt,eq_comm]

def triple (p q r : Perm n) : Flow n := fun e => weight p e+1*(weight q e+1*weight r e)

theorem triple_bits (E : Edges n) (p q r : Perm n) (i) :
    read E (triple p q r) i=(encode E p i ^^ encode E q i ^^ encode E r i) := by
  let e := (extra E)[i.val]
  change decide (triple p q r e=1)=(decide (p e.2=e.1) ^^ decide (q e.2=e.1) ^^ decide (r e.2=e.1))
  by_cases a : p e.2=e.1 <;> by_cases b : q e.2=e.1 <;> by_cases c : r e.2=e.1 <;>
    simp [triple,weight,a,b,c]
  decide

theorem rejected (E : Edges n) (p q r : Perm n) (hp : Supported E p) (hq : Supported E q)
    (hr : Supported E r) (v : Vertex n) (pq : cellAt p v≠cellAt q v) (pr : cellAt p v≠cellAt r v)
    (qr : cellAt q v≠cellAt r v) : ExactOneChordDecoder.decode E (read E (triple p q r))=none := by
  have balanced : Balanced E (triple p q r) := by
    intro f
    change ForestChordCode.pairing src dst (cells E) (fun e => weight p e+1*(weight q e+1*weight r e)) f=_
    rw [linear src dst _ (nodup E) (weight p), linear src dst _ (nodup E) (weight q),
      weighted_boundary E p hp,weighted_boundary E q hq,weighted_boundary E r hr]
    exact (by decide : ∀ a : FieldBit, a+1*(a+1*a)=a) _
  have edge (a : Perm n) (ha : Supported E a) :
      cellAt a v∈cells E ∧ incident v (cellAt a v)=true := by
    cases v with
    | inl i => simpa [cellAt,mem_cells,incident,src,dst] using ha (a.symm i)
    | inr j => simpa [cellAt,mem_cells,incident,src,dst] using ha j
  cases h : ExactOneChordDecoder.decode E (read E (triple p q r)) with
  | none => rfl
  | some f =>
    obtain ⟨a,ha,_,code⟩ := (ExactOneChordDecoder.decode_iff ..).mp h
    have same := unique E (weighted_boundary E a ha) balanced ((read_matching E a).trans code)
    have first := same _ (edge p hp).1
    have second := same _ (edge q hq).1
    simp only [triple,on_star _ _ _ (edge p hp).2,pq,pr,ite_false,ite_true] at first
    simp only [triple,on_star _ _ _ (edge q hq).2,qr,Ne.symm pq,ite_false,ite_true] at second
    by_cases one : cellAt p v=cellAt a v
    · have other : cellAt q v≠cellAt a v := fun e => pq (one.trans e.symm)
      simp [other] at second
    · simp [one] at first

private theorem thin_surj (E : Edges n) (p : Perm n) (hp : Supported E p) (thin : Thin E) :
    Function.Surjective (fun q : {q : Perm n // Supported E q} => encode E q.val) := by
  intro b
  obtain ⟨u,hu,code⟩ := extension E p hp b
  obtain ⟨q,hq,eq⟩ := matching E hu thin
  refine ⟨⟨q,hq⟩,?_⟩
  change encode E q=b
  rw [←code,←read_matching E q]
  funext i
  have mem : (extra E)[i.val]∈cells E := (chord_sublist src dst (cells E)).subset (List.getElem_mem (l:=extra E) _)
  change decide (weight (W:=FieldBit) q (extra E)[i.val]=1)=decide (u (extra E)[i.val]=1)
  rw [eq _ mem]

/-- In a used mask, every allowed edge is witnessed by an actual perfect matching. -/
theorem tight_iff (E : Edges n) (p : Perm n) (hp : Supported E p)
    (live : ∀ e∈cells E, ∃ q : Perm n, Supported E q ∧ q e.2=e.1) :
    Nat.card {q : Perm n // Supported E q}=2^rank E ↔ Thin E := by
  classical
  let := Fintype.ofFinite {q : Perm n // Supported E q}
  let enc := fun q : {q : Perm n // Supported E q} => encode E q.val
  have counts : Nat.card {q : Perm n // Supported E q}=2^rank E ↔ Function.Surjective enc := by
    have H := Fintype.bijective_iff_injective_and_card enc
    have card : Fintype.card (Fin (rank E) → Bool)=2^rank E := by simp
    rw [Nat.card_eq_fintype_card,←card]
    exact ⟨fun eq => (H.mpr ⟨injective E,eq⟩).2,fun onto => Fintype.card_of_bijective (f:=enc) ⟨injective E,onto⟩⟩
  rw [counts]
  refine ⟨?_,thin_surj E p hp⟩
  intro onto v
  by_contra exceeds
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp (lt_of_not_ge exceeds)
  have witness (e) (he : e∈star E v) : ∃ q : Perm n, Supported E q ∧ e=cellAt q v := by
    obtain ⟨q,hq,eq⟩ := live e (List.mem_toFinset.mp (mem_filter.mp he).1)
    have val := on_star q v e (mem_filter.mp he).2
    by_cases z : e=cellAt q v
    · exact ⟨q,hq,z⟩
    · simp [weight,eq,z] at val
  obtain ⟨x,hx,rfl⟩ := witness a ha
  obtain ⟨y,hy,rfl⟩ := witness b hb
  obtain ⟨z,hz,rfl⟩ := witness c hc
  obtain ⟨m,hm⟩ := onto (read E (triple x y z))
  have yes := (ExactOneChordDecoder.decode_iff E (read E (triple x y z)) m.val).mpr ⟨m,m.property,rfl,hm⟩
  rw [rejected E x y z hx hy hz v ab ac bc] at yes
  contradiction

theorem pruned (E : Edges n) (p : Perm n) (hp : Supported E p) :
    Nat.card {q : Perm n // Supported E q}=2^rank (prune E p) ↔ Thin (prune E p) := by
  let H := prune E p
  have good (q) : Supported H q ↔ Supported E q := supported_prune E p hp q
  rw [←Nat.card_congr (Equiv.subtypeEquivRight good)]
  apply tight_iff H p ((good p).mpr hp)
  intro e he
  obtain ⟨q,hq,eq⟩ := (prune_iff E p hp ..).mp ((mem_cells H e).mp he)
  exact ⟨q,(good q).mpr hq,eq⟩

/-- Inspect degrees after pruning with a supported reference matching. -/
def tightCheck (E : Edges n) (p : Perm n) := decide (∀ v, (star (prune E p) v).card≤2)

theorem check_iff (E : Edges n) (p : Perm n) (hp : Supported E p) :
    tightCheck E p=true ↔ Nat.card {q : Perm n // Supported E q}=2^rank (prune E p) := by
  rw [pruned E p hp]
  exact decide_eq_true_iff

end D5.S3.Geometry.AngularReadouts.ExactOneChordEquality
