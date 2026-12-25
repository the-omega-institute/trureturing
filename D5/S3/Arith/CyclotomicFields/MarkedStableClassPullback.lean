/- GID: D5/S3/Arith/CyclotomicFields/MarkedStableClassPullback
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/MarkedStableClassPullback
   mirror-E: none(waiver:conditional-marked-class-action)
   anchors: []
   utility: none
   digest: Exact norm-genus pullback and stabilization of augmentation on cyclic class models. -/
import D5.S3.Arith.CyclotomicFields.MarkedNormDivisibilityCutoff
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open scoped BigOperators
namespace D5.S3.Arith.CyclotomicFields.MarkedStableClassPullback

/-- The actual lower norm and upper genus jointly determine every source
class, with exact compatibility in the lower genus. The cutoff hypothesis
is not a pullback hypothesis: it is obtained here from the fixed mark of
sharp genus depth, by the existing marked norm cutoff theorem. In particular
the norm is an isomorphism on the augmentation images (stated as unique
preimages) and detects the entire upper augmentation action. -/
theorem marked_stable_class_pullback {A B : Type*}
    [AddCommGroup A] [AddCommGroup B]
    (p e r s : ℕ) (hp : p.Prime) (hs : 0 < s) (hrs : r ≤ s)
    (hdiv : p^r ∣ p^s)
    (S : AddMonoid.End A)
    (hkill : ∀ a : A, p^s • a=0)
    (hnorm : ∀ a : A,(∑ i ∈ Finset.range (p^(e+1)),S^[i] a)=0)
    (N : A→+B) (hNonto : Function.Surjective N)
    (hN : ∀ a : A,N a=0 ↔ ∃ y : A,a=p^r • y)
    (g : A→+ZMod (p^s)) (hgo : Function.Surjective g)
    (g₀ : B→+ZMod (p^r))
    (hg : ∀ a : A,g a=0 ↔ ∃ y : A,a=(S-1 : AddMonoid.End A) y)
    (hreduce : ∀ a : A,g₀ (N a) =
        ZMod.castHom hdiv (ZMod (p^r)) (g a))
    (Y : B→+B)
    (hcomm : ∀ a : A, Y (N a)=N ((S-1 : AddMonoid.End A) a))
    (P : A) (hP : N P=0) (hfix : (S-1 : AddMonoid.End A) P=0)
    (hdepth : ¬∃ z : ZMod (p^s),g P=p^(r+1) • z) :
    (∀ b : B,∀ z : ZMod (p^s),
      g₀ b=ZMod.castHom hdiv (ZMod (p^r)) z ↔
        ∃! a : A,N a=b ∧ g a=z) ∧
    (∀ b : B,(∃ c : B,b=Y c) ↔
        ∃! a : A,N a=b ∧ (∃ c : A,a=(S-1 : AddMonoid.End A) c)) ∧
    (∀ a : A,Y (N a)=0 ↔ (S-1 : AddMonoid.End A) a=0) := by
  let X : AddMonoid.End A := S-1
  let R := ZMod.castHom hdiv (ZMod (p^r))
  let I : A→+A := AddMonoidHom.id A
  letI : NeZero (p^s) := ⟨(Nat.pow_pos hp.pos).ne'⟩
  have hI : ∀ a : A,I a=0 ↔ ∃ y : A,a=p^s • y := by
    intro a
    change a=0 ↔ _
    constructor
    · intro h
      exact ⟨0,by rw [h,nsmul_zero]⟩
    · rintro ⟨y,hy⟩
      rwa [hkill] at hy
  have hIo : Function.Surjective I := fun a => ⟨a,rfl⟩
  have hcut : ∀ a : A,X (p^r • a)=0 :=
    (MarkedNormDivisibilityCutoff.marked_composite_norm_cutoff
      p e s s r (r+1) hp hs hrs (by omega) S hkill hnorm
      I N hIo hI hN g hg P hP hfix hdepth I X hIo (fun _ => rfl)).2.1
  obtain ⟨b₁,hb₁⟩ := hgo 1
  have hgX (a : A) : g (X a)=0 := (hg _).mpr ⟨a,rfl⟩
  have hgen (a : A) : ∃ k : ℕ, ∃ c : A,a=k • b₁+X c := by
    let k := (g a).val
    have hk : g (k • b₁)=g a := by
      rw [map_nsmul,hb₁,nsmul_eq_mul,mul_one]
      exact ZMod.natCast_zmod_val _
    have hd : g (a-k • b₁)=0 := by rw [map_sub,hk,sub_self]
    obtain ⟨c,hc⟩ := (hg _).mp hd
    refine ⟨k,c,?_⟩
    change a=k • b₁+X c
    change a-k • b₁=X c at hc
    rw [← hc]
    abel
  -- The key disjointness is proved, not supplied as a hypothesis.
  have hdisj (a : A) (ha : N a=0) (hga : g a=0) : a=0 := by
    obtain ⟨y,hy⟩ := (hN _).mp ha
    obtain ⟨k,c,hc⟩ := hgen y
    have hcyc : a=(p^r*k) • b₁ := by
      rw [hy,hc,nsmul_add,← map_nsmul X,hcut,add_zero,← mul_nsmul,
        Nat.mul_comm k (p^r)]
    have hz : ((p^r*k : ℕ):ZMod (p^s))=0 := by
      rw [hcyc,map_nsmul,hb₁,nsmul_eq_mul,mul_one] at hga
      exact hga
    obtain ⟨m,hm⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hz
    rw [hcyc,hm,mul_nsmul,hkill,nsmul_zero]
  have huniq (a a' : A) (hn : N a=N a') (hg' : g a=g a') : a=a' := by
    apply sub_eq_zero.mp
    apply hdisj (a-a')
    · rw [map_sub,hn,sub_self]
    · rw [map_sub,hg',sub_self]
  have hkerR (z : ZMod (p^s)) (hz : R z=0) :
      ∃ k : ℕ,z=((p^r*k : ℕ):ZMod (p^s)) := by
    let n := z.val
    have hn : (n : ZMod (p^s))=z := ZMod.natCast_zmod_val _
    have hk : (n : ZMod (p^r))=0 := by
      rw [← hn,map_natCast] at hz
      exact hz
    obtain ⟨k,hk'⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hk
    exact ⟨k,by rw [← hk',hn]⟩
  refine ⟨?_,?_,?_⟩
  · intro b z
    constructor
    · intro h
      obtain ⟨a,ha⟩ := hNonto b
      have hz : R (z-g a)=0 := by
        change g₀ b=R z at h
        have hR : g₀ (N a)=R (g a) := hreduce a
        rw [map_sub,← h,← hR,ha,sub_self]
      obtain ⟨k,hk⟩ := hkerR _ hz
      have hq : N ((p^r*k) • b₁)=0 :=
        (hN _).mpr ⟨k • b₁,by rw [Nat.mul_comm (p^r) k,mul_nsmul]⟩
      have hqg : g ((p^r*k) • b₁)=z-g a := by
        rw [map_nsmul,hb₁,nsmul_eq_mul,mul_one,← hk]
      refine ⟨a+(p^r*k) • b₁,⟨?_,?_⟩,?_⟩
      · rw [map_add,ha,hq,add_zero]
      · rw [map_add,hqg]; abel
      · intro a' ha'
        apply huniq
        · rw [ha'.1,map_add,ha,hq,add_zero]
        · rw [ha'.2,map_add,hqg]; abel
    · rintro ⟨a,ha,_⟩
      rw [← ha.1,← ha.2]
      exact hreduce a
  · intro b
    constructor
    · rintro ⟨c,rfl⟩
      obtain ⟨a,ha⟩ := hNonto c
      refine ⟨X a,⟨by rw [← ha,hcomm],⟨a,rfl⟩⟩,?_⟩
      intro a' ha'
      apply huniq
      · rw [ha'.1,← ha,hcomm]
      · obtain ⟨v,hv⟩ := ha'.2
        change a'=X v at hv
        rw [hv,hgX,hgX]
    · rintro ⟨a,ha,_⟩
      obtain ⟨c,hc⟩ := ha.2
      exact ⟨N c,by rw [← ha.1,hc,hcomm]⟩
  · intro a
    constructor
    · intro ha
      apply hdisj
      · exact (hcomm a).symm.trans ha
      · exact hgX a
    · intro ha
      rw [hcomm,ha,map_zero]

#print axioms marked_stable_class_pullback
end D5.S3.Arith.CyclotomicFields.MarkedStableClassPullback
