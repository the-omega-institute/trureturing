/- GID: D5/S3/Arith/CyclotomicFields/RelativeReflectionNormLattice
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/RelativeReflectionNormLattice
   mirror-E: none(waiver:relative-signed-unit-lattice-model)
   anchors: []
   utility: none
   digest: The two relative reflections and extended lower lattice give an exact negative Cayley quotient with a trace-norm kernel. -/
import D5.S3.Arith.CyclotomicFields.MarkedRelativeTailRigidity
import Mathlib.Tactic.Abel

/-! Relative reflection-fixed lattices and the exact cyclic trace-norm kernel. -/

namespace D5.S3.Arith.CyclotomicFields.RelativeReflectionNormLattice
open OrdinaryGoldenGenus

/-- In the relative integral lattice, the two fixed reflection
families and the extended lower lattice are removed by an exact
negative Cayley quotient. The actual cyclic trace supplies the base
norm and annihilation of Cayley differences. The last two clauses
identify the kernel of the quotient norm by explicit representatives,
rather than assuming a norm quotient isomorphism. -/
theorem relative_reflection_norm_lattice {A B : Type*}
    [AddCommGroup A] [AddCommGroup B]
    (σ : A ≃+ A) (τ Y : A →+ A) (T : B →+ B)
    (e : B →+ A) (N : A →+ B) (n : ℕ)
    (hτ : ∀ a, τ (τ a)=a)
    (hT : ∀ b, T (T b)=b)
    (hconj : ∀ a, τ (σ a)=σ.symm (τ a))
    (hcayley : ∀ a, σ a-a=σ (Y a)+Y a)
    (hplus : Function.Injective (fun a : A=>σ a+a))
    (h2A : Function.Bijective (fun a : A=>a+a))
    (h2B : Function.Bijective (fun b : B=>b+b))
    (he : Function.Injective e)
    (hfix : ∀ b, σ (e b)=e b)
    (hcomp : ∀ b, τ (e b)=e (T b))
    (hNormτ : ∀ a, N (τ a)=T (N a))
    (htrace : ∀ a, e (N a)=trace σ.toAddMonoidHom n a)
    (horder : ∀ a, power σ.toAddMonoidHom n a=a)
    (htorsion : Function.Injective (fun b : B=>n • b)) :
    (∀ a : A, ∃ u v : A, τ u=u ∧ τ v= -v ∧ a=u+v) ∧
    (∀ a : A, τ a= -a →
      ((∃ b : B, ∃ u v : A, τ u=u ∧ σ (τ v)=v ∧ a=e b+u+v) ↔
       (∃ b : B, ∃ d : A, T b= -b ∧ τ d=d ∧ a=e b+Y d))) ∧
    (∀ a : A, τ a= -a →
      ((∃ b : B, N a=n • b) ↔
       (∃ b : B, ∃ k : A, T b= -b ∧ τ k= -k ∧ N k=0 ∧ a=e b+k))) ∧
    (∀ k : A, τ k= -k → N k=0 →
      ((∃ b : B, ∃ u v : A, τ u=u ∧ σ (τ v)=v ∧ k=e b+u+v) ↔
       (∃ d : A, τ d=d ∧ k=Y d))) := by
  have hanti (a : A) : τ (Y a)= -Y (τ a) :=
    reflection_anticommutes_with_cayley σ τ Y hconj hcayley hplus a
  have hp (j : ℕ) (b : B) : power σ.toAddMonoidHom j (e b)=e b := by
    induction j with
    | zero => rfl
    | succ j ih => rw [power,ih]; exact hfix b
  have htr (j : ℕ) (b : B) :
      trace σ.toAddMonoidHom j (e b)=j • e b := by
    induction j with
    | zero => simp [trace]
    | succ j ih => rw [trace,ih,hp,succ_nsmul]
  have hNe (b : B) : N (e b)=n • b := by
    apply he
    rw [htrace,htr,map_nsmul]
  have hpow (j : ℕ) (a : A) : power σ.toAddMonoidHom j (σ a)=
      σ (power σ.toAddMonoidHom j a) := by
    change power σ.toAddMonoidHom j (σ.toAddMonoidHom a)=
      σ.toAddMonoidHom (power σ.toAddMonoidHom j a)
    simpa only [orbitWord,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,one_zsmul,add_zero] using
      (MarkedRelativeTailRigidity.orbit_intertwine σ.toAddMonoidHom σ.toAddMonoidHom
        (fun _=>rfl) a [(j,1)]).symm
  have htrσ (j : ℕ) (a : A) :
      trace σ.toAddMonoidHom j (σ a)=
      trace σ.toAddMonoidHom j a+power σ.toAddMonoidHom j a-a := by
    induction j with
    | zero => simp [trace,power]
    | succ j ih =>
      simp only [trace,ih,hpow,power]
      abel
  have hNσ (a : A) : N (σ a)=N a := by
    apply he
    rw [htrace,htrace,htrσ,horder]
    abel
  have hNY (a : A) : N (Y a)=0 := by
    have h := congrArg N (hcayley a)
    rw [map_sub,map_add,hNσ,sub_self,hNσ] at h
    apply h2B.1
    change N (Y a)+N (Y a)=(0:B)+0
    rw [←h,zero_add]
  have hsplit (a : A) :
      ∃ u v : A, τ u=u ∧ τ v= -v ∧ a=u+v := by
    obtain ⟨u,hu⟩ := h2A.2 (a+τ a)
    obtain ⟨v,hv⟩ := h2A.2 (a-τ a)
    change u+u=a+τ a at hu
    change v+v=a-τ a at hv
    refine ⟨u,v,?_,?_,?_⟩
    · apply h2A.1
      change τ u+τ u=u+u
      rw [←map_add τ,hu,map_add,hτ]
      abel
    · apply h2A.1
      change τ v+τ v= -v+ -v
      rw [←map_add τ,hv,map_sub,hτ,←neg_add,hv]
      abel
    · apply h2A.1
      change a+a=(u+v)+(u+v)
      calc
        a+a=(a+τ a)+(a-τ a) := by abel
        _=(u+u)+(v+v) := by rw [hu,hv]
        _=_ := by abel
  have hsplitB (b : B) :
      ∃ c d : B, T c=c ∧ T d= -d ∧ b=c+d := by
    obtain ⟨c,hc⟩ := h2B.2 (b+T b)
    obtain ⟨d,hd⟩ := h2B.2 (b-T b)
    change c+c=b+T b at hc
    change d+d=b-T b at hd
    refine ⟨c,d,?_,?_,?_⟩
    · apply h2B.1
      change T c+T c=c+c
      rw [←map_add T,hc,map_add,hT]
      abel
    · apply h2B.1
      change T d+T d= -d+ -d
      rw [←map_add T,hd,map_sub,hT,←neg_add,hd]
      abel
    · apply h2B.1
      change b+b=(c+d)+(c+d)
      calc
        b+b=(b+T b)+(b-T b) := by abel
        _=(c+c)+(d+d) := by rw [hc,hd]
        _=_ := by abel
  have href (d : A) (hd : τ d=d) : σ (τ (d+Y d))=d+Y d := by
    rw [map_add,hanti,hd,map_add,map_neg]
    calc
      σ d + -σ (Y d) = d+(σ d-d)-σ (Y d) := by abel
      _ = d+Y d := by rw [hcayley]; abel
  have hmain (a : A) (ha : τ a= -a) :
      (∃ b : B, ∃ u v : A, τ u=u ∧ σ (τ v)=v ∧ a=e b+u+v) ↔
      (∃ b : B, ∃ d : A, T b= -b ∧ τ d=d ∧ a=e b+Y d) := by
    constructor
    · rintro ⟨b,u,v,hu,hv,hav⟩
      obtain ⟨c,f,hc,hf,hb⟩ := hsplitB b
      obtain ⟨d,g,hd,hg,hvg⟩ := hsplit v
      have hYg : g=Y d := by
        apply hplus
        change σ g+g=σ (Y d)+Y d
        rw [←hcayley]
        have hh := hv
        rw [hvg,map_add,hd,hg,map_add,map_neg] at hh
        calc
          σ g+g=σ d-(σ d+ -σ g)+g := by abel
          _=σ d-d := by rw [hh]; abel
      have hA : a=(e c+u+d)+(e f+Y d) := by
        rw [hav,hb,hvg,hYg,map_add]
        abel
      have hpos : τ (e c+u+d)=e c+u+d := by
        rw [map_add,map_add,hcomp,hc,hu,hd]
      have hneg : τ (e f+Y d)= -(e f+Y d) := by
        rw [map_add,hcomp,hf,map_neg,hanti,hd]
        abel
      have hzero : e c+u+d=0 := by
        have hh : (e c+u+d)+(e c+u+d)=0 := by
          have h := ha
          rw [hA,map_add,hpos,hneg] at h
          calc
            _=(e c+u+d) + -(e f+Y d) + ((e c+u+d)+(e f+Y d)) := by abel
            _=0 := by rw [h]; abel
        apply h2A.1
        change (e c+u+d)+(e c+u+d)=(0:A)+0
        rw [hh,zero_add]
      refine ⟨f,d,hf,hd,?_⟩
      rw [hA,hzero,zero_add]
    · rintro ⟨b,d,hb,hd,had⟩
      refine ⟨b,-d,d+Y d,by rw [map_neg,hd],href d hd,?_⟩
      rw [had]
      abel
  refine ⟨hsplit,hmain,?_,?_⟩
  · intro a ha
    constructor
    · rintro ⟨b,hn⟩
      have hb : T b= -b := by
        apply htorsion
        change n • T b=n • (-b)
        have h := hNormτ a
        rw [ha,map_neg,hn,map_nsmul] at h
        rw [smul_neg]
        exact h.symm
      refine ⟨b,a-e b,hb,?_,?_,?_⟩
      · rw [map_sub,ha,hcomp,hb,map_neg]; abel
      · rw [map_sub,hn,hNe,sub_self]
      · abel
    · rintro ⟨b,k,hb,hk,hN,hak⟩
      exact ⟨b,by rw [hak,map_add,hNe,hN,add_zero]⟩
  · intro k hk hNk
    rw [hmain k hk]
    constructor
    · rintro ⟨b,d,hb,hd,hkd⟩
      have hn : n • b=0 := by
        have h := hNk
        rw [hkd,map_add,hNe,hNY,add_zero] at h
        exact h
      have hb0 : b=0 := htorsion (by simpa using hn)
      exact ⟨d,hd,by simpa [hb0] using hkd⟩
    · rintro ⟨d,hd,hkd⟩
      exact ⟨0,d,by simp,hd,by simpa using hkd⟩

#print axioms relative_reflection_norm_lattice
end D5.S3.Arith.CyclotomicFields.RelativeReflectionNormLattice
