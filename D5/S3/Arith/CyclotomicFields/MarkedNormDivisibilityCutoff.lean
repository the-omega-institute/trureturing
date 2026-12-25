/- GID: D5/S3/Arith/CyclotomicFields/MarkedNormDivisibilityCutoff
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/MarkedNormDivisibilityCutoff
   mirror-E: none(waiver:conditional-marked-class-action)
   anchors: []
   utility: none
   digest: Composed norm kernel, exact genus depth and the cyclic marked augmentation cutoff. -/
import D5.S3.Arith.CyclotomicFields.MarkedNormAugmentation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open scoped BigOperators
namespace D5.S3.Arith.CyclotomicFields.MarkedNormDivisibilityCutoff

/-- Actual composition of two class-model norms. Their stated power kernels
and surjectivity imply the exact lower power kernel, including both
directions of marked divisibility. No ideal-class identification is assumed. -/
theorem composite_norm_divisibility {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (p b t : ℕ) (htb : t≤b) (N : A→+B) (M : B→+C)
    (honto : Function.Surjective N)
    (hN : ∀ x : A,N x=0 ↔ ∃ y : A,x=p^b • y)
    (hM : ∀ x : B,M x=0 ↔ ∃ y : B,x=p^t • y)
    (x : A) : M (N x)=0 ↔ ∃ y : A,x=p^t • y := by
  constructor
  · intro hx
    obtain ⟨z,hz⟩ := (hM (N x)).mp hx
    obtain ⟨w,hw⟩ := honto z
    have hdiff : N (x-p^t • w)=0 := by
      rw [map_sub,map_nsmul,hw,hz,sub_self]
    obtain ⟨v,hv⟩ := (hN (x-p^t • w)).mp hdiff
    have he : p^b=p^(b-t)*p^t := by rw [←pow_add,Nat.sub_add_cancel htb]
    refine ⟨w+p^(b-t) • v,?_⟩
    calc
      x=p^t • w+(x-p^t • w) := by abel
      _=p^t • (w+p^(b-t) • v) := by rw [hv,he,mul_nsmul,nsmul_add]
  · rintro ⟨y,rfl⟩
    apply (hM _).mpr
    exact ⟨N y,map_nsmul N _ _⟩

private theorem genus_unit_of_exact_depth {A : Type*} [AddCommGroup A]
    (p d t : ℕ) (hp : p.Prime) (hd : 0<d)
    (g : A→+ZMod (p^d)) (P q : A) (hP : P=p^t • q)
    (hdepth : ¬∃ z : ZMod (p^d),g P=p^(t+1) • z) :
    IsUnit (g q) := by
  letI : NeZero (p^d) := ⟨(Nat.pow_pos hp.pos).ne'⟩
  by_contra hn
  have hv : p ∣ (g q).val := by
    by_contra h
    apply hn
    rw [←ZMod.natCast_zmod_val (g q)]
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp hd).mpr h
  obtain ⟨k,hk⟩ := hv
  have hq : g q=p • ((k:ℕ):ZMod (p^d)) := by
    calc
      g q=((g q).val:ZMod (p^d)) := (ZMod.natCast_zmod_val _).symm
      _=p • ((k:ℕ):ZMod (p^d)) := by rw [hk,Nat.cast_mul,nsmul_eq_mul]
  apply hdepth
  refine ⟨(k:ZMod (p^d)),?_⟩
  rw [hP,map_nsmul,hq,←mul_nsmul,←pow_succ']

private theorem genus_unit_decomposition {A : Type*} [AddCommGroup A]
    (d : ℕ) (X : A→+A) (g : A→+ZMod d)
    (hker : ∀ x : A,g x=0 ↔ ∃ y : A,x=X y)
    (q : A) (hq : IsUnit (g q)) (a : A) :
    ∃ k : ℤ,∃ c : A,a=k • q+X c := by
  obtain ⟨u,hu⟩ := hq
  obtain ⟨k,hk⟩ := ZMod.intCast_surjective
    (g a*((u⁻¹ : (ZMod d)ˣ):ZMod d))
  have hm : (k:ZMod d)*g q=g a := by
    rw [hk,←hu,mul_assoc]
    simp
  have hz : g (a-k • q)=0 := by
    rw [map_sub,map_zsmul,zsmul_eq_mul,hm,sub_self]
  obtain ⟨c,hc⟩ := (hker _).mp hz
  exact ⟨k,c,by rw [←hc]; abel⟩

/-- The exact-depth fixed mark generates the whole scalar image, rather
than only a quotient. The proof works on that actual additive subgroup
and directly reuses frozen nilpotent fixed generation. The conditional
anti-ray class-field attachment is written separately. -/
private theorem fixed_scalar_image {A : Type*} [AddCommGroup A]
    (n : ℕ) (X : A→+A) (hn : ∃ k : ℕ,∀ a : A,X^[k] a=0)
    (P q : A) (hP : P=n • q) (hfix : X P=0)
    (hgen : ∀ a : A,∃ k : ℤ,∃ c : A,a=k • q+X c) :
    ∀ a : A,∃ k : ℤ,n • a=k • P := by
  let F : A→+A :=
    { toFun := fun a => n • a
      map_zero' := nsmul_zero n
      map_add' := fun a b => nsmul_add a b n }
  have hFP : F q=P := hP.symm
  have hcomm (a : A) : X (F a)=F (X a) := by
    change X (n • a)=n • X a
    exact map_nsmul X n a
  let B := F.range
  let T : B→+B :=
    { toFun := fun x =>
        ⟨X (x:A),by
          obtain ⟨y,hy⟩ := x.property
          exact ⟨X y,(hcomm y).symm.trans (congrArg (fun z : A => X z) (show F y = (x:A) from hy))⟩⟩
      map_zero' := Subtype.ext (map_zero X)
      map_add' := fun a b => Subtype.ext (map_add X (a:A) (b:A)) }
  have hT (x : B) : ((T x : B):A)=X (x:A) := rfl
  have hit (k : ℕ) (x : B) : ((T^[k] x : B):A)=X^[k] (x:A) := by
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply',hT,ih]
  obtain ⟨k,hk⟩ := hn
  have hnil : ∃ k : ℕ,∀ x : B,T^[k] x=0 := by
    refine ⟨k,fun x => Subtype.ext ?_⟩
    rw [hit,hk] <;> rfl
  let P' : B := ⟨P,⟨q,hFP⟩⟩
  let H : AddSubgroup B := AddSubgroup.zmultiples P'
  have hfixed : ∀ x ∈ H,T x=0 := by
    intro x hx
    change x ∈ AddSubgroup.zmultiples P' at hx
    obtain ⟨j,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    apply Subtype.ext
    rw [hT,AddSubgroup.coe_zsmul,map_zsmul]
    change j • X P=0
    rw [hfix,zsmul_zero]
  have hdec : ∀ x : B,∃ b ∈ H,∃ c : B,x=b+T c := by
    intro x
    obtain ⟨a,ha⟩ := x.property
    obtain ⟨j,c,hc⟩ := hgen a
    let c' : B := ⟨F c,⟨c,rfl⟩⟩
    refine ⟨j • P',AddSubgroup.zsmul_mem_zmultiples P' j,c',?_⟩
    apply Subtype.ext
    change (x:A)=((j • P':B):A)+(T c':A)
    rw [AddSubgroup.coe_zsmul,hT]
    change (x:A)=j • P+X (F c)
    rw [←ha,hc,map_add,map_zsmul,hFP,←hcomm]
  have htop : H=⊤ :=
    ReflectionIdealDescent.RamifiedPrimeUnitNorm.fixed_hits_quotient T H hfixed hnil hdec
  intro a
  let a' : B := ⟨F a,⟨a,rfl⟩⟩
  have hmem : a' ∈ H := by rw [htop]; simp
  change a' ∈ AddSubgroup.zmultiples P' at hmem
  obtain ⟨j,hj⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
  refine ⟨j,?_⟩
  have HJ := congrArg (fun x : B => (x:A)) hj
  rw [AddSubgroup.coe_zsmul] at HJ
  exact HJ.symm

/-- Exact class-model principalness at the lower composite norm layer,
together with a sharp genus depth (no next power lift), forces the entire
scaled source class subgroup to be cyclic generated by the marked class.
Its augmentation vanishes. This descends to any surjective equivariant
class-model norm and kills its higher scalar augmentation layer. -/
theorem marked_composite_norm_cutoff {A B C D : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    (p s d b t j : ℕ) (hp : p.Prime) (hd : 0<d) (htb : t≤b) (htj : t<j)
    (S : AddMonoid.End A)
    (hkill : ∀ a : A,p^d • a=0)
    (hnorm : ∀ a : A,(∑ i ∈ Finset.range (p^(s+1)),S^[i] a)=0)
    (N : A→+B) (M : B→+C) (honto : Function.Surjective N)
    (hN : ∀ a : A,N a=0 ↔ ∃ y : A,a=p^b • y)
    (hM : ∀ a : B,M a=0 ↔ ∃ y : B,a=p^t • y)
    (g : A→+ZMod (p^d))
    (hg : ∀ a : A,g a=0 ↔ ∃ y : A,a=(S-1 : AddMonoid.End A) y)
    (P : A) (hP : M (N P)=0) (hfix : (S-1 : AddMonoid.End A) P=0)
    (hdepth : ¬∃ z : ZMod (p^d),g P=p^(t+1) • z)
    (J : A→+D) (Y : D→+D) (hJ : Function.Surjective J)
    (hcomm : ∀ a : A,Y (J a)=J ((S-1 : AddMonoid.End A) a)) :
    (∀ a : A,∃ k : ℤ,p^t • a=k • P) ∧
    (∀ a : A,(S-1 : AddMonoid.End A) (p^t • a)=0) ∧
    (∀ a : D,Y (p^(j-1) • a)=0) := by
  obtain ⟨q,hq⟩ := (composite_norm_divisibility p b t htb N M honto hN hM P).mp hP
  have hu := genus_unit_of_exact_depth p d t hp hd g P q hq hdepth
  have hg' : ∀ a : A,∃ k : ℤ,∃ c : A,a=k • q+(S-1 : AddMonoid.End A) c :=
    genus_unit_decomposition (p^d) (S-1 : AddMonoid.End A) g hg q hu
  have hnil : ∃ k : ℕ,∀ a : A,((S-1 : AddMonoid.End A) : A→A)^[k] a=0 :=
    ⟨_,MarkedNormAugmentation.norm_zero_augmentation_iterate p s d hp hd S hkill hnorm⟩
  have hcyc := fixed_scalar_image (p^t) (S-1 : AddMonoid.End A) hnil P q hq hfix hg'
  have hz : ∀ a : A,(S-1 : AddMonoid.End A) (p^t • a)=0 := by
    intro a
    obtain ⟨k,hk⟩ := hcyc a
    rw [hk,map_zsmul,hfix,zsmul_zero]
  refine ⟨hcyc,hz,?_⟩
  intro a
  obtain ⟨c,rfl⟩ := hJ a
  have he : p^(j-1)=p^(j-1-t)*p^t := by
    rw [←pow_add,Nat.sub_add_cancel (by omega : t≤j-1)]
  calc
    Y (p^(j-1) • J c)=Y (J (p^t • (p^(j-1-t) • c))) := by
      rw [he,mul_nsmul,map_nsmul J,map_nsmul J]
    _=0 := by rw [hcomm,hz,map_zero]

#print axioms composite_norm_divisibility
#print axioms marked_composite_norm_cutoff
end D5.S3.Arith.CyclotomicFields.MarkedNormDivisibilityCutoff
