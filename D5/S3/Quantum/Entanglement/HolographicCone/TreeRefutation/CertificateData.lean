/- GID: D5/S3/Quantum/Entanglement/HolographicCone/TreeRefutation/CertificateData
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/TreeRefutation/CertificateData
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: Certificate datatypes and the 415 packed candidate signatures for ray #111. -/

module

import Mathlib.Data.Nat.Notation

/-! Datatypes and the packed table of candidate bulk signatures. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.privateModule false
set_option maxRecDepth 4096

namespace D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation

private inductive DpllTree where
  | done (index : Fin 415)
  | fail (code : ℕ)
  | branch (x : Fin 128) (falseBranch trueBranch : DpllTree)
  | units (steps : List (ℕ × Fin 128 × Bool)) (next : DpllTree)

private inductive CertificateTable (α : Type) where
  | entry (value : α)
  | branch (even odd : CertificateTable α)

private def CertificateTable.get {α : Type} : CertificateTable α → ℕ → α
  | .entry a, _ => a
  | .branch l r, i => if i % 2 = 0 then l.get (i / 2) else r.get (i / 2)

set_option linter.style.longLine.maxLineLength 130 in
private def signatureTable : CertificateTable ℕ :=
  (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch
    (.entry 0xaaa8a8a8aaa8a000aaa0800080808000)
    (.entry 0xffff0000fce80000fec00000f0800000)) (.branch
    (.entry 0xff00ff00fe00e000fc00f000f0008000)
    (.entry 0xffffffe0fee8e0000000000000000000))) (.branch (.branch
    (.entry 0xfef0f000fee0a000fee0f000f0808000)
    (.entry 0xffffffa800000000eee0000000000000))
    (.entry 0xfff8ffc8fee8e000eee0000000000000))) (.branch (.branch (.branch
    (.entry 0xf0f0f0e0f0e0c000f0c0f00080808000)
    (.entry 0xffffe8e8fce8e0000000000000000000))
    (.entry 0xfff0ffe0fe00c000fae0f000f0008000)) (.branch (.branch
    (.entry 0xfef0f0e0fee0e000fec0f00080808000)
    (.entry 0xffffffc800000000fc00f00000000000))
    (.entry 0xffff0000fae80000fca00000f0800000)))) (.branch (.branch (.branch (.branch
    (.entry 0xf0f0f000f0e0c000f0c0f000f0808000)
    (.entry 0xffff0000fec80000fce00000f0800000)) (.branch
    (.entry 0xfff0ffe0f000c000fce0f000f0008000)
    (.entry 0xffffffe8fce80000eee0000000000000))) (.branch (.branch
    (.entry 0xfef0f0e0fe00e000fee0f000f0008000)
    (.entry 0xffffffa8fce8e000eee0000000000000))
    (.entry 0xffff0000faa80000fea00000f0800000))) (.branch (.branch (.branch
    (.entry 0xfee0f0e0fee0a000fee0f000f0808000)
    (.entry 0xfffff8c800000000fee0f00000000000))
    (.entry 0xfff8ffa8fae8e0000000000000000000)) (.branch (.branch
    (.entry 0xff00ff00fe00a000fa00f000f0008000)
    (.entry 0xffffffc8fe00e000fa00f00000000000))
    (.entry 0xffff0000fcc80000fac00000f0800000))))) (.branch (.branch (.branch (.branch (.branch
    (.entry 0xf0e0f0e0f0e0e000f0e0f000f0808000)
    (.entry 0xffff0000fea80000fea00000f0800000)) (.branch
    (.entry 0xfff0ffe0f000a000fae0f000f0008000)
    (.entry 0xffffffe800000000fee0f00000000000))) (.branch (.branch
    (.entry 0xfef0f000fee0e000fea0f000f0808000)
    (.entry 0xffffffa8eee8e000eee0000000000000))
    (.entry 0xfff8ffe8fee8e0000000000000000000))) (.branch (.branch (.branch
    (.entry 0xf0f0f0e0f0e0e000f0c0f000f0800000)
    (.entry 0xfffff8a8fe00e000fa00f00000000000))
    (.entry 0xfff0ffe0fe00e000fae0f000f0008000)) (.branch (.branch
    (.entry 0xff00ff00f000a000fe00f000f0008000)
    (.entry 0xffffffc8fae8e0000000000000000000))
    (.entry 0xffff0000fca80000fae00000f0800000)))) (.branch (.branch (.branch (.branch
    (.entry 0xf0f0f0e0f0e0a000f0a0f00080808000)
    (.entry 0xffff0000fee80000fca00000f0800000)) (.branch
    (.entry 0xfff0ffe0f000e000fee0f000f0008000)
    (.entry 0xffffffe8fe00e000fce0f00000000000))) (.branch (.branch
    (.entry 0xfef0f0e0fee0c000fea0f000f0808000)
    (.entry 0xffffffa8fe00e000fee0f00000000000))
    (.entry 0xffff0000fac80000fce00000f0800000))) (.branch (.branch (.branch
    (.entry 0xfef0e0e0fee0e000fea08000f0808000)
    (.entry 0xfffff8e800000000fce0f00000000000))
    (.entry 0xfff8ffc8fae80000eee0000000000000)) (.branch (.branch
    (.entry 0xff00ff00fe00c000fc00f000f0008000)
    (.entry 0xffffffc8fee8e0000000000000000000))
    (.entry 0xffff0000fce80000eee0000000000000)))))) (.branch (.branch (.branch (.branch (.branch (.branch
    (.entry 0xeee8e8e8eee8e000eee0800080808000)
    (.entry 0xffff0000fea80000fae00000f0800000)) (.branch
    (.entry 0xfff0ffe000000000fae0f00000000000)
    (.entry 0xffffffe800000000fae0f00000000000))) (.branch (.branch
    (.entry 0xfef0f000fee0c000fec0f000f0808000)
    (.entry 0xffffffa800000000fce0f00000000000))
    (.entry 0xfff8ffe8fce80000eee0000000000000))) (.branch (.branch (.branch
    (.entry 0xf0f0f0e0f0e0e000f0a0f00080808000)
    (.entry 0xffffe8e8fee8e000eee0000000000000))
    (.entry 0xfff0ffe0fe00c000fee0f000f0008000)) (.branch (.branch
    (.entry 0xfef0f0e0fee0e000fee0f000f0800000)
    (.entry 0xffffffc8eee8e0000000000000000000))
    (.entry 0xffff0000fae80000fec00000f0800000)))) (.branch (.branch (.branch (.branch
    (.entry 0xf0f0f000f0e0e000f0e0f000f0808000)
    (.entry 0xffff0000fee80000eee0000000000000)) (.branch
    (.entry 0xfff0ffe0f000e000fae0f000f0008000)
    (.entry 0xffffffe8fe00e000eee0000000000000))) (.branch (.branch
    (.entry 0xfef0f0e0fee0a000fec0f000f0808000)
    (.entry 0xffffffa8fe00e000fae0f00000000000))
    (.entry 0xffff0000fac80000fac00000f0800000))) (.branch (.branch (.branch
    (.entry 0xfef00000fee00000fea00000f0800000)
    (.entry 0xfffff8c8fe00e000fce0f00000000000))
    (.entry 0xfff8ffa8fce8e000eee0000000000000)) (.branch (.branch
    (.entry 0xff00ff00fe00a000fe00f000f0008000)
    (.entry 0xffffffc8fe00e000fe00f00000000000))
    (.entry 0xffff0000fcc80000fce00000f0800000))))) (.branch (.branch (.branch (.branch (.branch
    (.entry 0xf0f0f000f0e0a000f0a0f000f0808000)
    (.entry 0xffff0000fec80000fac00000f0800000)) (.branch
    (.entry 0xfff0ffe0f000a000fee0f000f0008000)
    (.entry 0xffffffe8fae80000eee0000000000000))) (.branch (.branch
    (.entry 0xfef0f000fee0e000fee0f000f0808000)
    (.entry 0xffffffa8fae8e000eee0000000000000))
    (.entry 0xffff0000faa80000fae00000f0800000))) (.branch (.branch (.branch
    (.entry 0xf0f0f0e0f0e0e000f0e0f000f0808000)
    (.entry 0xfffff8a8fe00e000fe00f00000000000))
    (.entry 0xfff0ffe0fe00e000fee08000f0008000)) (.branch (.branch
    (.entry 0xff00ff00f000e000fa00f000f0008000)
    (.entry 0xffffffc8fce8e0000000000000000000))
    (.entry 0xffff0000fca80000fea00000f0800000)))) (.branch (.branch (.branch (.branch
    (.entry 0xf0f0f0e0f0e0a000f0e0f00080808000)
    (.entry 0xffff0000fee80000fec00000f0800000)) (.branch
    (.entry 0xfff0ffe0fe00a000fce0f000f0008000)
    (.entry 0xffffffe8fee80000eee0000000000000))) (.branch (.branch
    (.entry 0xfef0f0e0fee0c000fee0f000f0808000)
    (.entry 0xffffffa8fee8e000eee0000000000000))
    (.entry 0xffff0000fae80000eee0000000000000))) (.branch (.branch (.branch
    (.entry 0xfef0f000fee0a000fea0f000f0808000)
    (.entry 0xfffff8e8fe00e000fc00f00000000000))
    (.entry 0xfff8ffc8fce8e0000000000000000000)) (.branch (.branch
    (.entry 0xff00ff00fe00e000fa00f00000000000)
    (.entry 0xffffffe0fae8e0000000000000000000))
    (.entry 0xffff0000fce80000fca00000f0800000))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch
    (.entry 0xeee0e0e0eee0e000eee0800080808000)
    (.entry 0xffff0000fea80000faa00000f0800000)) (.branch
    (.entry 0xff00ff00fe00e000fe00f00000000000)
    (.entry 0xffffffe800000000eee0000000000000))) (.branch (.branch
    (.entry 0xfef0f000fee0c000fea0f000f0808000)
    (.entry 0xffffffa800000000fae0f00000000000))
    (.entry 0xfff8ffe8fae8e0000000000000000000))) (.branch (.branch (.branch
    (.entry 0xf0f0f0e0f0e0c000f0e0f00080808000)
    (.entry 0xffffe8e8fe00e000eee0000000000000))
    (.entry 0xfff0ffe0fe00c000fce0f000f0008000)) (.branch (.branch
    (.entry 0xfef0f0e0fee0e000fec0f000f0808000)
    (.entry 0xffffffc800000000fe00f00000000000))
    (.entry 0xffff0000fae80000fce00000f0800000)))) (.branch (.branch (.branch (.branch
    (.entry 0xf0f0f000f0e0e000f0a0f000f0808000)
    (.entry 0xffff0000fec80000fec00000f0800000)) (.branch
    (.entry 0xfff0ffe0f000c000fee0f000f0008000)
    (.entry 0xffffffe8fce8e000eee0000000000000))) (.branch (.branch
    (.entry 0xfef0f0e0fee0a000fea0f000f0808000)
    (.entry 0xffffffa8fe00e000eee0000000000000))
    (.entry 0xffff0000faa80000fee00000f0800000))) (.branch (.branch (.branch
    (.entry 0xfee0f0e0fee0e000fee0f000f0800000)
    (.entry 0xfffff8c8fe00e000fae0f00000000000))
    (.entry 0xfff8ffa8fce80000eee0000000000000)) (.branch (.branch
    (.entry 0xff00ff00fe00a000fc00f000f0008000)
    (.entry 0xffffffc8fe00e000fc00f00000000000))
    (.entry 0xffff0000fcc80000fca00000f0800000))))) (.branch (.branch (.branch (.branch (.branch
    (.entry 0xf0f0e0e0f0e0e000f0c08000f0808000)
    (.entry 0xffff0000fea80000fee00000f0800000)) (.branch
    (.entry 0xfff0ffe0f000a000fce0f000f0008000)
    (.entry 0xffffffe8eee8e000eee0000000000000))) (.branch (.branch
    (.entry 0xfef0f000fee0e000fec0f000f0808000)
    (.entry 0xffffffa8fae80000eee0000000000000))
    (.entry 0xffff0000faa80000faa00000f0800000))) (.branch (.branch (.branch
    (.entry 0xf0f0f0e0f0e0e000f0e0f00080808000)
    (.entry 0xfffff8a8fe00e000fc00f00000000000))
    (.entry 0xfff0ffe0fe00e000fce0f00000000000)) (.branch (.branch
    (.entry 0xff00ff00f000c000fc00f000f0008000)
    (.entry 0xffffffc8fce800000000000000000000))
    (.entry 0xffff0000fca80000fcc00000f0800000)))) (.branch (.branch (.branch (.branch
    (.entry 0xf0f0f0e0f0e0a000f0c0f00080808000)
    (.entry 0xffff0000fee80000fce00000f0800000)) (.branch
    (.entry 0xfff0ffe0fe00a000fae0f000f0008000)
    (.entry 0xffffffe8fe00e000fee0f00000000000))) (.branch (.branch
    (.entry 0xfef0f0e0fee0c000fec0f000f0808000)
    (.entry 0xffffffa8fee80000eee0000000000000))
    (.entry 0xffff0000fac80000fec00000f0800000))) (.branch (.branch (.branch
    (.entry 0xfef0e0e0fee0e000fee08000f0808000)
    (.entry 0xfffff8e8fe00e000fa00f00000000000))
    (.entry 0xfff8ffc8fae8e000eee0000000000000)) (.branch (.branch
    (.entry 0xff00ff00fe00c000fe00f000f0008000)
    (.entry 0xffffffe0eee8e0000000000000000000))
    (.entry 0xffff0000fce80000fac00000f0800000)))))) (.branch (.branch (.branch (.branch (.branch (.branch
    (.entry 0xf0e0f0e0f0e0c000f0e0f000f0808000)
    (.entry 0xffff0000fea80000fcc00000f0800000)) (.branch
    (.entry 0xfff0ffe000000000fee0f00000000000)
    (.entry 0xffffffe800000000fce0f00000000000))) (.branch (.branch
    (.entry 0xfef0f000fee0c000fee0f000f0808000)
    (.entry 0xffffffa800000000fee0f00000000000))
    (.entry 0xfff8ffe8fce8e000eee0000000000000))) (.branch (.branch (.branch
    (.entry 0xf0f0f0e0f0e0e000f0a0f000f0808000)
    (.entry 0xfffff8a800000000fce0f00000000000))
    (.entry 0xfff0ffe0fe00e000fae08000f0008000)) (.branch (.branch
    (.entry 0xff00ff00f000a000fa00f000f0008000)
    (.entry 0xffffffc8fae800000000000000000000))
    (.entry 0xffff0000fca80000faa00000f0800000)))) (.branch (.branch (.branch (.branch
    (.entry 0xf0f0f0e0f000c000f0e0f000f0008000)
    (.entry 0xffff0000fee80000fac00000f0800000)) (.branch
    (.entry 0xfff0ffe0f000e000fce0f000f0008000)
    (.entry 0xffffffe8fe00e000fae0f00000000000))) (.branch (.branch
    (.entry 0xfef0f0e0fee0a000fee0f000f0808000)
    (.entry 0xffffffa8fe00e000fce0f00000000000))
    (.entry 0xffff0000fac80000fca00000f0800000))) (.branch (.branch (.branch
    (.entry 0xfef00000fee00000fee00000f0800000)
    (.entry 0xfffff8c8fe00e000fee0f00000000000))
    (.entry 0xfff8ffa8fee8e0000000000000000000)) (.branch (.branch
    (.entry 0xff00ff00fe00c000fa00f000f0008000)
    (.entry 0xffffffc8fee800000000000000000000))
    (.entry 0xffff0000fcc80000fec00000f0800000))))) (.branch (.branch (.branch (.branch (.branch
    (.entry 0xf0f0f000f0e0a000f0e0f000f0808000)
    (.entry 0xffff0000fec80000fca00000f0800000)) (.branch
    (.entry 0xfff0ffe0f000c000fae0f000f0008000)
    (.entry 0xffffffe8fae8e000eee0000000000000))) (.branch (.branch
    (.entry 0xfef0f0e0fe00c000fee0f000f0008000)
    (.entry 0xffffffa8fce80000eee0000000000000))
    (.entry 0xffff0000faa80000fcc00000f0800000))) (.branch (.branch (.branch
    (.entry 0xfe00f000fe00c000fe00f000f0008000)
    (.entry 0xfffff8c800000000fae0f00000000000))
    (.entry 0xfff0ffe0fe00e000fee0f000f0008000)) (.branch (.branch
    (.entry 0xff00ff00f000e000fe00f000f0008000)
    (.entry 0xffffffc8fe00e0000000000000000000))
    (.entry 0xffff0000fca80000fee00000f0800000)))) (.branch (.branch (.branch (.branch
    (.entry 0xf0f0f0e0f0e0c000f0a0f00080808000)
    (.entry 0xffffe8e8fae8e0000000000000000000)) (.branch
    (.entry 0xfff0ffe0fe00a000fee0f000f0008000)
    (.entry 0xffffffe8fee8e000eee0000000000000))) (.branch (.branch
    (.entry 0xfef0f0e0fee0e000fea0f000f0800000)
    (.entry 0xffffffc800000000fa00f00000000000))
    (.entry 0xffff0000fae80000fac00000f0800000))) (.branch (.branch (.branch
    (.entry 0xfef0f000fee0a000fec0f000f0808000)
    (.entry 0xfffff8e8fe00e000fe00f00000000000))
    (.entry 0xfff8ffc8fee80000eee0000000000000)) (.branch (.branch
    (.entry 0xff00ff00fe00e000fc008000f0008000)
    (.entry 0xffffffe0fce8e0000000000000000000))
    (.entry 0xffff0000fce80000fce00000f0800000)))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch
    (.entry 0xccc8c8c8ccc8c000ccc0800080808000)
    (.entry 0xffff0000fce80000fee00000f0800000)) (.branch
    (.entry 0xff00ff00fe00e000fe008000f0008000)
    (.entry 0xffffffe0fee8e000eee0000000000000))) (.branch (.branch
    (.entry 0xfef0f000fee0c000fea0f00080808000)
    (.entry 0xffffffa800000000fa00f00000000000))
    (.entry 0xfff8ffe8fae80000eee0000000000000))) (.branch (.branch (.branch
    (.entry 0xf0f0f0e0f0e0c000f0c0f000f0808000)
    (.entry 0xffffe8e8fce8e000eee0000000000000))
    (.entry 0xfff0ffe0fe00c000fce08000f0008000)) (.branch (.branch
    (.entry 0xfef0f0e0fee0e000fec0f000f0800000)
    (.entry 0xffffffc800000000fce0f00000000000))
    (.entry 0xffff0000fae80000fcc00000f0800000)))) (.branch (.branch (.branch (.branch
    (.entry 0xf0f0f000f0e0c000f0e0f000f0808000)
    (.entry 0xffff0000fec80000fea00000f0800000)) (.branch
    (.entry 0xfff0ffe0f000c000fee08000f0008000)
    (.entry 0xffffffe8fce8e0000000000000000000))) (.branch (.branch
    (.entry 0xfef0f0e0fee0a000fea0f00080808000)
    (.entry 0xffffffa8fe00e0000000000000000000))
    (.entry 0xffff0000faa80000fec00000f0800000))) (.branch (.branch (.branch
    (.entry 0xfee0f0e0fee0c000fee0f000f0808000)
    (.entry 0xfffff8c8fe00e000fa00f00000000000))
    (.entry 0xfff8ffa8fae8e000eee0000000000000)) (.branch (.branch
    (.entry 0xff00ff00fe00a000fc008000f0008000)
    (.entry 0xffffffc8fe00e000fae0f00000000000))
    (.entry 0xffff0000fcc80000fae00000f0800000))))) (.branch (.branch (.branch (.branch (.branch
    (.entry 0xf0f0e0e0f0e0e000f0a08000f0808000)
    (.entry 0xffff0000fea80000fec00000f0800000)) (.branch
    (.entry 0xfff0ffe0f000a000fce08000f0008000)
    (.entry 0xffffffe8eee8e0000000000000000000))) (.branch (.branch
    (.entry 0xfef0f000fee0e000fec0f00080808000)
    (.entry 0xffffffa8fae800000000000000000000))
    (.entry 0xfff8ffe8fee8e000eee0000000000000))) (.branch (.branch (.branch
    (.entry 0xf0f0f0e0f0e0e000f0c0f000f0808000)
    (.entry 0xfffff8a8fe00e000fae0f00000000000))
    (.entry 0xfff0ffe0fe00e000fce08000f0008000)) (.branch (.branch
    (.entry 0xff00ff00f000c000fa00f000f0008000)
    (.entry 0xffffffc8fae8e000eee0000000000000))
    (.entry 0xffff0000fca80000fca00000f0800000)))) (.branch (.branch (.branch (.branch
    (.entry 0xf0f0f0e0f0e0a000f0a0f000f0808000)
    (.entry 0xffff0000fee80000fcc00000f0800000)) (.branch
    (.entry 0xfff0ffe0fe00a000fae08000f0008000)
    (.entry 0xffffffe8fe00e000fe00f00000000000))) (.branch (.branch
    (.entry 0xfef0f0e0fee0c000fec0f00080808000)
    (.entry 0xffffffa8fee800000000000000000000))
    (.entry 0xffff0000fac80000fea00000f0800000))) (.branch (.branch (.branch
    (.entry 0xfef0e0e0fee0e000fec08000f0808000)
    (.entry 0xfffff8e800000000fee0f00000000000))
    (.entry 0xfff8ffc8fae8e0000000000000000000)) (.branch (.branch
    (.entry 0xff00ff00fe00c000fe008000f0008000)
    (.entry 0xffffffc8fee8e000eee0000000000000))
    (.entry 0xffff0000fce80000faa00000f0800000)))))) (.branch (.branch (.branch (.branch (.branch (.branch
    (.entry 0xf0e0f0e0f0e0a000f0e0f000f0808000)
    (.entry 0xffff0000fea80000fca00000f0800000)) (.branch
    (.entry 0xfff0ffe000000000fce0f00000000000)
    (.entry 0xffffffe800000000fc00f00000000000))) (.branch (.branch
    (.entry 0xfef0f000fee0c000fee0f00080808000)
    (.entry 0xffffffa800000000fe00f00000000000))
    (.entry 0xfff8ffe8fce8e0000000000000000000))) (.branch (.branch (.branch
    (.entry 0xf0f0f0e0f0e0e000f0a0f000f0800000)
    (.entry 0xfffff8a800000000fae0f00000000000))
    (.entry 0xfff0ffe0fe00e000eee0000000000000)) (.branch (.branch
    (.entry 0xfef0f0e0fee0e000fee0f000f0808000)
    (.entry 0xffffffc8eee8e000eee0000000000000))
    (.entry 0xffff0000fae80000fee00000f0800000)))) (.branch (.branch (.branch (.branch
    (.entry 0xf0f0f0e0f000a000f0e0f000f0008000)
    (.entry 0xffff0000fee80000faa00000f0800000)) (.branch
    (.entry 0xfff0ffe0f000e000fce08000f0008000)
    (.entry 0xffffffe8fe00e000fa00f00000000000))) (.branch (.branch
    (.entry 0xfef0f0e0fee0a000fee0f00080808000)
    (.entry 0xffffffa8fe00e000fc00f00000000000))
    (.entry 0xffff0000fac80000fae00000f0800000))) (.branch (.branch (.branch
    (.entry 0xfef00000fee00000fec00000f0800000)
    (.entry 0xfffff8c8fe00e000fe00f00000000000))
    (.entry 0xfff8ffa8fee80000eee0000000000000)) (.branch (.branch
    (.entry 0xff00ff00fe00c000fa008000f0008000)
    (.entry 0xffffffc8fe00e000fee0f00000000000))
    (.entry 0xffff0000fcc80000fea00000f0800000))))) (.branch (.branch (.branch (.branch (.branch
    (.entry 0xf0f0f000f0e0a000f0c0f000f0808000)
    (.entry 0xffff0000fec80000fae00000f0800000)) (.branch
    (.entry 0xfff0ffe0f000c000fae08000f0008000)
    (.entry 0xffffffe8fae8e0000000000000000000))) (.branch (.branch
    (.entry 0xfef0f0e0fe00a000fee0f000f0008000)
    (.entry 0xffffffa8fce800000000000000000000))
    (.entry 0xffff0000faa80000fca00000f0800000))) (.branch (.branch (.branch
    (.entry 0xfe00f000fe00a000fe00f000f0008000)
    (.entry 0xfffff8a8fe00e000fee0f00000000000))
    (.entry 0xfff0ffe0fe00e000fee0f00000000000)) (.branch (.branch
    (.entry 0xff00ff00f000e000fc00f000f0008000)
    (.entry 0xffffffc8fce8e000eee0000000000000))
    (.entry 0xffff0000fca80000fec00000f0800000)))) (.branch (.branch (.branch (.branch
    (.entry 0xf0f0f0e0f0e0a000f0e0f000f0808000)
    (.entry 0xffff0000fee80000fee00000f0800000)) (.branch
    (.entry 0xfff0ffe0fe00a000fee08000f0008000)
    (.entry 0xffffffe8fee8e0000000000000000000))) (.branch (.branch
    (.entry 0xfef0f0e0fee0e000fea0f00080808000)
    (.entry 0xffffffc800000000eee0000000000000))
    (.entry 0xffff0000fae80000faa00000f0800000))) (.branch (.branch (.branch
    (.entry 0xfef0f000fee0a000fec0f00080808000)
    (.entry 0xfffff8e8fe00e000fce0f00000000000))
    (.entry 0xfff8ffc8fce8e000eee0000000000000)) (.branch (.branch
    (.entry 0xff00ff00fe00e000fa00f000f0008000)
    (.entry 0xffffffe0fae8e000eee0000000000000))
    (.entry 0xffff0000fce80000fcc00000f0800000))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch
    (.entry 0xeee8e8e8eee8e000eee0000000000000)
    (.entry 0xffff0000fea80000fac00000f0800000)) (.branch
    (.entry 0xff00ff00fe00e000fe00f000f0008000)
    (.entry 0xffffffe800000000fa00f00000000000))) (.branch (.branch
    (.entry 0xfef0f000fee0c000fec0f00080808000)
    (.entry 0xffffffa800000000fc00f00000000000))
    (.entry 0xfff8ffe8fae8e000eee0000000000000))) (.branch (.branch (.branch
    (.entry 0xf0f0f0e0f0e0c000f0e0f000f0808000)
    (.entry 0xffffe8e8fee8e0000000000000000000))
    (.entry 0xfff0ffe0fe00c000fee08000f0008000)) (.branch (.branch
    (.entry 0xfef0f0e0fee0e000fee0f00080808000)
    (.entry 0xffffffc800000000fee0f00000000000))
    (.entry 0xffff0000fae80000fea00000f0800000)))) (.branch (.branch (.branch (.branch
    (.entry 0xf0f0f000f0e0e000f0c0f000f0808000)
    (.entry 0xffff0000fec80000fee00000f0800000)) (.branch
    (.entry 0xfff0ffe0f000e000fae08000f0008000)
    (.entry 0xffffffe8fe00e0000000000000000000))) (.branch (.branch
    (.entry 0xfef0f0e0fee0a000fec0f00080808000)
    (.entry 0xffffffa8fe00e000fa00f00000000000))
    (.entry 0xffff0000fac80000faa00000f0800000))) (.branch (.branch (.branch
    (.entry 0xfee0f0e0fee0e000fee0f000f0808000)
    (.entry 0xfffff8c8fe00e000fc00f00000000000))
    (.entry 0xfff8ffa8fce8e0000000000000000000)) (.branch (.branch
    (.entry 0xff00ff00fe00a000fe008000f0008000)
    (.entry 0xffffffc8fe00e000fce0f00000000000))
    (.entry 0xffff0000fcc80000fcc00000f0800000))))) (.branch (.branch (.branch (.branch (.branch
    (.entry 0xf0f0e0e0f0e0e000f0e08000f0808000)
    (.entry 0xffff0000fec80000faa00000f0800000)) (.branch
    (.entry 0xfff0ffe0f000a000fee08000f0008000)
    (.entry 0xffffffe8fae800000000000000000000))) (.branch (.branch
    (.entry 0xfef0f000fee0e000fee0f00080808000)
    (.entry 0xffffffa8fae8e0000000000000000000))
    (.entry 0xffff0000faa80000fac00000f0800000))) (.branch (.branch (.branch
    (.entry 0xf0f0f0e0f0e0e000f0e0f000f0800000)
    (.entry 0xfffff8a8fe00e000fce0f00000000000))
    (.entry 0xfff0ffe0fe00e000fce0f000f0008000)) (.branch (.branch
    (.entry 0xff00ff00f000c000fe00f000f0008000)
    (.entry 0xffffffc8fce80000eee0000000000000))
    (.entry 0xffff0000fca80000fce00000f0800000)))) (.branch (.branch (.branch (.branch
    (.entry 0xf0f0f0e0f0e0a000f0c0f000f0808000)
    (.entry 0xffff0000fee80000fea00000f0800000)) (.branch
    (.entry 0xfff0ffe0fe00a000fce08000f0008000)
    (.entry 0xffffffe8fee800000000000000000000))) (.branch (.branch
    (.entry 0xfef0f0e0fee0c000fee0f00080808000)
    (.entry 0xffffffa8fee8e0000000000000000000))
    (.entry 0xffff0000fac80000fee00000f0800000))) (.branch (.branch (.branch
    (.entry 0xfef0f000fee0a000fea0f00080808000)
    (.entry 0xfffff8e8fe00e000fae0f00000000000))
    (.entry 0xfff8ffc8fce80000eee0000000000000)) (.branch (.branch
    (.entry 0xff00ff00fe00e000fa008000f0008000)
    (.entry 0xffffffe0eee8e000eee0000000000000))
    (.entry 0xffff0000fce80000fae00000f0800000)))))) (.branch (.branch (.branch (.branch (.branch (.branch
    (.entry 0xf0e0f0e0f0e0e000f0e0f000f0800000)
    (.entry 0xffff0000fea80000fce00000f0800000)) (.branch
    (.entry 0xfff0ffe0f000a000fae08000f0008000)
    (.entry 0xffffffe800000000fe00f00000000000))) (.branch (.branch
    (.entry 0xfef0f000fee0e000fea0f00080808000)
    (.entry 0xffffffa8eee8e0000000000000000000))
    (.entry 0xfff8ffe8fee80000eee0000000000000))) (.branch (.branch (.branch
    (.entry 0xf0f0f0e0f0e0e000f0c0f00080808000)
    (.entry 0xfffff8a800000000fee0f00000000000))
    (.entry 0xfff0ffe0fe00e000fae0f00000000000)) (.branch (.branch
    (.entry 0xff00ff00f000a000fc00f000f0008000)
    (.entry 0xffffffc8fae80000eee0000000000000))
    (.entry 0xffff0000fca80000fac00000f0800000)))) (.branch (.branch (.branch (.branch
    (.entry 0xf0f0f0e0f000e000f0e0f000f0008000)
    (.entry 0xffff0000fee80000fae00000f0800000)) (.branch
    (.entry 0xfff0ffe0f000e000fee08000f0008000)
    (.entry 0xffffffe8fe00e000fc00f00000000000))) (.branch (.branch
    (.entry 0xfef0f0e0fee0c000fea0f00080808000)
    (.entry 0xffffffa8fe00e000fe00f00000000000))
    (.entry 0xffff0000fac80000fcc00000f0800000))) (.branch (.branch (.branch
    (.entry 0xfef0e0e0fe00e000fee08000f0008000)
    (.entry 0xfffff8e800000000fae0f00000000000))
    (.entry 0xfff8ffa8fee8e000eee0000000000000)) (.branch (.branch
    (.entry 0xff00ff00fe00c000fc008000f0008000)
    (.entry 0xffffffc8fee80000eee0000000000000))
    (.entry 0xffff0000fcc80000fee00000f0800000))))) (.branch (.branch (.branch (.branch (.branch
    (.entry 0xf0f0f000f0e0c000f0a0f000f0808000)
    (.entry 0xffff0000fec80000fcc00000f0800000)) (.branch
    (.entry 0xfff0ffe0f000c000fce08000f0008000)
    (.entry 0xffffffe8fce800000000000000000000))) (.branch (.branch
    (.entry 0xfef0f0e0fe00e000fee0f00000000000)
    (.entry 0xffffffa8fce8e0000000000000000000))
    (.entry 0xffff0000faa80000fce00000f0800000))) (.branch (.branch (.branch
    (.entry 0xfe00f000fe00e000fe00f000f0008000)
    (.entry 0xfffff8c800000000fce0f00000000000))
    (.entry 0xfff8ffa8fae80000eee0000000000000)) (.branch (.branch
    (.entry 0xff00ff00fe00a000fa008000f0008000)
    (.entry 0xffffffc8fe00e000eee0000000000000))
    (.entry 0xffff0000fcc80000faa00000f0800000)))) (.branch (.branch (.branch (.branch
    (.entry 0xf0f0f0e0f0e0c000f0a0f000f0808000)
    (.entry 0xffffe8e8fae8e000eee0000000000000))
    (.entry 0xfff0ffe0fe00c000fae08000f0008000)) (.branch (.branch
    (.entry 0xfef0f0e0fee0e000fea0f000f0808000)
    (.entry 0xffffffc800000000fae0f00000000000))
    (.entry 0xffff0000fae80000fae00000f0800000))) (.branch (.branch (.branch
    (.entry 0xfef0f000fee0a000fee0f00080808000)
    (.entry 0xfffff8e8fe00e000fee0f00000000000))
    (.entry 0xfff8ffc8fee8e0000000000000000000)) (.branch (.branch
    (.entry 0xff00ff00fe00e000fc00f00000000000)
    (.entry 0xffffffe0fce8e000eee0000000000000))
    (.entry 0xffff0000fce80000fea00000f0800000)))))))))

end D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation
