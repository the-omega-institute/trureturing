# Binary conjugate projection

## Abstract

A rank-one binary quadratic operator determines the conjugate projection and sandwich rank.

Let V be any finite-dimensional vector space over GF(2), H and D endomorphisms of V, and B an invertible linear map of V. Products of endomorphisms denote composition, with the rightmost map applied first. Set F=H^2+H+I and write rank for the GF(2)-dimension of the image. Assume rank(F)=1, FD=0, DBF=0, and rank(D)=dim(V)-1.

**Theorem 1.1 (The forced projection and rank obstruction).**

$$(\operatorname{rank}(F)=1\land FD=0\land DBF=0\land \operatorname{rank}(D)=\operatorname{dim}(V)-1)\Rightarrow (F^{2}=F\land \operatorname{ker}(F)=\operatorname{im}(D)\land \operatorname{im}(F)=\operatorname{ker}(DB)\land \operatorname{rank}(DBD)=\operatorname{rank}(D))$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/Galois/BinaryConjugateProjection.conjugate_projection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

H commutes with F, so H preserves the one-dimensional image of F. On any nonzero vector spanning that image, H is multiplication by a scalar c in GF(2). Thus c is 0 or 1 and c^2+c+1=1; F fixes the image and is idempotent.

FD=0 puts image(D) inside kernel(F). Rank-nullity and the two rank assumptions make their dimensions equal, proving kernel(F)=image(D). Because B is invertible, DB has the same image and rank as D. The relation DBF=0 and rank-nullity then give image(F)=kernel(DB). If DBDx=0, Dx lies both in image(F) and kernel(F). Idempotence forces Dx=0. The converse is immediate, so DBD and D have equal kernels and, by rank-nullity, equal ranks.

For the trace comparison in the invertible-difference branch of the Castello et al. arXiv:2501.03802v1 section 9(2) six-term-support problem, take V=GF(2^17) as a binary vector space, write P=A+omega B, Q=C+omega D, and H=B^(-1)A. Once scalar descent and the split-operator dimension argument supply rank(H^2+H+I)=1 and rank(D)=16, the identities PQ=QP=0 yield FD=DBF=0 by coefficient comparison. The theorem then forces rank(DBD)=16. The exact kernel and image conclusions identify the projection onto B^(-1)(kernel(D)) along image(D). This is a conditional linear-algebra obstruction; scalar descent, the rank premises, the Ore coefficient formulas, finite-field encodings and exclusion of particular coefficient fibres require their own evidence. The external open problem is not settled by this theorem.

## References

- Truth anchor: `D5/S3/Factorization/Galois/BinaryConjugateProjection.conjugate_projection`
