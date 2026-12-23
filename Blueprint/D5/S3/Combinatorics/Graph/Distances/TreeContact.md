# Distances along a tree path

## Abstract

The unique path from a vertex to a spine meets it first at a contact vertex. Distances to other spine vertices then add along the spine.

**Theorem 1.1 (First contact with the spine).**

$$\exists i\in \operatorname{Fin}(\operatorname{length}(p)+1),\exists k\in \mathbb{N},k\le \operatorname{length}(q)\land q(k)=p(i)\land (\forall l<k,\neg (q(l)\in \operatorname{support}(p)))\land (\forall j\in \operatorname{Fin}(\operatorname{length}(p)+1),\operatorname{dist}(x,p(j))=\operatorname{dist}(x,p(i))+\operatorname{natDist}(i,j))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/TreeContact.exists_first_contact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Darja Rupnik Poklukar (2026). *Extremal Trees for Degree-Eccentricity Indices*. DOI: [10.48550/arXiv.2612.16448](https://doi.org/10.48550/arXiv.2612.16448). URL: <https://arxiv.org/abs/2612.16448v1>.

*Commentary.*

Let T be a tree on any carrier V, p a simple path from a to b, x any vertex, and q the unique tree path from x to a. The expression p(i) denotes the vertex at position i, and natDist is the absolute natural distance between positions. The path to a spine endpoint first meets the given path at a uniquely positioned vertex. The theorem supplies a contact and the distance formula at every position.

**Theorem 1.2 (Eccentricity from a diametral pair).**

$$\operatorname{ecc}(T,v)=\operatorname{max}(\operatorname{edist}(T,v,a),\operatorname{edist}(T,v,b))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/TreeContact.eccent_eq_max_edist_of_diametral` (`✓ std3`). ∎

*Citation.* Darja Rupnik Poklukar (2026). *Extremal Trees for Degree-Eccentricity Indices*. DOI: [10.48550/arXiv.2612.16448](https://doi.org/10.48550/arXiv.2612.16448). URL: <https://arxiv.org/abs/2612.16448v1>.

*Commentary.*

Let T be a tree on a finite carrier and let a and b be vertices whose distance equals the diameter. The identity holds for every vertex v. The distances and eccentricity in the equation are extended natural numbers. Lemma 2.1 gives the maximum-distance identity.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/TreeContact.eccent_eq_max_edist_of_diametral`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/TreeContact.exists_first_contact`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/TreeTransmission](TreeTransmission.md)
