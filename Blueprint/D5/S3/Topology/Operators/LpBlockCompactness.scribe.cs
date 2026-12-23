using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Operators;

internal sealed class LpBlockCompactnessDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Compact block operators on arbitrary lp sums are characterized by compact blocks and cofinite norm decay.",
        H("Compact block operators on arbitrary lp sums"),
        Blocks(
            Describe.Lean(DescribeId.Create("compact-block-criterion"),
                DeclarationHandle.Create("D5/S3/Topology/Operators/LpBlockCompactness.isCompactOperator_mapCLM_iff"),
                H("Compactness and cofinite decay"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Topology/dingfangtang2026homogeneous")),
                Blocks(
                    Paragraph(Text("Let I be an arbitrary type, k an RCLike field, and E and F families of normed additive groups and normed k-spaces over I. The universes of I, k, the E fibers and the F fibers are independent. Assume every F fiber is complete. For every extended nonnegative real p with 1 ≤ p, every family T_i:E_i→L[k]F_i, and every real K with 0 ≤ K and norm(T_i) ≤ K for all i, let S=lp.mapCLM p T hK hTK. Then S is a compact operator if and only if every T_i is compact and the real function i↦norm(T_i) tends to zero along the cofinite filter on I.")),
                    Paragraph(Text("To obtain each compact block from S, compose the single-coordinate embedding, S, and coordinate evaluation. For norm decay, fix ε>0 and consider indices with block norm at least ε. Choose unit vectors whose block images have norm greater than ε/2. The assembled images lie in one compact set and any two distinct such images have distance greater than ε/2, as seen in one coordinate. A finite cover by balls of radius ε/4 assigns distinct centers to these images, so there are only finitely many such indices.")),
                    Paragraph(Text("Conversely, truncate to a finite set of coordinates. Each truncation is a finite sum of compact block maps composed with continuous coordinate embeddings and evaluations, hence is compact. Outside a sufficiently large finite set, every block norm is at most ε/2. The existing mapCLM norm estimate bounds the norm of the truncation error by ε/2. The finite truncations therefore converge to S in operator norm, and completeness of the target lp space permits the compact-operator norm-limit theorem.")),
                    Paragraph(Text("This covers p=1 and p=infinity without any summation expansion of an arbitrary infinity-norm vector. It includes empty and finite I, zero fibers and zero blocks, and compact blocks with infinite-dimensional ranges. No completeness of E, countability, nonempty-index, finite-rank or finite-dimensional hypothesis is imposed. Finite coordinate support is used only to form a finite sum of compact maps."))),
                DescribeRole.Theorem),
            Paragraph(Text("Ding, Fang and Tang, Lemma 2.4, uses finite-dimensional orthogonal Hilbert blocks with polynomially decaying norms. The theorem here supplies its compactness step after an exact correspondence with the relevant Hilbert sum has been established. The Hilbert-sum correspondence, singular-value counting, weak Schatten bound and full Arveson–Douglas theorem are outside this result. The arbitrary-index, vector-valued iff is a general compact-operator criterion; no literature novelty is claimed.")))));
}
