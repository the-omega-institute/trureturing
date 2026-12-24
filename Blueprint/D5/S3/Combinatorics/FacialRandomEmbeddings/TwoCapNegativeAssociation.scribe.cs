using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;

internal sealed class TwoCapNegativeAssociationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Singleton-complement reduction for the two-cap count law",
        H("Singleton-complement reduction for the two-cap count law"), Blocks(
            Describe.Lean(DescribeId.Create("diamond-cap-two-joint-singleton-hit"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapNegativeAssociation.joint_equals_single_hits"),
                H("Two disjoint increasing events can occur jointly only through singleton hits"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use disjoint blocks and monotone events depending on their own block, neither allowing the empty configuration. On support of at most two caps, a joint hit consists of precisely one cap in each block."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-cap-two-weighted-event-lift"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapNegativeAssociation.cap_two_event_lift"),
                H("Disjoint OR inequalities lift to arbitrary increasing block events"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For nonnegative configuration weights supported on at most two caps, assume the singleton-hit product inequality for the same weights. Summing the joint equality and using monotonicity then gives the event inequality; probability weights are normalized."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-cap-two-singleton-complement-sign"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapNegativeAssociation.all_disjoint_or_iff_singleton"),
                H("One singleton-complement sign controls all exchangeable disjoint block OR tests"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For m ≥ 2, q ≥ 0 and (m−1)q ≤ p, the other block can grow to the complement and full-partition comparison is ordered by the block-size product."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-cap-two-singleton-moment-score"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapNegativeAssociation.normalized_singleton_sign"),
                H("The singleton-complement sign is an exact moment expression"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With the stated nonzero normalizer, the exchangeable capped count law has the indicated normalized singleton-complement sign."))), DescribeRole.Theorem))));
}
