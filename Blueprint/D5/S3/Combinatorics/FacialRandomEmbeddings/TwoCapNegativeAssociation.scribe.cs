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
                Blocks(Paragraph(Text("With at most two caps, each of two disjoint nonempty restrictions has cardinality one. Internally enabled pairs can increase marginals, not joint mass."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-cap-two-weighted-event-lift"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapNegativeAssociation.cap_two_event_lift"),
                H("Disjoint OR inequalities lift to arbitrary increasing block events"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact joint event equality is summed against arbitrary nonnegative configuration weights."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-cap-two-singleton-complement-sign"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapNegativeAssociation.all_disjoint_or_iff_singleton"),
                H("One singleton-complement sign controls all exchangeable disjoint block OR tests"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The other block can grow to the complement, and the full-partition comparison is ordered by its block-size product."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-cap-two-singleton-moment-score"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapNegativeAssociation.normalized_singleton_sign"),
                H("The singleton-complement sign is an exact moment expression"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The scope is the exchangeable capped law, not the unrestricted signed random embedding sampler."))), DescribeRole.Theorem))));
}
