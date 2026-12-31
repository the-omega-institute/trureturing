using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.HigherUnbiased;

internal sealed class BinarySpreadAnchorDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/HigherUnbiased/BinarySpreadAnchor.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Binary perfect-match conflicts reduce exactly to Boolean pair clauses",
        H("Binary perfect-match conflicts reduce exactly to Boolean pair clauses"),
        Blocks(
            Paragraph(Text("The characteristic-two elliptic-spread extension criterion uses actual quotient-direction pair matchings. When q is two, anchoring one of three directions leaves exactly two at every other member. This native module checks the arbitrary-index exact reduction and reconstruction, conditional on the inverse perfect-match maps supplied by the separate geometric proof. It does not claim a native SCC decision theorem or the arbitrary-field holonomy count.")),
            Describe.Lean(DescribeId.Create("decode-avoids"), DeclarationHandle.Create(Module + "decode_avoids"),
                H("The two residual choices exclude the anchor conflict"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Decode selects one of the two unexcluded directions."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("decode-complete"), DeclarationHandle.Create(Module + "decode_complete"),
                H("Every residual direction has a Boolean encoding"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exhaust the two possible residual directions."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("decode-injective"), DeclarationHandle.Create(Module + "decode_injective"),
                H("Boolean encodings are unique"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two residual choices are distinct."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("clauses-iff-pairwise"), DeclarationHandle.Create(Module + "clauses_iff_pairwise"),
                H("Boolean clauses characterize every forbidden residual pair"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A clause is violated precisely when both chosen residual directions conflict."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("anchor-clauses-iff-proper"), DeclarationHandle.Create(Module + "anchor_clauses_iff_proper"),
                H("Anchor-compatible full assignment iff residual clauses"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("All anchor edges are handled by exclusion and inverse consistency."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("proper-iff-anchor-boolean"), DeclarationHandle.Create(Module + "proper_iff_anchor_boolean"),
                H("Exact existence equivalence and reconstruction"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A full compatible assignment exists exactly when one anchor color admits a Boolean solution."))), DescribeRole.Theorem)
        )));
}
