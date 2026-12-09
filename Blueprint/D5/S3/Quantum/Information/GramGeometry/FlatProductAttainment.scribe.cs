using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class FlatProductAttainmentDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Operations on raw matrices with flat real product statistics.",
        H("Direct sums and relabeling of flat product matrices"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("sum-attainment"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Information/GramGeometry/FlatProductAttainment.sum_attainment"),
                H("Joining disjoint right-coordinate blocks preserves flatness"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Take two positive semidefinite matrices with a common left coordinate set " +
                    "and two right coordinate sets. Each has product quadratic value equal to " +
                    "the product of the squared norms. Form the block diagonal matrix on " +
                    "the disjoint sum of the right coordinate sets. The product value splits " +
                    "into the two block values. The squared trace and rank each add."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("reindex-attainment"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Information/GramGeometry/FlatProductAttainment.reindex_attainment"),
                H("Relabeling right coordinates preserves the three matrix properties"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Take an equivalence between right coordinate sets and use it to relabel " +
                    "both right indices of the raw product matrix. Positive semidefiniteness " +
                    "and the product quadratic law are preserved. The squared trace and rank " +
                    "are equal to those of the original matrix."))),
                DescribeRole.Theorem)),
        []));
}
