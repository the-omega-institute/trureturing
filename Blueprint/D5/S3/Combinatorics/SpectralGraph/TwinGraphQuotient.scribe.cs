using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph;

internal sealed class TwinGraphQuotientDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Separation of the root-pair eigenvalue",
        H("Separation of the root-pair eigenvalue"),
        Blocks(Describe.Lean(
            DescribeId.Create("root-pair-quotient-exclusion"),
            DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/TwinGraphQuotient.rootPair_not_mem_quotient_spectrum"),
            H("Separation of the root-pair eigenvalue"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "Equal coordinates on the two copies of each base vertex give an invariant subspace. "
                + "In pair-value coordinates the Laplacian on this subspace is represented by the "
                + "quotient matrix. At the root-pair eigenvalue the integer characteristic determinant "
                + "has residue two modulo four. The real quotient therefore has no eigenvalue at that "
                + "label."))),
            DescribeRole.Theorem))));
}
