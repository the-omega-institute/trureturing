using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class SikoraCollapseTransferDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/SikoraCollapseTransfer.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Algebra/sikora2026alon");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A bounded coefficient at the chromatic cap exists on the vertex side exactly when one exists on the part side.",
        H("Finite-grid transfer for multipartite coefficients"),
        Blocks(
            Describe.Lean(DescribeId.Create("exists-coeff-at-cap-iff"),
                DeclarationHandle.Create(Prefix + "exists_coeff_at_cap_iff"),
                H("Transfer at the chromatic cap"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For positive part sizes, the complete multipartite graph polynomial has a nonzero coefficient " +
                    "with every exponent at most the number of parts minus one exactly when the collapsed polynomial " +
                    "does. The collapsed pair exponent for part sizes m and n is (m − 1)(n − 1) + 1."))),
                DescribeRole.Theorem))));
}
