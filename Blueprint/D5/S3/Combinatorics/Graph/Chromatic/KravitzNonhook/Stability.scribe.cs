using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chromatic.KravitzNonhook;

internal sealed class StabilityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Stability";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/kravitz2026epositive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Stability of the chromatic Schur coefficient",
        H("Stability of the chromatic Schur coefficient"),
        Blocks(
            Describe.Lean(DescribeId.Create("pad-zeros"),
                DeclarationHandle.Create(Owner + ".padZeros"),
                H("Padded index"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Append the given number of zero entries to the original tuple."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("schur-coefficient-chromatic-pad-zeros"),
                DeclarationHandle.Create(Owner + ".schurCoefficient_chromatic_padZeros"),
                H("Zero-padding the Schur index"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every finite simple graph, natural tuple λ and number of extra colors, the alternant readout at λ padded with one zero per extra color equals the readout for the original palette at λ. Setting the last variable to zero discards colorings that use that color. The specialized Vandermonde is the previous one multiplied by the product of the earlier variables, which cancels the staircase shift in the target exponent."))),
                DescribeRole.Theorem))));
}
