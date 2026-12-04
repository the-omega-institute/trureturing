using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviLowResidues;

internal sealed class JohnsonRaviLowResiduesTwentySixMixedAtFortyDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedAtForty";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Coverage of the mixed-section check at index forty.",
        H("Coverage of the mixed-section check at index forty"),
        Blocks(
            Claim("checked_40", "All index-40 occupancies pass",
                "The proof filters the index-40 list by the preliminary occupancy test and covers the remaining occupancies with the checked blocks. The filter soundness theorem restores the full list."))));

    private static DocumentBlock.Describe Claim(string declaration, string title, string paragraph) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-low-residues-distance26-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(paragraph))), DescribeRole.Theorem);
}
