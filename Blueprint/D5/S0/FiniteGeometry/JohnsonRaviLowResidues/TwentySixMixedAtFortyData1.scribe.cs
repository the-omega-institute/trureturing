using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviLowResidues;

internal sealed class JohnsonRaviLowResiduesTwentySixMixedAtFortyData1Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedAtFortyData1";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Explicit records for the mixed-section check at forty.",
        H("Explicit records for the mixed-section check at forty"),
        Blocks(
            Claim("checked_40_16_16", "Occupancy (41, 16, 16)",
                "The stored requirements and masked records replay the mixed-section check for this occupancy."),
            Claim("checked_40_16_17", "Occupancy (41, 16, 17)",
                "The stored requirements and masked records replay the mixed-section check for this occupancy."),
            Claim("checked_40_16_18", "Occupancy (41, 16, 18)",
                "The stored requirements and masked records replay the mixed-section check for this occupancy."),
            Claim("checked_40_16_19", "Occupancy (41, 16, 19)",
                "The stored requirements and masked records replay the mixed-section check for this occupancy."))));

    private static DocumentBlock.Describe Claim(string declaration, string title, string paragraph) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-low-residues-distance26-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(paragraph))), DescribeRole.Theorem);
}
