using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviLowResidues;

internal sealed class JohnsonRaviLowResiduesTwentySixMixedAtFortyData2Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedAtFortyData2";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Explicit records for the mixed-section check at forty.",
        H("Explicit records for the mixed-section check at forty"),
        Blocks(
            Claim("checked_40_16_20", "Occupancy (41, 16, 20)",
                "The stored requirements and masked records replay the mixed-section check for this occupancy."),
            Claim("checked_40_17_17", "Occupancy (41, 17, 17)",
                "The stored requirements and masked records replay the mixed-section check for this occupancy."),
            Claim("checked_40_17_18", "Occupancy (41, 17, 18)",
                "The stored requirements and masked records replay the mixed-section check for this occupancy."),
            Claim("checked_40_17_19", "Occupancy (41, 17, 19)",
                "The stored requirements and masked records replay the mixed-section check for this occupancy."),
            Claim("checked_40_17_20", "Occupancy (41, 17, 20)",
                "The stored requirements and masked records replay the mixed-section check for this occupancy."))));

    private static DocumentBlock.Describe Claim(string declaration, string title, string paragraph) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-low-residues-distance26-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(paragraph))), DescribeRole.Theorem);
}
