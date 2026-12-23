using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviLowResidues;

internal sealed class JohnsonRaviLowResiduesTwentySixLossDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixLoss";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Total loss over low shifts at distance twenty-six.",
        H("Total loss over low shifts at distance twenty-six"),
        Blocks(
            Claim("low_loss26", "All low shifts pay the total loss bound",
                "Let L contain at least 28 shifts, each with loss at most 25 on B, and suppose |B| has residue 26 or 55 modulo 81. The sum of the losses over L is at least 26(|L| − 26). A minimum-total-loss independent four-tuple determines the majority round. The proof uses stability and bounds the two edits by the ordinary and wrapped estimates."))));

    private static DocumentBlock.Describe Claim(string declaration, string title, string paragraph) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-low-residues-distance26-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(paragraph))), DescribeRole.Theorem);
}
