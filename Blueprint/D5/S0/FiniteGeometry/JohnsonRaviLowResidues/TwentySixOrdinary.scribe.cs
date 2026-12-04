using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviLowResidues;

internal sealed class JohnsonRaviLowResiduesTwentySixOrdinaryDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixOrdinary";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ordinary and horizontal wrapped edits.",
        H("Ordinary and horizontal wrapped edits"),
        Blocks(
            Claim("ordinary26_loss", "Edits with size difference 26",
                "For the stated fiber bounds over an 81-point subspace and the cap-25 charge bound, a pair of edits of total size at most 100 and size difference 26 contributes total loss at least 26(|L| − 26) when |L| is at least 28 and every shift in L has loss at most 25 on the smaller edit. The subspace cardinality forces the ambient dimension to be at least four."),
            Claim("wrapped26_horizontal_loss", "A horizontal loss estimate for the larger wrapped edit",
                "For at least 28 shifts in an 81-point subspace, the larger edit alone contributes at least 26(|L| − 26) + 2 if its size lies between 55 and 77 and each subspace fiber has at most 40 points."))));

    private static DocumentBlock.Describe Claim(string declaration, string title, string paragraph) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-low-residues-distance26-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(paragraph))), DescribeRole.Theorem);
}
