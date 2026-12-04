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
                "Assume the cap-25 charge bound and an 81-point subspace over which each fiber of the larger edit has at most 40 points. A pair of edits of total size at most 100 and size difference 26 contributes total loss at least 26(|L| − 26) when |L| is at least 28 and every shift in L has loss at most 25 on the smaller edit. The size bounds give at most 37 points in the smaller edit, so each of its fibers also has at most 37 points. The subspace cardinality forces the ambient dimension to be at least four."),
            Claim("wrapped26_horizontal_loss", "A horizontal loss estimate for the larger wrapped edit",
                "For at least 28 shifts in an 81-point subspace, the larger edit alone contributes at least 26(|L| − 26) + 12 if its size lies between 55 and 77 and each subspace fiber has at most 40 points. Each fiber of size z contributes min(z, 27) to the clipped mass. The inequality 27z ≤ 40 min(z, 27) bounds the total clipped mass below by the ceiling of 27 times the edit size divided by 40."))));

    private static DocumentBlock.Describe Claim(string declaration, string title, string paragraph) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-low-residues-distance26-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(paragraph))), DescribeRole.Theorem);
}
