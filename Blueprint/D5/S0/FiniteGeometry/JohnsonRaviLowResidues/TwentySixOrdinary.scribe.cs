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
                "For at least 28 shifts in an 81-point subspace, the larger edit alone contributes at least 68 + 42(|L| − 28) if its size lies between 55 and 80 and each subspace fiber has at most 40 points. Let m be the sum of min(z, 27) over fiber sizes z and let k count the fibers of size greater than 27. The cap gives |X| ≤ m + 13k and 27k ≤ m, which force m ≥ 42 when |X| ≥ 55. The deficit at every size from 55 through 80 is at least 26, so the horizontal deficit estimate gives 26 + 42(|L| − 27) = 68 + 42(|L| − 28). In particular this implies the required loss 26(|L| − 26) on the wrapped branch."))));

    private static DocumentBlock.Describe Claim(string declaration, string title, string paragraph) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-low-residues-distance26-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(paragraph))), DescribeRole.Theorem);
}
