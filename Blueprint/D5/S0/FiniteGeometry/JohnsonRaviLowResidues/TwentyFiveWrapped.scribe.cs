using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviLowResidues;

internal sealed class JohnsonRaviLowResiduesTwentyFiveWrappedDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveWrapped";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Threshold rank and cross-fiber overlap bound the ordered triples of both signs of edits.",
        H("The transverse wrapped majority-edit bound"),
        Blocks(
            Claim("wrapped_transverse25", "Joint loss for wrapped edits with a transverse shift",
                "Let L contain at least 27 shifts, each of loss at most 24 on B, and let f be a minimum-total-loss independent family of four shifts in L. Use its maximum direction loss as the cap. Let C be the majority rounding in cosets of the span of f and assume every shift in L preserves C. If L has a shift outside that span and the two edit sizes are |X| = 56 + |Y|, their combined loss over L is at least 25(|L| − 25).",
                "The majority edit budget and the cap-dependent charges restrict the two sorted positive fiber lists. The horizontal overlaps satisfy the rank bound for every pair of prefixes. The transverse overlaps satisfy both the per-shift bound from the top occupancies and the cross-fiber ordered-pair bound. These estimates give the partition overlap inequality its inputs."))));

    private static DocumentBlock.Describe Claim(string declaration, string title, params string[] paragraphs) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-low-residues-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(System.Array.ConvertAll(paragraphs, paragraph => Paragraph(Text(paragraph)))),
            DescribeRole.Theorem);
}
