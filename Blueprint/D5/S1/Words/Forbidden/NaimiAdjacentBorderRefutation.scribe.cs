using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.Forbidden;

internal sealed class NaimiAdjacentBorderRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/Forbidden/NaimiAdjacentBorderRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Rewriting/naimi2026swapping");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One four-pattern cycle refutes both proposed sufficient conditions.",
        H("Two insufficient border conditions"),
        Blocks(
            Describe.Lean(DescribeId.Create("naimi-two-proposals"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("Proposed sufficient conditions"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Section 8 asks about two universal criteria for "
                    + "cycling occurrences of distinct patterns of the same positive length. "
                    + "The first requires each adjacent pair to be compatible in both "
                    + "directions. The second requires equal self-border sets and a "
                    + "common directed border set along the forward edges."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("naimi-two-proposals-refuted"),
                DeclarationHandle.Create(Prefix + "result"),
                H("A conflict at one shared coordinate"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Use the cycle 01, 34, 12, 56 on the alphabet "
                        + "0 through 6. Each self-border set is {0, 2}, and every "
                        + "adjacent directed border set is {0} in either direction, "
                        + "including the closing edge.")),
                    Paragraph(Text("The exact record of 012 is 01 at start 0 and "
                        + "12 at start 1. The required 34 at start 0 and 56 at start 1 "
                        + "force 4 and 5 at the same output coordinate 1. Thus both "
                        + "universal criteria fail on this cycle."))),
                DescribeRole.Theorem))));
}
