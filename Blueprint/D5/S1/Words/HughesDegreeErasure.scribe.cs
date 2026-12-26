using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words;

internal sealed class HughesDegreeErasureDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/HughesDegreeErasure.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Words/hughes2026a27755");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite binary language erases degree two even though every word pair has degrees one through three.",
        H("A gap in minimum insertion degrees"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("hughes-degree-erasure-claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("A consequence of the degree No-Gap conjecture"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "In Sections 2 and 11 of Hughes, stage k inserts k successive pieces of a "
                    + "source word among k+1 successive pieces of a host word. Pieces may be empty. "
                    + "A word has the least positive degree of any representation, over all hosts. "
                    + "Fix the source aaa over the alphabet a, b. Suppose the host language B "
                    + "is finite and every individual host with aaa has spectrum {1,2,3}. "
                    + "The claim says that if stages one and two coincide then stage three "
                    + "is contained in stage two. This would follow from Conjecture 1."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("hughes-degree-erasure-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Competing hosts erase the intermediate degree"),
                StatementSource.FromAuthor(F.Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Write (x,y,z) for three runs of a separated by two single b letters, "
                        + "allowing zero lengths. Use all triples of sum 15 having a coordinate "
                        + "above 6, together with (5,5,5). Each individual host has degrees "
                        + "one through three by HughesUnaryInsertion.inserted_spectrum. "
                        + "A source mask with at most k runs gives k insertion pieces by "
                        + "padding with empty pairs. In reverse, each pair introduces at most "
                        + "one new source run.")),
                    Paragraph(Text(
                        "Every output has sum 18. The center (6,6,6) can only come from (5,5,5), "
                        + "with one insertion in each gap. Any other output has a coordinate "
                        + "above 6. If that coordinate is at least 10, subtract 3 there. "
                        + "Otherwise the other two coordinates sum to at least 9, so subtract "
                        + "3 from one of them. In each case a retained host gives a one-piece "
                        + "representation. Thus the language spectrum is exactly {1,3}. "
                        + "This answers the finite representation-erasure question in Section 11. "
                        + "It leaves the two-singleton conjecture separate."))),
                DescribeRole.Theorem))));
}
