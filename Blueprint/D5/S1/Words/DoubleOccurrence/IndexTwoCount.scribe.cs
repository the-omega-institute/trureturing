using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.DoubleOccurrence;

internal sealed class IndexTwoCountDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/DoubleOccurrence/IndexTwoCount.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The index-two count of leximin double occurrence words is the cubic of Conjecture 6.1.",
        H("Conjecture 6.1 from Pattern Recurrence Indices of Double Occurrence Words"),
        Blocks(
            Describe.Lean(DescribeId.Create("the-number-of-leximin-words-of-index-two"),
                DeclarationHandle.Create(Prefix + "conjecture_6_1"), H("The number of leximin words of index two"),
                StatementSource.FromAuthor(CountFormula()), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/cohenriderriehlwanghu2026patternrecurrence")),
                Blocks(SourceClaim(), Paragraph(Text("The subtype counts length twice n, and every occurring letter has multiplicity two, so size is n. Its leximin condition counts one word in each class under relabeling. The two-step reduction condition excludes a one-step reduction. The polynomial numerator is nonnegative and divisible by three on the stated range."))), DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("cohen-rider-riehl-wang-hu-2026-index-two"), ResolutionKind.Proved)))));

    private static Formula CountFormula()
    {
        var n = FormulaDsl.Id("n");
        var a = new Formula.Subscript(FormulaDsl.Id("a"), Seq(n, Comma, D(2)));
        var numerator = Seq(D(7), Sp, new Formula.Power(n, D(3)), Sp, Minus, Sp,
            D(1, 8), Sp, new Formula.Power(n, D(2)), Sp, Minus, Sp, D(7), Sp, n,
            Sp, Plus, Sp, D(3, 0));
        return Disp(Seq(Forall, Sp, n, Colon, Sp, Seq(Mathbb, Grp(FormulaDsl.Id("N"))),
            Comma, Sp, n, Sp, Geq, Sp, D(3), Sp, Implies, Sp,
            Equal(a, new Formula.Fraction(numerator, D(3)))));
    }

    private static DocumentBlock SourceClaim()
    {
        var n = FormulaDsl.Id("n");
        var rhs = Seq(new Formula.Fraction(D(7), D(3)), Sp, new Formula.Power(n, D(3)),
            Sp, Minus, Sp, D(6), Sp, new Formula.Power(n, D(2)),
            Sp, Minus, Sp, new Formula.Fraction(D(7), D(3)), Sp, n, Sp, Plus, Sp, D(1, 0));
        return Paragraph(Text("“For every integer "), Math(Seq(n, Sp, Geq, Sp, D(3))),
            Text(", the number of leximin DOWs of size "), Math(n),
            Text(" with pattern recurrence index two is "),
            Math(Equal(new Formula.Subscript(FormulaDsl.Id("a"), Seq(n, Comma, D(2))), rhs)),
            Text(".” (Section 6, Conjecture 6.1, equation (2).)"));
    }
}
