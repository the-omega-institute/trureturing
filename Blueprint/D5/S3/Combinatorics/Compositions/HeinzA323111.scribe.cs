using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Compositions;

internal sealed class HeinzA323111Document : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Compositions/HeinzA323111.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Combinatorics/heinz2019a323111");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The half-total range asymptotic for ordered compositions.",
        H("Compositions with half-total range"),
        Blocks(
            Describe.Lean(DescribeId.Create("heinz-a323111-count"),
                DeclarationHandle.Create(Owner + "count"),
                H("The range count"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The sequence counts ordered lists of positive integers with sum 2n "
                    + "whose largest and smallest parts differ by n. Both extrema must occur. "
                    + "The count is zero at n = 0."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("heinz-a323111-result"),
                DeclarationHandle.Create(Owner + "result"),
                H("The normalized count tends to one"),
                StatementSource.FromAuthor(LimitFormula()),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The real ratio 8a(n)/(n·2ⁿ) tends to 1 as n tends to infinity.")),
                    Paragraph(Text("A largest part in a counted composition exceeds n and is unique. "
                        + "Subtract n from that part and mark its position. The result is a composition "
                        + "of n with a marked smallest part that also occurs elsewhere. Adding n at the "
                        + "marked position inverts the construction.")),
                    Paragraph(Text("Splitting at a marked 1 gives a pair of unrestricted compositions. "
                        + "For n at least 2 the number of such marks is (n+2)·2ⁿ/8. Subtract the marks at "
                        + "a unique 1 and add the marks at repeated minima greater than 1. In the first "
                        + "case, deleting the 1 leaves a composition with parts at least 2 and a recorded "
                        + "insertion position. In the second case, keep the composition and the mark.")),
                    Paragraph(Text("The counts of compositions with parts at least 2 satisfy the Fibonacci "
                        + "recurrence by splitting at the first part. They are bounded by (7/4)ⁿ. Each "
                        + "correction count is between zero and n·(7/4)ⁿ. The normalized error is at most "
                        + "2/n + 8·(7/8)ⁿ for n at least 2."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("oeis-a323111-half-total-composition-range"), ResolutionKind.Proved)))));

    private static Formula LimitFormula()
    {
        var n = F.Id("n");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var reals = Seq(Mathbb, Grp(F.Id("R")));
        var numerator = Multiply(D(8), Cast(Call("count", n), reals));
        var denominator = Multiply(Cast(n, reals), new Formula.Power(D(2), n));
        var sequence = Seq(Open, F.Id("fun"), Sp, Cast(n, naturals), Sp, Mapsto, Sp,
            new Formula.Fraction(numerator, denominator), Close);
        return Disp(Call("Tendsto", sequence, F.Id("atTop"), Call("nhds", D(1))));
    }

    private static Formula Cast(Formula term, Formula type) => Seq(Open, term, Colon, Sp, type, Close);
    private static Formula Multiply(Formula a, Formula b) =>
        new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);
}
