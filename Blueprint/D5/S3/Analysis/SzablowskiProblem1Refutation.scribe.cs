using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis;

internal sealed class SzablowskiProblem1RefutationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Analysis/SzablowskiProblem1Refutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/szablowski2012peculiar");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An admissible Askey–Wilson generating series has no polynomial first Jackson quotient.",
        H("Refutation of Szabłowski’s Problem 1"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("szablowski-problem-1"),
                DeclarationHandle.Create(Owner + "claim"),
                H("The polynomial family in Problem 1"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "Section 3, Problem 1 asks for a polynomial family in x satisfying a three-term recurrence "
                        + "and the Jackson derivative identity at every order. Use the real interval [−1, 1], "
                        + "the generating-series range |t| < 1, the q-Pochhammer factors and the normalization of (1.6). "
                        + "The identity is asserted wherever its series and coefficient divisions are defined. "
                        + "At zero the iterate uses the power-series value supplied by Remark 3."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("szablowski-witness-series-value"),
                DeclarationHandle.Create(Owner + "witness_generating_half"),
                H("Generating value for the order-one witness"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "The recurrence uses the printed coefficient dₙ in (1.5) away from (n, q) = (0, 0). "
                        + "At n = 0 and q ≠ 0, the factor q⁻¹(1 − 1 − q) equals −1, so d₀ is a + b + c − abc. "
                        + "Lean uses the unique punctured limit to fill d₀ at q = 0 and evaluate it for the witness.")),
                    Paragraph(Text(
                        "Take q = 0, a = b = 1/2 and c = d = −1/2. Equations (1.5) and (1.6) give "
                        + "the first four terms 1, 2x, 4x² − 25/16 and 8x³ − 5x, with the free recurrence "
                        + "Aₙ₊₁ = 2xAₙ − Aₙ₋₁ for n at least 3. The degree-one correction in (1.6) is −5/8.")),
                    Paragraph(Text(
                        "On |x| ≤ 1/4 the terms weighted by (1/2)ⁿ are bounded in absolute value by (3/4)ⁿ. "
                        + "Summing the weighted recurrence gives F(x, 1/2) = (x + 55)/(64(5/4 − x)). "
                        + "The t = 0 series is 1."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("szablowski-problem-1-refutation"),
                DeclarationHandle.Create(Owner + "result"),
                H("The first Jackson derivative has no polynomial factor"),
                StatementSource.FromAuthor(Disp(new Formula.Not(FormulaDsl.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Set t = 1/2 at the witness parameters. The order-one identity would imply "
                        + "(x + 55) P(x) = 130x − 50 on |x| ≤ 1/4, since D₀F at t = 1/2 is "
                        + "2(F(x, 1/2) − F(x, 0)). Polynomial identity extends the cleared equality to all real x. "
                        + "At x = −55 it is impossible. Every family in Problem 1 would supply such a polynomial."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("szablowski-2012-problem-1"),
                    ResolutionKind.Refuted)))));
}
