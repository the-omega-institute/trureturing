using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Probability.FrankCopula;

internal sealed class FrankCopulaDebyeIntegralDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Probability/FrankCopula/DebyeIntegral";
    private static readonly LibraryNoteRef Genest =
        LibraryNoteRef.Create("D5/L/Asymptotics/genest1987frank");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Frank logarithm over a square is expressed and bounded using Debye moments.",
        H("Frank copula Debye integrals"),
        Blocks(
            Describe.Lean(DescribeId.Create("frank-debye-double-integral"),
                DeclarationHandle.Create(Module + ".H_eq"),
                H("The scaled Frank integral"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Genest),
                Blocks(Paragraph(Text("For positive t, write w(x) = 1 − exp(−x) and L(t,x,y) = −log(1 − w(x)w(y)/w(t)). The integral of L over the square [0,t]² equals t³/3 − t S(t) + 2 T(t), where S and T are the integrals over [0,t] of x/(exp(x) − 1) and x²/(exp(x) − 1). The proof uses the parameter derivative and Fubini on a bounded three-variable kernel. It adapts Marcus Rockel’s FrankRho.H_eq from Corrram/copula at fe53ea2f3e6af41da8541e7d0aa2edc38ed0dcc8 under Apache-2.0."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("frank-debye-finite-bound"),
                DeclarationHandle.Create(Module + ".finite_debye"),
                H("Thirty-two modes and the remainder"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Genest),
                Blocks(Paragraph(Text("For positive t, t S(t) − 2 T(t) is at least t times the sum of the first thirty-two reciprocal squares plus t/33, minus four times the sum of the first thirty-two reciprocal cubes and 4/(2·32²). A finite geometric expansion isolates the remainder in both integrals. The first exponential correction dominates the endpoint loss in the lower estimate."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("frank-debye-positive-correlation"),
                DeclarationHandle.Create(Module + ".positive_debye"),
                H("A positive Debye correlation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Genest),
                Blocks(Paragraph(Text("For t greater than twelve, the expression 1 − 12(t S(t) − 2 T(t))/t³ is positive. The first integrand is bounded above by one, and the second is nonnegative on the integration interval."))),
                DescribeRole.Theorem))));
}
