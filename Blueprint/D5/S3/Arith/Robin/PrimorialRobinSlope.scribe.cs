using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Robin;

internal sealed class PrimorialRobinSlopeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Robin/PrimorialRobinSlope.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Inserting one prime into the squarefree primorial gives an exact change in the Robin log score. At large prime cutoffs its normalized signed slope tracks the Chebyshev theta error.",
        H("Robin score increments at a prime"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("primorial-before"),
                DeclarationHandle.Create(Prefix + "primorialBefore"),
                H("Primorial before insertion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The lower primorial is the product of the primes strictly below the prime cutoff."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("literal-slope"),
                DeclarationHandle.Create(Prefix + "slope"),
                H("Slope of the Robin log score"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Subtract the log scores of the two consecutive squarefree primorials and divide by the increment in their log sizes."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("strict-primorial-quotient"),
                DeclarationHandle.Create(Prefix + "primorialBefore_eq_div"),
                H("Integer quotient before insertion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At a prime cutoff the quotient of the larger primorial by that prime is the lower primorial."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("prime-log-clock"),
                DeclarationHandle.Create(Prefix + "lowerLog"),
                H("Logarithmic clock before insertion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At p the lower clock is theta(p) − log(p)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("exact-slope"),
                DeclarationHandle.Create(Prefix + "slope_eq_euler_sub_integral"),
                H("Exact Euler and integral terms"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Multiplicativity supplies the Euler gain log(1+1/p). The change in the Robin denominator is the integral of 1/(t log t) from the lower log size to the upper one. Both are divided by log p."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("signed-asymptotic"),
                DeclarationHandle.Create(Prefix + "slope_signed_asymptotic"),
                H("Signed Chebyshev asymptotic"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Multiplying the slope by p² log p gives A(p)(theta(p) − p) with additive error of absolute value at most 3 log p at sufficiently large primes. The coefficient A is positive eventually and tends to one. The proof uses the prime number theorem and the sign of the activation-density derivative."))),
                DescribeRole.Theorem))));
}
