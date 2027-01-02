using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.HigherUnbiased;

internal sealed class SchurTraceCoreDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/HigherUnbiased/SchurTraceCore.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Complete projection summation, rectangular Gram resolvent traces, and exact weighted inverse-trace Cauchy equality.",
        H("Schur trace and inverse-trace equality core"),
        Blocks(
            Paragraph(Text("The universal selected-sum proof (all-order extension of Designolle–Farkas Theorem 9, arXiv:2609.20728v1) averages actual diagonal Schur inverse traces. This native module proves the literal matrix completeness and Gram trace manipulations, and the finite weighted positive-eigenvalue Cauchy product and its pointwise scalar equality case. The abstract Gram Schur block inverse and all setting subset averages of the full physical theorem remain in the written all-order proof.")),
            Describe.Lean(DescribeId.Create("schur-trace-sum"), DeclarationHandle.Create(Module + "schur_trace_sum"),
                H("Literal complete-projection Schur trace summation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The rectangular Gram term can be moved across the cyclic trace and the complete projection sum removes the outcome compression exactly. Unequal or zero outcome projections need no rank weights."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gram-resolvent-trace"), DeclarationHandle.Create(Module + "gram_resolvent_trace"),
                H("Actual Gram resolvent trace conversion"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("From the literal matrix inverse equation one obtains the Gram-times-resolvent trace as x plus one times resolvent trace minus its block dimension."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weighted-inverse-cauchy"), DeclarationHandle.Create(Module + "weighted_inverse_cauchy"),
                H("Weighted inverse trace Cauchy inequality"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A finite positive spectrum with nonnegative weights has trace and inverse-trace product at least the square of its total weight. Zero weights are permitted."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weighted-cauchy-square-identity"), DeclarationHandle.Create(Module + "weighted_cauchy_square_identity"),
                H("Exact pairwise square defect"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The inverse-trace Cauchy deficit is half the sum of the nonnegative weighted squared eigenvalue differences divided by their positive pair product."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weighted-cauchy-equal-value"), DeclarationHandle.Create(Module + "weighted_cauchy_equal_value"),
                H("Pointwise equality of all positive-weight eigenvalues"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The sum of pairwise nonnegative squared differences vanishes only when every pair with positive weights has equal eigenvalues."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weighted-equal-constant"), DeclarationHandle.Create(Module + "weighted_equal_constant"),
                H("Equality identifies the actual weighted scalar"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every positive-weight eigenvalue equals the ratio of the weighted trace to the total weight when Cauchy is an equality."))), DescribeRole.Theorem)
        )));
}
