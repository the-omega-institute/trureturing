using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZeroData.CenteredLi;

internal sealed class DiscrepancyDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/ZeroData/CenteredLi/Discrepancy.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Parseval controls a boundary term and two discrepancy Fourier densities.",
        H("Finite square means of differentiated Fourier coefficients"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("anglecoefficient"),
                DeclarationHandle.Create(Prefix + "angleCoefficient"),
                H("AngleCoefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a complex function f on the real line and natural n, A(f,n) is 2 pi times the normalized Fourier coefficient at the negative integer -n on (-pi,pi]."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("anglecoefficient-eq-integral"),
                DeclarationHandle.Create(Prefix + "angleCoefficient_eq_integral"),
                H("AngleCoefficient eq integral"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every complex f and natural n, A(f,n) equals the oriented integral from -pi to pi of f(x)exp(i n x)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("anglecoefficient-real-sum-sq-le"),
                DeclarationHandle.Create(Prefix + "angleCoefficient_real_sum_sq_le"),
                H("AngleCoefficient real sum sq le"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every complex f belonging to L2 on (-pi,pi] and natural N, sum_(n<N) Re(A(f,n)) squared is at most 2 pi times the squared norm integral of f from -pi to pi."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("differentiated-angle-parseval"),
                DeclarationHandle.Create(Prefix + "differentiated_angle_parseval"),
                H("Differentiated angle parseval"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let f and g belong to L2 on (-pi,pi], let N>=1 be natural and B real, and let b and r be real sequences. Assume that the absolute value of b(n) is at most B and r(n)=b(n)-Re(A(f,n))-n Re(A(g,n)) for all n<N. The bound at n=0 implies B>=0. Then the root mean square of r is at most B+sqrt(2 pi integral of the squared norm of f/N)+(N-1)sqrt(2 pi integral of the squared norm of g/N), with both integrals from -pi to pi."))),
                DescribeRole.Theorem))));
}
