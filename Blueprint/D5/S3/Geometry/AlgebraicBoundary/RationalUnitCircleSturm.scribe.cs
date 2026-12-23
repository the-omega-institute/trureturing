using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.AlgebraicBoundary;

internal sealed class RationalUnitCircleSturmDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/AlgebraicBoundary/RationalUnitCircleSturm.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A rational Sturm test for unit-circle roots",
        H("A rational Sturm test for unit-circle roots"),
        Blocks(
            Describe.Lean(DescribeId.Create("halfanglepolynomial"), DeclarationHandle.Create(Prefix + "halfAnglePolynomial"),
                H("halfAnglePolynomial"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a rational polynomial P of natural degree d, L is the sum from k = 0 through d of the coefficient of X^k in P times (1 + X)^k (1 - X)^(d - k)."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("evenpart"), DeclarationHandle.Create(Prefix + "evenPart"),
                H("evenPart"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each even k in the degree range of L, take its coefficient of X^k times (-1)^(k/2) on the same power X^k. Sum these terms to obtain F."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("oddpart"), DeclarationHandle.Create(Prefix + "oddPart"),
                H("oddPart"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each odd k in the degree range of L, take its coefficient of X^k times (-1)^floor(k/2) on the same power X^k. Sum these terms to obtain G."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("halfanglenorm"), DeclarationHandle.Create(Prefix + "halfAngleNorm"),
                H("halfAngleNorm"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The rational polynomial H is F squared plus G squared for the two parts of L. The parts satisfy L(it) = F(t) + iG(t) after extension of coefficients."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("halfanglenorm-eval-zero"), DeclarationHandle.Create(Prefix + "halfAngleNorm_eval_zero"),
                H("halfAngleNorm eval zero"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every P over the rationals, H(0) = P(1)^2."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("unitcircle-root-free-iff"), DeclarationHandle.Create(Prefix + "unitCircle_root_free_iff"),
                H("unitCircle root free iff"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every rational P with P(1) nonzero, P has no complex root of norm one exactly when P(-1) is nonzero and the rational Sturm chain starting with H and H derivative has equal sign variations at both infinities. At positive infinity read leading coefficients. At negative infinity multiply each by (-1) to the natural degree of that chain member. For a real t, the half-angle map sends t to (1+it)/(1-it). It covers every unit point z except -1 via t = Im(z)/(1+Re(z)). Sturm–Tarski with test polynomial 1 counts each distinct real root of H once."))), DescribeRole.Theorem),
            Paragraph(Text("For the rational polynomial 1 + X, H is the constant 4 and both variations are zero. The separate evaluation at -1 detects the unit-circle root."))), []));
}
