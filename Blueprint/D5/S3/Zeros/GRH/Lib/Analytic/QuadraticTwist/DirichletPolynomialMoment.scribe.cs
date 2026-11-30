using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist;

internal sealed class DirichletPolynomialMomentDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite weighted Jacobi polynomial second moment", H("Dirichlet Polynomial Moment"),
        Blocks(
            Describe.Lean(DescribeId.Create("jacobi-polynomial-second-moment"),
                DeclarationHandle.Create("D5/S3/Zeros/GRH/Lib/Analytic/QuadraticTwist/"
                    + "DirichletPolynomialMoment.sum_sq_jacobiPolynomial_le"),
                H("Weighted Jacobi polynomial second moment"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let S be any finite set of positive integers, u any complex coefficients, "
                        + "and X a natural number. Sum the squared modulus of the polynomial "
                        + "∑_{n ∈ S} u(n) J(−d | n) over the integers X < d ≤ 2X.")),
                    Paragraph(Text(
                        "Each ordered pair (n, m) in S × S contributes at most X |u(n)u(m)| "
                        + "to the bound if nm or 2nm is a square. Every other pair contributes "
                        + "at most 4 √(nm) (1 + log(nm)) |u(n)u(m)|.")),
                    Paragraph(Text(
                        "Expanding against the complex conjugate and multiplying the Jacobi "
                        + "symbols reduces each pair to a character sum with denominator nm. "
                        + "The resonant sum uses the X terms of the interval. For the other pairs, "
                        + "norm_sum_jacobiSym_le bounds the two prefixes at X and 2X."))),
                DescribeRole.Theorem))));
}
