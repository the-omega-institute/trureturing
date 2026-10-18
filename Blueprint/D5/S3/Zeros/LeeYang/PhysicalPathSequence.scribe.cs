using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros.LeeYang;

internal sealed class PhysicalPathSequenceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Zeros/LeeYang/PhysicalPathSequence.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strictly positive split sequences give an infinite family of boundary-path polynomials with unit-circle zeros.",
        H("Positive split sequences on a two-edge boundary path"),
        Blocks(
            Describe.Lean(DescribeId.Create("positive-path-polynomial"),
                DeclarationHandle.Create(Prefix + "pathPolynomial"),
                H("The boundary-path polynomial"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a natural number b and a real sequence v, this is "
                    + "(1-X) times the sum, over the inclusive interval from 1 to b-1, "
                    + "of C(v(l))(1-X^l)(1+X^(b+1-l)). Subtraction in the exponents "
                    + "is natural subtraction. Complex roots refer to the polynomial "
                    + "obtained by mapping its real coefficients to the complex numbers."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("positive-path-roots"),
                DeclarationHandle.Create(Prefix + "positive_path_roots"),
                H("All roots for every positive sequence"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every b at least two and every sequence strictly "
                    + "positive on 1,...,b-1, every complex root of the boundary-path "
                    + "polynomial has norm one. The sequence may be asymmetric. "
                    + "The case b=2, repeated roots and the points 1 and -1 are included.")),
                    Paragraph(Text("Write S(l,z)=1+z+...+z^(l-1), and let the seed be "
                    + "the sum of v(l)S(l,X). Its degree is at most b-2. Multiplication "
                    + "by 1-z gives the positive coefficient sum minus the sum of "
                    + "v(l)z^l. In the open unit disk the latter sum has strictly smaller "
                    + "norm than the former, so the seed has no zero there. The original "
                    + "polynomial equals (1-z)^2 times (seed(z)+z^b seed(1/z)). "
                    + "Reciprocal completion therefore proves the assertion. "
                    + "The physical application separately supplies the factorial "
                    + "weights and the native split-and-state identity."))),
                DescribeRole.Theorem))));
}
