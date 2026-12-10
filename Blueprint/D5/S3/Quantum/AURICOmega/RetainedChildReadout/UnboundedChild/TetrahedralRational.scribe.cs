using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild;

internal sealed class TetrahedralRationalDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralRational.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact rational child dimensions of the tetrahedral table",
        H("Exact rational child dimensions of the tetrahedral table"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("tetrahedral-integral-weights"),
                DeclarationHandle.Create(Module + "target_weights"),
                H("The tetrahedral probabilities have denominator 96"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The four relation classes have integral weights 3, 0, 1 and 2. Dividing each weight by 96 gives its cell probability in the tetrahedral table."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("tetrahedral-gaussian-exact-child-dimension"),
                DeclarationHandle.Create(Module + "gaussian_rational_tetrahedral_exact_cost"),
                H("The Gaussian-rational minimum is two"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With one level, the same-sign off-diagonal cell divided by the diagonal cell would give a Gaussian-rational norm of one third. Reduction modulo three and descent forbid that norm. At two levels, the complex representation of the quaternion columns gives a positive trace-one Gram matrix on the eight parent labels. The four classes of squared block norms give the required tetrahedral table. [Formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1518)"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("tetrahedral-real-two-level-obstruction"),
                DeclarationHandle.Create(Module + "real_two_level_obstruction"),
                H("Two real-rational levels cannot realize the tetrahedral table"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The rational support has dimension at most four. The compressed parent projectors yield three anticommuting axes with zero first moments and equal positive second moments. A common block with all three axes active forces a rational sum of two squares to equal one third. In the remaining case, a rank-two axis gives a singular cross block and a rational eigenvalue of the corresponding diagonal block. The same forbidden ratio follows."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("tetrahedral-real-exact-child-dimension"),
                DeclarationHandle.Create(Module + "real_rational_tetrahedral_exact_cost"),
                H("The real-rational minimum is three"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The trace condition excludes a zero-dimensional input. A padded one-level input would realize the table with two levels, which the support obstruction excludes. The construction at three levels uses the six edges of the tetrahedron. Each parent takes the three edges through its vertex or the complement, with the sign choosing the set of rows."))),
                DescribeRole.Theorem))));
}
