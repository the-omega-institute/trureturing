using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class OuterProductSignStabilityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Quantitative inversion of the finite real quadratic observations used in auxiliary compensation.",
        H("Sharp sign-free outer-product stability"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("outer-product-sign-stability"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/Matrix/OuterProductSignStability.sign_stability"),
                H("Sharp distance between sign classes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For finite real vectors x and y, put a = ∑ xᵢ², b = ∑ yᵢ², and c = ∑ xᵢyᵢ. The squared Frobenius discrepancy D between their outer products equals a² + b² − 2c². The smaller squared distance between opposite sign choices is a + b − 2|c|.")),
                    Paragraph(Text("Twice D minus the square of that distance is (a − b)² + 4|c|(a + b − 2|c|). Both terms are nonnegative. Consequently a Frobenius error bound α gives a nearest-sign Euclidean distance bound 2^(1/4)√α. This is the finite block inversion estimate used downstream of the RH-labelled native quadratic observations."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("outer-product-exact-sign-fibre"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/Matrix/OuterProductSignStability.eq_or_eq_neg_of_outer_eq"),
                H("The zero-error sign fibre"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Identical outer products give D = 0. The smaller squared sign distance is then zero, so each coordinate agrees with the selected common sign."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("outer-product-sharp-constant"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/Matrix/OuterProductSignStability.sharp_constant"),
                H("Optimality of the constant two"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For the coordinate vectors (1, 0) and (0, 1), the smaller squared distance and the squared Frobenius discrepancy both equal two. The proposed uniform inequality therefore requires its coefficient to be at least two."))),
                DescribeRole.Theorem))));
}
