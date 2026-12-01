using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class TetrahedralSquarePreparationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/TetrahedralSquarePreparation";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact integer tetrahedral preparation and its signed relative products.",
        H("The four common-shell preparation numerators"),
        Blocks(
            Describe.Lean(DescribeId.Create("tetrahedral-common-norms"),
                DeclarationHandle.Create($"{Module}.four_common_norms"),
                H("Four preparation points have squared norm u²+3v²"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The four sign labels of product +1 give one common squared norm N. The points are distinct when v is nonzero."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("tetrahedral-common-dots"),
                DeclarationHandle.Create($"{Module}.six_common_dots"),
                H("Six pairs of distinct indices have one signed scalar overlap"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every pair of distinct indices has dot product C=u²−v². When N>0, the signed angle cosine is the rational number C/N and the angle is arccos(C/N)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("tetrahedral-signed-products"),
                DeclarationHandle.Create($"{Module}.six_ordered_products"),
                H("The exact six relative signed quaternion products"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The six homogeneous pair products have scalar C, a designated zero imaginary coordinate and the signed coordinate combinations 2uv+2v² and 2uv−2v². When N>0, division by N gives rational unit relative quaternions. Reversal gives quaternion conjugation."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("tetrahedral-preparation-sum"),
                DeclarationHandle.Create($"{Module}.preparation_sum"),
                H("The four imaginary parts center exactly"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The sum of the four numerator quaternions is scalar 4u."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("tetrahedral-product-norm"),
                DeclarationHandle.Create($"{Module}.product_norm_formula"),
                H("Each pair numerator has squared norm N²"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The sum of squares of u²−v² and the two combinations 2uv±2v² equals (u²+3v²)². This is an exact homogeneous scale identity for the signed pair products."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("tetrahedral-field-square"),
                DeclarationHandle.Create($"{Module}.preparation_field_square"),
                H("The shell and common overlap give an exact field square"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With N=u²+3v² and C=u²−v², the integer identity (N−C)(N+3C)=16(uv)² is the cleared tetrahedral square constraint."))),
                DescribeRole.Theorem)
        )));
}
