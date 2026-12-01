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
                Blocks(Paragraph(Text("The four imaginary sign triples with positive sign product have one common quaternion norm shell."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("tetrahedral-common-dots"),
                DeclarationHandle.Create($"{Module}.six_common_dots"),
                H("Six distinct pairs have one signed scalar overlap"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every distinct pair has dot product u²−v². On dividing by the positive common squared norm, this supplies the common relative angle."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("tetrahedral-signed-products"),
                DeclarationHandle.Create($"{Module}.six_ordered_products"),
                H("The exact six relative signed quaternion products"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The six homogeneous pair products have scalar u²−v², one zero imaginary coordinate and the signed coordinate combinations 2uv+2v² and 2uv−2v². These yield an exact rational relative angular law when u and v are integers."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("tetrahedral-preparation-sum"),
                DeclarationHandle.Create($"{Module}.preparation_sum"),
                H("The four imaginary parts center exactly"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The sum of the four numerator quaternions is scalar 4u."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("tetrahedral-product-norm"),
                DeclarationHandle.Create($"{Module}.product_norm_formula"),
                H("Each pair numerator has the exact squared norm of the common shell"),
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
