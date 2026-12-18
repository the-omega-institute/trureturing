using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;

internal sealed class ConditionedCapPairDependenceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Pair dependence at residual deficit ten in the diamond cap sector",
        H("Pair dependence at residual deficit ten in the diamond cap sector"), Blocks(
            Describe.Lean(DescribeId.Create("diamond-conditioned-cap-covariance"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/ConditionedCapPairDependence.covariance_formula"),
                H("The exact covariance factors with zeros at two and four sites"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Pinning at least two caps removes the singleton correction. At residual deficit ten, the exact pair count distinguishes two deficit-five tiles from the three-three-four through sector."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-conditioned-cap-discriminant"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/ConditionedCapPairDependence.diagonal_discriminant_negative"),
                H("The diagonal count discriminant is negative already at three sites"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The quadratic discriminant detects nonreal diagonal roots even in the cases where two-coordinate covariance is nonpositive."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-conditioned-cap-anti-negative-association"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/ConditionedCapPairDependence.conditioning_obstructs_negative_assoc"),
                H("Two fixed unpinned sites violate negative association when more than four sites remain"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At residual deficit ten and with more than four unpinned sites, the positive covariance of the two site indicators rules out negative association."))), DescribeRole.Theorem))));
}
