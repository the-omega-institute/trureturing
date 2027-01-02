using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra;
internal sealed class CopositiveZeroFaceDimensionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CopositiveZeroFaceDimension", H("Completely positive zero-face dimension lower bound"), Blocks(
            Paragraph(Text("Actual finite nonnegative Gram matrices and protected copositive forms. A coordinate basis of zero rays and an independent off-diagonal witness give a literal lower bound on the dimension of the zero-face span. The finite classification of order-six copositive extreme rays and maximal-face reduction are in the written proof.")),
            Describe.Lean(DescribeId.Create("outeriscp"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/CopositiveZeroFaceDimension.outerIsCP"),
                H("outerIsCP"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every nonnegative vector gives an actual one-column completely positive Gram matrix."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pairingouter"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/CopositiveZeroFaceDimension.pairingOuter"),
                H("pairingOuter"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal matrix entry pairing with the rank-one Gram is the quadratic form."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("outermemzeroface"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/CopositiveZeroFaceDimension.outerMemZeroFace"),
                H("outerMemZeroFace"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A nonnegative zero contributes its actual outer product to the completely positive zero face."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("compatiblezero"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/CopositiveZeroFaceDimension.compatibleZero"),
                H("compatibleZero"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two compatible nonnegative zeros of the protected copositive form have a nonnegative zero sum."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("congruenceouter"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/CopositiveZeroFaceDimension.congruenceOuter"),
                H("congruenceOuter"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Congruence carries the actual outer product to the outer product of the transformed vector."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("coordinatefamilyindependent"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/CopositiveZeroFaceDimension.coordinateFamilyIndependent"),
                H("coordinateFamilyIndependent"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Coordinate basis rays and an additional ray with a nonzero off-diagonal coordinate product have independent outer forms."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dimensionlower"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/CopositiveZeroFaceDimension.dimensionLower"),
                H("dimensionLower"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The span of the actual zero face has dimension at least the vector dimension plus one under these witness hypotheses."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("compatibledimensionlower"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/CopositiveZeroFaceDimension.compatibleDimensionLower"),
                H("compatibleDimensionLower"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A compatible pair in a spanning coordinate zero basis yields that dimension bound."))), DescribeRole.Theorem))));
}
