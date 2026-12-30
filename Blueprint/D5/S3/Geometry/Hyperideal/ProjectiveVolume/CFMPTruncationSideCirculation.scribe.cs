using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;
internal sealed class CFMPTruncationSideCirculationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CFMPTruncationSideCirculation", H("Actual truncation side ratio and six-corner circulation"), Blocks(
            Paragraph(Text("The protected original selected-edge raw cosine is exactly the ratio of the cosh and sinh of the three actual truncation side lengths. The positive six-cosh domain permits exact cancellation without speculative geometric assumptions. The literal eight-cell owner atlas then excludes the surviving flat state by the sum of six actual corner inequalities. The theorem formalizes this last-model obstruction; the separate carrier gluing census, other model-pruning steps, minimizer existence and analytic Monge inequality remain written results.")),
            Describe.Lean(DescribeId.Create("side-length-formula"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPTruncationSideCirculation.sideLength_formula"),
                H("Actual positive truncation side formula"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("This is the explicit arcosh expression with the square root of the product of incident squared-cosh defects."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-raw-cos-side-ratio"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPTruncationSideCirculation.actual_rawCos_side_ratio"),
                H("Exact cancellation in the protected original cosine"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive original coshes greater than one, the protected raw cosine agrees with the hyperbolic side ratio, using its actual N and D1,D2 definitions."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("flat-iff-side-reverse-triangle"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPTruncationSideCirculation.flat_iff_side_reverse_triangle"),
                H("Exact selected-edge flat criterion"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Raw cosine at most minus one is equivalent to the long truncation side dominating the sum of the other two, including equality."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ordinary-determinant-side-triangle"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPTruncationSideCirculation.ordinary_determinant_side_triangle"),
                H("Ordinary determinant gives the strict side inequality"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The protected negative original Gram determinant forces the strict selected-edge truncation triangle inequality."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-six-corner-circulation"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPTruncationSideCirculation.literal_six_corner_circulation"),
                H("Actual six-row order-free circulation contradiction"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The six selected corners are read from the concrete eight-cell owner rows in physical edge order. Three strict ordinary rows and three reverse flat rows cancel in their actual side signatures, so no positive owner-cosh assignment realizes all six."))), DescribeRole.Theorem)
        )));
}
