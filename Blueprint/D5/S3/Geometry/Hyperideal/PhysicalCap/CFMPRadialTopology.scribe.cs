using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;
internal sealed class CFMPRadialTopologyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CFMPRadialTopology", H("Exact finite translated-cosh radial threshold"), Blocks(
            Describe.Lean(DescribeId.Create("scaled-quartic-strict"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology.scaled_quartic_strict"),
                H("Strict scaled radial quartic ordering"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a negative quartic coefficient and nonnegative lower linear and quadratic terms, the exact cubic-normalized quartic is strictly decreasing on positive radii; the cubic term cancels."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("quartic-negative-at-large-radius"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology.quartic_negative_at_large_radius"),
                H("Constructive finite exterior radius"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A negative quartic coefficient permits an explicitly constructed positive radius where the quartic is negative."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("quartic-unique-positive-threshold"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology.quartic_unique_positive_threshold"),
                H("Unique positive quartic threshold"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Under the stated coefficient signs the quartic has exactly one positive zero, using IVT and strict scaled ordering."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("quartic-sign-around-threshold"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology.quartic_sign_around_threshold"),
                H("Exact quartic sign across its threshold"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive radii the quartic is strictly positive before its positive root and strictly negative after it."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-negative-discriminant-threshold"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology.actual_negative_discriminant_threshold"),
                H("Actual translated-cosh Gram unique finite threshold"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive six-slot coefficients and negative opposite-pair discriminant, the actual original Gram determinant has a unique positive zero."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-sign-around-threshold"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology.actual_sign_around_threshold"),
                H("Exact actual Gram ray phase transition"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual original determinant is strictly negative before the unique positive threshold and strictly positive after it. This extends the prior local contraction by a complete finite radial sign test; global analytic topology and smooth deformation remain written."))), DescribeRole.Theorem))));
}
