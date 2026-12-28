using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;
internal sealed class CFMPRadialTopologyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CFMPRadialTopology", H("Global shared-owner translated-cosh radial determinant law"), Blocks(
            Describe.Lean(DescribeId.Create("radial-det"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology.radial_det"),
                H("Exact translated-cosh Gram quartic"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The negative original Gram determinant is the exact quartic in the common positive radial parameter, with opposite-pair discriminant and adjacent-slot quadratic coefficient."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cubic-nonneg"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology.cubic_nonneg"),
                H("Nonnegative cubic coefficient under nonnegative discriminant"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive six-slot coefficients, nonnegative opposite-pair discriminant implies nonnegative cubic coefficient; the algebra covers repeated equal coefficients."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("polynomial-shrink"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology.polynomial_shrink"),
                H("Derivative-free positive quartic radial shrink"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Under the stated coefficient sign condition, strict positivity at unit radius implies strict positivity at every positive radius at most one."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("radial-ordinary-shrink"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology.radial_ordinary_shrink"),
                H("Actual original Gram radial shrink"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For arbitrary positive translated-cosh coefficients, a strictly negative actual original Gram determinant at unit radius remains strictly negative on every smaller positive radius."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("radial-ordinary-all-scales"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology.radial_ordinary_all_scales"),
                H("All positive radii under nonnegative discriminant"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual original Gram determinant is strictly negative for every positive radial parameter whenever the opposite-pair discriminant is nonnegative."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("radial-ordinary-ordered"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology.radial_ordinary_ordered"),
                H("Ordered actual Gram radial no-reentry"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Strictly negative original Gram determinant at any positive radius implies strictly negative determinant at every smaller positive radius, without a normalization assumption."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("shared-carrier-radial-shrink"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology.shared_carrier_radial_shrink"),
                H("Universal shared-owner ordinary determinant preservation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For arbitrary tetrahedron and owner types with any six-slot owner map, all literal Gram signs remain strict on every smaller positive radial parameter simultaneously. Owner repetitions are permitted. The global analytic diffeomorphism and smooth zero-angle limit are separately established in the written source."))), DescribeRole.Theorem))));
}
