using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;
internal sealed class CFMPIdealEscapeEntropyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CFMPIdealEscapeEntropy", H("Exact truncation link area and ideal entropy identities"), Blocks(
            Describe.Lean(DescribeId.Create("actual-link-numerator-det"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPIdealEscapeEntropy.actual_link_numerator_det"),
                H("Exact original Gram link Schur determinant"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For the three actual incident coshes, the determinant of the scaled link numerator Gram equals the negative original tetrahedral Gram determinant."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scaled-link-det"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPIdealEscapeEntropy.scaled_link_det"),
                H("Exact scaled link Gram determinant"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The determinant of the three-coordinate scaled link Gram is the product of the squared coordinate scales times the triangle Gram defect."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-link-defect"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPIdealEscapeEntropy.actual_link_defect"),
                H("Actual truncation link determinant transport"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Under the stated exact link cosine cross-identities and incident scale squares, the scaled triangle Gram defect equals the negative original tetrahedral determinant."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("area-product-real"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPIdealEscapeEntropy.area_product_real"),
                H("Exact real angle-product numerator identity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The real component of the three complex cosine-sine numerator product obeys the exact polynomial cross-identity with the triangle defect and the sum of side coshes."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("area-product-imag"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPIdealEscapeEntropy.area_product_imag"),
                H("Exact imaginary angle-product coefficient identity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The imaginary coefficient of the three angle numerator product obeys the exact companion polynomial identity used for the hyperbolic link-area half-angle formula."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ideal-entropy-log-ratio"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPIdealEscapeEntropy.ideal_entropy_log_ratio"),
                H("Exact ideal-degeneration logarithm and entropy identity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive U,V,W with U=V+W the weighted opposite-pair square logarithm difference is exactly twice binary Shannon entropy of V/U. Volume asymptotics and analytic angle limits remain independently established in the written source."))), DescribeRole.Theorem))));
}
