using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class GoldenRayFiltrationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "GoldenRayFiltration", H("Exact finite golden ray filtration shear"), Blocks(
            Describe.Lean(DescribeId.Create("cancellation-congruence-shear"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenRayFiltration.cancellation_congruence_shear"),
                H("cancellation congruence shear"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The unit cancellation congruence is equivalent to the stated shear."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mixed-grade-shear"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenRayFiltration.mixed_grade_shear"),
                H("mixed grade shear"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A nested divisibility grade transforms under the exact shear."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("sheared-rectangle-card"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenRayFiltration.sheared_rectangle_card"),
                H("sheared rectangle card"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The shear preserves the exact rectangle cardinality."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("divisible-fin-card"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenRayFiltration.divisible_fin_card"),
                H("divisible fin card"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The finite divisible residue set has the stated cardinality."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("power-digit-card"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenRayFiltration.power_digit_card"),
                H("power digit card"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The digit power divisibility cardinality is exact."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ray-rectangle-count"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenRayFiltration.ray_rectangle_count"),
                H("ray rectangle count"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The finite sheared ray rectangle cardinality is the product of the two available digit counts."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scaled-unit-dvd"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenRayFiltration.scaled_unit_dvd"),
                H("scaled unit dvd"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Scaled unit divisibility is equivalent to the reduced exponent divisibility."))), DescribeRole.Theorem))));
}
