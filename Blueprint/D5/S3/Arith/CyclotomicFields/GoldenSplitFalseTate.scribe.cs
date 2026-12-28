using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class GoldenSplitFalseTateDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "GoldenSplitFalseTate", H("Exact split false Tate ramification arithmetic"), Blocks(
            Describe.Lean(DescribeId.Create("mixed-grade-projection"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenSplitFalseTate.mixed_grade_projection"),
                H("mixed grade projection"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The mixed conductor grade has the exact projected golden exponent divisibility."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("split-break-closed"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenSplitFalseTate.split_break_closed"),
                H("split break closed"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Closed split relative upper break formula in the normalized tower."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("inert-split-jump-gap"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenSplitFalseTate.inert_split_jump_gap"),
                H("inert split jump gap"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact positive inert-minus-split jump difference."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("first-higher-split-jump"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenSplitFalseTate.first_higher_split_jump"),
                H("first higher split jump"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The first higher split-relative jump has the stated value."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("split-discriminant-sum"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenSplitFalseTate.split_discriminant_sum"),
                H("split discriminant sum"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The finite discriminant sum reduces to the stated closed arithmetic expression."))), DescribeRole.Theorem))));
}
