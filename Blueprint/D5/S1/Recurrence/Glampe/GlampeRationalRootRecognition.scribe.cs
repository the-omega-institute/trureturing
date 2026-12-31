using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.Glampe;
internal sealed class GlampeRationalRootRecognitionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/Glampe/GlampeRationalRootRecognition.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Actual rational and repeated characteristic-root gibonacci recognition.",
        H("Glampe equation (10): rational root and repeated root classification"),
        Blocks(
            Paragraph(Text("The integer monic characteristic equation forces rational roots to be integral. Both the repeated-discriminant and the remaining split rational nonunit-root branches are completely recognized without assuming auxiliary roots. All endpoints direct Lean4.35 standard three axioms.")),
            Describe.Lean(DescribeId.Create("rational-root-integral"),
                DeclarationHandle.Create(Prefix + "rational_root_integral"),
                H("rational_root_integral"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Any rational root of the actual integer monic quadratic is integral."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("repeated-root-integer"),
                DeclarationHandle.Create(Prefix + "repeated_root_integer"),
                H("repeated_root_integer"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Zero discriminant and nonzero r give an actual nonzero integral repeated characteristic root."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("repeated-discriminant-all-fields-iff"),
                DeclarationHandle.Create(Prefix + "repeated_discriminant_all_fields_iff"),
                H("repeated_discriminant_all_fields_iff"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Complete repeated-root nongeometric branch for actual parameters and all characteristic-zero fields."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rational-square-roots-integer"),
                DeclarationHandle.Create(Prefix + "rational_square_roots_integer"),
                H("rational_square_roots_integer"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Square nonzero rational discriminant yields two distinct integer roots with Vieta identities."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rational-square-nonunit-no-multiplier"),
                DeclarationHandle.Create(Prefix + "rational_square_nonunit_no_multiplier"),
                H("rational_square_nonunit_no_multiplier"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("All remaining square-discriminant actual nongeometric nonunit-root sequences have no nontrivial polynomial multipliers."))), DescribeRole.Theorem)
        )));
}
