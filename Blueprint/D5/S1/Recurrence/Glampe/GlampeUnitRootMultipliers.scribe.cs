using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.Glampe;
internal sealed class GlampeUnitRootMultipliersDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/Glampe/GlampeUnitRootMultipliers.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Actual unit characteristic-root gibonacci polynomial multipliers.",
        H("Glampe equation (10): a characteristic root plus or minus one"),
        Blocks(
            Paragraph(Text("Explicit binomial coefficients and parity masks construct all multipliers in the literal recurrence, for arbitrary nonzero seed and characteristic-zero coefficient fields. The repeated and geometric cases reuse the exact native classifications. All endpoints passed direct Lean4.35 checking with exact supplier sources and standard three axioms.")),
            Describe.Lean(DescribeId.Create("unit-power-mask"),
                DeclarationHandle.Create(Prefix + "unit_power_mask"),
                H("unit_power_mask"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact parity encoding of any characteristic root plus or minus one."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("binet-unit-multiplier"),
                DeclarationHandle.Create(Prefix + "binet_unit_multiplier"),
                H("binet_unit_multiplier"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Constructive polynomial identity using the binomial expansion and a single parity bit per monomial."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-unit-root-all-multipliers"),
                DeclarationHandle.Create(Prefix + "actual_unit_root_all_multipliers"),
                H("actual_unit_root_all_multipliers"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("All positive multipliers for every nonzero integer seed and integer recurrence with characteristic root plus or minus one, including repeated and geometric cases."))), DescribeRole.Theorem)
        )));
}
