using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.Glampe;
internal sealed class GlampeCoefficientDescentDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/Glampe/GlampeCoefficientDescent.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Coefficient field invariance of actual gibonacci polynomial multipliers.",
        H("Glampe equation (10): rational descent and field invariance"),
        Blocks(
            Paragraph(Text("The exact Eq10 over any characteristic-zero field is equivalent to the rational coefficient version without changing the monomial parity mask. This transfers root-based classification across arbitrary coefficient fields. A rational linear left inverse of the field embedding yields the descent, not an extra rational-coefficient hypothesis. Direct Lean4.35 validation standard three axioms only.")),
            Describe.Lean(DescribeId.Create("admits-rat-of-field"),
                DeclarationHandle.Create(Prefix + "admits_rat_of_field"),
                H("admits_rat_of_field"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Rational-linear retraction of a characteristic-zero field sends every coefficient of the actual multiplier to a rational coefficient while retaining the exact parity mask."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("admits-field-of-rat"),
                DeclarationHandle.Create(Prefix + "admits_field_of_rat"),
                H("admits_field_of_rat"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Rational coefficients lift the literal multiplier to every characteristic-zero field."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("admits-field-iff-rat"),
                DeclarationHandle.Create(Prefix + "admits_field_iff_rat"),
                H("admits_field_iff_rat"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The entire actual Eq10 existence problem is field invariant."))), DescribeRole.Theorem)
        )));
}
