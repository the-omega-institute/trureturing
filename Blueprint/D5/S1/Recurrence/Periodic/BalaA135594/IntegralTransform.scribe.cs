using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.Periodic.BalaA135594;
internal sealed class IntegralTransformDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/Periodic/BalaA135594/IntegralTransform.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Actual A135594 IntegralTransform identity.",
        H("Bala A135594: IntegralTransform"),
        Blocks(
            Paragraph(Text("The literal OEIS A135594 binomial-transform numerator is proved exactly equal to two to the index times an integer polynomial-operator evaluation. The proof uses the commuting-operator binomial theorem and the protected A000364 secant identity; no integrality assumption or rounding is required. Exact odd-ring reduction recovers the fully classified normalized residues. All endpoints passed direct Lean4.35 checking with standard three axioms.")),
            Describe.Lean(DescribeId.Create("e"),
                DeclarationHandle.Create(Prefix + "E"),
                H("E"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Integer polynomial endomorphism ring."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("bala-integer"),
                DeclarationHandle.Create(Prefix + "balaInteger"),
                H("balaInteger"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Actual integer A135594 sequence as the integral endomorphism power evaluated at zero."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("numerator-operator-binomial"),
                DeclarationHandle.Create(Prefix + "numerator_operator_binomial"),
                H("numerator_operator_binomial"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal source numerator equals the binomial power of D squared minus identity."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("bala-numerator-integral"),
                DeclarationHandle.Create(Prefix + "bala_numerator_integral"),
                H("bala_numerator_integral"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The numerator equals two to the index times the integer sequence, proving integrality."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("bala-integer-source-identity"),
                DeclarationHandle.Create(Prefix + "bala_integer_source_identity"),
                H("bala_integer_source_identity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The integral operator sequence equals the original rationally normalized binomial transform."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("bala-integer-odd-reduction"),
                DeclarationHandle.Create(Prefix + "bala_integer_odd_reduction"),
                H("bala_integer_odd_reduction"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact integer sequence reduces to the previously classified odd residues."))), DescribeRole.Theorem)
        )));
}
