using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class ReflectionIdealDescentDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Reflection-unit Hilbert–90 descent and the golden norm exponent",
        H("Reflection-unit Hilbert–90 descent and the golden norm exponent"), Blocks(
            Describe.Lean(DescribeId.Create("reflection-descent-ramified-pair"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionIdealDescent.ramified_pair_valuation"),
                H("The first wild jet controls both ramified valuations"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The break-one uniformizer has nonzero first digit. Its coefficient is the Hilbert–90 lift valuation modulo p, and reflection pairs the two valuations."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reflection-descent-norm-exponent"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionIdealDescent.one_lift_detects_norm"),
                H("A single lift detects the golden unit norm"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Under the written ideal descent and after two actual independent jets certify the full quotient, one unit norm exponent generates the residual norm image."))), DescribeRole.Theorem))));
}
