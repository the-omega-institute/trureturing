using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class ReflectionTraceRowDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Trace of a normalized reflection unit supplies the wild row",
        H("Trace of a normalized reflection unit supplies the wild row"), Blocks(
            Describe.Lean(DescribeId.Create("reflection-newton-single"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionTraceRow.newton_single"),
                H("Newton's recurrence has just its first power-sum term"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At precision p squared, the first power sum is square-zero and all higher power sums vanish in the first break-one layer."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reflection-newton-trace-row"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionTraceRow.translated_norm_eq_neg_trace"),
                H("The translated norm is exactly the negative translated trace modulo p squared"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Written arithmetic attachment: for the actual cyclic totally ramified local degree-p field with unique break one, the different exponent is 2p minus 2. Trace sends the maximal ideal into p and its square into p squared by the trace-dual lattice, supplying the native Newton hypotheses. Dividing the congruence by p replaces the norm determinant in the wild row by one linear trace. The global arithmetic attachment and class conclusions are not formalized here."))), DescribeRole.Theorem))));
}
