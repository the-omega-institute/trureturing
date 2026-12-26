using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;
internal sealed class MUBCheckerNormDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Literal checkerboard scalar half norm",
        H("Literal checkerboard scalar half norm"), Blocks(
            Describe.Lean(DescribeId.Create("mub-checkerboard-half-norm"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/MUBCheckerNorm.chart_phase_forces_polynomial"),
                H("The supplied checkerboard phase forces an integer polynomial half norm"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Clear the sector and crossing scales in the literal reciprocal chart. Pair the simultaneous sign reversal of internal radicals; the resulting equation has a four-term pair-radical norm. The proof does not assume radical independence or claim a root exclusion, geometric chart extraction or MUB6 settlement."))), DescribeRole.Theorem))));
}
