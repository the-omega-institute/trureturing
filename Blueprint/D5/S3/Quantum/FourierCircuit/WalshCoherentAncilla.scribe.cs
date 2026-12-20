using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class WalshCoherentAncillaDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Characteristic roots and gain bounds for weighted qubit blocks",
        H("Characteristic roots and gain bounds for weighted qubit blocks"), Blocks(
            Describe.Lean(DescribeId.Create("dag-coherent-walsh-eigenvalues"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/WalshCoherentAncilla.coherent_eigenvalues"),
                H("The characteristic roots of the weighted block have an exact radical"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For nonnegative weights a and b and parameters r²+h²=1, the two displayed roots have the trace and determinant of the block. The roots have opposite weak signs, and the sum of their absolute values is the stated radical."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dag-coherent-walsh-one-sided"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/WalshCoherentAncilla.coherent_gain"),
                H("The summed scalar score increases by at most h/2"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For nonnegative site weights and h≥0, each block’s radical is between the absolute weight difference and that difference plus h times the total weight. When the weights sum to one over the finite set, the summed score gain is between zero and h/2."))), DescribeRole.Theorem))));
}
