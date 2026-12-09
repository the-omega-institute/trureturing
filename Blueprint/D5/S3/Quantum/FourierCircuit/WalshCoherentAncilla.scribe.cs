using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class WalshCoherentAncillaDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A coherent qubit preserves the strict Walsh prior reversal",
        H("A coherent qubit preserves the strict Walsh prior reversal"), Blocks(
            Describe.Lean(DescribeId.Create("dag-coherent-walsh-eigenvalues"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/WalshCoherentAncilla.coherent_eigenvalues"),
                H("The literal noncommuting block has an exact Helstrom radical"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Attach the same label-dependent pure qubit to both classical experiments. Each record block is the weighted difference of the two rank-one projectors. Its determinant is minus the product of the two weights times the squared transverse amplitude. The native eigenvalue formulas certify the sum of absolute eigenvalues, including zero weights."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dag-coherent-walsh-one-sided"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/WalshCoherentAncilla.coherent_gain"),
                H("Each experiment gains between zero and half the transverse amplitude"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The upper certificate uses four times the product of the two joint flag weights at most their summed weight squared. Summing the one-sided block bounds over the literal flags yields a bound for the change in the difference of the two scores, not twice that bound."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dag-coherent-walsh-prior-crossing"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/WalshCoherentAncilla.coherent_crossing"),
                H("Both strict prior reversals survive in a noncommuting pair"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use the four-weight Walsh fixture, and attach qubit vectors (1,0) and (16383,256)/16385. The rational transverse amplitude is smaller than twice either classical advantage. The actual label state commutator has a nonzero flag block. Pulling measurements back along a quantum channel would give same-prior score monotonicity, so neither lifted experiment can be simulated from the other by a label-independent quantum channel. Quantum effect and channel assembly are written; no arbitrary noncommuting or diamond-embedding classifier is claimed."))), DescribeRole.Theorem))));
}
