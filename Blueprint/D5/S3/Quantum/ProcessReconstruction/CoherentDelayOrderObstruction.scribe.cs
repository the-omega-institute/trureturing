using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.ProcessReconstruction;

internal sealed class CoherentDelayOrderObstructionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A stationary finite-memory process in which coherent readouts defeat operational domination.",
        H("A two-slot obstruction to coherent order domination"),
        Blocks(Describe.Lean(
            DescribeId.Create("coherent-delay-order-obstruction"),
            DeclarationHandle.Create(
                "D5/S3/Quantum/ProcessReconstruction/CoherentDelayOrderObstruction.delay_order_separation"),
            H("Product domination and coherent separation"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/ProcessReconstruction/wang2026quantumtimeseries")),
            Blocks(Paragraph(Text(
                "Each local operation acts on the exposed memory qubit before the exchange. "
                + "Two specified measure-and-prepare outcomes replace both original qubits, even when "
                + "the input is correlated with a history reference. A Pauli Z history prepares the "
                + "second seam state. Every selected local Kraus word has a product trace effect, and "
                + "its reachable probability is at most twice the stationary probability. Two local "
                + "X-basis effects attain this factor. The coherent tester stores the first input and "
                + "projects the two inputs onto their singlet. Its stationary probability is zero, "
                + "while its reachable probability is 1/3."))),
            DescribeRole.Theorem))));
}
