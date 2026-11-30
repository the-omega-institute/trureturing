using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.ProcessReconstruction;

internal sealed class PauliDiagonalPPTSharpDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/ProcessReconstruction/PauliDiagonalPPTSharp.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ProcessReconstruction/singh2026boundtomography");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp realignment bounds for Pauli-diagonal PPT probes on two qubits per party.",
        H("Realignment and faithfulness of Pauli-diagonal PPT probes"),
        Blocks(
            Theorem("ppt-realignment-bound", "two_qubit_ppt_realignment_bound",
                "Upper bound in terms of the least realignment singular value",
                "For every normalized Pauli-diagonal PPT state on two four-dimensional parties, "
                + "the trace norm of its realignment is at most 5/4 plus three times its least "
                + "singular value. Positivity and positivity after partial transpose give "
                + "the six-vertex sign inequalities used in the bound."),
            Theorem("ppt-real-attainment", "two_qubit_ppt_realignment_attains",
                "Attainment throughout the interval",
                "For every a from 3/4 to 1, a mixture of the six-Bell witness and a uniform "
                + "four-Bell state is normalized and PPT. Its realignment trace norm is "
                + "1/2 + a and its least singular value is a/3 − 1/4. This attains the bound "
                + "at every least singular value from 0 to 1/12."))));

    private static DocumentBlock Theorem(string id, string declaration, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Module + declaration),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))),
            DescribeRole.Theorem);
}
