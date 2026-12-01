using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.UniformCertification;

internal sealed class CompactGapDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/UniformCertification/CompactGap";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ProcessReconstruction/maowangguli2026uniformcertification");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The low-fidelity normalized amplitudes form a closed subset of a compact finite-dimensional ball. The continuous two-setting distance achieves a minimum, which is positive by exact identification.",
        H("Compact pure-state separation"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("mao-uniform-compactgap-summary"),
                DeclarationHandle.Create(Module + ".summary"),
                H("Summary"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every register size, complex amplitude and single-qubit matrix U, the summary records the Born coordinates for the identity and U, indexed by setting and labelled bitstring."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-compactgap-compact-gap"),
                DeclarationHandle.Create(Module + ".compact_gap"),
                H("Compact gap"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For any register size and single-qubit matrix U, assume a normalized target amplitude. Suppose every normalized amplitude agreeing with the target on the labelled coordinates for the identity and U has the same outer product. For every beta > 0 there is a delta > 0 such that every normalized complex amplitude of squared fidelity at most 1 − beta to the target has maximum-norm summary distance at least delta."))),
                DescribeRole.Theorem)),
        []));
}
