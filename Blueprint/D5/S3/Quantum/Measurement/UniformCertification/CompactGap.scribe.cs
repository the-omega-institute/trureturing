using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.UniformCertification;

internal sealed class CompactGapDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/UniformCertification/CompactGap";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Quantum/maowangguli2026uniformcertification");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The low-fidelity normalized amplitudes form a closed subset of a compact finite-dimensional ball. The continuous two-setting distance achieves a minimum, which is positive by exact identification.",
        H("Compact pure-state separation"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("mao-uniform-compactgap-mass-eq-normsq"),
                DeclarationHandle.Create(Module + ".mass_eq_normSq"),
                H("Mass eq normsq"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The low-fidelity normalized amplitudes form a closed subset of a compact finite-dimensional ball. The continuous two-setting distance achieves a minimum, which is positive by exact identification."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-compactgap-target-mass"),
                DeclarationHandle.Create(Module + ".target_mass"),
                H("Target mass"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The low-fidelity normalized amplitudes form a closed subset of a compact finite-dimensional ball. The continuous two-setting distance achieves a minimum, which is positive by exact identification."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-compactgap-summary"),
                DeclarationHandle.Create(Module + ".summary"),
                H("Summary"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The low-fidelity normalized amplitudes form a closed subset of a compact finite-dimensional ball. The continuous two-setting distance achieves a minimum, which is positive by exact identification."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-compactgap-compact-gap"),
                DeclarationHandle.Create(Module + ".compact_gap"),
                H("Compact gap"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The low-fidelity normalized amplitudes form a closed subset of a compact finite-dimensional ball. The continuous two-setting distance achieves a minimum, which is positive by exact identification."))),
                DescribeRole.Theorem)),
        []));
}
