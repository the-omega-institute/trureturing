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
                DescribeId.Create("mao-uniform-compactgap-mass-eq-normsq"),
                DeclarationHandle.Create(Module + ".mass_eq_normSq"),
                H("Mass eq normsq"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every finite complex amplitude v, the complex embedding of its sum of squared moduli equals the scalar product of v with itself."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-compactgap-target-mass"),
                DeclarationHandle.Create(Module + ".target_mass"),
                H("Target mass"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The sum of squared moduli of the target amplitude is one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-compactgap-summary"),
                DeclarationHandle.Create(Module + ".summary"),
                H("Summary"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For each six-qubit complex amplitude the summary is indexed by a setting (computational or Hadamard) and a labelled six-bit word, and contains its Born probability."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-compactgap-compact-gap"),
                DeclarationHandle.Create(Module + ".compact_gap"),
                H("Compact gap"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every positive beta, there exists a positive delta such that every normalized complex six-qubit amplitude with fidelity at most 1-beta has maximum-norm summary distance at least delta from the target."))),
                DescribeRole.Theorem)),
        []));
}
