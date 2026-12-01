using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.UniformCertification;

internal sealed class PureContinuityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/UniformCertification/PureContinuity";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Quantum/maowangguli2026uniformcertification");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A common phase aligns the pure vectors so their squared distance is at most twice the infidelity. Cauchy-Schwarz applied to the squared-modulus differences bounds every event probability.",
        H("Fidelity bounds for probabilities"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("mao-uniform-purecontinuity-unitary-mass"),
                DeclarationHandle.Create(Module + ".unitary_mass"),
                H("Unitary mass"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A common phase aligns the pure vectors so their squared distance is at most twice the infidelity. Cauchy-Schwarz applied to the squared-modulus differences bounds every event probability."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-purecontinuity-pure-fidelity"),
                DeclarationHandle.Create(Module + ".pure_fidelity"),
                H("Pure fidelity"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A common phase aligns the pure vectors so their squared distance is at most twice the infidelity. Cauchy-Schwarz applied to the squared-modulus differences bounds every event probability."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-purecontinuity-mass-smul"),
                DeclarationHandle.Create(Module + ".mass_smul"),
                H("Mass smul"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A common phase aligns the pure vectors so their squared distance is at most twice the infidelity. Cauchy-Schwarz applied to the squared-modulus differences bounds every event probability."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-purecontinuity-mass-sub"),
                DeclarationHandle.Create(Module + ".mass_sub"),
                H("Mass sub"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A common phase aligns the pure vectors so their squared distance is at most twice the infidelity. Cauchy-Schwarz applied to the squared-modulus differences bounds every event probability."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-purecontinuity-phase-alignment"),
                DeclarationHandle.Create(Module + ".phase_alignment"),
                H("Phase alignment"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A common phase aligns the pure vectors so their squared distance is at most twice the infidelity. Cauchy-Schwarz applied to the squared-modulus differences bounds every event probability."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-purecontinuity-event-phase"),
                DeclarationHandle.Create(Module + ".event_phase"),
                H("Event phase"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A common phase aligns the pure vectors so their squared distance is at most twice the infidelity. Cauchy-Schwarz applied to the squared-modulus differences bounds every event probability."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-purecontinuity-event-fidelity-bound"),
                DeclarationHandle.Create(Module + ".event_fidelity_bound"),
                H("Event fidelity bound"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A common phase aligns the pure vectors so their squared distance is at most twice the infidelity. Cauchy-Schwarz applied to the squared-modulus differences bounds every event probability."))),
                DescribeRole.Theorem)),
        []));
}
