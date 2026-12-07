using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.UniformCertification;

internal sealed class PureContinuityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/UniformCertification/PureContinuity";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ProcessReconstruction/maowangguli2026uniformcertification");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A common phase aligns the pure vectors so their squared distance is at most twice the infidelity. Cauchy-Schwarz applied to the squared-modulus differences bounds every event probability.",
        H("Fidelity bounds for probabilities"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("mao-uniform-purecontinuity-unitary-mass"),
                DeclarationHandle.Create(Module + ".unitary_mass"),
                H("Unitary mass"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every finite index type, every unitary U and complex amplitude v, the sum of squared moduli is preserved by U."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-purecontinuity-pure-fidelity"),
                DeclarationHandle.Create(Module + ".pure_fidelity"),
                H("Pure fidelity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every pair of finite complex amplitudes, fidelity to the outer product of the second is the squared modulus of their scalar product."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-purecontinuity-mass-smul"),
                DeclarationHandle.Create(Module + ".mass_smul"),
                H("Mass smul"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every finite amplitude v and complex scalar c, the squared mass of c v equals the squared modulus of c times the mass of v."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-purecontinuity-mass-sub"),
                DeclarationHandle.Create(Module + ".mass_sub"),
                H("Mass sub"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The mass of the difference of two arbitrary amplitudes equals their masses added minus twice the real part of their scalar product."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-purecontinuity-phase-alignment"),
                DeclarationHandle.Create(Module + ".phase_alignment"),
                H("Phase alignment"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every two normalized finite complex amplitudes v,w there is a complex scalar c of squared modulus one for which the mass of v-cw is at most twice one minus the squared fidelity."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-purecontinuity-event-phase"),
                DeclarationHandle.Create(Module + ".event_phase"),
                H("Event phase"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every common matrix, amplitude, finite set of bitstrings, and unit-modulus scalar c, the event probability is invariant under scaling the amplitude by c."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-purecontinuity-event-fidelity-bound"),
                DeclarationHandle.Create(Module + ".event_fidelity_bound"),
                H("Event fidelity bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every size n, common unitary U, pair of normalized complex amplitudes v,w and finite labelled outcome event E, the absolute event-probability difference is at most 2 sqrt(2(1-F)), where F is their squared fidelity."))),
                DescribeRole.Theorem)),
        []));
}
