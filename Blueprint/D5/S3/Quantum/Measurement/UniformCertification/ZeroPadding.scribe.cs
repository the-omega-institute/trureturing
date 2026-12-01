using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.UniformCertification;

internal sealed class ZeroPaddingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/UniformCertification/ZeroPadding";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ProcessReconstruction/maowangguli2026uniformcertification");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A common rotation factors between the original six sites and the added zero sites. The ancilla-zero outcome probability measures the mass of the slice at zero, and normalization of that slice reduces low-fidelity separation to six qubits.",
        H("Uniform gaps after zero padding"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("mao-uniform-zeropadding-pad"),
                DeclarationHandle.Create(Module + ".pad"),
                H("Pad"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every k and six-qubit amplitude v, pad is the product of v with the amplitude supported at the all-zero k-bit string, transported through the append equivalence."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-zeropadding-padstate"),
                DeclarationHandle.Create(Module + ".padState"),
                H("Padstate"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Append k zeros to a matrix by the Kronecker product with the pure zero-ancilla projector and reindex by the append equivalence."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-zeropadding-pad-pure"),
                DeclarationHandle.Create(Module + ".pad_pure"),
                H("Pad pure"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every k and amplitude v, padding its outer product equals the outer product of its padded amplitude."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-zeropadding-pad-mass"),
                DeclarationHandle.Create(Module + ".pad_mass"),
                H("Pad mass"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every k and amplitude v, padding preserves the total squared mass."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-zeropadding-padded-ambiguity"),
                DeclarationHandle.Create(Module + ".padded_ambiguity"),
                H("Padded ambiguity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Start with a normalized six-qubit amplitude and a positive semidefinite trace-one matrix with equal Born probabilities for every common single-qubit unitary and every label. For each k, the padded amplitude remains normalized and the padded matrix remains positive semidefinite of trace one. The padded pair still has equal Born probabilities for all such unitaries and all padded labels, and its squared fidelity equals that of the original pair."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-zeropadding-paddedsummary"),
                DeclarationHandle.Create(Module + ".paddedSummary"),
                H("Paddedsummary"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every k, padded amplitude and single-qubit matrix U, the summary contains the labelled first-six marginals for the identity and U, and the all-zero ancillary probability in the computational basis."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-zeropadding-summarysetting-unitary"),
                DeclarationHandle.Create(Module + ".summarySetting_unitary"),
                H("Summarysetting unitary"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("If the supplied single-qubit matrix U is unitary, every summary coordinate selects a unitary, either the identity or U."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-zeropadding-padded-gap"),
                DeclarationHandle.Create(Module + ".padded_gap"),
                H("Padded gap"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Given a single-qubit unitary U, assume a normalized six-qubit target and a positive maximum-norm gap delta in its data for the identity and U for every normalized pure competitor with squared fidelity at most 19/20. There is a positive d, independent of the number of zero qubits, such that every normalized padded-register amplitude with squared fidelity at most 9/10 to the padded target has padded summary distance at least d in the maximum norm."))),
                DescribeRole.Theorem)),
        []));
}
