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
                Blocks(Paragraph(Text("For every k, the padded target is normalized, the padded mixed matrix is positive semidefinite with trace one, every uniform unitary gives identical labelled Born probabilities, and the squared fidelity remains 19798/22201."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-zeropadding-paddedsummary"),
                DeclarationHandle.Create(Module + ".paddedSummary"),
                H("Paddedsummary"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every k and padded amplitude, the summary contains the labelled first-six marginal probabilities in each of two bases and the all-zero ancillary probability in the computational basis."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-zeropadding-summarysetting-unitary"),
                DeclarationHandle.Create(Module + ".summarySetting_unitary"),
                H("Summarysetting unitary"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every summary coordinate selects a unitary setting: identity or Hadamard."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-zeropadding-padded-gap"),
                DeclarationHandle.Create(Module + ".padded_gap"),
                H("Padded gap"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("There exists a positive real d, independent of the number of zero qubits, such that every normalized complex competitor with padded fidelity at most 9/10 has summary distance at least d in the maximum norm."))),
                DescribeRole.Theorem)),
        []));
}
