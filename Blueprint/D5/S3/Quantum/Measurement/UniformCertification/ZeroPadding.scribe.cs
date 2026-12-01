using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.UniformCertification;

internal sealed class ZeroPaddingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/UniformCertification/ZeroPadding";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Quantum/maowangguli2026uniformcertification");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A common rotation factors between the original six sites and the added zero sites. The ancilla-zero outcome probability measures the mass of the slice at zero, and normalization of that slice reduces low-fidelity separation to six qubits.",
        H("Uniform gaps after zero padding"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("mao-uniform-zeropadding-pad"),
                DeclarationHandle.Create(Module + ".pad"),
                H("Pad"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A common rotation factors between the original six sites and the added zero sites. The ancilla-zero outcome probability measures the mass of the slice at zero, and normalization of that slice reduces low-fidelity separation to six qubits."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-zeropadding-padstate"),
                DeclarationHandle.Create(Module + ".padState"),
                H("Padstate"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A common rotation factors between the original six sites and the added zero sites. The ancilla-zero outcome probability measures the mass of the slice at zero, and normalization of that slice reduces low-fidelity separation to six qubits."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-zeropadding-pad-pure"),
                DeclarationHandle.Create(Module + ".pad_pure"),
                H("Pad pure"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A common rotation factors between the original six sites and the added zero sites. The ancilla-zero outcome probability measures the mass of the slice at zero, and normalization of that slice reduces low-fidelity separation to six qubits."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-zeropadding-pad-mass"),
                DeclarationHandle.Create(Module + ".pad_mass"),
                H("Pad mass"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A common rotation factors between the original six sites and the added zero sites. The ancilla-zero outcome probability measures the mass of the slice at zero, and normalization of that slice reduces low-fidelity separation to six qubits."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-zeropadding-padded-ambiguity"),
                DeclarationHandle.Create(Module + ".padded_ambiguity"),
                H("Padded ambiguity"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A common rotation factors between the original six sites and the added zero sites. The ancilla-zero outcome probability measures the mass of the slice at zero, and normalization of that slice reduces low-fidelity separation to six qubits."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-zeropadding-paddedsummary"),
                DeclarationHandle.Create(Module + ".paddedSummary"),
                H("Paddedsummary"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A common rotation factors between the original six sites and the added zero sites. The ancilla-zero outcome probability measures the mass of the slice at zero, and normalization of that slice reduces low-fidelity separation to six qubits."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-zeropadding-summarysetting-unitary"),
                DeclarationHandle.Create(Module + ".summarySetting_unitary"),
                H("Summarysetting unitary"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A common rotation factors between the original six sites and the added zero sites. The ancilla-zero outcome probability measures the mass of the slice at zero, and normalization of that slice reduces low-fidelity separation to six qubits."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-zeropadding-padded-gap"),
                DeclarationHandle.Create(Module + ".padded_gap"),
                H("Padded gap"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("There exists a positive real d, independent of the number of zero qubits, such that every normalized complex competitor with padded fidelity at most 9/10 has summary distance at least d in the maximum norm."))),
                DescribeRole.Theorem)),
        []));
}
