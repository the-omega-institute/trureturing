using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.UniformCertification;

internal sealed class ExactIdentificationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/UniformCertification/ExactIdentification";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Quantum/maowangguli2026uniformcertification");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The normalized target and the positive trace-one mixed matrix have equal complete uniform laws. Equality of computational and Hadamard distributions for any complex amplitude forces its projector to equal the target.",
        H("Exact six-qubit identification"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("mao-uniform-exactidentification-target"),
                DeclarationHandle.Create(Module + ".target"),
                H("Target"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The normalized target and the positive trace-one mixed matrix have equal complete uniform laws. Equality of computational and Hadamard distributions for any complex amplitude forces its projector to equal the target."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-exactidentification-competitor"),
                DeclarationHandle.Create(Module + ".competitor"),
                H("Competitor"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The normalized target and the positive trace-one mixed matrix have equal complete uniform laws. Equality of computational and Hadamard distributions for any complex amplitude forces its projector to equal the target."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-exactidentification-fidelity"),
                DeclarationHandle.Create(Module + ".fidelity"),
                H("Fidelity"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The normalized target and the positive trace-one mixed matrix have equal complete uniform laws. Equality of computational and Hadamard distributions for any complex amplitude forces its projector to equal the target."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-exactidentification-hadamard-unitary"),
                DeclarationHandle.Create(Module + ".hadamard_unitary"),
                H("Hadamard unitary"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The normalized target and the positive trace-one mixed matrix have equal complete uniform laws. Equality of computational and Hadamard distributions for any complex amplitude forces its projector to equal the target."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-exactidentification-two-basis-unique"),
                DeclarationHandle.Create(Module + ".two_basis_unique"),
                H("Two basis unique"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The normalized target and the positive trace-one mixed matrix have equal complete uniform laws. Equality of computational and Hadamard distributions for any complex amplitude forces its projector to equal the target."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-exactidentification-six-qubit-exact"),
                DeclarationHandle.Create(Module + ".six_qubit_exact"),
                H("Six qubit exact"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The target has unit squared norm, and the mixed competitor is positive semidefinite with trace one. Any complex amplitude whose two labelled laws equal the target has the same outer product. All two-by-two complex unitaries give equal laws on the target and competitor. The squared fidelity is exactly 19798/22201."))),
                DescribeRole.Theorem)),
        []));
}
