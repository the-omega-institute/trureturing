using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.UniformCertification;

internal sealed class UniformBornDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/UniformCertification/UniformBorn";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Quantum/maowangguli2026uniformcertification");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform measurements act by the same two-by-two operator on every labelled qubit. The tensor product respects multiplication and the adjoint.",
        H("Uniform measurement laws"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("mao-uniform-uniformborn-parallel"),
                DeclarationHandle.Create(Module + ".parallel"),
                H("Parallel"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Uniform measurements act by the same two-by-two operator on every labelled qubit. The tensor product respects multiplication and the adjoint."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-uniformborn-born"),
                DeclarationHandle.Create(Module + ".born"),
                H("Born"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Uniform measurements act by the same two-by-two operator on every labelled qubit. The tensor product respects multiplication and the adjoint."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-uniformborn-parallel-one"),
                DeclarationHandle.Create(Module + ".parallel_one"),
                H("Parallel one"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Uniform measurements act by the same two-by-two operator on every labelled qubit. The tensor product respects multiplication and the adjoint."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-uniformborn-parallel-unitary"),
                DeclarationHandle.Create(Module + ".parallel_unitary"),
                H("Parallel unitary"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Uniform measurements act by the same two-by-two operator on every labelled qubit. The tensor product respects multiplication and the adjoint."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-uniformborn-born-pure"),
                DeclarationHandle.Create(Module + ".born_pure"),
                H("Born pure"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Uniform measurements act by the same two-by-two operator on every labelled qubit. The tensor product respects multiplication and the adjoint."))),
                DescribeRole.Theorem)),
        []));
}
