using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.UniformCertification;

internal sealed class SingletActionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/UniformCertification/SingletAction";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Quantum/maowangguli2026uniformcertification");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two-qubit determinant identity for the singlet factors over the three disjoint pairs via a bijection between their ordered sites and the six labels.",
        H("Common-unitary singlet action"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("mao-uniform-singletaction-parallel-columns"),
                DeclarationHandle.Create(Module + ".parallel_columns"),
                H("Parallel columns"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The two-qubit determinant identity for the singlet factors over the three disjoint pairs via a bijection between their ordered sites and the six labels."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-singletaction-parallel-conjugate"),
                DeclarationHandle.Create(Module + ".parallel_conjugate"),
                H("Parallel conjugate"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The two-qubit determinant identity for the singlet factors over the three disjoint pairs via a bijection between their ordered sites and the six labels."))),
                DescribeRole.Theorem)),
        []));
}
