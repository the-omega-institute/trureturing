using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.UniformCertification;

internal sealed class SingletActionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/UniformCertification/SingletAction";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ProcessReconstruction/maowangguli2026uniformcertification");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two-qubit determinant identity for the singlet factors over the three disjoint pairs via a bijection between their ordered sites and the six labels.",
        H("Common-unitary singlet action"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("mao-uniform-sixqubitdata-singletcolumns"),
                DeclarationHandle.Create(Module + ".singletColumns"),
                H("Singletcolumns"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The rational column at each matching is the product over its three pairs of the difference of their two bits."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-singletaction-parallel-columns"),
                DeclarationHandle.Create(Module + ".parallel_columns"),
                H("Parallel columns"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every two-by-two complex matrix U, multiplication of V on the left by the sixfold common tensor power equals det(U) cubed times V."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-singletaction-parallel-conjugate"),
                DeclarationHandle.Create(Module + ".parallel_conjugate"),
                H("Parallel conjugate"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every unitary U and arbitrary five-by-five complex A, conjugation of V A V* by the common tensor equals V A V*, because the determinant factor has modulus one."))),
                DescribeRole.Theorem)),
        []));
}
