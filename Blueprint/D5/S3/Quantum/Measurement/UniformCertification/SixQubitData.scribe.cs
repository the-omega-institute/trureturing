using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.UniformCertification;

internal sealed class SixQubitDataDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/UniformCertification/SixQubitData";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Quantum/maowangguli2026uniformcertification");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Five products of three singlets and an exact positive coefficient matrix supply the rational witness.",
        H("Six-qubit rational certificate"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("mao-uniform-sixqubitdata-singletcolumns"),
                DeclarationHandle.Create(Module + ".singletColumns"),
                H("Singletcolumns"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Five products of three singlets and an exact positive coefficient matrix supply the rational witness."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-sixqubitdata-targetcoefficients"),
                DeclarationHandle.Create(Module + ".targetCoefficients"),
                H("Targetcoefficients"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Five products of three singlets and an exact positive coefficient matrix supply the rational witness."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-sixqubitdata-mixedcoefficients"),
                DeclarationHandle.Create(Module + ".mixedCoefficients"),
                H("Mixedcoefficients"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Five products of three singlets and an exact positive coefficient matrix supply the rational witness."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-sixqubitdata-target-norm"),
                DeclarationHandle.Create(Module + ".target_norm"),
                H("Target norm"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Five products of three singlets and an exact positive coefficient matrix supply the rational witness."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-sixqubitdata-matching-diagonal"),
                DeclarationHandle.Create(Module + ".matching_diagonal"),
                H("Matching diagonal"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Five products of three singlets and an exact positive coefficient matrix supply the rational witness."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-sixqubitdata-mixed-trace"),
                DeclarationHandle.Create(Module + ".mixed_trace"),
                H("Mixed trace"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Five products of three singlets and an exact positive coefficient matrix supply the rational witness."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-sixqubitdata-mixed-positive"),
                DeclarationHandle.Create(Module + ".mixed_positive"),
                H("Mixed positive"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Five products of three singlets and an exact positive coefficient matrix supply the rational witness."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-sixqubitdata-gram-fidelity-numerator"),
                DeclarationHandle.Create(Module + ".gram_fidelity_numerator"),
                H("Gram fidelity numerator"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Five products of three singlets and an exact positive coefficient matrix supply the rational witness."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-sixqubitdata-exact-fidelity"),
                DeclarationHandle.Create(Module + ".exact_fidelity"),
                H("Exact fidelity"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Five products of three singlets and an exact positive coefficient matrix supply the rational witness."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-sixqubitdata-exact-infidelity"),
                DeclarationHandle.Create(Module + ".exact_infidelity"),
                H("Exact infidelity"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Five products of three singlets and an exact positive coefficient matrix supply the rational witness."))),
                DescribeRole.Theorem)),
        []));
}
