using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.UniformCertification;

internal sealed class SixQubitDataDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/UniformCertification/SixQubitData";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ProcessReconstruction/maowangguli2026uniformcertification");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Five products of three singlets and an exact positive coefficient matrix supply the rational witness.",
        H("Six-qubit rational certificate"),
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
                DescribeId.Create("mao-uniform-sixqubitdata-targetcoefficients"),
                DeclarationHandle.Create(Module + ".targetCoefficients"),
                H("Targetcoefficients"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The rational coefficient vector is (3,-4,-3,-8,-5)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-sixqubitdata-mixedcoefficients"),
                DeclarationHandle.Create(Module + ".mixedCoefficients"),
                H("Mixedcoefficients"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The symmetric five-by-five matrix Q has rows (15,-9,-6,-19,-12), (-9,16,8,27,16), (-6,8,9,19,14), (-19,27,19,54,35), and (-12,16,14,35,25)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-sixqubitdata-target-norm"),
                DeclarationHandle.Create(Module + ".target_norm"),
                H("Target norm"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The trace of the unnormalized rational target outer product is 596."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-sixqubitdata-matching-diagonal"),
                DeclarationHandle.Create(Module + ".matching_diagonal"),
                H("Matching diagonal"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every labelled six-bit word, the two rational numerator matrices have the same diagonal entry."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-sixqubitdata-mixed-trace"),
                DeclarationHandle.Create(Module + ".mixed_trace"),
                H("Mixed trace"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The mixed numerator has trace 596, by equality of the diagonal entries."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-sixqubitdata-mixed-positive"),
                DeclarationHandle.Create(Module + ".mixed_positive"),
                H("Mixed positive"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The complex embedding of the normalized rational mixed matrix is positive semidefinite. An exact LDL transpose factorization has positive pivots 15, 53/5, 253/53, 1438/759 and 1407/1438."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-sixqubitdata-gram-fidelity-numerator"),
                DeclarationHandle.Create(Module + ".gram_fidelity_numerator"),
                H("Gram fidelity numerator"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The trace of the product of the two unnormalized rational numerators is 316768."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-sixqubitdata-exact-fidelity"),
                DeclarationHandle.Create(Module + ".exact_fidelity"),
                H("Exact fidelity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The rational trace product of the two normalized matrices is 19798/22201."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-sixqubitdata-exact-infidelity"),
                DeclarationHandle.Create(Module + ".exact_infidelity"),
                H("Exact infidelity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("One minus the rational trace product is 2403/22201."))),
                DescribeRole.Theorem)),
        []));
}
