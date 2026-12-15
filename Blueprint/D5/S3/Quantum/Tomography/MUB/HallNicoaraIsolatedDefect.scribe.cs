using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Tomography.MUB;

internal sealed class HallNicoaraIsolatedDefectDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Tomography/MUB/HallNicoaraIsolatedDefect";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumContext/hallnicoara2026isolatedhadamard");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module,
            "Prove isolation with positive defect for a complex Hadamard matrix.",
            "exact-kernel-verified-isolation-proof"),
        H("An isolated complex Hadamard matrix with positive defect"),
        Blocks(
            Describe.Lean(DescribeId.Create("hall-nicoara-isolated-defect-claim"),
                DeclarationHandle.Create(Module + ".claim"),
                H("An isolated dephased matrix with a nonzero tangent"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "There exists a square complex matrix of positive order with unit-modulus "
                        + "entries, orthogonal rows and first row and column equal to one. It has a "
                        + "nonzero real tangent with zero first row and column that solves the "
                        + "linearized row equations. In some entrywise neighborhood, the matrix is "
                        + "the only dephased complex Hadamard matrix."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("hall-nicoara-isolated-defect-result"),
                DeclarationHandle.Create(Module + ".result"),
                H("Existence of an isolated matrix with positive defect"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "The witness has order thirteen. The matrix and tangent use the exponent and integer tables of Hall and "
                        + "Nicoara. A finite-field certificate reduces a square minor of the "
                        + "linearized row equations and checks that its pivots are nonzero.")),
                    Paragraph(Text(
                        "A linear combination cancels the first-order row equations. Compactness "
                        + "of normalized chords would give a tangent of norm one with vanishing "
                        + "second-order obstruction. The kernel is a line, and the quadratic "
                        + "coefficient on its generator is nonzero."))),
                DescribeRole.Theorem))));
}
