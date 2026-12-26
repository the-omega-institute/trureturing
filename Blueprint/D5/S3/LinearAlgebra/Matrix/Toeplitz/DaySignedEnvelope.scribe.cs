using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix.Toeplitz;

internal sealed class DaySignedEnvelopeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A signed-mode expansion for all sizes.",
        H("A signed-mode expansion for all sizes"),
        Blocks(Describe.Lean(
            DescribeId.Create("exists-small-pos-signedenvelope"),
            DeclarationHandle.Create("D5/S3/LinearAlgebra/Matrix/Toeplitz/DaySignedEnvelope.exists_small_pos_signedEnvelope"),
            H("A signed-mode expansion for all sizes"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/LinearAlgebra/alekseyevkhomovsky2026structuredrecurrences")),
            Blocks(Paragraph(Text("On one small positive interval for each exponent, the undamped determinants expand in signed product bases with complex polynomial envelopes. Every envelope has its exact maximal degree and is nonzero, including the degree-zero case. The formula holds for every natural size, including zero."))),
            DescribeRole.Theorem))));
}
