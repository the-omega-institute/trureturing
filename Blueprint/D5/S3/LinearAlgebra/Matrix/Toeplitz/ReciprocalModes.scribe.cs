using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix.Toeplitz;

internal sealed class ReciprocalModesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Separation after transcendental evaluation.",
        H("Separation after transcendental evaluation"),
        Blocks(Describe.Lean(
            DescribeId.Create("distantfactor-mode-bases-injective"),
            DeclarationHandle.Create("D5/S3/LinearAlgebra/Matrix/Toeplitz/ReciprocalModes.distantFactor_mode_bases_injective"),
            H("Separation after transcendental evaluation"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/LinearAlgebra/alekseyevkhomovsky2026structuredrecurrences")),
            Blocks(Paragraph(Text("At a positive transcendental parameter with the specified ordered negative roots, numerical evaluation embeds the rational function field. Splitting-field embeddings transfer the Laurent-order computation to these real roots, distinguishing the products with different integer exponents."))),
            DescribeRole.Theorem))));
}
