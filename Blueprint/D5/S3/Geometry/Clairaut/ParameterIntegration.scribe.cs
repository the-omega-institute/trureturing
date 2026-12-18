using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Clairaut;

internal sealed class ParameterIntegrationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Smooth parameters at a collapsed interval.",
        H("Smooth parameters at a collapsed interval"),
        Blocks(Describe.Lean(
            DescribeId.Create("result"),
            DeclarationHandle.Create("D5/S3/Geometry/Clairaut/ParameterIntegration.intervalIntegral_factor_coalescing"),
            H("Smooth parameters at a collapsed interval"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/LieTheory/omegainstitute2026quantumgeometry")),
            Blocks(Paragraph(Text("The interval integral of a jointly smooth kernel is the signed range times an"
                + " averaged kernel. When the endpoints coincide, the average takes the original"
                + " kernel value there. A compact unit interval provides the common domination"
                + " needed for joint derivatives. The same construction gives division by a scale"
                + " through its zero face. The scalar inverse keeps the other parameters fixed."))),
            DescribeRole.Theorem))));
}
