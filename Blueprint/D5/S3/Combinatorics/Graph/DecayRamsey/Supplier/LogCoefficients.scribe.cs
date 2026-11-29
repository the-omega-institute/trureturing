using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.DecayRamsey.Supplier;

internal sealed class LogCoefficientsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Eventual logarithmic bounds on multicolor triangle Ramsey numbers.",
        H("Logarithmic Ramsey coefficients"),
        Blocks(
            Describe.Lean(DescribeId.Create("triangle-ramsey-log-coefficients"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/DecayRamsey/Supplier/LogCoefficients.triangleRamseyNumber_log_sharp_coefficients"),
                H("Eventual lower and upper coefficients"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/openai2026multicolortriangleramsey")),
                Blocks(Paragraph(Text("For each positive real ε, all sufficiently large integer color counts k have log Rₖ(3) between (1/3 − ε) times k log k and (1 + ε) times k log k. The lower estimate uses the recursive stage bounds. The upper estimate uses the factorial upper bound."))),
                DescribeRole.Theorem)),
        []));
}
