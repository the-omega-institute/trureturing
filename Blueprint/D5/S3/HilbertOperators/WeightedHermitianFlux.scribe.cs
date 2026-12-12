using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.HilbertOperators;

internal sealed class WeightedHermitianFluxDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A Hermitian Schrödinger system has an exact weighted probability derivative controlled by the local weighted row sums.",
        H("Weighted Hermitian flux"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-probability-derivative"),
                DeclarationHandle.Create("D5/S3/HilbertOperators/WeightedHermitianFlux.weighted_probability_derivative"),
                H("Weighted probability flux and local shell bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a finite Hermitian matrix, real coordinate weights and a differentiable Schrödinger state, the derivative of the weighted squared norm equals the antisymmetrized sum of edge currents.")),
                    Paragraph(Text("The absolute current is bounded by the local weighted matrix row sums times the squared coordinate norms. The row envelope can be zero away from the occupation shell where the cutoff weight varies.")),
                    Paragraph(Text("This estimate applies to the finite occupation tests of the radiation quartic and underlies the time-integrated shell mass criterion."))),
                DescribeRole.Theorem)
        ), []));
}
