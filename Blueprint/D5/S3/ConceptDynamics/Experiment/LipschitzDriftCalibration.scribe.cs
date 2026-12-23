using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Experiment;

internal sealed class LipschitzDriftCalibrationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact gain set for bounded errors and a common drift of bounded slope.",
        H("Calibration across observation times"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("drift-feasible-iff"),
                DeclarationHandle.Create("D5/S3/ConceptDynamics/Experiment/LipschitzDriftCalibration.feasible_iff"),
                H("Pairwise consistency under a Lipschitz drift bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Given a finite nonempty family of real sample times, subtract the gain-scaled template from every reading. A single drift and individually bounded errors explain these residuals exactly when every pairwise residual difference is bounded by the two error tolerances plus the drift rate times the absolute time difference.")),
                    Paragraph(Text("The maximum of the downward cones from the lower residual endpoints is a global Lipschitz drift. Each cone controls its own lower endpoint and the pairwise inequalities control every upper endpoint. Repeated times share a drift value and add no drift allowance. The interval selection principle appears in Proposition 2.9 of https://arxiv.org/abs/2306.14042.")),
                    Paragraph(Text("The compact retarded source provides early and late zero-response windows around a nonzero tide. The deterministic test applies to reduced four-cell readings with a common drift on the actual acquisition clock and independently justified tolerances.")),
                    Paragraph(Text("Retarded and rational replay https://github.com/the-omega-institute/trureturing-experiments/blob/eefec2f106d5b13c7d9a0c33290b8368fd7041df/experiments/quantum-geometry/compact-ward-density/README.md"))),
                DescribeRole.Theorem)), []));
}
