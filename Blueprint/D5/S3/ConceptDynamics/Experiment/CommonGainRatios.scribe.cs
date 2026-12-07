using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Experiment;

internal sealed class CommonGainRatiosDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One reference reading gives an exact joint test for ratios with bounded errors and unknown common gain.",
        H("Joint feasibility of detector ratios"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("common-gain-ratios-compatibility"),
                DeclarationHandle.Create("D5/S3/ConceptDynamics/Experiment/CommonGainRatios.compatible_iff"),
                H("Joint ratio feasibility at the common gain floor"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Every observed ratio divides a numerator reading by the same reference reading. Assume a positive lower bound on the gain and enough clearance to keep the reference reading positive over its permitted error interval.")),
                    Paragraph(Text("If the observed ratios are possible at any gain above the floor, multiply all errors and readings by the floor divided by that gain. The ratios stay fixed and the absolute error bounds still hold. The resulting reference reading lies within the reference bounds at the floor.")),
                    Paragraph(Text("Conversely, one reference value in that interval must satisfy all numerator residual bounds when multiplied by their respective ratios. It determines errors that realize the ratios at the gain floor. For a fixed candidate ratio vector, all these inequalities constrain the same scalar reference value."))),
                DescribeRole.Theorem)), []));
}
