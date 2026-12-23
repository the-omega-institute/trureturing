using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Experiment;

internal sealed class TwoFactorInteractionCalibrationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four readings at two settings of each factor give an exact feasible gain set.",
        H("Two-factor calibration with bounded errors"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("two-factor-feasible-iff"),
                DeclarationHandle.Create("D5/S3/ConceptDynamics/Experiment/TwoFactorInteractionCalibration.feasible_iff"),
                H("Exact consistency of the two-factor gain"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Give each of two preparation settings two further readings at different apparatus settings. For any real gain, the observations fit the known template times that gain plus arbitrary additive setting offsets and bounded cell errors exactly when the absolute alternating residual is at most the sum of the four nonnegative bounds.")),
                    Paragraph(Text("The alternating sum cancels the offsets. To attain every admissible residual, distribute its magnitude proportionally to the four bounds and use the checkerboard signs. If all bounds vanish, the residual must vanish. The remaining table then has zero alternating sum and decomposes as a row effect plus a column effect.")),
                    Paragraph(Text("An application actively rotates a prescribed compact stress source by a quarter turn about the sight line with the detector basis fixed. The feasible gain set checks consistency with an independently specified signed response. A joint preparation and orientation nuisance of the same parity must be covered by the error bounds.")),
                    Paragraph(Text("Retarded and rational replays https://github.com/the-omega-institute/trureturing-experiments/blob/2bc0a13188c5604a6356db6735835bfea7bd03a5/experiments/quantum-geometry/compact-ward-density/README.md"))),
                DescribeRole.Theorem)), []));
}
