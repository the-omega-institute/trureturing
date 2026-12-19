using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class JointSurvivalReadoutDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/JointSurvivalReadout";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One coupling controls survival and the integrated signed readout tail for the same capped profile.",
        H("Joint stability of survival and signed readout"),
        Blocks(
            Describe.Lean(DescribeId.Create("joint-survival-readout-transport"),
                DeclarationHandle.Create(Gid + ".joint_transport"),
                H("Transport of one profile with both bounds"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let P and Q be finite measures on positive times and let pi couple them. "
                        + "The readouts F and G are integrable on their respective marginals. "
                        + "The paired signed transport theorem gives a single target profile k for a source "
                        + "profile h of zero signed mass. It preserves the absolute cap and gives "
                        + "separate upper bounds on the positive and negative part masses.")),
                    Paragraph(Text(
                        "The two strict threshold indicators disagree on the half-open interval from "
                        + "min(F(w), G(v)) to max(F(w), G(v)). Its length is |F(w) − G(v)|. "
                        + "Integrating the absolute pointwise difference over thresholds bounds the change in the "
                        + "integrated absolute tail. The pointwise difference integral is bounded by the "
                        + "pi integral of the interval length weighted by the magnitude of the source profile. "
                        + "Both differences are therefore bounded by D, the cap times the pi integral of the interval length. "
                        + "The finite first moments and zero signed mass make each tail integrable. "
                        + "The same k controls every nonnegative survival threshold with bound C, "
                        + "the cap times the pi integral of |w − v|/max(w,v)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("shifted-survival-tolerance-comparison"),
                DeclarationHandle.Create(Gid + ".shifted_both"),
                H("Comparison with enlarged survival tolerance"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For each measure, take the supremum of the integrated absolute signed tail over "
                    + "the capped zero-mass profiles with the stated part budgets and survival norm "
                    + "at most epsilon. Nonnegative budgets and tolerance admit the zero profile on both measures. Either supremum at epsilon "
                    + "is at most the other at epsilon + C plus D. The reverse inequality uses "
                    + "the coupling with its coordinates exchanged."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("same-survival-tolerance-comparison"),
                DeclarationHandle.Create(Gid + ".same_tolerance"),
                H("Comparison at the same positive tolerance"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For epsilon > 0, multiply the profile at enlarged tolerance by "
                    + "epsilon/(epsilon + C). Zero signed mass and the cap and budgets are preserved "
                    + "as feasibility conditions. Both norms scale with the profile. The two suprema "
                    + "at epsilon differ by at most epsilon/(epsilon + C) times D plus "
                    + "C/(epsilon + C) times M, where M is the cap "
                    + "times the greater first absolute readout moment. This argument uses the "
                    + "homogeneous survival constraint. An externally prescribed residual requires "
                    + "a separate estimate."))),
                DescribeRole.Theorem))));
}
