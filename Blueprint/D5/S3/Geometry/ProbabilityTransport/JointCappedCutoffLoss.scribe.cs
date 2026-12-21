using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class JointCappedCutoffLossDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/JointCappedCutoffLoss";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The difference between a cutoff certificate and a feasible corrected payoff decomposes into four losses on the actual measures.",
        H("Equality and near-optimality at a compact cutoff"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("fixed-slope-loss-identity"),
                DeclarationHandle.Create(Gid + ".fixed_slope_loss_identity"),
                H("Exact loss at a cutoff"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a continuous readout on a compact carrier, take a feasible pair and split "
                    + "the cap into the removal and its unused remainder. The certificate gap "
                    + "equals the added-measure deficit, the cutoff times the unused budget, "
                    + "the removal shortfall below the cutoff, and the unused-capacity surplus "
                    + "above the cutoff. The identity holds for every real cutoff."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("fixed-slope-eq-cutoff-cost-iff"),
                DeclarationHandle.Create(Gid + ".fixed_slope_eq_cutoff_cost_iff"),
                H("All equality cases"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Take the deficit relative to a maximizing corrected readout and use a nonnegative "
                    + "cutoff. Equality puts the addition on the maximum and fills the common budget "
                    + "at a positive cutoff. Removal below the cutoff and unused capacity above it "
                    + "have zero mass. Each part may have mass at the cutoff."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("fixed-slope-violation-mass-le"),
                DeclarationHandle.Create(Gid + ".fixed_slope_violation_mass_le"),
                H("Combined mass of violations"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Fix a positive threshold for the size of a violation. Add the mass of the "
                    + "addition whose deficit reaches that threshold, the removal that far below "
                    + "the cutoff, and the unused cap that far above it. Their sum is at most "
                    + "the certificate gap divided by the threshold."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("fixed-slope-value-eq-cutoff-cost"),
                DeclarationHandle.Create(Gid + ".fixed_slope_value_eq_cutoff_cost"),
                H("Any minimizing cutoff gives the attained value"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Every nonnegative minimizer of the scalar certificate at a maximizing "
                    + "corrected readout gives the original greatest feasible corrected payoff. "
                    + "The scalar objective is identical at any two maximizing readouts."))),
                DescribeRole.Theorem))));
}
