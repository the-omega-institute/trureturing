using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope;

internal sealed class DerivativesDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/Derivatives";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The cutoff moment endpoints determine the ordinary one-sided derivatives of the fixed-slope optimum.",
        H("Moment differences and the one-sided slopes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("qualifying-cutoff-defect-interval"),
                DeclarationHandle.Create(Gid + ".qualifying_cutoff_defect_interval"),
                H("All first-moment differences at an attaining pair"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Fix a slope for a continuous readout on a nonempty compact real carrier and a finite "
                    + "cap carried by it. A qualifying cutoff brackets the prescribed common mass with its "
                    + "strict and closed tail masses. At zero cutoff use the smaller of the budget and total "
                    + "cap mass. The attainable differences are the closed interval from the least addition "
                    + "moment minus the greatest removal moment to the greatest addition moment minus the "
                    + "least removal moment. Common padding retains the moment difference and the corrected "
                    + "payoff of any slack attainer at zero cutoff."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("qualifying-cutoff-derivatives"),
                DeclarationHandle.Create(Gid + ".qualifying_cutoff_derivatives"),
                H("The ordinary left and right derivatives"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "With the same compact carrier, readout, cap, budget and qualifying cutoff, the "
                    + "fixed-slope maximum is the envelope of affine payoffs indexed by the compact feasible "
                    + "moment and readout image. The ordinary left derivative is the least removal moment "
                    + "minus the greatest addition moment. The ordinary right derivative is the greatest "
                    + "removal moment minus the least addition moment. Both derivatives are zero at zero mass."))),
                DescribeRole.Theorem))));
}
