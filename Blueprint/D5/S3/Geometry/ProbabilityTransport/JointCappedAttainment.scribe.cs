using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class JointCappedAttainmentDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/JointCappedAttainment";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite cap gives a maximizing measure pair on compact support.",
        H("Attainment of capped readout loss"),
        Blocks(Describe.Lean(
            DescribeId.Create("exists-maximizing-capped-pair"),
            DeclarationHandle.Create(Gid + ".exists_maximizing_capped_pair"),
            H("An attained maximum for the measure relaxation"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Fix a compact set on the real line, a readout continuous there, "
                    + "a nonnegative budget and a finite positive cap measure carried by the set. "
                    + "Consider two nonnegative measures carried by the set. They have equal masses "
                    + "and equal first moments. The removal is dominated by the cap, and the common "
                    + "mass is at most half the budget. The added readout minus the removed readout "
                    + "attains a maximum over these pairs.")),
                Paragraph(Text(
                    "The unused portion of the cap is a third positive measure. "
                    + "The sum of that measure and the removal equals the cap. "
                    + "All three measures lie in compact families with bounded mass. "
                    + "The cap equality and moment equalities define closed conditions there.")),
                Paragraph(Text(
                    "Bounded continuous extensions of time and readout preserve their integrals "
                    + "for measures carried by the compact set. "
                    + "Their integrals are continuous in the weak topology. "
                    + "The zero addition and removal make the feasible set nonempty, "
                    + "so the loss attains a maximum."))),
            DescribeRole.Theorem))));
}
