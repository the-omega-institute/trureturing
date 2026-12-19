using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class RestrictedSignedProfileExtensionDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/RestrictedSignedProfileExtension";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A signed profile on a measurable window extends precisely when its mass and deficit fit the two budgets.",
        H("Exact extension capacity for a restricted signed profile"),
        Blocks(
            Describe.Lean(DescribeId.Create("restricted-signed-profile-extension"),
                DeclarationHandle.Create(Gid + ".extension_characterization"),
                H("Feasibility and attainment by a constant on the complement"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let P be a probability measure, S a measurable set, and h a measurable real "
                        + "profile bounded in absolute value by Δ ≥ 0 almost everywhere on S. "
                        + "Integrate the positive and negative parts of h over S against P to obtain "
                        + "p and n. Write b for the reference mass of the complement.")),
                    Paragraph(Text(
                        "A measurable extension agreeing with h almost everywhere on S, with mean "
                        + "zero, absolute value at most Δ almost everywhere, and positive integral "
                        + "at most m, exists exactly when max(p,n) ≤ m and |p − n| ≤ Δb. "
                        + "The constructed extension is constant on the complement and has global "
                        + "positive integral exactly max(p,n).")),
                    Paragraph(Text(
                        "Any zero-mean extension must pay the window deficit p − n outside S. "
                        + "Its positive and negative masses are equal, and each dominates its "
                        + "restriction to S. The least global positive mass is attained by taking "
                        + "the constant (n − p)/b when b is positive. At b = 0 the deficit is zero "
                        + "and the outside constant can be zero. Atoms require no splitting.")),
                    Paragraph(Text(
                        "With density bounds l and u around 1, use Δ = u − l and "
                        + "m = min(1 − l,u − 1). The bounded-density difference equivalence then "
                        + "gives two normalized densities in [l,u]. The contribution of the "
                        + "complement to a weighted survival test still depends on the test "
                        + "integral over that complement."))),
                DescribeRole.Theorem))));
}
