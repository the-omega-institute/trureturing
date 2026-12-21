using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class JointCappedTwoAtomDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/JointCappedTwoAtom";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Common padding and Jensen's inequality give the exact capped value for two endpoint atoms.",
        H("Exact capped transport with two endpoint atoms"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("common-padding"),
                DeclarationHandle.Create(Gid + ".exists_common_padding"),
                H("Padding up to a prescribed common mass"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let the real carrier be compact, the readout continuous there, and the "
                    + "finite cap supported there. A target mass between the original common "
                    + "mass and both the budget and cap mass can be reached by adding the "
                    + "same submeasure of the unused cap to each side. Feasibility, the "
                    + "moment defect and the readout difference are preserved."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exact-max-at-mean"),
                DeclarationHandle.Create(Gid + ".exact_max_at_mean"),
                H("Value at a maximizing feasible mean"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "On the unit interval with continuous concave readout, nonnegative endpoint "
                    + "capacities and positive saturated mass, maximize the gap above the endpoint "
                    + "chord on the interval of means permitted by those capacities. The exact "
                    + "constrained value is the gap at that mean times the saturated mass. "
                    + "Endpoint removal and Dirac addition at that mean attain it. Common "
                    + "padding handles smaller masses, and Jensen's inequality bounds addition "
                    + "at any fixed mean."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exists-exact-max"),
                DeclarationHandle.Create(Gid + ".exists_exact_max"),
                H("Existence of an attaining mean and measure pair"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "With the same hypotheses and positive saturated mass, the feasible mean "
                    + "interval is nonempty and compact. The continuous chord gap attains its "
                    + "maximum there, and the indicated Dirac addition and endpoint removal "
                    + "have equal first moments and the required common mass."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exact-max-zero"),
                DeclarationHandle.Create(Gid + ".exact_max_zero"),
                H("Zero saturated mass"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For nonnegative capacities and budget, if the smaller of the budget and "
                    + "total capacity is zero, the equal-moment maximum is zero. The zero pair "
                    + "attains it for every real readout on the carrier."))),
                DescribeRole.Theorem))));
}
