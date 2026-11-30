using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Estimation.SequentialDecisionRisk;

internal sealed class PoissonPhysicalResidualTailDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Estimation/SequentialDecisionRisk/PoissonPhysicalResidualTail";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two Poisson factorial shifts give the strict tail of the physical unmarked signed mass.",
        H("The strict tail of the physical Poisson discrepancy"),
        Blocks(
            Paragraph(Text(
                "Let L be the private return length, A=L−1/2, B=L−1, and p_t the Poisson singleton "
                + "mass at nonnegative intensity t. The unmarked signed mass b_t(k) is p_t(k) "
                + "times A t²+B t−A k(k−1)−B k. The strict signed tail at j sums b_t(k) over k>j. "
                + "The calculation uses the physical field before the upward count correction.")),
            Theorem("strict-tail", "residualTail_eq", "Exact signed tail",
                "For natural L and every natural cutoff j≥1, the strict tail at intensity t equals "
                + "−p_t(j)[A(tj+t²)+Bt]. The identity includes t=0. The Poisson recurrences express "
                + "the tail summand as the difference of two consecutive terms of a summable sequence."),
            Theorem("paired-tail", "paired_residualTail_eq", "Difference of tails at tied labels",
                "Let the two nonnegative intensities be j+h and j−h with real h and j≥1. "
                + "If α p_(j+h)(j)=p_(j−h)(j), then α times the strict tail at j+h minus the strict "
                + "tail at j−h equals −2h p_(j−h)(j)(3Aj+B). The hypotheses allow j−h=0.")))));

    private static DocumentBlock Theorem(string id, string name, string heading, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name), H(heading),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
