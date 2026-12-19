using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class AtomicSurvivalEpigraphDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/AtomicSurvivalEpigraph";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The best uniform correction for a finite atomic reference measure has finite primal and dual certificates.",
        H("Finite optimization of atomic survival correction"),
        Blocks(
            Describe.Lean(DescribeId.Create("atomic-sup-epigraph"),
                DeclarationHandle.Create(Gid + ".atomic_sup_epigraph"),
                H("Exact epigraph on the threshold grid"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Use finitely many distinct positive sites wᵢ with positive masses mᵢ. "
                        + "The finite knot set contains zero and all the sites. The residual R is affine "
                        + "on each closed interval between consecutive knots and constant after the last knot. "
                        + "For any error level e, the existence of a correction with uniform error at most e "
                        + "over all nonnegative thresholds is equivalent to feasibility of the following finite constraints.")),
                    Paragraph(Text(
                        "The positive and negative masses pᵢ and nᵢ are nonnegative and satisfy "
                        + "pᵢ+nᵢ ≤ Δmᵢ. Their difference sums to the required signed mass, and their two "
                        + "sums are bounded by their respective budgets. At each nonnegative knot t, require "
                        + "|R(t)+∑ᵢ(pᵢ−nᵢ) max(1−t/wᵢ,0)| ≤ e. The resulting profile takes the value "
                        + "(pᵢ−nᵢ)/mᵢ at wᵢ. Overlap of the two masses at one site can only consume budget.")),
                    Paragraph(Text(
                        "Between adjacent knots the signed residual is affine. Its absolute value is bounded "
                        + "by the larger absolute endpoint value. Beyond the final knot the survival contribution "
                        + "vanishes and the residual is constant."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("atomic-lp-certificate"),
                DeclarationHandle.Create(Gid + ".atomic_lp_certificate"),
                H("Attainment and a matching dual certificate"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Under the same site and residual assumptions, suppose at least one profile is feasible. "
                        + "The finite program minimizes the nonnegative error coordinate e. Its rows are the site "
                        + "caps, the two inequalities specifying the signed mass, the two part budgets, and "
                        + "the two inequalities at each nonnegative knot. Write these rows as A x ≤ b with "
                        + "objective c·x, where c selects e.")),
                    Paragraph(Text(
                        "There is a feasible profile attaining the smallest uniform error and a nonnegative "
                        + "dual vector y with −Aᵀ y ≤ c. The attained error equals −b·y. Every dual vector "
                        + "satisfying these inequalities gives a lower bound by the same objective formula.")),
                    Paragraph(Text(
                        "Finite strong duality gives matching values after embedding the real coefficients into "
                        + "the extended linear program. The zero dual vector supplies dual feasibility because "
                        + "the objective coefficients are nonnegative. Weak duality and the epigraph equivalence "
                        + "transfer the two certificate bounds to the original atomic profiles."))),
                DescribeRole.Theorem))));
}
