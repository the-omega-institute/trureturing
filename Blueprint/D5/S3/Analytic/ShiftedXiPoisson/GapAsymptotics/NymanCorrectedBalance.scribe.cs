using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics;

internal sealed class NymanCorrectedBalanceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanCorrectedBalance.";

    private static DocumentBlock Statement(string id, string theorem, string heading, string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + theorem), H(heading),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Stability of the corrected three-node Nyman balance",
        H("Stability of the corrected three-node Nyman balance"),
        Blocks(
            Statement("uniform-rescaled-correction", "bounded_rescaledGapCorrection",
                "The rescaled correction has uniform bounds",
                "Fix k, c = (2(k+1))^(1/(k+2)), and a correction U(p,q,a) bounded and uniformly Lipschitz in a on [1/2,3/2] when |p|, |q| ≤ 1. For 0 ≤ λ ≤ 1 with λ(3c/2) ≤ 1/2, the rescaled correction g(y) = y^(k+2) U(p,q,1−λ y) is bounded and uniformly Lipschitz on [c/2,3c/2]."),
            Statement("eventual-correction-bound", "eventually_uniform_rescaledGapCorrection",
                "Ordered shrinking gaps satisfy the correction bounds",
                "Let t tend to zero from the right with q(t) tending to zero and eventually 0 < p(t) < q(t). Take λ = (pq(p+q))^(1/(k+2)). The uniform bounds for g hold eventually over the entire band."),
            Statement("balance-on-band", "corrected_gap_balance_on_band",
                "The corrected balance increases on the band",
                "Under the ordered gap-path and bounded Lipschitz correction hypotheses, add N g to the two-term rescaled balance, with N = pq(p+q). The result is eventually continuous and strictly increasing on [c/2,3c/2]. Its value at each fixed y in the band tends to 2y^(k+2)−4(k+1)."),
            Statement("unique-corrected-root", "eventually_unique_corrected_gap_root",
                "The corrected balance has one root on the band",
                "With the same hypotheses, opposite endpoint signs give a root in (c/2,3c/2). Strict increase makes it unique on [c/2,3c/2]."),
            Statement("corrected-root-limit", "corrected_gap_root_tendsto",
                "The corrected roots retain the leading scale",
                "Any eventual family of corrected roots w in the closed band tends to c. The limiting signs at fixed test points on either side of c localize the root."),
            Statement("corrected-displacement", "corrected_gap_displacement",
                "The balance limit determines the displacement limit",
                "Under the same hypotheses, let y tend to c and let w eventually be a root on the closed band. If the corrected balance at y divided by a scale s tends to v, then (y−w)/s tends to v divided by 2(k+2)c^(k+1). The mean-value secant of the two-term balance has this positive limit, and the correction changes it by a quantity tending to zero.")),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/NymanTruncatedBalanceDisplacement"))
        ]));
}
