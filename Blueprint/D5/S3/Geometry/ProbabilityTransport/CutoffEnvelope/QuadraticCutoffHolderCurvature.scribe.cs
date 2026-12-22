using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope;

internal sealed class QuadraticCutoffHolderCurvatureDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffHolderCurvature";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every bounded admissible curvature interval occurs with sub-Lipschitz incoming cutoff profiles.",
        H("Realizing curvature intervals with Hölder incoming densities"),
        Blocks(Describe.Lean(
            DescribeId.Create("quadratic-cutoff-holder-cluster-realization"),
            DeclarationHandle.Create(Gid + ".quadratic_cutoff_holder_cluster_realization"),
            H("A fixed-budget cap with a prescribed ordinary curvature cluster set"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Fix 0<α<1 and 0≤l≤1/4≤u. A single continuous nonnegative cap density f on "
                    + "[−1,1] gives the removal envelope H of −x² at budget B=C((0,1]). The two "
                    + "incoming densities agree on (0,1/2). Each satisfies a pairwise Hölder bound "
                    + "on [0,1/2], with constant 1+32u·8^α. Each is strictly positive on (0,1/2), "
                    + "and each incoming primitive is t²/2+O(t^(1+1/α)) as t tends to zero from above.")),
                Paragraph(Text(
                    "The envelope is C² at 1 with H″(1)=B/2. Anchor the upper-tail quadratic Q at 1. H agrees with Q "
                    + "on [1,2), and (H(1−s)−Q(1−s))/s³ tends to 1/24. For 0<s<1 the actual "
                    + "cutoffs −1+s/2 and s/2 have tail mass B, and both ordinary derivatives "
                    + "exist at 1−s. The quotient (H″(1−s)−B/2)/s is eventually in [l,u], and its "
                    + "right-hand cluster set at zero is exactly [l,u].")),
                Paragraph(Text(
                    "Use the positive pulse profile g at distance min(|x+1|,|x|) from the two "
                    + "incoming origins. The two exchanged intervals carry the same mass, and "
                    + "translation by one turns their first-moment difference into that mass. "
                    + "This gives the cubic coefficient using the primitive limit. The ordinary "
                    + "curvature formula reads the normalized profile at s/2, which preserves its "
                    + "right-hand cluster set."))),
            DescribeRole.Theorem))));
}
