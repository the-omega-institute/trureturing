using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class CompactSignedProfileTransferDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/CompactSignedProfileTransfer";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A change of compact reference law transports feasible signed profiles with a common test bound.",
        H("Feasible signed profiles under a compact reference change"),
        Blocks(
            Describe.Lean(DescribeId.Create("compact-signed-profile-transfer"),
                DeclarationHandle.Create(Gid + ".exists_feasible_transfer_of_uniform_cdf_error"),
                H("Uniform Lipschitz test error in both directions"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let A > 0 and let μ be a probability supported on [0,A]. Its closed-ray "
                        + "cumulative mass differs from x/A by at most ε ≥ 0 for x in [0,A]. "
                        + "Use μ and the uniform probability on [0,A] in either order as P and Q. "
                        + "For nonnegative density bounds l,u write m = min(1 − l,u − 1). A profile "
                        + "is feasible when its mean is zero, its absolute value is at most u − l "
                        + "almost everywhere, and its positive part integrates to at most m.")),
                    Paragraph(Text(
                        "Every measurable P-feasible profile has a measurable Q-feasible transfer. "
                        + "The same transfer changes the signed integral of every L-Lipschitz test "
                        + "on [0,A] by at most 2mLAε. Atoms in μ and the cases ε = 0 and m = 0 are "
                        + "included. The two signed integrals only use test values on [0,A].")),
                    Paragraph(Text(
                        "At a common rank t in (0,1), the closed-ray CDF bound puts the generalized "
                        + "quantile within Aε of At. Reweight this coupling separately by two "
                        + "normalized densities whose difference is the source profile. Their "
                        + "target marginals preserve both probability masses and the common "
                        + "density bounds. The difference between test integrals is charged to "
                        + "the original signed profile on the coupling, whose absolute integral "
                        + "is at most 2m.")),
                    Paragraph(Text(
                        "The quadratic positive-part survival test with threshold y has Lipschitz "
                        + "constant at most B²A on [0,A], uniformly for y ≥ 0. The compact comparison "
                        + "leaves compensation outside the window and the full recovery coefficient open."))),
                DescribeRole.Theorem))));
}
