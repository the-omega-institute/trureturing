using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Estimation.SequentialDecisionRisk;

internal sealed class PoissonEndpointDeletionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact flow and clipping for a count-deletion kernel with two free endpoints.",
        H("Poisson endpoint deletion"),
        Blocks(
            Definition("endpoint-mass", "endpointMass", "One free endpoint",
                "For return length L and base u ≥ 0, endpoint r has weight u^r divided by the sum "
                + "of u^i over 0 ≤ i < L. The exponent zero contributes one at u = 0."),
            Definition("joint-mass", "jointMass", "The reference law",
                "A state (r,s,k) records the two free endpoint lengths and the number of complete "
                + "returns. The two endpoint masses and the Poisson singleton of intensity τ are "
                + "multiplied. The one-loop experiment of horizon N uses u^L = τ/N."),
            Theorem("joint-mass-probability", "jointMass_probability", "The reference law is normalized",
                "For L > 0, every joint singleton mass is nonnegative and the family has sum one."),
            Definition("deletion-rate", "q", "The four possible deletions",
                "From (r,s,k), deleting two complete returns has rate (L − 1/2)k(k − 1), "
                + "and deleting one has rate (L − 1)k. These two transitions preserve the endpoints. "
                + "A transition that deletes one complete return and shortens exactly one endpoint "
                + "has rate k for each choice of the shorter length. The count guards exclude "
                + "unavailable deletions and every other rate is zero."),
            Definition("endpoint-tail", "endpointTail", "Longer endpoints contributing to inflow",
                "For a destination endpoint r, the geometric tail is the sum of u^j over "
                + "1 ≤ j ≤ L − 1 − r, with zero for an empty range."),
            Theorem("incoming-mass", "incoming_mass", "Exact inflow at a destination",
                "At (r,s,k), multiply the joint singleton mass by the sum of four terms. "
                + "They are (L − 1/2)τ², (L − 1)τ, τ times the tail at r, and τ times the tail at s. "
                + "The Poisson factorial shifts and the reindexing of longer endpoints give "
                + "the product identity also at zero intensity and at vanishing singleton masses."),
            Definition("outgoing-rate", "outgoingRate", "The rate leaving a source",
                "At (r,s,k) the rate is (L − 1/2)k(k − 1) + (L − 1 + r + s)k."),
            Definition("row-states", "rowStates", "A finite carrier of each row",
                "The carrier contains all endpoint pairs and all counts up to the source count, "
                + "including the source itself."),
            Theorem("outgoing-mass", "outgoing_mass", "Exact outgoing mass",
                "Summing the deletion rates over the full destination space gives the outgoing rate. "
                + "There are exactly r shorter first endpoints and s shorter second endpoints. "
                + "Counts zero and one are included."),
            Definition("generator", "Q", "The signed generator",
                "Subtract the outgoing rate from the diagonal of the deletion rates."),
            Definition("clipped-row", "clippedRow", "The clipped one-jump row",
                "Divide the rates by M = max(N,a), where a is the outgoing rate. The source "
                + "receives the holding mass 1 − a/M."),
            Definition("signed-row", "signedRow", "The signed Euler row",
                "Add the identity row to the generator row divided by N."),
            Theorem("clipped-row-probability", "clippedRow_probability", "Clipping yields probability rows",
                "For each source and each N > 0 the clipped row has nonnegative entries and "
                + "sums to one over the full destination space."),
            Theorem("clipping-row-l-one", "clipping_row_l1", "Exact error of clipping",
                "For each source and N > 0 the L1 distance to the signed Euler row is "
                + "2 max(a/N − 1, 0), bounded by 2(a/N)². The increase at the source and "
                + "the aggregate decrease at off-diagonal destinations agree."))));

    private static DocumentBlock Definition(string id, string name, string heading, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name), H(heading),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string heading, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name), H(heading),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
