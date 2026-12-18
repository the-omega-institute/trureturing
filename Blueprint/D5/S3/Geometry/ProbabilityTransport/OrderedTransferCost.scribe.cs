using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class OrderedTransferCostDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/OrderedTransferCost";
    private const string Digest =
        "The absolute-distance cost of a mass transfer across an ordered cut is an extended excess integral.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "analytic-inequality"),
        H("The transport cost of an ordered mass transfer"),
        Blocks(Describe.Lean(
            DescribeId.Create("ordered-transfer-cost"),
            DeclarationHandle.Create(Gid + ".ordered_transfer_cost"),
            H("Exact cost across the cut"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let C be a finite measure on the real line and let L and H be probability "
                    + "measures. For a cut c, let L be supported on the left closed half-line and H "
                    + "on the right closed half-line, up to null sets. For transmitted mass m ≥ 0, "
                    + "the infimum of the absolute-distance cost between C+mL and C+mH equals m "
                    + "times the sum of the extended integrals of c−x under L and y−c under H.")),
                Paragraph(Text(
                    "A coupling uses the diagonal for C and the product of L and H for the "
                    + "transferred mass. Its cost attains the stated value. Bounded 1-Lipschitz "
                    + "truncations of x−c give the opposite inequality for every coupling. "
                    + "Their marginal integrals cancel the common measure before taking the "
                    + "monotone limit of the two nonnegative excesses. For m above zero, an "
                    + "infinite excess on either side forces infinite cost."))),
            DescribeRole.Theorem))));
}
