using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class InertIndexCertificateDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite arithmetic endpoints for the auxiliary inert common-index certificate",
        H("Finite arithmetic endpoints for the auxiliary inert common-index certificate"), Blocks(
            Describe.Lean(DescribeId.Create("wss-inert-index-balanced-lower"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/InertIndexCertificate.balanced_collision_lower"),
                H("The balanced collision baseline is a lower bound for every occupancy vector"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Twice the excess over the floor-and-remainder baseline is the sum of consecutive-integer products in the deviations from the lower load. Those products are nonnegative for every integral occupancy, including loads below the baseline."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wss-inert-index-paired-shortfall"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/InertIndexCertificate.even_pair_shortfall"),
                H("Complete the paired allocation one increment per Frobenius orbit"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A fixed child first receives its even floor, and each conjugate child its ordinary floor. The shortfall is even and smaller than twice the orbit count, so each selected child orbit consumes one two-point increment."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wss-inert-index-rational-variance"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/InertIndexCertificate.one_level_budget"),
                H("Adding the one rational point retains a uniform variance bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Propagation under arity at least four bounds paired occupancies by eight thirds from the mean. The one rational point gives one linear term and one constant in the centered square sum; the halved variance is bounded by thirty-two ninths per bin plus nineteen sixths per level."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wss-inert-index-seven-budget"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/InertIndexCertificate.across_levels_sandwich"),
                H("The excess over the summed collision baseline is at most seven times the degree"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For N≥0, suppose the total bin budget is at most 4N/3, the number of levels is at most N/4, and the terminal excess is between zero and N. Each level i must satisfy 0≤Cᵢ−Sᵢ≤(32/9)bᵢ+19/6. The total collision cost plus the terminal excess then lies between the summed baseline and that baseline plus 7N."))), DescribeRole.Theorem))));
}
