using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.Projection;
internal sealed class EssentialAdversaryMixturesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Essential adversary mixtures in actual shared-private recovery", H("Infinite physical incidence counterfamily to single-adversary dual tests"), Blocks(
            Describe.Lean(DescribeId.Create("actual-essential-adversary-mixture-family"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/EssentialAdversaryMixtures.actual_essential_adversary_mixture_family"),
                H("All individual adversary inequalities pass but no common route exists for every K>=4"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For K ordinary labels of private multiplicity K minus four, one exceptional label of multiplicity 2K minus four, and one highest label of multiplicity 2K minus one, the actual decoder-free dual inequality at success 1/(2K) holds for every normalized probability pair. Finite nonnegative amplitude mass transfer and the exact piecewise rational polynomial comparison establish all single-adversary tests, not only uniform subsets. Yet the actual common shared route cone fails: exact singleton peeling forces the residual capacities below the sharp weighted uniform-adversary bound. The existing complete finite-adversary dual then requires a genuinely mixed obstruction. The explicit rational mixture weights, quantitative optimized-risk gap, and full arbitrary-CPTP physical channel attachment remain separate written mathematics."))), DescribeRole.Theorem))));
}
