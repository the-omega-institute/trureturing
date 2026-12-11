using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;
internal sealed class BipartiteBlochRankDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Actual Bloch rank constrains block-constant Born profiles",
        H("Actual Bloch rank constrains block-constant Born profiles"), Blocks(
            Describe.Lean(DescribeId.Create("bipartite-bloch-born-block"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BipartiteBlochRank.actual_born_block"),
                H("The exact rank condition for two pairs"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Representing each sector by four real three-dimensional Bloch columns forces the square of the common signed cross overlap to equal the product of the two within-pair Born probabilities. The within-pair probabilities must be strictly less than one."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("bipartite-bloch-construct"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BipartiteBlochRank.construct_born_block"),
                H("Construct a sector attaining the rank condition"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The equality is sufficient for the single-sector Gram under the indicated probability bounds. This does not give joint sector phase compatibility."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("bipartite-bloch-half-cross"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BipartiteBlochRank.half_cross_impossible"),
                H("Balanced cross Born entries cannot have two strict within-pair overlaps"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("This rules out the constant one-half cross profile in the four-site two-pair transport fixture with strict within-pair probabilities."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("bipartite-bloch-twin-block"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BipartiteBlochRank.actual_twin_block"),
                H("The rank condition with one twin pair"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The single duplicate-cross-profile pair gives a necessary quadratic identity in the two other cross probabilities and their mutual overlap; this applies to the two-plus-one-plus-one support."))), DescribeRole.Theorem))));
}
