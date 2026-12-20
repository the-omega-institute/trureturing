using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;
internal sealed class BipartiteBlochRankDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Actual Bloch rank constrains block-constant Born profiles",
        H("Actual Bloch rank constrains block-constant Born profiles"), Blocks(
            Describe.Lean(DescribeId.Create("bipartite-bloch-born-block"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BipartiteBlochRank.actual_born_block"),
                H("The exact rank condition for two pairs"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Assume the Gram of four real three-dimensional Bloch columns has the two-pair block form, with within-pair entries 2a−1 and 2b−1 and all four cross entries 2p−1. If a and b are both below one, then (2p−1)² = ab. In particular a constant one-half cross probability forces ab = 0 and excludes a two-pair profile with both a and b strictly between zero and one."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("bipartite-bloch-construct"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BipartiteBlochRank.born_block_realizable_iff"),
                H("The rank condition characterizes single-sector realization"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For both within-pair probabilities in the interval from zero up to one, excluding one, the relation exactly characterizes realization by four columns in real three-space. The construction handles a zero within-pair probability directly. Joint compatibility of sector phases and transport remains outside this single-sector statement."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("bipartite-bloch-twin-block"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BipartiteBlochRank.actual_twin_block"),
                H("The rank condition with one twin pair"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use the unit-diagonal Gram of four real three-dimensional columns. The twin pair has signed inner product u≠1. The two twins have the same signed overlaps c and d with the first and second singleton columns, whose mutual signed overlap is e. Then (1+u)(1−e²)=2(c²+d²−2cde)."))), DescribeRole.Theorem))));
}
