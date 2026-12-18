using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;
internal sealed class BargmannGlobalFlipPartitionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Global Bargmann flip support on coherent site sets",
        H("Global Bargmann flip support on coherent site sets"), Blocks(
            Describe.Lean(DescribeId.Create("mub-global-flip-one-class"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BargmannGlobalFlipPartition.unique_nonzero_class"),
                H("Local triangle constraints force one global active character"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Using the common sector square-class span from the mixed Gram determinant, this gives global rank increase at most one even for repeated Born triples. The physical and multiquadratic inputs are supplied by the written assembly."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-global-flip-born-block"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BargmannGlobalFlipPartition.cross_block_born_constant"),
                H("Repeated Born profiles exhaust each active block pair"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Unflipped pairs form an equivalence relation. The double-flip identity makes the ordered Born triple constant across every pair of distinct equivalence classes."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-global-uniform-flip-obstruction"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BargmannGlobalFlipPartition.opposite_pair_prevents_triple"),
                H("A repeated opposite pair cannot participate in a triple flip"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In a four-site all-active uniform Born pattern it forces every triangle to orient cyclically, an impossible four-site tournament. The product calculation and tournament contradiction are native; the chart assembly is written."))), DescribeRole.Theorem))));
}
