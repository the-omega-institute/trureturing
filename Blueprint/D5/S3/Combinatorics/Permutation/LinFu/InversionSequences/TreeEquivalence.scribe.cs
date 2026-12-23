using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.InversionSequences;

internal sealed class LinFuInversionSequencesTreeEquivalenceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Growth steps give an explicit equivalence between 110 avoiders and Callan trees.",
        H("Sequences and Callan trees"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-inversion-sequences-tree-equivalence"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/TreeEquivalence.treeEquiv"),
                H("Sequences and Callan trees"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Repeated left deletion gives the expansion word with initial width equal to the number of zeros. Decode the operations in reverse to recover the sequence. Compose this stream equivalence with tree decoding."))),
                DescribeRole.Definition)),
        []));
}
