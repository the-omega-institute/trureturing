using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.IndexedReadout;

internal sealed class OrderedDeletionXorDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Permutation/IndexedReadout/OrderedDeletionXor.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two distinct deleted indices yield equal XOR readings at at most one position.",
        H("Ordered deletions translated by XOR"),
        Blocks(
            Describe.Lean(DescribeId.Create("ordered-deletion-xor-read"),
                DeclarationHandle.Create(Prefix + "read"), H("Indexed XOR reading"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The offset, deleted index and position are natural numbers. "
                    + "Take the position itself if it lies strictly before the deleted index, "
                    + "or the position plus one otherwise. Apply XOR with the deleted index and then "
                    + "with the offset."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("ordered-deletion-xor-agreement"),
                DeclarationHandle.Create(Prefix + "agreement_unique"), H("Agreement at at most one position"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix a common offset. If two distinct deleted indices give equal readings "
                        + "at each of two positions, then the positions are equal.")),
                    Paragraph(Text("An agreement must occur between the smaller and larger deleted index, "
                        + "including the smaller endpoint only. The XOR of the agreeing position and its "
                        + "successor equals the XOR of the two indices. Divide the indices and positions by "
                        + "the power of two at the highest differing digit. The two deleted indices and every "
                        + "agreeing adjacent pair must cross the same consecutive quotient boundary."))),
                DescribeRole.Theorem))));
}
