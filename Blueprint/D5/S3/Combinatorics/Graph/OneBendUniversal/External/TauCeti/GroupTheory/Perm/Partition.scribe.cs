using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.OneBendUniversal.External.TauCeti.GroupTheory.Perm;

internal sealed class PartitionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/OneBendUniversal/External/TauCeti/GroupTheory/Perm/Partition.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RibbonEmbeddings/tauceti2026planarprerequisites");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The quotient of the ground type by the same-cycle relation is equivalent to the disjoint sum of the nontrivial cycle factors and the fixed points of the permutation.",
        H("Cycle orbit partition"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "orbitQuotientEquivCycleFactorsSumFixedPoints"),
                H("Cycle orbit partition"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The quotient of the ground type by the same-cycle relation is equivalent to the disjoint sum of the nontrivial cycle factors and the fixed points of the permutation."))), DescribeRole.Definition))));
}
