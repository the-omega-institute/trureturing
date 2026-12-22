using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.OneBendUniversal.External.TauCeti.GroupTheory.Perm.OrbitCount;

internal sealed class BasicDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/OneBendUniversal/External/TauCeti/GroupTheory/Perm/OrbitCount/Basic.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RibbonEmbeddings/tauceti2026planarprerequisites");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "On a finite ground type, the number of cycles of a permutation is at most the cardinality of the ground type, by surjectivity of the quotient map.",
        H("The finite permutation orbit bound"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "orbitCount_le_card"),
                H("The finite permutation orbit bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("On a finite ground type, the number of cycles of a permutation is at most the cardinality of the ground type, by surjectivity of the quotient map."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("source-partition"),
                DeclarationHandle.Create(Prefix + "orbitQuotientEquivCycleFactorsSumFixedPoints"),
                H("Cycle orbit partition"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The quotient of the ground type by the same-cycle relation is equivalent to the disjoint sum of the nontrivial cycle factors and the fixed points of the permutation."))), DescribeRole.Definition))));
}
