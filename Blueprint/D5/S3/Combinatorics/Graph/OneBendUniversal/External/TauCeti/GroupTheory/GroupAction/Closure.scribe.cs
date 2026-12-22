using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.OneBendUniversal.External.TauCeti.GroupTheory.GroupAction;

internal sealed class ClosureDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/OneBendUniversal/External/TauCeti/GroupTheory/GroupAction/Closure.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RibbonEmbeddings/tauceti2026planarprerequisites");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "If a function is unchanged by the action of every element of a generating set, it is unchanged by the action of every group element in the subgroup closure of that set.",
        H("Generator-invariance extends to the subgroup"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "apply_eq_of_mem_closure"),
                H("Generator-invariance extends to the subgroup"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("If a function is unchanged by the action of every element of a generating set, it is unchanged by the action of every group element in the subgroup closure of that set."))), DescribeRole.Theorem))));
}
