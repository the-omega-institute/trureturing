using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.OneBendUniversal.External.TauCeti.Algebra.GroupAction;

internal sealed class OrbitRelQuotientDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/OneBendUniversal/External/TauCeti/Algebra/GroupAction/OrbitRelQuotient.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RibbonEmbeddings/tauceti2026planarprerequisites");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A surjective function constant under the action of each generator in a set is constant on the orbits of its generated subgroup. If the orbit quotient is finite, the target cardinality is no greater than its cardinality.",
        H("Counting orbits through an invariant quotient"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "card_le_card_orbitRelQuotient_closure_of_surjective"),
                H("Counting orbits through an invariant quotient"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("A surjective function constant under the action of each generator in a set is constant on the orbits of its generated subgroup. If the orbit quotient is finite, the target cardinality is no greater than its cardinality."))), DescribeRole.Theorem))));
}
