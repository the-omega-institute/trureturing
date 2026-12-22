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
                Blocks(Paragraph(Text("A surjective function constant under the action of each generator in a set is constant on the orbits of its generated subgroup. If the orbit quotient is finite, the target cardinality is no greater than its cardinality."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("source-setoid"),
                DeclarationHandle.Create(Prefix + "map_of_le_surjective"),
                H("Coarsening an equivalence quotient"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("When one equivalence relation on a type is contained in another, the quotient map induced by the identity on representatives is surjective."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("source-closure"),
                DeclarationHandle.Create(Prefix + "apply_eq_of_mem_closure"),
                H("Generator-invariance extends to the subgroup"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("If a function is unchanged by the action of every element of a generating set, it is unchanged by the action of every group element in the subgroup closure of that set."))), DescribeRole.Theorem))));
}
