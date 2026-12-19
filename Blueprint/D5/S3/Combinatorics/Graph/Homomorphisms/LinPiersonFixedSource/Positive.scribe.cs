using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonFixedSource;

internal sealed class PositiveDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A disjoint edge and complete bipartite graph supply spanning families at orders eight and nine.",
        H("Fixed-source spanning families at orders eight and nine"),
        Blocks(
            Result("fixed-source-order-eight", "hasSpanningFamily_eight", "Order eight", 3),
            Result("fixed-source-order-nine", "hasSpanningFamily_nine", "Order nine", 4),
            Paragraph(Text("For each target, choose the ordered image of the source edge and the ordered images of the three vertices on one side of the bipartite component. Each remaining vertex maps into the intersection of those three target neighborhoods. The neighborhoods include diagonal adjacency where the target has a loop.")),
            Paragraph(Text("The counts use the multiset of nonempty fiber sizes and one column for every partition of the order. Order the blocks by partition length and by the number of target vertices incident to an edge or loop. A map cannot use an isolated target vertex, so the blocks above the diagonal vanish. On the diagonal, the count uses precisely the maps onto the active target vertices.")),
            Paragraph(Text("The diagonal counts agree with the corresponding blocks of the tabulated matrices. A verified left-inverse product modulo 101 gives a nonzero determinant for each tabulated matrix. The actual fiber-count matrices have the same determinants by block triangularity. The exact H-chromatic coefficient scaling then transfers spanning to the labeling polynomials."))),
        []));

    private static DocumentBlock Result(string id, string declaration, string title, int rightSize) =>
        Describe.Lean(DescribeId.Create(id),
            DeclarationHandle.Create(
                "D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource/Positive." + declaration),
            H(title),
            StatementSource.FromAuthor(Disp(new Formula.Apply(
                Seq(Operatorname, Grp(F.Id("HasSpanningFamily"))),
                [new Formula.Apply(
                    Seq(Operatorname, Grp(F.Id("bipartiteSource"))),
                    [rightSize == 3 ? D(3) : D(4)])]))),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Algebra/linpierson2025distinguishability")),
            Blocks(Paragraph(Text("The source has a disjoint edge and a complete bipartite component with three vertices on one side. The loop-permitted targets have the same order as the source."))),
            DescribeRole.Theorem);
}
