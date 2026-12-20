using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.TreeRecords;

internal sealed class DuchiLilloRecordBijectionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/duchilillopuertorosastrandafir2026genesis");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Connected acyclic simple graphs on the same labels, rooted at 0, give the two classes in the question. Orienting the tree toward 0 makes the attachment rotations available on these classes.",
        H("A direct bijection for Duchi et al. Corollary 3.7"),
        Blocks(
            Describe.Lean(DescribeId.Create("graph"),
                DeclarationHandle.Create(Prefix + "graph"),
                H("Undirected graph of a parent map"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("Distinct labels are adjacent if one is the parent of the other. The formal self-parent at 0 contributes no edge."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("rootwalk"),
                DeclarationHandle.Create(Prefix + "rootWalk"),
                H("Walking to the root"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("Follow successive parents to 0 in the associated graph. The root gives the empty walk, and the height strictly decreases at every step."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("graph-connected"),
                DeclarationHandle.Create(Prefix + "graph_connected"),
                H("Connectedness of the associated graph"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("The walks to 0 connect any two vertices by following the first walk and reversing the second."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("graph-istree"),
                DeclarationHandle.Create(Prefix + "graph_isTree"),
                H("Acyclicity and connectedness"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("The frozen CayleyParent.rootMapEquiv from RootedCoordinates sends a root-fixing parent map reaching 0 to a tree. Its adjacency agrees with the existing undirected graph because the root fixes itself and nonroot parents strictly decrease height."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("graph-injective"),
                DeclarationHandle.Create(Prefix + "graph_injective"),
                H("Uniqueness of the parent map"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("Two parent-map trees on the same labels with the same associated graph have the same parent map."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("graphequiv"),
                DeclarationHandle.Create(Prefix + "graphEquiv"),
                H("Equivalence of the tree carriers"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("For every natural n, taking the undirected graph and orienting a graph tree toward 0 are inverse between parent-map trees and connected acyclic graphs on the labels from 0 to n. Package the parent map as CayleyParent.RootMap and use the inverse of CayleyParent.rootMapEquiv; the forward graph is exactly the undirected graph defined above."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("mem-rootwalk-iff"),
                DeclarationHandle.Create(Prefix + "mem_rootWalk_iff"),
                H("Vertices along the root walk"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("A label y lies in the support of the walk from x to 0 exactly when y is reached from x by parent iteration."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rootwalk-ispath"),
                DeclarationHandle.Create(Prefix + "rootWalk_isPath"),
                H("The root walk is a path"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("For every label x the associated walk from x to 0 visits each label at most once."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("strictancestor"),
                DeclarationHandle.Create(Prefix + "StrictAncestor"),
                H("Strict ancestry in the graph"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("A is a strict ancestor of b if a differs from b and occurs on a path from b to 0. In a tree that path is unique."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("record"),
                DeclarationHandle.Create(Prefix + "Record"),
                H("Positive records in a graph tree"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("A nonzero graph vertex is a record when it is larger than each strict ancestor."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("doublyrecordcovering"),
                DeclarationHandle.Create(Prefix + "DoublyRecordCovering"),
                H("Doubly record-covering pairs in a graph tree"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("Both labels are records, the first is smaller, no record intervenes in label order, and the first is a strict ancestor of the second."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("nopair"),
                DeclarationHandle.Create(Prefix + "NoPair"),
                H("No doubly record-covering pair in a graph tree"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("No ordered pair of labels satisfies the graph-tree doubly record-covering predicate."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("strictancestor-graph-iff"),
                DeclarationHandle.Create(Prefix + "strictAncestor_graph_iff"),
                H("Strict ancestry agrees"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("For b distinct from 0, a is a strict ancestor of b in the graph exactly when a is reached from the parent of b in the parent map."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("record-graph-iff"),
                DeclarationHandle.Create(Prefix + "record_graph_iff"),
                H("Record predicates agree"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("For every label and parent-map tree, the graph and parent-map definitions of record agree on the associated graph."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pair-graph-iff"),
                DeclarationHandle.Create(Prefix + "pair_graph_iff"),
                H("Pair predicates agree"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("For every two labels and parent-map tree, the two definitions of doubly record-covering agree on the associated graph."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("nopair-graph-iff"),
                DeclarationHandle.Create(Prefix + "noPair_graph_iff"),
                H("The source predicates agree"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("The associated graph has no doubly record-covering pair exactly when the parent-map tree has none."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("largest-adj-root-iff"),
                DeclarationHandle.Create(Prefix + "largest_adj_root_iff"),
                H("The target predicates agree"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("On labels from 0 through n + 1, the largest label is adjacent to 0 in the associated graph exactly when its parent is 0."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("directbijection"),
                DeclarationHandle.Create(Prefix + "directBijection"),
                H("The direct graph-tree bijection"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("For each positive largest label, orient the source graph toward 0, rotate the attachments left, and take the undirected graph. The inverse orients toward 0, rotates the attachments right, and takes the undirected graph."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Existence of the requested bijection"), StatementSource.FromAuthor(EquivalenceFormula()),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("For each natural m there is an equivalence between the two graph-tree subtypes on labels from 0 through m + 1. The source has no doubly record-covering pair and the target has the largest label adjacent to 0."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("duchi-et-al-2026-direct-record-bijection"), ResolutionKind.Proved)),
            Describe.Lean(DescribeId.Create("corollary-3-7"),
                DeclarationHandle.Create(Prefix + "corollary_3_7"),
                H("Equality of the two tree counts"), StatementSource.FromAuthor(CardinalityFormula()),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("Corollary 3.7 gives equal cardinalities for the two graph-tree subtypes on labels from 0 through m + 1. Here the equality follows from the direct bijection."))),
                DescribeRole.Theorem)), []));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula Par(Formula value) => Seq(Open, value, Close);
    private static Formula GraphClass(Formula g, Formula graphTrees, Formula property) =>
        Seq(OpenBrace, g, Sp, Colon, Sp, graphTrees, Sp, Mid, Sp, property, CloseBrace);

    private static Formula GraphStatement(bool cardinality)
    {
        Formula m = F.Id("m"), g = F.Id("G"), h = F.Id("H");
        Formula top = Seq(m, Plus, D(1));
        Formula graph = Call("SimpleGraph", Call("Fin", Seq(Par(top), Plus, D(1))));
        Formula graphTrees = GraphClass(g, graph, Call("IsTree", g));
        Formula source = GraphClass(h, graphTrees, Call("NoPair", Call("val", h)));
        Formula target = GraphClass(h, graphTrees, Call("Adj", Call("val", h), Call("last", top), D(0)));
        Formula relation = cardinality
            ? Seq(Call("card", source), Sp, F.Eq, Sp, Call("card", target))
            : Call("Nonempty", Call("Equiv", source, target));
        return Disp(Seq(Forall, Sp,
            Par(Seq(m, Sp, Colon, Sp, Mathbb, Grp(F.Id("N")))), Comma, Sp, relation));
    }

    private static Formula EquivalenceFormula() => GraphStatement(false);
    private static Formula CardinalityFormula() => GraphStatement(true);
}
