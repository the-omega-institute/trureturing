using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Forts;

internal sealed class BinaryDotProductGapDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Forts/BinaryDotProductGap.";
    private static readonly LibraryNoteRef QuestionSource =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/deaett2026matroid");
    private static readonly LibraryNoteRef RankSource =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/barioli2009minimumrank");

    private static readonly Formula V = F.Id("V");
    private static readonly Formula B = F.Id("B");
    private static readonly Formula G = F.Id("G");
    private static readonly Formula A = F.Id("A");
    private static readonly Formula C = F.Id("C");
    private static readonly Formula Hit = F.Id("H");
    private static readonly Formula Real = Seq(Mathbb, Grp(F.Id("R")));
    private static readonly Formula Binary = Seq(Mathbb, Grp(F.Id("F")), Underscore, Grp(Num(2)));
    private static readonly Formula VertexSet = Call("Finset", V);
    private static readonly Formula Collection = Call("Finset", VertexSet);
    private static readonly Formula RealMatrix = Call("Matrix", V, V, Real);
    private static readonly Formula KernelForts = F.Id("kernelForts");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A seventeen-vertex graph separates real graph-pattern nullity from compatible-fort transversal size.",
        H("A strict compatible-fort transversal gap"),
        Blocks(
            Paragraph(DefinitionDsl.Text("Deaett, Furst, Hutchens and Mitchell recall in Section 5 of "
                + "arXiv:2611.01102v1 whether a graph can have strictly smaller combinatorially "
                + "symmetric maximum nullity than its compatible-fort transversal parameter. "
                + "They attribute the question to Furst, Hutchens, Mitchell and Zhang, Question 3.05 "
                + "of Compatible forts and maximum nullity of a graph.")),
            Node("vertex-type", "Vertex", "Vertex type", VertexType(),
                "The left side consists of seven points. The right side consists of seven original "
                + "lines and three distinct additional line vertices.", DescribeRole.Definition),
            Node("binary-adjacency", "binaryAdjacency", "Binary adjacency", BinaryAdjacency(),
                "The points and original lines are each labelled by the nonzero binary triples, "
                + "in numeric order with the least significant bit first. The additional lines "
                + "repeat the three coordinate unit labels in order. The dot product takes place "
                + "in the binary field.", DescribeRole.Definition),
            Node("graph", "graph", "Dot-product graph",
                All("v", V, All("w", V, Logic(Call("Adj", G, F.Id("v"), F.Id("w")),
                    FormulaLogicOperator.Iff, Equal(Call("B", F.Id("v"), F.Id("w")), Num(1))))),
                "The binary matrix is symmetric and vanishes on both same-side blocks.",
                DescribeRole.Definition),
            Node("kernel-forts", "kernelForts", "Nonzero kernel supports", KernelSupportFamily(),
                "Take the vertex support of every nonzero vector in the kernel of binary adjacency.",
                DescribeRole.Definition),
            Node("binary-nullity", "binary_nullity", "Binary kernel dimension",
                Equal(Nullity(Binary, B), Num(11)),
                "The two incidence blocks factor through the three binary coordinates, so the whole "
                + "adjacency matrix has rank at most six. The rows and columns for the original "
                + "coordinate vertices give an identity minor after swapping the two column blocks. "
                + "This gives rank six and kernel dimension eleven."),
            Node("compatible-forts", "kernel_forts_compatible", "A compatible collection of forts",
                FortCollection(G, KernelForts),
                "A single neighbor in a support would make the corresponding adjacency product "
                + "coordinate equal one. For distinct supports, the difference of the binary "
                + "vectors is nonzero and vanishes at every common support vertex."),
            Node("hitting-lower-bound", "kernel_forts_hitting_lower_bound", "Every hitting set has size at least eleven",
                All("H", VertexSet, Logic(Hits(KernelForts), FormulaLogicOperator.Implies,
                    new Formula.Relation(Num(11), FormulaRelationOperator.LessThanOrEqual, Call("card", Hit)))),
                "Restriction of the binary kernel to the hitting set is injective. A nonzero vector "
                + "in the kernel of this restriction would have a support disjoint from the hitting set."),
            Node("real-rank-bound", "graph_pattern_rank_lower_bound", "Every real pattern matrix has rank at least seven",
                All("A", RealMatrix, Logic(Pattern(G), FormulaLogicOperator.Implies,
                    new Formula.Relation(Num(7), FormulaRelationOperator.LessThanOrEqual, Call("rank", A)))),
                "Barioli et al., Example 4.3, give real minimum rank four for the Fano complement "
                + "pattern. Their Proposition 4.2 gives the rank gain from a column with a single "
                + "nonzero. In the Lean proof, if the original line-to-point block had rank at most "
                + "three, its three unit rows would determine all columns. In the pivot coordinates, "
                + "each two-coordinate "
                + "column and the corresponding pair of coordinates of column seven lie in the "
                + "same one-dimensional kernel on the matching pair row. Row seven annihilates each "
                + "two-coordinate column. It would therefore vanish on each of the three pairs of "
                + "coordinates of column seven separately. The three pair sums force all three "
                + "terms to be zero over the reals, contrary to the prescribed nonzeros. Appending "
                + "the three unit point rows and three additional line columns adds an invertible "
                + "diagonal block below a zero block. Its three pivots increase the rank lower bound by three.",
                provenance: AssessedProvenance.FromRepo(QuestionSource, RankSource)),
            Node("strict-gap", "strict_gap", "A strict gap on seventeen vertices", StrictGap(),
                "This work constructs the explicit bipartite witness and verifies the strict gap in Lean. "
                + "The rank bound gives real nullity at most ten for every matrix of the graph pattern. "
                + "Every hitting set of the displayed compatible collection has size at least eleven. "
                + "The pattern prescribes nonzero entries for every ordered adjacent pair and zero "
                + "entries for every ordered off-diagonal nonedge. Diagonal entries are arbitrary.",
                resolution: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("deaett-furst-hutchens-mitchell-compatible-fort-transversal-gap"),
                    ResolutionKind.Proved)))));

    private static DocumentBlock Node(string id, string declaration, string title, Formula statement,
        string explanation, DescribeRole role = DescribeRole.Theorem, AssessedProvenance? provenance = null,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(title),
            StatementSource.FromAuthor(Disp(statement)), provenance ?? AssessedProvenance.FromRepo(QuestionSource),
            Blocks(Paragraph(DefinitionDsl.Text(explanation))), role, resolution);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);

    private static Formula Logic(Formula left, FormulaLogicOperator op, Formula right) =>
        new Formula.Logic(left, op, right);

    private static Formula VertexType() => Equal(V,
        Call("DisjointSum", Call("Fin", Num(7)), Call("Fin", Num(10))));

    private static Formula BinaryAdjacency()
    {
        Formula p = F.Id("p"), l = F.Id("l"), v = F.Id("v"), w = F.Id("w");
        Formula entry = Call("B", v, w);
        Formula sameSide = Logic(
            Logic(Call("point", v), FormulaLogicOperator.And, Call("point", w)), FormulaLogicOperator.Or,
            Logic(Call("line", v), FormulaLogicOperator.And, Call("line", w)));
        Formula oppositeSides = All("p", Call("Fin", Num(7)), All("l", Call("Fin", Num(10)),
            Logic(Equal(Call("B", Call("inl", p), Call("inr", l)), Call("dot", Call("label", p), Call("label", l))),
                FormulaLogicOperator.And,
                Equal(Call("B", Call("inr", l), Call("inl", p)), Call("dot", Call("label", p), Call("label", l))))));
        return Logic(All("v", V, All("w", V, Logic(sameSide, FormulaLogicOperator.Implies, Equal(entry, Num(0))))),
            FormulaLogicOperator.And, oppositeSides);
    }

    private static Formula KernelSupportFamily()
    {
        Formula x = F.Id("x");
        return Equal(KernelForts,
            Seq(OpenBrace, Call("support", x), Sp, Mid, Sp,
                new Formula.Relation(x, FormulaRelationOperator.MemberOf, Call("ker", B)),
                Comma, Sp, NotEqual(x, Num(0)), CloseBrace));
    }

    private static Formula Nullity(Formula field, Formula matrix) =>
        Call("finrank", field, Call("ker", matrix));

    private static Formula FortCollection(Formula graph, Formula collection) =>
        Logic(new Formula.Relation(collection, FormulaRelationOperator.SubsetOf, Call("forts", graph)),
            FormulaLogicOperator.And, Call("IsCompatible", collection));

    private static Formula Hits(Formula collection)
    {
        Formula fort = F.Id("F");
        return All("F", VertexSet, Logic(new Formula.Relation(fort, FormulaRelationOperator.MemberOf, collection),
            FormulaLogicOperator.Implies, Call("Nonempty", Call("inter", Hit, fort))));
    }

    private static Formula Pattern(Formula graph) => Call("HasGraphPattern", graph, Real, A);

    private static Formula StrictGap()
    {
        Formula smaller = new Formula.Relation(Nullity(Real, A), FormulaRelationOperator.LessThan, Call("card", Hit));
        Formula comparison = All("A", RealMatrix, All("H", VertexSet,
            Logic(Pattern(G), FormulaLogicOperator.Implies,
                Logic(Hits(C), FormulaLogicOperator.Implies, smaller))));
        return Some("G", Call("SimpleGraph", V), Some("C", Collection,
            Logic(new Formula.Relation(C, FormulaRelationOperator.SubsetOf, Call("forts", G)),
                FormulaLogicOperator.And,
                Logic(Call("IsCompatible", C), FormulaLogicOperator.And, comparison))));
    }
}
