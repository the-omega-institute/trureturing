using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.LadderCut;

internal sealed class LadderCut3OrderDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/LadderCut/LadderCut3Order.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Local graph and vertex-order hypotheses give a nonempty enumeration of disconnected triples whose complements satisfy ridge exchange.",
        H("Ordered exchange for disconnected triples"),
        Blocks(Describe.Lean(
            DescribeId.Create("ladder-cut3-ordered-disconnected-triples"),
            DeclarationHandle.Create(Owner + "exists_ordered_disconnected_triples"),
            H("Complement ridge exchange in the order on disconnected triples"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Let G be a simple graph on a finite linearly ordered vertex type V. "
                    + "A disconnected triple is a three-element vertex finset whose induced graph is disconnected. "
                    + "On three vertices this is equivalent to inducing at most one edge. "
                    + "Write e for the enumeration and C(e, i) for the complement in V of the underlying triple at index i.")),
                Paragraph(Text("The LocalFacts hypothesis takes vertices first, block, and promoted and a vertex finset E. "
                    + "E consists of exactly the neighbors of first, has cardinality three, is independent, and has block as its least vertex. "
                    + "The vertex promoted belongs to E, differs from block, and is nonadjacent to every neighbor of block that is strictly later than block. "
                    + "Each vertex's neighbors are covered by a finset of cardinality at most three. "
                    + "Every vertex other than first has a strictly earlier neighbor, and every vertex adjacent to all of E equals first.")),
                Paragraph(Text("Put E last and order the other triples in blocks by their least vertex u. "
                    + "Rank the two other vertices by putting nonneighbors of u before neighbors and breaking ties by vertex order. "
                    + "In the block u = block, put promoted ahead of both groups. Compare the two ranks in increasing order lexicographically. "
                    + "The exceptional triple E itself makes the enumeration nonempty.")),
                Paragraph(Text("For earlier S and later T, the proof finds U before T and w in S ∖ T with U ∖ T = {w}. "
                    + "For ordinary triples in different blocks, use the earlier minimum to replace one member of T. "
                    + "Within a block, a shared tail vertex lets S serve as the witness, and disjoint tails use the earlier-ranked tail vertex. "
                    + "When T = E, choose a vertex of S outside E and distinct from first. It misses a member of E by the common-neighbor hypothesis. "
                    + "Taking complements turns the two set differences into the displayed ridge exchange.")),
                Paragraph(Text("LadderCut3Shelling proves LocalFacts for the physical-row graphs in the order along one row and back along the other. "
                    + "It takes first to be a₀, block to be a₁, promoted to be the seam neighbor q of a₀, and E to be {a₁, b₀, q}. "
                    + "The shelling theorem composes e with the bijection from deleted triples to facets and proves the common facet cardinality."))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var vertexType = F.Id("V");
        var graph = F.Id("G");
        var length = F.Id("length");
        var enumeration = F.Id("e");
        var indices = Call("Fin", length);
        var i = F.Id("i");
        var j = F.Id("j");
        var l = F.Id("l");
        var w = F.Id("w");
        var laterComplement = Call("C", enumeration, j);
        var ridge = new Formula.Relation(
            Call("sdiff", laterComplement, Call("C", enumeration, l)),
            FormulaRelationOperator.Equal, Call("singleton", w));
        var witness = Exists("l", indices, And(Lt(l, j),
            Exists("w", Call("sdiff", laterComplement, Call("C", enumeration, i)), ridge)));
        var exchange = All("i", indices, All("j", indices, Implies(Lt(i, j), witness)));
        var conclusion = Exists("length", F.Id("Nat"),
            Exists("e", Call("Equiv", indices, Call("DisconnectedTriple", graph)),
                And(Lt(D(0), length), exchange)));
        var facts = Call("LocalFacts", graph, F.Id("first"), F.Id("block"), F.Id("promoted"), F.Id("E"));
        var body = All("G", Call("SimpleGraph", vertexType),
            All("first", vertexType, All("block", vertexType, All("promoted", vertexType,
                All("E", Call("Finset", vertexType), Implies(facts, conclusion))))));
        return Disp(All("V", F.Id("Type"), Seq(
            OpenBracket, Call("LinearOrder", vertexType), CloseBracket, Sp,
            OpenBracket, Call("Fintype", vertexType), CloseBracket, Comma, Sp, body)));
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Exists(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), domain, body);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula Implies(Formula premise, Formula conclusion) =>
        new Formula.Logic(premise, FormulaLogicOperator.Implies, conclusion);
}
