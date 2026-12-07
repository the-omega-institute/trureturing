using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Separation;

internal sealed class CameronVinodKumarDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Topology/Separation/CameronVinodKumar.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Topology/cameronvinodkumar2026graphstopological");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A second-countable T1 topology on the naturals has exactly the binary Rado graph as its inseparability graph.",
        H("The Rado graph as the whole inseparability graph"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("binary-rado"),
                DeclarationHandle.Create(Owner + "binaryRado"),
                H("The binary Rado graph"),
                StatementSource.FromAuthor(Disp(BinaryAdjacency())),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Topology/cameron2013randomgraph")),
                Blocks(Paragraph(Text(
                    "The vertex type is Nat. For two distinct vertices the larger vertex is adjacent to the smaller exactly when the bit of the larger indexed by the smaller is set. "
                    + "The strict inequalities make adjacency irreflexive. Swapping the vertices interchanges the two disjuncts."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("inseparability-graph"),
                DeclarationHandle.Create(Owner + "inseparabilityGraph"),
                H("The inseparability graph of a topology"),
                StatementSource.FromAuthor(Disp(InseparabilityAdjacency())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "For any carrier X in Type u and topology t on X, the vertices are all of X. "
                    + "Distinct vertices are adjacent when every set in the neighborhood filter of the first meets every set in the neighborhood filter of the second. "
                    + "Each neighborhood contains an open neighborhood of its point, so the same criterion results from using only open neighborhoods. "
                    + "This is the graph of Definition 3.1(ii)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("remark-ten-nine"),
                DeclarationHandle.Create(Owner + "remark_10_9"),
                H("An exact realization on the natural numbers"),
                StatementSource.FromAuthor(Disp(Realization())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Remark 10.9 asks whether a countable space can have the Rado graph as its whole inseparability graph. "
                        + "The topology here is T1 and second countable on Nat. Its inseparability graph is equal to binaryRado on that carrier, so the identity on Nat gives a graph isomorphism. "
                        + "For every disjoint finite pair P and Q, a vertex outside their union is adjacent to every member of P and to no member of Q. Empty finite sets are included.")),
                    Paragraph(Text(
                        "To realize a finite disjoint set of required one bits and zero bits, add a fresh one bit above every prescribed index and above the desired bound. "
                        + "The sum of the corresponding distinct powers of two has exactly these one bits. Applying this to P and Q produces a vertex larger than every vertex in either set and gives the graph extension property.")),
                    Paragraph(Text(
                        "For each nonedge x < y, assign the pair a distinct natural coordinate by Nat.pair. "
                        + "The two subbasic sides contain x and y respectively, together with vertices of the form 2 to the power 2n+1 for which 2n+1 exceeds y. "
                        + "The bit of n at the pair's coordinate chooses the side. The sequence is independent because its vertices are even and their sole set bits have odd indices. "
                        + "A sequence vertex admitted to either side lies above both endpoints and has no edge to either. "
                        + "The opposite sides are therefore disjoint and have no cross edges.")),
                    Paragraph(Text(
                        "Use both sides of each nonedge and every singleton complement as the subbasis. "
                        + "If two vertices are adjacent, finite subbasic neighborhoods around them cannot impose opposite bits at a shared coordinate. "
                        + "Such an opposite pair of sides would either share a point or have a cross edge. "
                        + "A sufficiently large n realizing the combined bits gives a sequence vertex in both neighborhoods and avoids every singleton deleted by the finite selection. "
                        + "Arbitrary open neighborhoods contain such finite intersections. Nonedges already have disjoint subbasic neighborhoods. "
                        + "Singleton complements give T1, and the countable subbasis gives second countability."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("cameron-vinod-kumar-remark-10-9"),
                    ResolutionKind.Proved)))));

    private static Formula V(string name) => F.Id(name);
    private static Formula QualifiedCall(string owner, string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(V(owner), Dot, V(name))), [.. args]);
    private static Formula Apply(string name, params Formula[] args) => new Formula.Apply(V(name), [.. args]);
    private static Formula Paren(Formula body) => Seq(Open, body, Close);
    private static Formula Rel(Formula left, FormulaRelationOperator op, Formula right) =>
        new Formula.Relation(left, op, right);
    private static Formula Equal(Formula left, Formula right) => Rel(left, FormulaRelationOperator.Equal, right);
    private static Formula Mem(Formula left, Formula right) => Rel(left, FormulaRelationOperator.MemberOf, right);
    private static Formula And(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula Imp(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Ex(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Adj(Formula graph, Formula x, Formula y) =>
        Seq(graph, Dot, V("Adj"), Sp, x, Sp, y);
    private static Formula IffFormula(Formula left, Formula right) => Seq(left, Sp, Leftrightarrow, Sp, right);
    private static Formula Ins => Paren(Apply("inseparabilityGraph", V("t")));

    private static Formula BinaryAdjacency()
    {
        var x = V("x");
        var y = V("y");
        Formula Bit(Formula vertex, Formula index) =>
            Equal(Seq(vertex, Dot, V("testBit"), Sp, index), V("true"));
        return All("x", V("Nat"), All("y", V("Nat"),
            IffFormula(Adj(V("binaryRado"), x, y),
                Seq(Paren(And(Seq(x, Sp, Lt, Sp, y), Bit(y, x))), Sp, Lor, Sp,
                    Paren(And(Seq(y, Sp, Lt, Sp, x), Bit(x, y)))))));
    }

    private static Formula InseparabilityAdjacency()
    {
        var x = V("x");
        var y = V("y");
        var u = V("U");
        var v = V("V");
        var sets = Apply("Set", V("X"));
        Formula Nhds(Formula point) => Seq(Operatorname, Grp(V("nhds")), Sp, V("t"), Sp, point);
        var meet = QualifiedCall("Set", "Nonempty", QualifiedCall("Set", "inter", u, v));
        var neighbors = All("U", sets, Imp(Mem(u, Nhds(x)),
            All("V", sets, Imp(Mem(v, Nhds(y)), meet))));
        var body = All("X", Seq(V("Type"), Underscore, Grp(V("u"))),
            All("t", Apply("TopologicalSpace", V("X")), All("x", V("X"), All("y", V("X"),
                IffFormula(Adj(Ins, x, y), And(Seq(x, Sp, Neq, Sp, y), Paren(neighbors)))))));
        return All("u", V("UniverseLevel"), body);
    }

    private static Formula Realization()
    {
        var nat = V("Nat");
        var p = V("P");
        var q = V("Q");
        var z = V("z");
        var finsets = Apply("Finset", nat);
        var fresh = Seq(Neg, Sp, Paren(Mem(z, Paren(Seq(p, Sp, Cup, Sp, q)))));
        var positives = All("a", nat, Imp(Mem(V("a"), p), Adj(Ins, V("a"), z)));
        var negatives = All("b", nat, Imp(Mem(V("b"), q), Seq(Neg, Sp, Paren(Adj(Ins, V("b"), z)))));
        var extension = All("P", finsets, All("Q", finsets,
            Imp(Apply("Disjoint", p, q), Ex("z", nat, And(fresh, And(Paren(positives), Paren(negatives)))))));
        var iso = Apply("Nonempty", Paren(QualifiedCall("SimpleGraph", "Iso", Ins, V("binaryRado"))));
        return Ex("t", Apply("TopologicalSpace", nat),
            And(Apply("T1Space", V("t")), And(Apply("SecondCountableTopology", V("t")),
                And(Equal(Ins, V("binaryRado")), And(iso, Paren(extension))))));
    }
}
