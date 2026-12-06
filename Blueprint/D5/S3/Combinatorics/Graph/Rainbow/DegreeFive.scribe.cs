using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Rainbow;

internal sealed class DegreeFiveDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Rainbow/DegreeFive.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/kuangwang2026rainbowdigraphs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every nonempty finite loopless five-in, five-out digraph properly coloured with five colours contains a directed rainbow path of four arcs.",
        H("Directed rainbow paths at degree five"),
        Blocks(
            Node("directed-rainbow-path-four", "A path on the original carriers", "DirectedRainbowPathFour",
                PathDefinition(), "The value of the edge at index i is the ordered pair of vertices at i and i+1. Injectivity of p means that all five vertices are distinct. Injectivity of c composed with e means that the four colours are distinct.", DescribeRole.Definition),
            Node("saturated-centres", "Four saturated centres suffice", "saturated_centres_force_rainbow_four",
                CentreStatement(), "The relation R is loopless, assigns at most one colour to an ordered pair, and has at most one arc of each colour in each star. DistinctCore requires four distinct vertices with indices 0 to 3. Saturated requires every colour from 1 to 5 in both stars at those vertices. If no four-arc rainbow path exists, the centre table satisfies the endpoint test. Assign each missing incidence slot its actual exterior endpoint to obtain a legal completion. Table and merge-tree soundness then supply the path.", DescribeRole.Theorem),
            Node("original-carriers", "The arbitrary-host result", "degree_five_rainbow_path",
                HostStatement(), "Here HasArc is witnessed by an actual member of A with the specified endpoints and colour. Loopless requires different endpoints for every member of A. Opposite arcs can coexist. The number of unused colours exceeds the number of earlier vertices at each of the first three greedy extensions. Relabel those colours and apply the saturated-centre theorem.", DescribeRole.Theorem),
            Node("proper-stars", "Properness and degree give the per-colour stars", "paper_stars_iff",
                GraphStatement(true), "For any finite vertex type, arcCarrier G is the ordered adjacency relation of the Mathlib digraph G. PaperStars requires all incoming and outgoing neighbour types to have cardinality five and their induced colour maps to be injective. The equivalence uses the bijectivity of each star map onto the five-element palette.", DescribeRole.Theorem),
            Node("kuang-wang", "Kuang and Wang, Problem 1.3 at degree five", "kuang_wang_problem_1_3_degree_five",
                GraphStatement(false), "The loopless Mathlib digraph has arbitrary finite nonempty vertex type. The degree-five hypotheses are exactly PaperStars with the original colour map. This gives Bucić et al.'s Problem 1.6 at degree five. The arbitrary-host question for degrees at least six remains open.", DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("kuang-wang-2026-problem-1-3-degree-five"), ResolutionKind.Proved)))));

    private static DocumentBlock Node(string id, string title, string declaration,
        Formula formula, string prose, DescribeRole role, OpenProblemResolutionClaim? resolution = null) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role, openProblemResolutionClaim: resolution);

    private static Formula Type => F.Id("Type");
    private static Formula V => F.Id("V");
    private static Formula C => F.Id("C");
    private static Formula A => F.Id("A");
    private static Formula Colour => F.Id("c");
    private static Formula Graph => F.Id("G");
    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula ArcSet => Call("Set", Seq(V, Sp, Times, Sp, V));
    private static Formula Carrier => Call("arcCarrier", Graph);

    private static Formula PathDefinition()
    {
        var path = F.Id("p");
        var arcs = F.Id("e");
        var i = F.Id("i");
        var endpoints = Seq(Open, Apply(path, Call("castSucc", i)), Comma, Sp,
            Apply(path, Call("succ", i)), Close);
        return Types(Seq(All("A", ArcSet), All("c", Arrow(A, C)),
            Binary(Call("DirectedRainbowPathFour", A, Colour), Iff,
                Seq(Some("p", Arrow(Call("Fin", D(5)), V)),
                    And(Call("Injective", path),
                        Seq(Some("e", Arrow(Call("Fin", D(4)), A)),
                            And(Seq(All("i", Call("Fin", D(4))), Equal(Call("val", Apply(arcs, i)), endpoints)),
                                Call("Injective", Seq(Colour, Sp, Circ, Sp, arcs)))))))));
    }

    private static Formula CentreStatement()
    {
        var relation = F.Id("R");
        var centre = F.Id("v");
        Formula Arc(byte from, byte to, byte shade) =>
            Apply(relation, Apply(centre, D(from)), Apply(centre, D(to)), D(shade));
        return Seq(All("V", Type), All("R", Arrow(V, Arrow(V, Arrow(Nat, F.Id("Prop"))))),
            All("v", Arrow(Nat, V)),
            Binary(And(Call("Proper", relation), Call("DistinctCore", centre), Call("Saturated", relation, centre),
                Arc(0, 1, 1), Arc(1, 2, 2), Arc(2, 3, 3)), Implies, Call("RainbowFour", relation)));
    }

    private static Formula HostStatement() =>
        Types(Seq(Instances(true), All("A", ArcSet), All("c", Arrow(A, C)),
            Binary(And(Palette(), Call("Loopless", A), Star(true, A), Star(false, A)),
                Implies, Call("DirectedRainbowPathFour", A, Colour))));

    private static Formula GraphStatement(bool equivalence)
    {
        var paper = Call("PaperStars", Graph, Colour);
        var body = equivalence
            ? Binary(Palette(), Implies, Binary(paper, Iff, And(Star(true, Carrier), Star(false, Carrier))))
            : Binary(And(Palette(), Call("Loopless", Graph), paper), Implies, Call("DirectedRainbowPathFour", Carrier, Colour));
        return Types(Seq(Instances(!equivalence), All("G", Call("Digraph", V)), All("c", Arrow(Carrier, C)), body));
    }

    private static Formula Star(bool incoming, Formula carrier)
    {
        var u = F.Id("u");
        var v = F.Id("v");
        return Seq(Open, All(incoming ? "v" : "u", V), All("k", C),
            Seq(Exists, Bang, Sp, Bound(incoming ? "u" : "v", V), Comma, Sp),
            Call("HasArc", carrier, Colour, u, v, F.Id("k")), Close);
    }

    private static Formula Palette() => Equal(Call("card", C), D(5));
    private static Formula Types(Formula body) => Seq(All("V", Type), All("C", Type), body);
    private static Formula Instances(bool nonempty) => nonempty
        ? Seq(Instance("Finite", V), Instance("Nonempty", V), Instance("Fintype", C))
        : Seq(Instance("Finite", V), Instance("Fintype", C));
    private static Formula Instance(string name, Formula type) => Seq(OpenBracket, Call(name, type), CloseBracket, Sp);
    private static Formula All(string name, Formula type) => Seq(Forall, Sp, Bound(name, type), Comma, Sp);
    private static Formula Some(string name, Formula type) => Seq(Exists, Sp, Bound(name, type), Comma, Sp);
    private static Formula Bound(string name, Formula type) => Seq(Open, F.Id(name), Colon, Sp, type, Close);
    private static Formula Equal(Formula a, Formula b) => Binary(a, Eq, b);
    private static Formula Arrow(Formula a, Formula b) => Binary(a, To, b);
    private static Formula Binary(Formula a, Formula op, Formula b) => Seq(Open, a, Sp, op, Sp, b, Close);
    private static Formula And(params Formula[] terms) => terms.Aggregate((a, b) => Binary(a, Land, b));
    private static Formula Apply(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula Call(string name, params Formula[] args) => Apply(Seq(Mathrm, Grp(F.Id(name))), args);
}
