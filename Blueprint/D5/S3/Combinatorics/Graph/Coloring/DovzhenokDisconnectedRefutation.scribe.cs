using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class DovzhenokDisconnectedRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/DovzhenokDisconnectedRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/dovzhenok2026totallycolored");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A two-edge totally colored pattern refutes the disconnected-pattern existence condition.",
        H("Totally colored disconnected patterns"),
        Blocks(
            Node("totalgraph", "Total colorings", "TotalGraph",
                "The graph is simple and undirected. Its arbitrary vertex and edge colorings share the palette C. The edge-color function is defined on unordered vertex pairs and used only on pairs that are edges.",
                DescribeRole.Definition),
            Node("preservation", "Color preservation", "PreservesColors",
                "The injective graph homomorphism preserves the color of every pattern vertex and every pattern edge.",
                DescribeRole.Definition),
            Node("subgraph", "Color-isomorphic subgraphs", "IsCopy",
                "The graph isomorphism has the pattern as domain and the selected host subgraph as codomain. The codomain colors are inherited from the host. The subgraph can omit edges between its selected vertices.",
                DescribeRole.Definition),
            Node("degree", "Pattern degree", "copyDegree",
                "Take the cardinality of the subtype of host subgraphs that contain v and are color-isomorphic to the pattern. Each subgraph contributes once even when several isomorphisms have the same image.",
                DescribeRole.Definition),
            Node("iso", "Color-preserving isomorphism", "ColorIso",
                "The graph isomorphism preserves both vertex and edge colors.",
                DescribeRole.Definition),
            Node("claim", "Universal existence condition", "claim",
                "For every common nonempty palette and every fixed finite totally colored simple undirected pattern of order at least three that is disconnected and has at least two edges, the question asks whether an infinite sequence of pairwise nonisomorphic irregular hosts exists. Each host is labeled by Fin of its vertex count. Irregularity is injectivity of the pattern degree on the host vertices.",
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("dovzhenok-disconnected-result"),
                DeclarationHandle.Create(Prefix + "result"), H("The universal condition is false"),
                StatementSource.FromAuthor(Disp(new Formula.Not(Named("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Use the disjoint union of two edges, one with red vertices and one with blue vertices, and color both edges red. A qualifying subgraph is uniquely the union of a red edge on red vertices and a red edge on blue vertices. If such a pair exists, the red vertex class has at least two vertices. Its simple degrees have a repetition, since injectivity would force both an isolated and a universal vertex. Multiplying two equal red-class degrees by the number of blue-class edges gives equal pattern degrees. If no pair exists, every pattern degree is zero. Thus an irregular host has at most one vertex. The empty graph and the two colors of singleton graphs give only three color-isomorphism types."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("dovzhenok-2026-problem-1-2"),
                    ResolutionKind.Refuted)))));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create("dovzhenok-disconnected-" + id),
            DeclarationHandle.Create(Prefix + declaration), H(title), StatementSource.FromAuthor(FormulaFor(declaration)),
            AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text(prose))), role);

    private static Formula FormulaFor(string declaration)
    {
        Formula c = F.Id("C"), v = F.Id("V"), w = F.Id("W");
        Formula g = F.Id("G"), f = F.Id("F"), x = F.Id("x"), y = F.Id("y"), e = F.Id("e");
        Formula subgraph = F.Id("S"), map = F.Id("f"), i = F.Id("i"), j = F.Id("j"), n = F.Id("n");
        Formula nat = Seq(Mathbb, Grp(F.Id("N")));
        Formula fv = Field(f, "graph"), gv = Field(g, "graph");
        Formula mappedX = App(map, x), mappedY = App(map, y);
        Formula size = App(Q("Fintype", "card"), w);
        Formula edges = App(Q("Nat", "card"), Field(fv, "edgeSet"));
        Formula hosts = App(g, i), hostsJ = App(g, j);
        Formula host = Field(hosts, "snd"), hostJ = Field(hostsJ, "snd");
        Formula pattern = Call("TotalGraph", c, w);
        Formula hostType = Seq(Sigma, Sp, n, Colon, Sp, nat, Comma, Sp,
            Call("TotalGraph", c, Call("Fin", n)));
        Formula irregular = Bind(Forall, i, nat, App(Q("Function", "Injective"),
            Call("copyDegree", f, host)));
        Formula distinct = Call("Pairwise", Seq(Lambda, Sp, i, Sp, j, Sp, Mapsto, Sp,
            new Formula.Not(Call("ColorIso", host, hostJ))));
        Formula family = Bind(Exists, g, Arrow(nat, hostType), And(irregular, distinct));
        Formula eligible = Implies(Seq(D(3), Sp, Leq, Sp, size),
            Implies(new Formula.Not(Field(fv, "Connected")),
                Implies(Seq(D(2), Sp, Leq, Sp, edges), family)));
        Formula universal = Bind(Forall, c, Named("Type"),
            Seq(OpenBracket, Call("Nonempty", c), CloseBracket, Sp,
                Bind(Forall, w, Named("Type"),
                    Seq(OpenBracket, Call("Fintype", w), CloseBracket, Sp,
                        Bind(Forall, f, pattern, eligible)))));
        return Disp(declaration switch
        {
            "TotalGraph" => ForallType(c, ForallType(v,
                Eq(Call("TotalGraph", c, v), Seq(OpenBrace,
                Named("graph"), Colon, Sp, Call("SimpleGraph", v), Comma, Sp,
                Named("vertexColor"), Colon, Sp, Arrow(v, c), Comma, Sp,
                Named("edgeColor"), Colon, Sp, Arrow(App(Seq(Operatorname, Grp(F.Id("Sym"), D(2))), v), c), CloseBrace)))),
            "PreservesColors" => ForallGraphs(c, w, v, f, g,
                Bind(Forall, map, App(Q("SimpleGraph", "Copy"), fv, gv),
                    Iff(Call("PreservesColors", map), ColorLaw(f, g, mappedX, mappedY, x, y)))),
            "IsCopy" => ForallGraphs(c, w, v, f, g,
                Bind(Forall, subgraph, Field(gv, "Subgraph"),
                    Iff(Call("IsCopy", f, g, subgraph),
                        Bind(Exists, e, App(Q("SimpleGraph", "Iso"), fv, Field(subgraph, "coe")),
                            ColorLaw(f, g, Field(App(e, x), "val"), Field(App(e, y), "val"), x, y))))),
            "copyDegree" => ForallGraphs(c, w, v, f, g,
                Bind(Forall, x, v, Eq(Call("copyDegree", f, g, x), App(Q("Nat", "card"),
                    Seq(OpenBrace, subgraph, Colon, Sp, Field(gv, "Subgraph"), Sp, Mid, Sp,
                        And(Call("IsCopy", f, g, subgraph),
                            new Formula.Relation(x, FormulaRelationOperator.MemberOf, Field(subgraph, "verts"))),
                        CloseBrace))))),
            "ColorIso" => ForallGraphs(c, w, v, f, g,
                Iff(Call("ColorIso", f, g),
                    Bind(Exists, e, App(Q("SimpleGraph", "Iso"), fv, gv),
                        Call("PreservesColors", Field(e, "toCopy"))))),
            "claim" => Iff(Named("claim"), universal),
            _ => throw new System.ArgumentOutOfRangeException(nameof(declaration))
        });
    }

    private static Formula ForallGraphs(Formula c, Formula w, Formula v, Formula f, Formula g, Formula body) =>
        ForallType(c, ForallType(w, ForallType(v,
            Bind(Forall, f, Call("TotalGraph", c, w), Bind(Forall, g, Call("TotalGraph", c, v), body)))));

    private static Formula ForallType(Formula carrier, Formula body) =>
        Bind(Forall, carrier, Named("Type"), body);

    private static Formula ColorLaw(Formula f, Formula g, Formula a, Formula b, Formula x, Formula y) =>
        And(Seq(Forall, Sp, x, Comma, Sp, Eq(App(Field(g, "vertexColor"), a), App(Field(f, "vertexColor"), x))),
            Seq(Forall, Sp, x, Sp, y, Comma, Sp,
                Implies(App(Field(Field(f, "graph"), "Adj"), x, y),
                    Eq(App(Field(g, "edgeColor"), Pair(a, b)), App(Field(f, "edgeColor"), Pair(x, y))))));

    private static Formula Pair(Formula a, Formula b) => Seq(F.Id("s"), Open, a, Comma, Sp, b, Close);
    private static Formula App(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula Call(string name, params Formula[] args) => App(Named(name), args);
    private static Formula Q(string owner, string name) => Field(Named(owner), name);
    private static Formula Field(Formula f, string name) => Seq(f, Dot, Named(name));
    private static Formula Bind(Formula quantifier, Formula name, Formula type, Formula body) =>
        Seq(quantifier, Sp, Open, name, Colon, Sp, type, Close, Comma, Sp, body);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, b);
    private static Formula Implies(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula And(Formula a, Formula b) =>
        new Formula.Logic(Seq(Open, a, Close), FormulaLogicOperator.And, Seq(Open, b, Close));
    private static Formula Arrow(Formula a, Formula b) => new Formula.TypeArrow(a, b);

    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
}
