using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hypergraphs;

internal sealed class ZhangAntiregularIndependenceRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hypergraphs/ZhangAntiregularIndependenceRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/zhang2023thresholdindependence");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An antiregular 3-hypergraph and a non-isomorphic T2-threshold hypergraph share an independence polynomial.",
        H("Independence-polynomial uniqueness for antiregular hypergraphs"),
        Blocks(
            Node("antiregular", "Antiregular building strings", "IsAntiregular", AntiregularFormula(),
                "Definition 1.1 and Equation (5) of Zhang's arXiv v1 introduce vertices in order. "
                + "The first k minus one bits are zero. Both bit choices are allowed at the next position, "
                + "and the bits then alternate. A zero adds an isolated vertex. A one adds every k-subset "
                + "consisting of that vertex and k minus one earlier vertices. "
                + "The order f transports the index subsets to the vertex set. The membership test uses "
                + "the greatest index in the subset, so it determines the entire edge set.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("claim", "The positive answer within the T2 class", "claim",
                Disp(Iff(Named("claim"), Parenthesized(ClaimBody()))),
                "Section 4 immediately before Example 3 asks whether the independence polynomials "
                + "of antiregular k-hypergraphs determine them within the T2-threshold class. "
                + "Section 5 repeats the question. The two T2 hypotheses each use their own real labels "
                + "and strict threshold as in Definition 4.1(T2). Theorem 4.3 gives T2 for the antiregular class. "
                + "Equation (8) counts the independent subsets by size, including the empty set. "
                + "An isomorphism is a vertex bijection carrying the entire edge set onto the other edge set.",
                DescribeRole.Definition, AssessedProvenance.FromRepo(Source)),
            Node("result", "A five-vertex counterexample", "result",
                Disp(new Formula.Not(Parenthesized(ClaimBody()))),
                "For k equal to three, introduce the vertices in order (3,1,2,0,4) with bits 00101. "
                + "The bit at vertex 2 adds {1,2,3}, and the bit at vertex 4 adds every triple through vertex 4. "
                + "This gives K5, which omits triples 012, 013 and 023. Its partner H5 omits 012, 013 and 014. "
                + "In vertex order (0,1,2,3,4), use labels (0,1,1,1,3) with threshold 2 for K5 "
                + "and labels (0,0,1,1,1) with threshold 1 for H5. The label sums exceed their thresholds "
                + "exactly on the respective edge triples. Each hypergraph has the empty set, five singletons, "
                + "ten pairs and three triples as independent sets. H5 has a vertex of degree five, "
                + "whereas the degrees of K5 are 3, 4, 4, 4 and 6. Isomorphisms preserve these degrees.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("zhang-2026-antiregular-hypergraph-independence-polynomial"),
                    ResolutionKind.Refuted)))));

    private static DocumentBlock Node(string id, string title, string declaration, Formula formula,
        string prose, DescribeRole role, AssessedProvenance provenance,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("zhang-antiregular-independence-" + id),
            DeclarationHandle.Create(Prefix + declaration), H(title), StatementSource.FromAuthor(formula),
            provenance, Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula App(Formula function, params Formula[] args) => new Formula.Apply(function, [.. args]);
    private static Formula Call(string name, params Formula[] args) => App(Named(name), args);
    private static Formula Member(Formula value, string field) => Seq(value, Dot, Named(field));
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Nats() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Bind(Formula token, string name, Formula type, Formula body) =>
        Seq(token, Sp, Parenthesized(Seq(F.Id(name), Colon, Sp, type)), Comma, Sp, body);
    private static Formula All(string name, Formula type, Formula body) => Bind(Forall, name, type, body);
    private static Formula Some(string name, Formula type, Formula body) => Bind(Exists, name, type, body);
    private static Formula Equal(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula InSet(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.MemberOf, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Implies(Formula a, Formula b) =>
        new Formula.Logic(Parenthesized(a), FormulaLogicOperator.Implies, Parenthesized(b));
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, b);
    private static Formula InstanceBinders(Formula v) =>
        Seq(OpenBracket, Call("Fintype", v), CloseBracket, Sp,
            OpenBracket, Call("DecidableEq", v), CloseBracket);
    private static Formula VertexType(string name, Formula body) =>
        Seq(Forall, Sp, Parenthesized(Seq(F.Id(name), Colon, Sp, Named("Type"), Sp, F.Id("u"))), Sp,
            InstanceBinders(F.Id(name)), Comma, Sp, body);
    private static Formula HypergraphType(Formula v) => Call("KHypergraph", F.Id("k"), v);

    private static Formula AntiregularFormula()
    {
        Formula k = F.Id("k"), v = F.Id("V"), a = F.Id("A"), n = F.Id("n"), f = F.Id("f");
        Formula b = F.Id("b"), s = F.Id("S"), i = F.Id("i"), j = F.Id("j");
        Formula indices = Call("Fin", n);
        Formula start = App(Member(Named("Nat"), "sub"), k, D(1));
        Formula offset = App(Member(Named("Nat"), "sub"), Member(i, "val"), start);
        Formula parity = Equal(App(Member(Named("Nat"), "mod"), offset, D(2)),
            Call("ite", Equal(b, Named("true")), D(0), D(1)));
        Formula greatest = All("j", indices, Implies(InSet(j, s), Le(j, i)));
        Formula dominating = Some("i", indices, And(InSet(i, s),
            And(Parenthesized(greatest), And(Le(start, Member(i, "val")), parity))));
        Formula image = App(Member(Named("Finset"), "map"), Member(f, "toEmbedding"), s);
        Formula test = All("S", Call("Finset", indices), Implies(Equal(Call("card", s), k),
            Iff(InSet(image, Member(a, "edges")), Parenthesized(dominating))));
        Formula positive = new Formula.Relation(D(0), FormulaRelationOperator.LessThan, n);
        Formula construction = Some("n", Nats(), Some("f", Call("Equiv", indices, v),
            Some("b", Named("Bool"), And(positive, Parenthesized(test)))));
        return Disp(All("k", Nats(), VertexType("V", All("A", HypergraphType(v),
            Iff(Call("IsAntiregular", a), Parenthesized(construction))))));
    }

    private static Formula ClaimBody()
    {
        Formula k = F.Id("k"), v = F.Id("V"), w = F.Id("W"), a = F.Id("A"), h = F.Id("H");
        Formula body = Implies(Le(D(3), k), Implies(Call("IsAntiregular", a),
            Implies(Call("IsT2Threshold", a), Implies(Call("IsT2Threshold", h),
                Implies(Equal(Call("indepPoly", a), Call("indepPoly", h)), Call("Isomorphic", a, h))))));
        return Seq(Forall, Sp,
            Parenthesized(Seq(k, Colon, Sp, Nats())), Sp,
            Parenthesized(Seq(v, Colon, Sp, Named("Type"))), Sp,
            Parenthesized(Seq(w, Colon, Sp, Named("Type"))), Sp,
            InstanceBinders(v), Sp, InstanceBinders(w), Comma, Sp,
            All("A", HypergraphType(v), All("H", HypergraphType(w), body)));
    }
}
