using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder15;

internal sealed class Coloring15Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Coloring15.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/lin2026takagi");
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Each chosen simple edge has one color, and the full incident spectrum at a vertex is a half-open interval.",
        H("An interval edge coloring on fifteen vertices"),
        Blocks(
            Node("Vertex", "Vertices", "The vertex carrier is Fin 15.", DescribeRole.Definition, AssessedProvenance.FromRepo(Source)),
            Node("Pair", "Ordered endpoint pairs", "An edge is stored with its smaller endpoint first. Both coordinates lie in Fin 15.", DescribeRole.Definition, AssessedProvenance.FromRepo(Source)),
            Node("ends", "Endpoints of a pair", "The finite endpoint set is the pair of its first and second coordinates.", DescribeRole.Definition, AssessedProvenance.FromRepo(Source)),
            Node("Coloring", "An interval edge coloring", "For span s, the finite edge set consists of strictly increasing pairs. The color function takes values from 1 through s on those edges. Two incident edges of equal color coincide, and every color in the palette occurs. For each vertex v and every natural t, an incident edge of color t exists exactly when first(v) ≤ t < stop(v). The interval may be empty. The model admits disconnected graphs and isolated vertices.", DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("Coloring.truncate", "Initial palette truncation", "The edge set keeps precisely the edges of color at most k, where k ≤ s. The vertex carrier and the lower endpoint stay fixed. The upper endpoint becomes the minimum of its old value and k + 1.", DescribeRole.Definition, AssessedProvenance.FromRepo(Source)),
            Node("Coloring.matching", "A color class", "The class consists of edges whose color is t.", DescribeRole.Definition, AssessedProvenance.FromRepo(Source)),
            Node("Coloring.active", "Active vertices of a color", "Take the finite union of endpoint sets over the matching of color t.", DescribeRole.Definition, AssessedProvenance.FromRepo(Source)),
            Node("Coloring.mem_active", "The spectrum in terms of active vertices", "An active vertex at t has t in its half-open spectrum, and conversely.", DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)),
            Node("Coloring.active_card", "Counting active vertices", "Every edge contributes its two distinct endpoints, and properness makes these endpoint sets disjoint within a color.", DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)),
            Node("inside", "Edges internal to a vertex set", "Filter the supplied edge set by membership of both endpoints in S.", DescribeRole.Definition, AssessedProvenance.FromRepo(Source)),
            Node("Coloring.weight_le_internal", "A single triangular contribution", "A non-internal matching edge consumes a distinct active vertex outside S. The bound uses the cardinality of the symmetric difference of S and the active set.", DescribeRole.Theorem, AssessedProvenance.FromLiterature(Source)),
            Node("Coloring.sum_weight_le_cap", "Matching contributions and simple-pair capacity", "Sum the lower bounds over the 24 colors and use the partition into disjoint color classes. For a cut with 2b active vertices, there are at most b(2b − 1) internal edges.", DescribeRole.Theorem, AssessedProvenance.FromLiterature(Source)))));

    private static DocumentBlock Node(string name, string title, string explanation, DescribeRole role,
        AssessedProvenance provenance) =>
        Describe.Lean(DescribeId.Create("interval-order15-coloring15-" + name.Replace('_', '-').Replace('.', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name[(name.LastIndexOf('.') + 1)..]), H(title),
            Statement(name),
            provenance, Blocks(Paragraph(Text(explanation))), role);

    private static StatementSource Statement(string name) => name switch
    {
        "Vertex" => StatementSource.FromAuthor(Disp(Eqn(V("Vertex"), Call("Fin", D(1, 5))))),
        "Pair" => StatementSource.FromAuthor(Disp(Eqn(V("Pair"), Call("Prod", V("Vertex"), V("Vertex"))))),
        "ends" => StatementSource.FromAuthor(Disp(All("e", V("Pair"), Eqn(Call("ends", V("e")), Seq(OpenBrace, Call("fst", V("e")), Comma, Sp, Call("snd", V("e")), CloseBrace))))),
        "Coloring" => StatementSource.FromAuthor(Disp(Eqn(Call("type", V("Coloring")), Arr(N, V("Type"))))),
        "Coloring.truncate" => StatementSource.FromAuthor(Disp(All("s", N, All("G", Call("Coloring", V("s")), All("k", N, All("h", Le(V("k"), V("s")), Eqn(Call("type", Call("truncate", V("G"), V("k"), V("h"))), Call("Coloring", V("k"))))))))),
        "Coloring.mem_active" => StatementSource.FromAuthor(Disp(All("s", N, All("G", Call("Coloring", V("s")), All("v", V("Vertex"), All("t", N, Iff(In(V("v"), Call("active", V("G"), V("t"))), And(Le(Call("first", V("G"), V("v")), V("t")), Lt(V("t"), Call("stop", V("G"), V("v"))))))))))),
        "Coloring.active_card" => StatementSource.FromAuthor(Disp(All("s", N, All("G", Call("Coloring", V("s")), All("t", N, Eqn(Call("card", Call("active", V("G"), V("t"))), Mul(D(2), Call("card", Call("matching", V("G"), V("t")))))))))),
        "Coloring.weight_le_internal" => StatementSource.FromAuthor(Disp(All("s", N, All("G", Call("Coloring", V("s")), All("t", N, All("x", N, All("y", N, All("b", N, All("S", Call("Finset", V("Vertex")), Imp(And(CutSize(), Le(CutDistance(V("t")), Mul(D(2), Call("max", Sub(V("x"), V("y")), Sub(V("y"), V("x")))))), Le(Call("weight", V("x"), V("b"), V("y")), Call("Int", Call("card", Call("inside", V("S"), Call("matching", V("G"), V("t")))))))))))))))),
        "Coloring.sum_weight_le_cap" => StatementSource.FromAuthor(Disp(All("G", Call("Coloring", D(2, 4)), All("coord", Arr(Call("Fin", D(2, 4)), N), All("x", N, All("b", N, All("S", Call("Finset", V("Vertex")), Imp(And(CutSize(), All("t", Call("Fin", D(2, 4)), Le(CutDistance(Add(Call("val", V("t")), D(1))), Mul(D(2), Call("max", Sub(V("x"), Call("coord", V("t"))), Sub(Call("coord", V("t")), V("x"))))))), Le(WeightSum(), Capacity()))))))))),
        _ => StatementSource.WithoutFormula(),
    };

    private static Formula V(string name) => FormulaDsl.Id(name);
    private static Formula Call(string name, params Formula[] arguments) =>
        arguments.Length == 0 ? new Formula.NamedConstant(FormulaIdentifier.Create(name))
            : new Formula.Apply(new Formula.NamedConstant(FormulaIdentifier.Create(name)), [.. arguments]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Rel(Formula a, FormulaRelationOperator op, Formula b) => new Formula.Relation(a, op, b);
    private static Formula Eqn(Formula a, Formula b) => Rel(a, FormulaRelationOperator.Equal, b);
    private static Formula Le(Formula a, Formula b) => Rel(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Lt(Formula a, Formula b) => Rel(a, FormulaRelationOperator.LessThan, b);
    private static Formula In(Formula a, Formula b) => Rel(a, FormulaRelationOperator.MemberOf, b);
    private static Formula Bin(Formula a, FormulaBinaryOperator op, Formula b) => new Formula.Binary(a, op, b);
    private static Formula Add(Formula a, Formula b) => Bin(a, FormulaBinaryOperator.Add, b);
    private static Formula Mul(Formula a, Formula b) => Bin(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Sub(Formula a, Formula b) => Bin(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Par(Formula a) => Seq(Open, a, Close);
    private static Formula Arr(Formula a, Formula b) => new Formula.TypeArrow(a, b);
    private static Formula Logic(Formula a, FormulaLogicOperator op, Formula b) => new Formula.Logic(Par(a), op, Par(b));
    private static Formula And(Formula a, Formula b) => Logic(a, FormulaLogicOperator.And, b);
    private static Formula Imp(Formula a, Formula b) => Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Iff(Formula a, Formula b) => Logic(a, FormulaLogicOperator.Iff, b);
    private static Formula N => Call("Nat");
    private static Formula WeightSum() =>
        Seq(new Formula.Subscript(Sum, Seq(V("t"), Colon, Call("Fin", D(2, 4)))), Sp,
            Par(Call("weight", V("x"), V("b"), Call("coord", V("t")))));
    private static Formula Capacity() =>
        Mul(Call("Int", V("b")), Par(Sub(Mul(D(2), Call("Int", V("b"))), D(1))));
    private static Formula CutSize() => Eqn(Call("card", V("S")), Mul(D(2), V("b")));
    private static Formula CutDistance(Formula time)
    {
        var active = Call("active", V("G"), time);
        var set = V("S");
        return Add(Call("card", Call("sdiff", set, active)), Call("card", Call("sdiff", active, set)));
    }
}
