using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyGraphs;

internal sealed class OpenTwinCutBoundDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CayleyGraphs/OpenTwinCutBound.";

    private static Formula Y => F.Id("Y");
    private static Formula X => F.Id("X");
    private static Formula A => F.Id("A");
    private static Formula Hs => F.Id("H");
    private static Formula S => F.Id("S");
    private static Formula Q => F.Id("Q");
    private static Formula T => F.Id("T");
    private static Formula q => F.Id("q");
    private static Formula t => F.Id("t");
    private static Formula Pi => F.Id("pi");
    private static Formula N => Seq(Mathbb, Grp(F.Id("N")));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The open-twin quotient classifies finite abelian Cayley hosts at the vertex-deletion cut bound.",
        H("Open twins at the abelian Cayley cut bound"),
        Blocks(
            Paragraph(Text("Let Y be a finite connected k-regular simple graph with k positive. Delete a vertex x to obtain a connected graph X of maximum degree k. For positive q, write Blow(G,q) for the graph on pairs consisting of a vertex of G and a clone index. Two pairs are adjacent exactly when their base vertices are adjacent.")),
            Paragraph(Text("The equality completion is Theorem 3.1 of Rigobert Fokam Souop and Laurent Bitjoka, Rigidity and complexity of signed states in minimum abelian Cayley hosts, arXiv:2612.18350v1. The coset criterion addresses the open-twin question in Section 6 at the cut bound.")),
            Result("open-twin-completion", "completion_at_cut_bound", "Completion at equality",
                Call("ExtendsToIso", Call("Blow", X, q), Call("Blow", Y, q), F.Id("G"), F.Id("f")),
                "If a regular graph G of order q times the order of Y contains Blow(X,q) by an induced embedding f, the embedding extends to an isomorphism from Blow(Y,q). The cut count forces the host degree to be kq and the complement to be independent. Each original row of adjacencies then has the same cardinality on both sides. The rows above neighbors of x meet the entire complement, and the other rows avoid it."),
            Result("open-twin-fixed-group", "fixed_group_criterion", "Criterion for a specified Cayley presentation",
                Iff(Call("IndEmb", Call("Blow", X, q), Call("Cay", A, S)),
                    Exists("t", N, And(
                        Call("UniformClassSize", Y, t),
                        And(Seq(Call("card", Hs), Sp, Eq, Sp, t, q),
                            And(Call("Iso", Q, Call("Cay", Call("Quot", A, Hs), T)),
                                Seq(Call("Preimage", Pi, T), Sp, Eq, Sp, S)))))),
                "The finite abelian group A has order q times the order of Y. Its connection set S omits zero and is closed under negation. H is the subgroup of translations preserving S, pi is the quotient map, T is the image of S, and Q is the graph on classes of vertices with equal open neighborhoods in Y. UniformClassSize(Y,t) means every such class contains exactly t vertices. The open neighborhoods of two Cayley vertices agree precisely when the vertices belong to the same H-coset. A class from Y contributes tq vertices in Blow(Y,q). In the converse direction, a quotient isomorphism and bijections from the classes to their corresponding cosets lift to an isomorphism of the completed graphs."),
            Result("open-twin-host-existence", "exists_host_iff", "Attainment of the cut bound",
                Iff(Call("AbelianHostAtOrder", Call("Blow", X, q), Seq(q, Call("card", F.Id("V")))),
                    Exists("t", N, And(Call("UniformClassSize", Y, t), Call("AbelianCayley", Q)))),
                "V is the vertex set of Y. AbelianHostAtOrder requires a finite abelian group of the indicated order, a symmetric connection set omitting zero, and an induced embedding. AbelianCayley requires a graph isomorphism to a finite abelian Cayley graph with such a connection set. Given a presentation of Q on B, take the group product of B and the cyclic group of order tq and pull the connection set back along the first projection. Each fiber has size tq. The resulting Cayley graph is isomorphic to Blow(Y,q).")),
        []));

    private static DocumentBlock Result(string id, string declaration, string title, Formula formula,
        string prose) => Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Iff(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);

    private static Formula Exists(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
}
