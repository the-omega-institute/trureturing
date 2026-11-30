using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyGraphs;

internal sealed class MultipartiteAbelianCayleyDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CayleyGraphs/MultipartiteAbelianCayley.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGroups/fokamsouopbitjoka2026inducedcayley");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A complete multipartite graph has least induced abelian Cayley host order equal to the number of parts times the largest part size.",
        H("Least abelian Cayley host of a complete multipartite graph"),
        Blocks(
            Describe.Lean(DescribeId.Create("multipartite-cayley-max-part-size"),
                DeclarationHandle.Create(Prefix + "maxPartSize"), H("Largest part size"),
                StatementSource.FromAuthor(Disp(MaximumStatement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The finite supremum is attained by a part when there is at least one part."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("multipartite-cayley-exact-order"),
                DeclarationHandle.Create(Prefix + "result"), H("Exact minimum and cyclic attainment"),
                StatementSource.FromAuthor(Disp(ResultStatement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For a host group A and a subset S, Admissible means that S omits zero and is closed under negation. "
                        + "IndEmb means there is an injective map from the sigma type of the parts to A such that a pair has distinct part indices exactly when its images are adjacent in the Cayley graph with connection set S.")),
                    Paragraph(Text("Choose a vertex in each part to form a clique, and take the independent set given by a largest part. "
                        + "A collision of two sums of their images would equate a clique difference with an independent-set difference unless the clique summands coincide. Cancellation then identifies the independent-set summands.")),
                    Paragraph(Text("In the cyclic host, a vertex with part index i and within-part index r receives the residue of i + kr. "
                        + "The representative is in the range from zero to one less than the host order. Quotient and remainder on division by k recover its indices. "
                        + "The connection set is the complement of the kernel of reduction modulo k. Adjacency is therefore equivalent to having different part indices.")),
                    Paragraph(Text("For one part the connection set is empty. For equal-size parts every residue is used. "
                        + "The three parts of sizes 1, 1 and 5 require order 15."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("fokam-souop-bitjoka-2026-multipartite-abelian-cayley"),
                    ResolutionKind.Proved)))));

    private static Formula Nat() => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula ExistsIn(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);

    private static Formula MaximumStatement()
    {
        Formula k = F.Id("k"), a = F.Id("a"), i = F.Id("i");
        var sup = new Formula.Subscript(Seq(Operatorname, Grp(F.Id("sup"))),
            Seq(i, Sp, InMacro, Sp, Call("Fin", k)));
        return All("k", Nat(), All("a", Seq(Open, Call("Fin", k), Sp, To, Sp, Nat(), Close),
            Seq(Call("maxPartSize", a), Sp, Eq, Sp, sup, Sp, Call("a", i))));
    }

    private static Formula ResultStatement()
    {
        Formula k = F.Id("k"), a = F.Id("a"), i = F.Id("i"), A = F.Id("A"), S = F.Id("S");
        var order = Seq(k, Sp, Times, Sp, Call("maxPartSize", a));
        var cyclic = Call("ZMod", order);
        var attainable = ExistsIn("S", Call("Set", cyclic),
            Seq(Call("Admissible", cyclic, S), Sp, Land, Sp, Call("IndEmb", a, cyclic, S)));
        var lower = All("A", F.Id("Type"), Seq(
            OpenBracket, Call("Fintype", A), CloseBracket, Sp,
            OpenBracket, Call("AddCommGroup", A), CloseBracket, Sp,
            All("S", Call("Set", A), Seq(Call("Admissible", A, S), Sp, Rightarrow, Sp,
                Call("IndEmb", a, A, S), Sp, Rightarrow, Sp, order, Sp, Le, Sp, Call("card", A)))));
        return All("k", Nat(), All("a", Seq(Open, Call("Fin", k), Sp, To, Sp, Nat(), Close),
            Seq(D(0), Sp, Lt, Sp, k, Sp, Rightarrow, Sp,
                Open, All("i", Call("Fin", k), Seq(D(0), Sp, Lt, Sp, Call("a", i))), Close, Sp, Rightarrow, Sp,
                Open, Call("card", cyclic), Sp, Eq, Sp, order, Close, Sp, Land, Sp,
                Open, attainable, Close, Sp, Land, Sp, Open, lower, Close)));
    }
}
