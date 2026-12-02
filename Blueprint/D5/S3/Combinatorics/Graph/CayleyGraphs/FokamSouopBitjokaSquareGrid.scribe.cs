using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyGraphs;

internal sealed class FokamSouopBitjokaSquareGridDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaSquareGrid.";
    private const string Problem = "fokam-souop-bitjoka-2026-square-grid-abelian-cayley";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/fokamsouopbitjoka2026minimumcayley");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a square grid of side at least three, the least abelian Cayley host order is the vertex count plus twice the side length.",
        H("Least abelian Cayley host of a square grid"),
        Blocks(
            Describe.Lean(DescribeId.Create("square-grid-host-order"),
                DeclarationHandle.Create(Prefix + "hostOrder"), H("Cyclic host order"),
                StatementSource.FromAuthor(Disp(HostOrderStatement())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The order equals the vertex count plus twice the side length."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("fokam-souop-bitjoka-square-grid-exact-order"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Exact order and cyclic attainment"),
                StatementSource.FromAuthor(Disp(ResultStatement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Admissible means that the connection set omits zero and is closed under "
                        + "negation. IndEmb means that an injection from the Cartesian square of the path "
                        + "on r vertices preserves and reflects adjacency in the Cayley graph defined "
                        + "by that set. The universal bound includes all finite additive commutative groups.")),
                    Paragraph(Text("Fokam Souop and Bitjoka give the cyclic construction in Proposition 4.4 "
                        + "for every side at least three and report the exact orders of fifteen and twenty-four at sides three and four, respectively. The new universal lower bound "
                        + "settles the remaining sides at least five.")),
                    Paragraph(Text("For degree-four hosts at sides at least four, the grid labels are affine. Inducedness excludes all nonzero "
                        + "kernel relations in the closed coordinate box except the possible corners. A "
                        + "square of labels or a tilted rectangle gives the bound. At sides at least five, the degree inequality "
                        + "leaves one higher-degree case below the proposed minimum, side five at order 34 and degree five. A checked "
                        + "search rules out that case. At side four, handshaking excludes the only higher-degree candidate below order 24. Another checked search establishes the reported side-three "
                        + "lower bound. The cyclic witness uses row-major labels with a stride one greater than the side length and uses signed steps "
                        + "of size one and the stride.")),
                    Paragraph(Text("Side three admits a non-affine induced embedding in the four-dimensional cube, "
                        + "the Cayley graph of (Z/2Z)^4 with the four unit vectors as steps. Take the product "
                        + "of two induced paths 00, 10, 11 in the two coordinate squares. The nine labels "
                        + "are distinct, and adjacency is exactly a one-bit difference. A constant first-coordinate "
                        + "increment would make the labels at (0,0) and (2,0) equal because every group element doubles to zero."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create(Problem), ResolutionKind.Proved)))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);

    private static Formula HostOrderStatement()
    {
        Formula r = F.Id("r");
        return Bind(FormulaQuantifier.ForAll, "r", Seq(Mathbb, Grp(F.Id("N"))),
            Seq(Call("hostOrder", r), Sp, Eq, Sp, r, Open, r, Sp, Plus, Sp, D(2), Close));
    }

    private static Formula ResultStatement()
    {
        Formula r = F.Id("r"), a = F.Id("A"), s = F.Id("S");
        var order = Seq(r, Open, r, Sp, Plus, Sp, D(2), Close);
        var cyclic = Call("ZMod", order);
        var upper = Bind(FormulaQuantifier.Exists, "S", Call("Set", cyclic), Seq(
            Call("Admissible", cyclic, s), Sp, Land, Sp, Call("IndEmb", r, cyclic, s), Sp, Land, Sp,
            Call("card", cyclic), Sp, Eq, Sp, order));
        var lower = Bind(FormulaQuantifier.ForAll, "A", F.Id("Type"), Seq(
            OpenBracket, Call("AddCommGroup", a), CloseBracket, Sp,
            OpenBracket, Call("Finite", a), CloseBracket, Sp,
            Bind(FormulaQuantifier.ForAll, "S", Call("Set", a), Seq(
                Call("Admissible", a, s), Sp, Rightarrow, Sp, Call("IndEmb", r, a, s), Sp,
                Rightarrow, Sp, order, Sp, Le, Sp, Call("card", a)))));
        return Bind(FormulaQuantifier.ForAll, "r", Seq(Mathbb, Grp(F.Id("N"))),
            Seq(D(3), Sp, Le, Sp, r, Sp, Rightarrow, Sp,
                Open, upper, Close, Sp, Land, Sp, Open, lower, Close));
    }
}
