using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.Permutohedra;

internal sealed class RossiAllIntervalsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Geometry/Permutohedra/RossiAllIntervals";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/rossi2026permutohedron");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Inversion labels extend to two EL-labelings of the permutohedron face lattice.",
        H("Rossi's EL-labeling conjecture"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("rossi-interval-maximal-chains"),
                DeclarationHandle.Create(Module + ".intervalMaxChain_iff"),
                H("Maximal chains and saturated chains"),
                StatementSource.FromAuthor(Disp(MaximalChains())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For any natural n, comparable faces x and y, and set S of faces, S is maximal by inclusion among chains in the closed interval from x to y exactly when there exists a unique saturated chain from x to y with vertex set S.")),
                    Paragraph(Text("The face type is finite since a nonempty face is determined by a finite set of cuts, with one extra element for the bottom face. Maximality forces both endpoints. Unless they coincide, the least vertex above the lower endpoint is a cover, since an intermediate face could otherwise be inserted. Induct on the finite vertex set after removing the lower endpoint. Conversely a saturated path allows no insertion between consecutive vertices, and the vertex set determines the next cover at each step."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("rossi-conjecture-eight-seven"),
                DeclarationHandle.Create(Module + ".rossi_conjecture_8_7"),
                H("Strict and weak EL-labelings with prescribed bottom edges"),
                StatementSource.FromAuthor(Disp(Settlement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Rossi's Conjecture 8.7 in arXiv:2611.25741v1 asks for a cover labeling with integer values from zero through n choose two, assigning the inversion count of each permutation to its bottom edge. Section 8.1 requires a unique rising maximal chain in each interval that is strictly lexicographically first. The construction here proves both readings of increasing and gives the same selected chain for both.")),
                    Paragraph(Text("Labels(n) is the function type from covers of Face(n) to Fin(n choose two plus one). A permutation p lists the entries in increasing position order. Inv(p) counts pairs of positions in ascending order whose values are in descending order. BottomCover(p) is the cover proposition from bottom to the atom of p. Edge(p,h) packages that cover using h. Label values in the displayed equalities are read as natural numbers.")),
                    Paragraph(Text("Chains(x,y) is the type of saturated cover paths from x to y. Strict(s,d) and Weak(w,d) mean that the word along d has strictly increasing and weakly increasing adjacent labels respectively. Lex(s,c,d) compares the words along c and d under s in strict lexicographic order on natural labels. Lex(w,c,d) uses w with the same strict order.")),
                    Paragraph(Text("For an interval starting above bottom, choose the least available merge label at each step. For an interval from bottom to a nonempty face, first choose its blockwise increasing atom. It has the unique least bottom label and all feasible first merges strictly increase that label. Every other atom with a suffix in the interval has an available descent. A rising suffix would start with a bad merge, causing a strict drop from its bottom label.")),
                    Paragraph(Text("On merge edges the weak labeling subtracts the source rank. Merge labels are at least that rank and source ranks rise by one. The first merge from an atom has rank zero, so the comparison to its bottom edge preserves rising-chain membership. An interval with equal endpoints has the empty label word."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("rossi-2026-el-labeling"),
                    ResolutionKind.Proved)))));

    private static Formula MaximalChains()
    {
        var n = F.Id("n");
        var x = F.Id("x");
        var y = F.Id("y");
        var s = F.Id("s");
        var c = F.Id("c");
        var d = F.Id("d");
        var faces = Call("Face", n);
        var chains = Call("Chains", x, y);
        var unique = Some("c", chains,
            Both(Equal(Call("Vertices", c), s),
                All("d", chains, If(Equal(Call("Vertices", d), s), Equal(d, c)))));
        return All("n", Seq(Mathbb, Grp(F.Id("N"))), All("x", faces, All("y", faces,
            If(Le(x, y), All("s", Call("Set", faces),
                Logic(Call("MaximalChain", x, y, s), FormulaLogicOperator.Iff,
                    Seq(Open, unique, Close)))))));
    }

    private static Formula Settlement()
    {
        var n = F.Id("n");
        var s = F.Id("s");
        var w = F.Id("w");
        var p = F.Id("p");
        var h = F.Id("h");
        var x = F.Id("x");
        var y = F.Id("y");
        var c = F.Id("c");
        var d = F.Id("d");
        var labels = Call("Labels", n);
        var faces = Call("Face", n);
        var chains = Call("Chains", x, y);
        var edge = Call("Edge", p, h);
        var inv = Call("Inv", p);
        var bottom = All("p", Call("Perm", Call("Fin", n)),
            All("h", Call("BottomCover", p),
                Both(Equal(Call("Val", s, edge), inv), Equal(Call("Val", w, edge), inv))));
        var strict = All("d", chains,
            Logic(Call("Strict", s, d), FormulaLogicOperator.Iff, Equal(d, c)));
        var weak = All("d", chains,
            Logic(Call("Weak", w, d), FormulaLogicOperator.Iff, Equal(d, c)));
        var lex = All("d", chains, If(NotEqual(d, c),
            Both(Call("Lex", s, c, d), Call("Lex", w, c, d))));
        var intervals = All("x", faces, All("y", faces, If(Le(x, y),
            Some("c", chains, Both(strict, Both(weak, lex))))));
        return All("n", Seq(Mathbb, Grp(F.Id("N"))), If(Le(D(2), n),
            Some("s", labels, Some("w", labels, Both(bottom, intervals)))));
    }

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Some(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), domain, body);
    private static Formula Logic(Formula left, FormulaLogicOperator op, Formula right) =>
        new Formula.Logic(left, op, right);
    private static Formula If(Formula left, Formula right) =>
        Logic(left, FormulaLogicOperator.Implies, Seq(Open, right, Close));
    private static Formula Both(Formula left, Formula right) =>
        Logic(Seq(Open, left, Close), FormulaLogicOperator.And, Seq(Open, right, Close));
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
}
