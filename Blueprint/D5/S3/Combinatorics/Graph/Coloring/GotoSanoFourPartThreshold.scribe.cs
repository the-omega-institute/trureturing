using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class GotoSanoFourPartThresholdDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Coloring/GotoSanoFourPartThreshold";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/gotosano2026fashion");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The three-color defect threshold and greatest minimum all-rebel utility on four equal parts.",
        H("Three colors on four equal parts"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("vertex-defect"),
                DeclarationHandle.Create(Module + ".vertexDefect"),
                H("Same-color neighbors"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "On Mathlib's complete equipartite graph with four parts of size s, defect "
                    + "counts the neighbors with the vertex's own color. A coloring is any map "
                    + "from Fin 4 × Fin s to Fin 3."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("all-rebel-utility"),
                DeclarationHandle.Create(Module + ".allRebelUtility"),
                H("All-rebel utility"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The utility is the integer count of differently colored neighbors minus "
                    + "the count of same-colored neighbors. Each vertex has 3s neighbors, "
                    + "so its utility equals 3s minus twice its defect."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("exact-threshold-and-all-rebel-utility"),
                DeclarationHandle.Create(Module + ".exact_threshold_and_allRebel_utility"),
                H("Exact defect threshold and attained maximum of minimum utility"),
                StatementSource.FromAuthor(F.Disp(Statement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For every natural s, write V(s) for Fin 4 × Fin s, C(s) for maps "
                        + "from V(s) to Fin 3, and h(s) for floor((3s + 3)/4) in the naturals. "
                        + "Write D(c,v) for vertex defect and U(c) for the integer utility function "
                        + "of a coloring c. The set in the second conjunct consists of the least "
                        + "values of the ranges of those utility functions.")),
                    Paragraph(Text(
                        "Count the colors in each part to form a four-by-three matrix. Every row "
                        + "sums to s. At each occupied cell the same-color neighbors are the entries "
                        + "of its column in the other three rows. Under the assumption 4d < 3s, the row and column "
                        + "support constraints and the bound on the total column mass force 3s ≤ 4d, a contradiction.")),
                    Paragraph(Text(
                        "Color h(s) vertices of each of the first two parts with color 0 and "
                        + "h(s) vertices of each of the last two with color 1. Give all remaining "
                        + "vertices color 2. Their respective defects are h(s) and 3(s − h(s)), "
                        + "with the latter applying to vertices of color 2 when that color is used. "
                        + "This proves the upper bound. On nonempty graphs, maximizing the least "
                        + "utility is equivalent to minimizing the greatest defect."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("goto-sano-four-part-all-rebel"),
                    ResolutionKind.Proved)))));

    private static Formula Statement()
    {
        var s = F.Id("s");
        var d = F.Id("d");
        var c = F.Id("c");
        var v = F.Id("v");
        var u = F.Id("u");
        var naturals = F.Seq(F.Mathbb, F.Grp(F.Id("N")));
        var integers = F.Seq(F.Mathbb, F.Grp(F.Id("Z")));
        var coloringType = Call("C", s);
        var vertexType = Call("V", s);
        var threeS = F.Seq(F.D(3), s);
        var threshold = F.Seq(
            F.Open, F.Forall, F.Sp, d, F.Colon, naturals, F.Comma, F.Sp,
            F.Open, F.Exists, F.Sp, c, F.Colon, coloringType, F.Comma, F.Sp,
            F.Forall, F.Sp, v, F.Colon, vertexType, F.Comma, F.Sp,
            Call("D", c, v), F.Le, F.Sp, d, F.Close, F.Sp, F.Iff, F.Sp,
            threeS, F.Le, F.D(4), d, F.Close);
        var candidateUtilities = F.Seq(
            F.OpenBrace, u, F.InMacro, integers, F.Mid, F.Sp,
            F.Exists, F.Sp, c, F.Colon, coloringType, F.Comma, F.Sp,
            Call("IsLeast", Call("range", Call("U", c)), u), F.CloseBrace);
        var greatestUtility = Call("IsGreatest", candidateUtilities,
            F.Seq(threeS, F.Minus, F.D(2), Call("h", s)));
        return F.Seq(
            F.Forall, F.Sp, s, F.Colon, naturals, F.Comma, F.Sp, threshold, F.Sp, F.Land, F.Sp,
            F.Open, F.D(0), F.Lt, s, F.Sp, F.Implies, F.Sp, greatestUtility, F.Close);
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
}
