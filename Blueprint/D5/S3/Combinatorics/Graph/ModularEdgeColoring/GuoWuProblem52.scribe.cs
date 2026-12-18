using F = StrataLint.Scribe.FormulaDsl;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ModularEdgeColoring;

internal sealed class GuoWuProblem52Document : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/ModularEdgeColoring/GuoWuProblem52.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/EdgeLabeling/guowu2026modular");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact sharpness in Guo–Wu Problem 5.2",
        H("Exact sharpness in Guo–Wu Problem 5.2"),
        Blocks(
            Describe.Lean(DescribeId.Create("guowuproblem52-1-x"),
                DeclarationHandle.Create(Owner + "X"), H("Left part"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The left part contains the t high indices and the 2(k − t) low indices."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("guowuproblem52-2-y"),
                DeclarationHandle.Create(Owner + "Y"), H("Right part"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The right part has one vertex for each projected matching."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("guowuproblem52-3-a"),
                DeclarationHandle.Create(Owner + "A"), H("High-degree part"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The high-degree indices are the first summand of the left part."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("guowuproblem52-4-ceilingpalette"),
                DeclarationHandle.Create(Owner + "ceilingPalette"), H("Exact palette"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The palette is k plus the ceiling of t(k − t)/(2k − t)."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("guowuproblem52-5-problem52-sharp-bipartite"),
                DeclarationHandle.Create(Owner + "problem52_sharp_bipartite"), H("An equality graph for every admissible parameter pair"),
                StatementSource.FromAuthor(F.Disp(Sharpness())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For each 1 ≤ t < k, which also forces k ≥ 2, a connected finite simple graph has the displayed part sizes and degree profile. The displayed set contains exactly the natural palettes admitting a modular coloring. IsLeast gives both a modular coloring using the ceiling palette and a lower bound on every palette admitting such a coloring.")),
                    Paragraph(Text("GPT Pro's construction uses one vertex of Y for each size-k matching of the cyclic matrix. An entry pairs a vertex of X with a color. Injectivity on both coordinates gives at most one edge per pair of vertices and k distinct incident colors at each vertex of Y. The local color degrees on X are the original matrix entries. Every high vertex is adjacent to all of Y, and every other vertex of X has a neighbor in Y. The bipartite lower bound gives minimality.")),
                    Paragraph(Text("Guo and Wu allow edges inside the specified parts. Their hypotheses give equal degree sums on X and Y, so the two parts have the same internal edge count. This graph realizes the zero-internal-edge case for every parameter pair. The quantifier over every feasible triple fails at k = 2, t = 1 and one internal edge on each side. For odd t, a palette of k would give one color of degree one everywhere because only the t high vertices can supply heavy colors. Such a color would form a perfect matching on an odd number of vertices."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("guo-wu-2026-modular-edge-coloring-problem-5-2"), ResolutionKind.Proved))
        ),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Graph/ModularEdgeColoring/Coloring")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Graph/ModularEdgeColoring/RegularMatchings"))
        ]));

    private static Formula Sharpness()
    {
        var k = F.Id("k");
        var t = F.Id("t");
        var g = F.Id("G");
        var x = Call("X", k, t);
        var y = Call("Y", k, t);
        var a = Call("A", k, t);
        var v = F.Id("v");
        var q = F.Id("q");
        var color = F.Id("phi");
        var zero = F.D(0);
        var twiceK = F.Seq(F.D(2), F.Sp, k);
        var leftSize = F.Seq(twiceK, F.Sp, F.Minus, F.Sp, t);
        var vertex = Call("Vertices", k, t);
        var degree = Call("deg", g, v);
        var profile = Bind(F.Forall, v, vertex,
            Eq(degree, Call("if", F.Seq(v, F.Sp, F.InMacro, F.Sp, a), twiceK, k)));
        var label = Bind(F.Exists, color, F.Seq(Call("edges", g), F.Sp, F.Rightarrow, F.Sp, Call("Fin", q)),
            Call("IsModularEdgeColoring", k, color));
        var palettes = F.Seq(F.OpenBrace, q, F.Sp, F.Colon, F.Sp, Named("Nat"),
            F.Sp, F.Mid, F.Sp, label, F.CloseBrace);
        var conditions = F.Seq(
            Call("Connected", g), F.Sp, F.Land, F.Sp,
            Call("IsBipartiteWith", g, x, y), F.Sp, F.Land, F.Sp,
            Eq(F.Seq(x, F.Sp, F.Cup, F.Sp, y), Named("univ")), F.Sp, F.Land, F.Sp,
            Eq(Call("card", x), leftSize), F.Sp, F.Land, F.Sp,
            Eq(Call("card", y), twiceK), F.Sp, F.Land, F.Sp,
            Eq(Call("card", a), t), F.Sp, F.Land, F.Sp,
            Call("Subset", a, x), F.Sp, F.Land, F.Sp,
            Paren(profile), F.Sp, F.Land, F.Sp,
            Eq(Call("card", Call("edges", Call("induce", g, x))), zero), F.Sp, F.Land, F.Sp,
            Call("IsLeast", palettes, Call("ceilingPalette", k, t)));
        var admissible = F.Seq(zero, F.Sp, F.Lt, F.Sp, t, F.Sp, F.Land, F.Sp, t, F.Sp, F.Lt, F.Sp, k);
        var conclusion = Bind(F.Exists, g, Call("SimpleGraph", vertex), conditions);
        return Bind(F.Forall, F.Seq(k, F.Comma, F.Sp, t), Named("Nat"),
            new Formula.Logic(Paren(admissible), FormulaLogicOperator.Implies, Paren(conclusion)));
    }

    private static Formula Bind(Formula quantifier, Formula name, Formula type, Formula body) =>
        F.Seq(quantifier, F.Sp, name, F.Sp, F.Colon, F.Sp, type, F.Comma, F.Sp, body);

    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Named(name), [.. args]);

    private static Formula Named(string name) => F.Seq(F.Operatorname, F.Grp(F.Id(name)));
    private static Formula Paren(Formula formula) => F.Seq(F.Open, formula, F.Close);
}
