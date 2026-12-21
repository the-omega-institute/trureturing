using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyColoring;

internal sealed class CirculantRainbowResultDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowResult.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/baratboyadzhiyskafreschi2026rainbow");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An absolute degree surplus above half the order guarantees a generator-based rainbow two-coloring on every finite cyclic Cayley presentation.",
        H("Positive answer to Question 6.7 for circulant graphs"),
        Blocks(
            Paragraph(Text("Let n be a positive natural number and S a finite subset of ZMod n. Write R for representations, U for the full cyclic group, M for missing, and B for smallTargets. In the endpoint S is an arbitrary set, automatically finite because n is positive. The source is Question 6.7, page 12 of arXiv:2609.11437v1.")),
            Node("missing", "Missing nonzero shifts", DescribeRole.Definition,
                Seq(
                F.Id("t"), InMacro, Sp, F.Id("M"), Open, F.Id("S"), Close, Iff, Sp, F.Id("t"), Neq, D(0),
                Land, Sp, Neg, Open, F.Id("t"), InMacro, Sp, F.Id("S"), Close),
                "These are precisely the nonadjacent displacements."),
            Node("smallTargets", "Missing shifts with few representations", DescribeRole.Definition,
                Seq(
                F.Id("t"), InMacro, Sp, F.Id("B"), Open, F.Id("S"), Comma, F.Id("r"), Close, Iff, Sp,
                F.Id("t"), InMacro, Sp, F.Id("M"), Open, F.Id("S"), Close, Land, Bar, F.Id("R"), Open,
                F.Id("S"), Comma, F.Id("t"), Close, Bar, Le, Sp, F.Id("r")),
                "The level cutoff is a natural number r."),
            Node("result", "Uniform real surplus for all positive cyclic orders", DescribeRole.Theorem,
                Seq(
                Exists, Sp, F.Id("C"), InMacro, Mathbb, Grp(F.Id("R")), Comma, Forall, Sp, F.Id("n"),
                InMacro, Mathbb, Grp(F.Id("N")), Comma, F.Id("n"), Gt, D(0), Implies, Forall, Sp,
                F.Id("S"), Subseteq, Operatorname, Grp(F.Id("ZMod")), Open, F.Id("n"), Close, Comma, Neg,
                Open, D(0), InMacro, Sp, F.Id("S"), Close, Implies, Open, Forall, Sp, F.Id("x"), InMacro,
                Sp, F.Id("S"), Comma, Minus, F.Id("x"), InMacro, Sp, F.Id("S"), Close, Implies,
                new Formula.Fraction(Seq(F.Id("n")), Seq(D(2))), Plus, F.Id("C"), Le, Sp, Bar, F.Id("S"),
                Bar, Implies, Operatorname, Grp(F.Id("GeneratorBasedRC2")), Open, F.Id("S"), Close),
                "The quantifier on C precedes n and S. A finite cyclic graph with the fixed inverse-closed zero-free generator set has degree |S| at every vertex by CayleyGridDegree.cayley_regular and Mathlib ncard_neighborSet. The endpoint uses the original GeneratorBasedRC2 predicate of BaratBoyadzhiyskaFreschiQuestion67Refutation. For a natural surplus C, every displacement has at least 2C ordered representations. If the number of missing shifts with at most r representations is at most 25r for all r, fair independent colors have total failure mass below one by the exponential tail estimate. Otherwise take the largest violating cutoff. The structural theorem gives a symmetric periodic half-set with full period subgroup size m greater than 50C. Use its membership baseline and flip each inverse-class color independently with probability 1/sqrt(m). Complementing shifts contribute at most 16/m and all remaining missing shifts contribute at most 921600m exp(-sqrt(m)/2400). The threshold lemma makes their sum less than one. Avoiding all failures gives the desired coloring by the shift equivalence. The theorem proves existence of an absolute constant, and the optimal constant remains open. The general finite Cayley alternative has the independent negative answer in BaratBoyadzhiyskaFreschiQuestion67Refutation.result. [Question 6.7](https://arxiv.org/pdf/2609.11437v1#page=12).", new OpenProblemResolutionClaim(ProblemSlugRef.Create("barat-boyadzhiyska-freschi-2026-circulant-rainbow"), ResolutionKind.Proved)))));

    private static DocumentBlock Node(string declaration, string title, DescribeRole role,
        Formula formula, string prose, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(declaration.ToLowerInvariant().Replace("_", "-")),
            DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);
}
