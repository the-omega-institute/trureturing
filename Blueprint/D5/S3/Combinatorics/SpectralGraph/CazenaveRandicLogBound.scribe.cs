using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph;

internal sealed class CazenaveRandicLogBoundDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/SpectralGraph/CazenaveRandicLogBound.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/cazenave2026spectralgraphconjecturesv2");
    private static readonly LibraryNoteRef Energy =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/liutangzhang2026squareenergy");
    private static readonly LibraryNoteRef Fms =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/favaronmaheosacle1993eigenvalues");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cazenave’s Table 1 row 29 holds with nonnegative spread and maximum-degree corrections.",
        H("The logarithmic Randić bound"),
        Blocks(
            Describe.Lean(DescribeId.Create("cazenave-randic-log-score"),
                DeclarationHandle.Create(Prefix + "score"),
                H("Vertex score"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For a simple graph G with N = n + 2 vertices, the score at v is R + log(d_v/(N − d_v)). R is the sum over unordered edges of the reciprocal square root of the product of endpoint degrees. It is the existing randic definition in CazenaveRandicSpectralBound."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cazenave-edge-product-spread"),
                DeclarationHandle.Create(Prefix + "edgeSpread"),
                H("Edge degree product spread"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source, Fms),
                Blocks(Paragraph(Text("H is the maximum of zero and the squared differences of the square roots of degree products of two actual edges. The total function is zero for edgeless graphs, and H is positive whenever two edges have unequal degree products. The maximum uses ordered vertex pairs with adjacency filtering."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cazenave-randic-log-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Strict second adjacency eigenvalue bound with spread and degree corrections"),
                StatementSource.FromAuthor(Disp(ClaimBody())), AssessedProvenance.FromRepo(Source, Energy, Fms),
                Blocks(
                    Paragraph(Text("Table 1 row 29, arXiv:2611.03879v2, corpus #708250, states that the second algebraically largest adjacency eigenvalue is at most the maximum vertex score. All eigenvalue occurrences are retained with multiplicity. The proof ranges over every N ≥ 2 using Fin (n + 2), with simple undirected connected graphs. Decidability is classical and the proof applies with every decidable adjacency instance.")),
                    Paragraph(Text("Write m for the edge count, ρ for λ₁, t for max(λ₂,0), and Δ for maximum degree. Favaron–Mahéo–Saclé gives m ≤ ρR using the square-root degree vector and the Rayleigh bound. The adjacency trace square is 2m, and the positive and negative spectral parts give ρ² + t² + s⁻ ≤ 2m. Liu–Tang–Zhang Theorem 1.2 gives s⁻ ≥ N − 1. The Lean proof derives this premise by using the original supported doubly nonnegative bound of NormalizedCliqueBlocks on the nonedge fold of the positive spectral part from HuHanSquareEnergy. The fold preserves the positive-part square trace as mass and its edge entries are squares.")),
                    Paragraph(Text("For an oriented edge uv write a = sqrt(d_u d_v). The residual a/ρ + ρ/a − 2 is nonnegative and the sum of these residuals over oriented edges is at most 2(ρR − m). Extracting a single edge residual from this sum and using a ≤ Δ gives (a − ρ)² ≤ 2ρΔ(ρR − m). Two edges with roots a and b therefore satisfy (a − b)² ≤ 8ρΔ(ρR − m). Taking the maximum gives H ≤ 8ρΔ(ρR − m).")),
                    Paragraph(Text("Completing the square with the residual estimate gives (N − 1)/(2Δ) + H/(8Δ³) ≤ R − λ₂ since 0 < ρ ≤ Δ. Since 1 ≤ Δ < N, the positive ratio x = (N − Δ)/Δ satisfies log x < (N − Δ)/(2Δ). Subtracting this strict upper bound from the quantitative gap leaves H/(8Δ³) + (Δ − 1)/(2Δ). A maximum-degree vertex maximizes the score by monotonicity of the degree ratio and logarithm. Hence λ₂ plus both corrections is strictly below the maximum score. Both corrections are nonnegative, so the theorem implies the strict and weak source bounds. The spread term is positive when edge degree products vary, and the degree term is positive when Δ > 1."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("op-cazenave2611-randic-log-bound"), ResolutionKind.Proved)))));

    private static Formula ClaimBody()
    {
        var n = F.Id("n");
        var g = F.Id("G");
        var vertices = Call("Fin", Seq(n, Plus, D(2)));
        var degree = Call("maxDegree", g);
        return All("n", F.Id("Nat"), All("G", Call("SimpleGraph", vertices),
            new Formula.Logic(Call("Connected", g), FormulaLogicOperator.Implies,
                new Formula.Relation(Seq(Call("adjEig", g, D(1)), Plus,
                        new Formula.Fraction(Call("edgeSpread", g),
                            Seq(D(8), new Formula.Power(degree, D(3)))), Plus,
                        new Formula.Fraction(Seq(degree, Minus, D(1)), Seq(D(2), degree))),
                    FormulaRelationOperator.LessThan,
                    Call("max", Call("image", Call("score", g), Call("univ", vertices)))))));
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
}
