using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Polygons;

internal sealed class MehrdadThinRingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Polygons/MehrdadThinRing.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/mehrdad2026minimum");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Concave neighborhood counts and endpoint bounds for a zonotope ring.",
        H("Conditional row and sector bounds for the planar thin ring"),
        Blocks(
            Paragraph(Text("For a natural radius n, the Lean hull P is the real Minkowski sum of segments "
                + "[0,m_d d] over primitive integer directions d=(a,b) with 0 ≤ a ≤ n, |b| ≤ n, "
                + "and a>0 or b>0. Here m_d=⌊n/max(|a|,|b|)⌋. Subtract the vector of coordinate minima "
                + "of the sum. For a real set K, write B_j(p) for the closed lattice box of radius j "
                + "about the lattice point p. Erosion E_j(K) consists of centers whose entire box "
                + "embeds in K. The ring R_n(K) consists of lattice points of K outside E_{n+1}(K). "
                + "Write N_K(p)=|B_n(p) ∩ R_n(K)| and Q=2n²+2n+1. Counts include the center when it belongs "
                + "to the counted set. For convex K, the four integer corners give the equivalent real-square "
                + "erosion test.")),
            new DocumentBlock.Section(H("Lean row theorems"), Blocks(
                Paragraph(Text("Fix K ⊆ ℝ², n ∈ ℕ, W,y ∈ ℤ and L mapping integers to integers. Put k=n+1, "
                    + "C(v)=max(L(v−k),L(v+k))+k, A=L(y) and B=C(y)−1. The Slice hypothesis requires "
                    + "convexity of K and the exact lattice hull row [L(v),W−L(v)] for every integer v "
                    + "between y−(2n+1) and y+(2n+1), inclusive. At each integer v between y−n and y+n "
                    + "it requires all four inequalities below.")),
                Paragraph(Text("2C(v) ≤ W makes the erosion row nonempty. L(v) ≤ A+n+1 and "
                    + "C(y) ≤ C(v)+n+1 give the two overlap constraints. B+n+C(v) ≤ W keeps the right "
                    + "ring interval beyond every radius-n window centered at x ∈ [A,B].")),
                Paragraph(Text("The four erosion corners on rows v−k and v+k give the eroded interval "
                    + "[C(v),W−C(v)]. Since (C(v),v) is eroded, (C(v)−k,v) is in the hull, so "
                    + "C(v) ≥ L(v)+k. The ring row is the union of [L(v),C(v)−1] and "
                    + "[W−C(v)+1,W−L(v)], with inclusive integer endpoints.")),
                Describe.Lean(DescribeId.Create("mehrdad-diagonal-truncation"),
                    DeclarationHandle.Create(Module + "diagonal_truncation"),
                    H("The diagonal truncates the left interval"),
                    StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("Under Slice, let h and x be integers. Assume h ≤ u+v for "
                        + "every lattice point (u,v) of K and 2y ≤ W. Then (x,y) ∈ R_n(K) "
                        + "and x ≤ y exactly when A ≤ x ≤ min(y,B) and h ≤ 2y. The right ring interval "
                        + "starts above W/2 by 2C(y) ≤ W. For a left ring point with x ≤ y, the support "
                        + "inequality gives h ≤ x+y ≤ 2y."))), DescribeRole.Theorem),
                Describe.Lean(DescribeId.Create("mehrdad-overlap-count-concave"),
                    DeclarationHandle.Create(Module + "overlap_count_concave"),
                    H("The full left interval has a concave count profile"),
                    StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("Under Slice, sum min(2n+1, r−l+1, x+n−l+1, r−x+n+1) over "
                        + "the integers v from y−n to y+n, with l=L(v) and r=C(v)−1 in each term. "
                        + "Each summand is a minimum of affine real functions of x, so the sum is "
                        + "concave on all of ℝ. At every integer x in [A,B], including x>y, separation "
                        + "removes the right interval and the drift inequalities give l−n−1 ≤ x ≤ r+n+1. "
                        + "Thus each term equals the inclusive cardinality of [l,r] ∩ [x−n,x+n], "
                        + "and the sum equals N_K((x,y))."))), DescribeRole.Theorem),
                Describe.Lean(DescribeId.Create("mehrdad-endpoint-lower-bound"),
                    DeclarationHandle.Create(Module + "endpoint_lower_bound"),
                    H("The two full-row endpoints bound the count"),
                    StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("Under Slice, for every integer A ≤ x ≤ B, concavity on "
                        + "the segment from A to B gives N_K((x,y)) ≥ min(N_K((A,y)),N_K((B,y))). "
                        + "The sector can use this bound even when its rightmost point lies before B."))),
                    DescribeRole.Theorem),
                Describe.Lean(DescribeId.Create("mehrdad-sector-core"),
                    DeclarationHandle.Create(Module + "sector_core"),
                    H("Conditional sector lower bound on the real zonotope"),
                    StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                    Blocks(
                        Paragraph(Text("Take K=P. The proof supplies convexity from the Minkowski sum. "
                            + "It assumes the exact hull rows and all four inequalities stated above, "
                            + "at least Q lattice hull points in B_n((A,y)), and an integer h such that "
                            + "h ≤ u+v for every lattice point (u,v) of P. For any integer x with "
                            + "x ≤ y, 2y ≤ W and (x,y) ∈ R_n(P), the conclusion is N_P((x,y)) ≥ Q.")),
                        Paragraph(Text("At (A,y), every lattice hull point in the window has (A−1,y) "
                            + "in its radius-k box. That exterior point keeps all those neighbors in the ring. "
                            + "At p=(B,y), the radius-n box is inside the radius-k box of the eroded center "
                            + "(C(y),y). If q and 2p−q in the window were both eroded, then for every "
                            + "u in B_k(p), the points u+q−p and u−q+p would be in P. Convexity puts their "
                            + "midpoint u in P, contradicting that p is in the ring. The center counts once "
                            + "and every opposite pair contributes at least one, giving Q. The diagonal "
                            + "description puts the query in the full left interval, where the endpoint "
                            + "bound applies."))), DescribeRole.Theorem))),
            new DocumentBlock.Section(H("The all-radii problem"), Blocks(
                Paragraph(Text("Mehrdad asks in §7.2 of arXiv:2611.18633v1 whether this ring is a core for "
                    + "every integer n≥1. The paper-based argument establishes that the finite nonempty ring "
                    + "has minimum closed count Q, attained at every lattice boundary point. "
                    + "It derives the row premises and the left endpoint count for n≥7, computes "
                    + "the six smaller radii by exact facet and interval enumeration, and uses "
                    + "Mehrdad's Lemma 3.5 for attainment.")),
                Paragraph(Text("For the normalized hull, `MehrdadAllRadii.thin_ring_lower` proves "
                    + "N_P(p) ≥ Q at every ring center p for every n ≥ 1. "
                    + "`MehrdadAllRadii.thin_ring_minimum` gives the same bound together with a lattice "
                    + "extreme point of P in the ring with N_P(p) = Q. The vertex lemmas give equality "
                    + "at every lattice extreme point. [All-radius theorems](ThinRings/Minimum.md)")),
                Paragraph(Text("Equality at lattice points in the relative interiors of edges follows in "
                    + "the mathematical proof from zero facet slack and Mehrdad's Lemma 3.5. The Lean "
                    + "attainment argument uses extreme points. Changing primitive representatives "
                    + "translates the unnormalized sum by an integral vector, and translating the hull "
                    + "translates its ring and preserves neighborhood counts. This transport is given "
                    + "in the mathematical proof. The Lean declarations use the fixed normalized hull. "
                    + "[Problem dossier](../../../../../Problems/mehrdad-planar-thin-ring-core.md)")))))));
}
