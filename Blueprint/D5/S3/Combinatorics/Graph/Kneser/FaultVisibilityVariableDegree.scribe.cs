using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Kneser;

internal sealed class FaultVisibilityVariableDegreeDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SetFamilies/cicerone2026faultvisibility");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Attained piecewise formulas for outer fault-tolerant visibility in K(n, 2) on post-subcubic and variable-degree intervals.",
        H("Exact outer Kneser visibility on post-subcubic and variable-degree intervals"),
        Blocks(
            Describe.Lean(DescribeId.Create("kneser-variable-degree-outer-exact"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityVariableDegree.outerShortest_variableDegree_exact"),
                H("Exact outer maximum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let n, d and k be natural numbers with d ≥ 4 and n > 6d + 24. Set L_d = ⌊dn/2⌋ − 3d and assume L_d ≤ k < L_(d+1). Set m_i = k + 1 + 3d + i for i = 0, 1, 2, 3 and b_i = ⌊(dn + i(d + 2))/2⌋ for i = 0, 1, 2. The greatest attainable cardinality under OuterShortest is (n choose 2) − m_1 if m_1 ≤ b_1, (n choose 2) − m_2 if m_1 > b_1 and m_2 ≤ b_2, and (n choose 2) − m_3 otherwise.")),
                    Paragraph(Text("Each distinct nonadjacent pair with at least one selected endpoint requires k + 1 internally disjoint shortest paths in the original K(n, 2) whose internal vertices are outside the selection. Its union is a ground triple and the eligible internal vertices are omitted pairs disjoint from that triple. An active triple contains at least one selected pair. At m omissions it can meet at most m − k − 1 omitted edges.")),
                    Paragraph(Text("For the upper bound, thin to the candidate forbidden omission count. The touch count is the degree sum on the triple minus its internal edge count. At touch cap 3d + i, with i = 0, 1, 2, a noncomplete omission graph has at most b_i edges. With total degree at least dn, pairing vertices outside a maximum-degree vertex's closed neighborhood forces maximum degree at most d + i. With that density and cap 3d + 1, the degree-(d + 1) vertices form a clique. With that density and cap 3d + 2, a degree-(d + 2) vertex neighbors every other vertex above degree d. If the total degree is at least dn, the cap is 3d + 2 and there is no degree-(d + 2) vertex, then at most two closed neighborhoods cover all vertices above degree d. The lower endpoint of the fault interval gives m_0 > b_0, and each subsequent cap rules out its omission count whenever m_i > b_i.")),
                    Paragraph(Text("For attainment at cap 3d + i, take i disjoint cliques of order d + 2 and a residual graph of maximum degree d. On q residual vertices use cyclic jumps of lengths 1 through ⌊d/2⌋. For odd d, add the matching from j to j + ⌊q/2⌋ for 0 ≤ j < ⌊q/2⌋. This gives exactly ⌊dq/2⌋ residual edges for either parity of q. Edges inside the cliques offset repeated contributions to the triple degree sum, so every triple meets at most 3d + i edges. If both capacity tests fail, use the cyclic construction of degree bound d + 1 on all n vertices. The strict upper endpoint gives m_3 ≤ ⌊(d + 1)n/2⌋. In each branch trim the graph to exactly m_i omissions.")),
                    Paragraph(Text("At (n, d, k) = (49, 4, 86), the first cap gives 100 omissions and the outer maximum is 1076.")),
                    Paragraph(Text("This uniform outer interval is a partial resolution of Problem 1 in Cicerone (arXiv:2612.20000v1). Theorem 6.8 starts at n = 2k + 6, and the source's high-fault mutual endpoint and finite table have different scopes. The preceding exact outer results concern separate fault or order ranges. Bounded searches of arXiv, OpenAlex and repository declarations found no covering exact result. The linear order threshold here is sufficient. Its optimal value and literature priority beyond the checked sources remain unverified. Cyclic nearest-neighbor and antipodal constructions are classical."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("cicerone-2026-kneser-variable-degree-outer"),
                    ResolutionKind.Proved)),
            Describe.Lean(DescribeId.Create("kneser-post-subcubic-outer-exact"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityVariableDegree.outerShortest_postSubcubic_exact"),
                H("Exact post-subcubic outer maximum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let n and k be natural numbers with n ≥ 61, ⌊3n/2⌋ < k + 10 and k + 13 ≤ 2n. Set j = k + 10 − ⌊3n/2⌋. The greatest attainable cardinality under OuterShortest is (n choose 2) − (k + 11) if j = 1 or if j = 2 and n is odd. In the remaining cases with j ≤ 3 it is (n choose 2) − (k + 12). For j ≥ 4 it is (n choose 2) − (k + 13).")),
                    Paragraph(Text("Each distinct nonadjacent pair with at least one selected endpoint needs k + 1 internally disjoint shortest paths in the original K(n, 2) whose internal vertices are outside the selection. For the upper bound, thin a putative larger selection to k + 10, k + 11, or k + 12 omissions according to the branch. The corresponding active-triple touch caps of 9, 10, and 11 bound the edge counts by ⌊3n/2⌋, ⌊(3n + 5)/2⌋, and ⌊(3n + 10)/2⌋. The last violated capacity forces one more omission.")),
                    Paragraph(Text("For attainment in the first two branches, take one or two disjoint five-cliques and put a cycle and a matching of offset ⌊q/2⌋ on the remaining q vertices. These graphs attain the capacities at touch caps 10 and 11 even when q is odd. In the last branch, the square of the n-cycle has 2n edges and touch cap 12. In each case retain exactly the required number of omitted edges.")),
                    Paragraph(Text("This settles the outer branch of Problem 1 in Cicerone (arXiv:2612.20000v1) on the stated interval. The strict lower endpoint follows the subcubic interval, and k + 13 ≤ 2n ends the interval just before the degree-four range begins. At j = 2, the maximum is 1736 for (n, k) = (61, 83) and 1794 for (n, k) = (62, 85)."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("cicerone-2026-kneser-post-subcubic-outer"),
                    ResolutionKind.Proved)))));
}
