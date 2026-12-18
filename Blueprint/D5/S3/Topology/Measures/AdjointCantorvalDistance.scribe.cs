using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Measures;

internal sealed class AdjointCantorvalDistanceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact distance center of a small-ratio geometric adjoint.",
        H("Center of distances of an adjoint Cantorval"),
        Blocks(
            Paragraph(Text("Problem 35 of the achievement-set survey concerns the adjoint of the achievement set of the sequence q^n, n ≥ 1. Its hull is [0,q/(1−q)]. Jastrzębski and Marchwicki use the normalized sequence (1−q)q^(n−1), n ≥ 1. The normalized hull is [0,1]. Their Section 2.2 describes the odd-filled construction and the four side copies with ratio q², and Section 5 gives small-ratio inclusions in its center of distances.")),
            Paragraph(Text("In the normalized model, gaps(q,0) is the open interval (q,1−q). The gaps at the next order are the images of the previous gaps under x ↦ qx and x ↦ 1−q+qx. Thus gaps(q,n) contains the open gaps of geometric order n+1. Let U be the union over indices 2n, and let V be the union over indices 2n+1, n ≥ 0. The adjoint A is [0,1] minus V. In particular the endpoints of the removed open gaps remain in A. U is the union of open odd-order gaps.")),
            Paragraph(Text("The distance center C(A) consists of all d ≥ 0 such that every x in A has some y in A with |x−y|=d. Let r=q², b=q−r and h=1/2−q. Put S={u+v | u,v in U} and define the operator on subsets of [0,1] by T(K)=rK ∪ (2r−rK) ∪ [2r,b] ∪ (b+rK).")),
            Describe.Lean(DescribeId.Create("upper-band-formula"),
                DeclarationHandle.Create("D5/S3/Topology/Measures/AdjointCantorvalDistance.upper_band_formula"),
                H("Exact compact recursion, upper band and greatest distance"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/glabpruswisniowski2025achievement"),
                    LibraryNoteRef.Create("D5/L/Analysis/jastrzebski2026center")),
                Blocks(
                    Paragraph(Text("For every real q with 0<q≤1/4 there is a nonempty compact K contained in [0,1] satisfying K=T(K). Every nonempty compact L contained in [0,1] with L=T(L) equals K. This K is [0,1] minus S and has greatest element b/(1−r). The exact equality C(A) ∩ [h,(1−q)/2] = h+(q/2)K holds on the closed testing interval. The entire center C(A) has greatest element h+q²/(2(1+q)).")),
                    Paragraph(Text("The even gaps are precisely qU and 1−q+qU. The open set U satisfies reflection under x ↦ 1−x. For a distance d in the upper band, any side point has a neighbor in the closed central interval. A central failure can only have its two candidate neighbors in the two side complements. Such neighbors have the form q(1−u) and 1−q+qv for u,v in U, and their separation is 2d. Conversely, these two points have their midpoint in the central interval. Hence failure is equivalent to 2(d−h)/q lying in S.")),
                    Paragraph(Text("The two-step gap recursion decomposes U into (q,1−q) and four affine copies of U of ratio r. The set S is open and invariant under s ↦ 2−s. Arbitrarily small positive points in U, together with the central open interval, give (q,1] contained in S. For s≤q, positivity of summands and separation of the side copies imply that s belongs to S exactly when s belongs to rS or b+rS. Within [0,2r] the complement splits into rK and 2r−rK by reflection. The full interval [2r,b] is missed, and the complement in [b,q] is b+rK. This gives the displayed recursion, with no endpoint removed by taking a closure.")),
                    Paragraph(Text("The missing-sum set is compact and contains zero. Two nonempty compact fixed sets in [0,1] approximate each other's points to within r^n for every n by following the same affine branch. In the connecting interval a point is shared exactly. Closedness then gives equality. Taking greatest elements in the recursion gives m=b+rm, since b>2r and m≥0. The greatest upper-band distance is therefore h+(q/2)m=h+q²/(2(1+q)).")),
                    Paragraph(Text("For (1−q)/2<d≤1/2, choose a sufficiently small u in U so that the point x=1−q+qu−d lies in [q,1−q] but x−d<0. Its right neighbor lies in the even gap set 1−q+qU. For d>1/2 the central point 1/2 excludes d using the hull. Distances below h are smaller than the attained upper-band maximum.")),
                    Paragraph(Text("At q=1/4 the normalized greatest distance is 11/40. Positive hull scaling gives the literal greatest distance 11/120."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("all-distance-formula"),
                DeclarationHandle.Create("D5/S3/Topology/Measures/AdjointCantorvalDistance.all_distance_formula"),
                H("Exact normalized center for ratios through one quarter"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/glabpruswisniowski2025achievement"),
                    LibraryNoteRef.Create("D5/L/Analysis/jastrzebski2026center")),
                Blocks(
                    Paragraph(Text("For 0<q≤1/4, let B={q} ∪ {q−q^n | n≥2} ∪ [q,h] ∪ (h+(q/2)K), with K the compact fixed point identified above. Then C(A) is the union of {0} and the sets r^j B over all integers j≥0.")),
                    Paragraph(Text("For 0≤d≤r/2, test the distance inside the first side copy rA. No point in this copy can reach beyond the adjacent gap by moving a distance at most r/2. Conversely a partner at distance d/r in A gives one at distance d in each of the four copies, and the middle interval supplies its own partners. Thus d works exactly when d/r works. The point r/2 rules out r/2<d≤r, and zero rules out r<d<b.")),
                    Paragraph(Text("For b≤d≤q, put m=(q−d)/r. A point x at or above q−d on the left half reaches the middle interval by adding d. For x≤q−d, its left candidate is negative, and its right candidate is in A exactly when q−d−x is in A, by reflection on [0,q]. This is equivalent to symmetry of the normalized truncation A ∩ [0,m] about m/2. For m≤r, the truncation test rescales by r. Above r, symmetry forces the endpoint into A beyond the first gap. The reflection of that gap is another gap of the same length with endpoints in A. The two first even-order gaps are the only gaps longer than a side copy, since any other gap is confined between adjacent side endpoints. Reflection therefore preserves the first gap or exchanges it with the opposite first gap, forcing m=q or m=1. Both truncations are symmetric. The successive powers of r give precisely the endpoints zero and q^n for n≥0, yielding q and q−q^n for n≥2 in the distance band.")),
                    Paragraph(Text("For q≤d≤h, points in the left half reach [q,1−q] by adding d, and points in the right half do so by subtracting d. Together with the upper-band result and the excluded upper distances, this exhausts all distances above r/2. Every positive distance undergoing repeated division by r eventually leaves [0,r/2], giving the stated union over scales."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-all-distance-formula"),
                DeclarationHandle.Create("D5/S3/Topology/Measures/AdjointCantorvalDistance.literal_all_distance_formula"),
                H("Exact center of the one-based geometric achievement set's adjoint"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/glabpruswisniowski2025achievement"),
                    LibraryNoteRef.Create("D5/L/Analysis/jastrzebski2026center")),
                Blocks(
                    Paragraph(Text("The literal achievement set consists of actual subseries sums of q^(n+1) over n≥0. The first open gap is (qT,q) for T=q/(1−q). Deeper gaps are its iterated images under x ↦ qx and x ↦ q+qx, with index n denoting order n+1. The literal adjoint adds the open gaps of orders 2n+1 to the achievement set. Its center of distances is the image of the entire normalized formula under d ↦ T d for 0<q≤1/4.")),
                    Paragraph(Text("The normalized digit sums of (1−q)q^n stay in the unit hull and avoid each removed gap by splitting the leading digit and the tail. Conversely a point surviving all gaps determines successive digits and remainders by inverse affine branch maps. Each remainder lies in [0,1], and the error after n digits is the remainder times q^n, which tends to zero. Multiplication by T sends these sums to the literal one-based sums and intertwines the two affine recursions at every order. Distinct gap orders are disjoint, so adding the odd open gaps gives precisely the complement of the even open gaps in the hull. Positive scaling multiplies every distance by T."))),
                DescribeRole.Theorem))));
}
