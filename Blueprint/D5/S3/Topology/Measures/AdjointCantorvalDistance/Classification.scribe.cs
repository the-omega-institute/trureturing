using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Measures.AdjointCantorvalDistance;

internal sealed class ClassificationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact distance center of a small-ratio geometric adjoint.",
        H("Center of distances of an adjoint Cantorval"),
        Blocks(
            Paragraph(Text("Problem 35 of the achievement-set survey concerns the adjoint of the achievement set of the sequence q^n, n ≥ 1. Its hull is [0,q/(1−q)]. Jastrzębski and Marchwicki use the normalized sequence (1−q)q^(n−1), n ≥ 1. The normalized hull is [0,1]. Their Section 2.2 describes the odd-filled construction and the four side copies with ratio q², and Fact 2.1 gives positive scaling of distance centers.")),
            Paragraph(Text("In the normalized model, gaps(q,0) is the open interval (q,1−q). The gaps at the next order are the images of the previous gaps under x ↦ qx and x ↦ 1−q+qx. Thus gaps(q,n) contains the open gaps of geometric order n+1. Let U be the union over indices 2n, and let V be the union over indices 2n+1, n ≥ 0. The adjoint A is [0,1] minus V. In particular the endpoints of the removed open gaps remain in A. U is the union of open odd-order gaps.")),
            Paragraph(Text("The distance center C(A) consists of all d ≥ 0 such that every x in A has some y in A with |x−y|=d. Let r=q², b=q−r and h=1/2−q. Put S={u+v | u,v in U} and define the operator on subsets of [0,1] by T(K)=rK ∪ (2r−rK) ∪ [2r,b] ∪ (b+rK).")),
            Paragraph(Text("Jastrzębski–Marchwicki Section 8.2 defines M_q=[0,1] minus (V+V). With V=qU ∪ (1−q+qU), restriction to [0,q] gives M_q ∩ [0,q]=qK, where K=[0,1] minus S. Lemma 8.3(ii) restricts this intersection to [0,q²], and part (i) identifies it with q²M_q for 0<q≤1/3. Hence K=qM_q. Multiplying the exact Lemma 8.3 recurrence by q gives T(K)=K. The overlap midpoint method of Lemmas 3.2 and 8.2 underlies the variable-distance upper-band equivalence, including its converse and the exclusion above the testing band.")),
            Paragraph(Text("Lemma 3.5 excludes (r/2,b) for q<√2−1. Lemma 3.9 and Theorem 5.1 give lifting and descent, hence the small-distance equivalence on [0,r/2] for the formal range. Theorems 5.3 and 5.5 and Corollaries 5.6–5.7 supply the middle interval and positive discrete inclusions on their stated ranges. Theorem 5.14 gives the connecting interval h+(q/2)[2r,b] for q<q₃≈0.258652, with Theorem 5.13 its q=1/4 case. The classification establishes the necessity of the discrete truncation endpoints and exhausts every distance in the small-ratio center.")),
            Describe.Lean(DescribeId.Create("all-distance-formula"),
                DeclarationHandle.Create("D5/S3/Topology/Measures/AdjointCantorvalDistance/Classification.all_distance_formula"),
                H("Exact normalized center for ratios through one quarter"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/glabpruswisniowski2025achievement"),
                    LibraryNoteRef.Create("D5/L/Analysis/jastrzebski2026center")),
                Blocks(
                    Paragraph(Text("For 0<q≤1/4, let B={q} ∪ {q−q^n | n≥2} ∪ [q,h] ∪ (h+(q/2)K), with K the unique nonempty compact subset of [0,1] identified by the upper-band theorem and satisfying K=rK ∪ (2r−rK) ∪ [2r,b] ∪ (b+rK). Then C(A) is the union of {0} and the sets r^j B over all integers j≥0.")),
                    Paragraph(Text("For 0≤d≤r/2, test the distance inside the first side copy rA. No point in this copy can reach beyond the adjacent gap by moving a distance at most r/2. Conversely a partner at distance d/r in A gives one at distance d in each of the four copies, and the middle interval supplies its own partners. Thus d works exactly when d/r works. The point r/2 rules out r/2<d≤r, and zero rules out r<d<b.")),
                    Paragraph(Text("For b≤d≤q, put m=(q−d)/r. A point x at or above q−d on the left half reaches the middle interval by adding d. For x≤q−d, its left candidate is negative, and its right candidate is in A exactly when q−d−x is in A, by reflection on [0,q]. This is equivalent to symmetry of the normalized truncation A ∩ [0,m] about m/2. For m≤r, the truncation test rescales by r. Above r, symmetry forces the endpoint into A beyond the first gap. The reflection of that gap is another gap of the same length with endpoints in A. The two first even-order gaps are the only gaps longer than a side copy, since any other gap is confined between adjacent side endpoints. Necessity follows because reflection must preserve the first gap or exchange it with the opposite first gap, forcing m=q or m=1. Both truncations are symmetric. The successive powers of r give precisely the endpoints zero and q^n for n≥0, yielding q and q−q^n for n≥2 in the distance band.")),
                    Paragraph(Text("For q≤d≤h, points in the left half reach [q,1−q] by adding d, and points in the right half do so by subtracting d. Together with the upper-band result and the excluded upper distances, this exhausts all distances above r/2. Every positive distance undergoing repeated division by r eventually leaves [0,r/2]. Conversely every admitted fundamental-band distance can be scaled down by any power of r, so both membership directions hold in the complete union."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-all-distance-formula"),
                DeclarationHandle.Create("D5/S3/Topology/Measures/AdjointCantorvalDistance/Classification.literal_all_distance_formula"),
                H("Exact center of the one-based geometric achievement set's adjoint"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/glabpruswisniowski2025achievement"),
                    LibraryNoteRef.Create("D5/L/Analysis/jastrzebski2026center")),
                Blocks(
                    Paragraph(Text("The literal achievement set consists of actual subseries sums of q^(n+1) over n≥0. The first open gap is (qT,q) for T=q/(1−q). Deeper gaps are its iterated images under x ↦ qx and x ↦ q+qx, with index n denoting order n+1. The literal adjoint adds the open gaps of orders 2n+1 to the achievement set. Its center of distances is the image of the entire normalized formula under d ↦ T d for 0<q≤1/4.")),
                    Paragraph(Text("The normalized digit sums of (1−q)q^n stay in the unit hull and avoid each removed gap by splitting the leading digit and the tail. Conversely a point surviving all gaps determines successive digits and remainders by inverse affine branch maps. Each remainder lies in [0,1], and the error after n digits is the remainder times q^n, which tends to zero. Multiplication by T sends these sums to the literal one-based sums and intertwines the two affine recursions at every order. Distinct gap orders are disjoint, so adding the odd open gaps gives precisely the complement of the even open gaps in the hull. Positive scaling multiplies every distance by T, as in Fact 2.1. The indexed HasSum reconstruction and gap-order bridge establish the exact correspondence with the survey’s literal model."))),
                DescribeRole.Theorem))));
}
