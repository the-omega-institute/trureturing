using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Measures;

internal sealed class AdjointCantorvalDistanceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact upper distance band and greatest distance of a small-ratio geometric adjoint.",
        H("Upper distance band of an adjoint Cantorval"),
        Blocks(
            Paragraph(Text("Problem 35 of the achievement-set survey concerns the adjoint of the achievement set of the sequence q^n, n ≥ 1. Its hull is [0,q/(1−q)]. Jastrzębski and Marchwicki use the normalized sequence (1−q)q^(n−1), n ≥ 1. The normalized hull is [0,1]. Their Section 2.2 describes the odd-filled construction and the four side copies with ratio q², and Fact 2.1 gives positive distance scaling. Lemmas 3.2 and 8.2 use overlapping gap pairs and midpoint witnesses, and Theorem 5.14 supplies a general upper-band inclusion.")),
            Paragraph(Text("In the normalized model, gaps(q,0) is the open interval (q,1−q). The gaps at the next order are the images of the previous gaps under x ↦ qx and x ↦ 1−q+qx. Thus gaps(q,n) contains the open gaps of geometric order n+1. Let U be the union over indices 2n, and let V be the union over indices 2n+1, n ≥ 0. The adjoint A is [0,1] minus V. In particular the endpoints of the removed open gaps remain in A. U is the union of open odd-order gaps.")),
            Paragraph(Text("The distance center C(A) consists of all d ≥ 0 such that every x in A has some y in A with |x−y|=d. Let r=q², b=q−r and h=1/2−q. Put S={u+v | u,v in U} and define the operator on subsets of [0,1] by T(K)=rK ∪ (2r−rK) ∪ [2r,b] ∪ (b+rK).")),
            Paragraph(Text("In Section 8.2 of Jastrzębski–Marchwicki, M_q=[0,1] minus (V+V). Since V=qU ∪ (1−q+qU), only qU can contribute to sums in [0,q], so M_q ∩ [0,q]=qK for K=[0,1] minus S. For 0<q≤1/3, Lemma 8.3(ii) excludes (q²,q] from M_q, and part (i) gives q²w in M_q exactly when w in M_q for w∈[0,1]. Thus qK=q²M_q and K=qM_q. Lemma 8.3(i)–(iv) gives M_q=rM_q ∪ (2q−rM_q) ∪ [2q,1−q] ∪ (1−q+rM_q). Multiplying by q gives exactly T's fixed-point equation, and the greatest element of K follows from it.")),
            Paragraph(Text("The connecting interval in the distance band, h+(q/2)[2r,b], is the inclusion of Theorem 5.14 on its source range q<q₃≈0.258652 (1−4q+2q³>0), which contains the full formal range. Theorem 5.13 is the case q=1/4.")),
            Describe.Lean(DescribeId.Create("upper-band-formula"),
                DeclarationHandle.Create("D5/S3/Topology/Measures/AdjointCantorvalDistance.upper_band_formula"),
                H("Exact upper band and greatest distance from the compact recursion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/glabpruswisniowski2025achievement"),
                    LibraryNoteRef.Create("D5/L/Analysis/jastrzebski2026center")),
                Blocks(
                    Paragraph(Text("For every real q with 0<q≤1/4 there is a nonempty compact K contained in [0,1] satisfying K=T(K). Every nonempty compact L contained in [0,1] with L=T(L) equals K. This K is [0,1] minus S and has greatest element b/(1−r). The exact equality C(A) ∩ [h,(1−q)/2] = h+(q/2)K holds on the closed testing interval. The entire center C(A) has greatest element h+q²/(2(1+q)).")),
                    Paragraph(Text("The even gaps are precisely qU and 1−q+qU. The open set U satisfies reflection under x ↦ 1−x. For a distance d in the upper band, any side point has a neighbor in the closed central interval. A central failure can only have its two candidate neighbors in the two side complements. Such neighbors have the form q(1−u) and 1−q+qv for u,v in U, and their separation is 2d. Conversely, these two points have their midpoint in the central interval. Hence failure is equivalent to 2(d−h)/q lying in S for every d in the closed testing interval. In particular, if the normalized displacement is absent from S, every point has a partner at distance d. This variable-distance converse, together with the upper exclusion below, establishes the exact band and global maximum.")),
                    Paragraph(Text("The two-step gap recursion decomposes U into (q,1−q) and four affine copies of U of ratio r. The set S is open and invariant under s ↦ 2−s. Arbitrarily small positive points in U, together with the central open interval, give (q,1] contained in S. For s≤q, positivity of summands and separation of the side copies imply that s belongs to S exactly when s belongs to rS or b+rS. Within [0,2r] the complement splits into rK and 2r−rK by reflection. The full interval [2r,b] is missed, and the complement in [b,q] is b+rK. This proves the rescaled Lemma 8.3 recursion in the formal model, with no endpoint removed by taking a closure.")),
                    Paragraph(Text("The missing-sum set is compact and contains zero. Two nonempty compact fixed sets in [0,1] approximate each other's points to within r^n for every n by following the same affine branch. In the connecting interval a point is shared exactly. Closedness then gives equality. Taking greatest elements in the recursion gives m=b+rm, since b>2r and m≥0. The greatest upper-band distance is therefore h+(q/2)m=h+q²/(2(1+q)).")),
                    Paragraph(Text("For (1−q)/2<d≤1/2, choose a sufficiently small u in U so that the point x=1−q+qu−d lies in [q,1−q] but x−d<0. Its right neighbor lies in the even gap set 1−q+qU. For d>1/2 the central point 1/2 excludes d using the hull. Distances below h are smaller than the attained upper-band maximum.")),
                    Paragraph(Text("At q=1/4 the normalized greatest distance is 11/40. Under the positive hull scaling of Fact 2.1 the corresponding literal greatest distance is 11/120. The complete small-ratio formula uses this upper-band result and treats the lower bands by side-copy scaling and symmetric truncations."))),
                DescribeRole.Theorem))));
}
