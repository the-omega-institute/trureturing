using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Measures.AdjointCantorvalDistance;

internal sealed class IntersectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact distance centers through one third.",
        H("Intersection of side and central distance tests"),
        Blocks(
            Paragraph(Text("Write A=adjoint(q) for the normalized odd-filled adjoint, U=oddGaps(q), V=evenGaps(q), r=q², b=q−r, h=1/2−q and D=(1−q)/2. For 0<q≤1/3, the distances d≥0 in C(A) are precisely those for which each point x of A has x−d or x+d in A. Reflection about 1/2 reduces the side test to x in A∩[0,q]. The central test quantifies independently over [q,1−q].")),
            Describe.Lean(DescribeId.Create("compact-missing-sums"),
                DeclarationHandle.Create("D5/S3/Topology/Measures/AdjointCantorvalDistance/Intersection.compact_missing_sums"),
                H("Compact missing-sum recursion through one third"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Analysis/jastrzebski2026center")),
                Blocks(
                    Paragraph(Text("For 0<q≤1/3, K=[0,1]∖(U+U) is compact and nonempty and satisfies K=rK ∪ (2r−rK) ∪ [2r,b] ∪ (b+rK). Every nonempty compact subset L of [0,1] satisfying this equation equals K.")),
                    Paragraph(Text("Jastrzębski–Marchwicki Lemma 8.3 gives this recursion after rescaling its even-gap complement by q. The Lean derivation uses the odd gaps directly. For sums at most q, the two contributing points must lie in the two leftmost copies. As 2b>q, only the sums r(U+U) and b+r(U+U) contribute. Every displacement strictly above q through 1 is a sum using the central open odd gap and arbitrarily small odd gaps, or two central points. Reflection of U gives reflection of its sumset about 1. The resulting complement has the three affine branches and the closed connecting interval, which is a singleton at q=1/3.")),
                    Paragraph(Text("Closedness follows from openness of the sumset. The uniqueness proof extends the frozen fixed_subset and fixed_unique construction behind AdjointCantorvalDistance.upper_band_formula from q≤1/4 to q≤1/3. Repeated application of the same branch gives approximations at distance at most r^k, and closedness gives inclusion in both directions."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("intersection-formula"),
                DeclarationHandle.Create("D5/S3/Topology/Measures/AdjointCantorvalDistance/Intersection.intersection_formula"),
                H("Exact normalized center through one third"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/glabpruswisniowski2025achievement"),
                    LibraryNoteRef.Create("D5/L/Analysis/jastrzebski2026center")),
                Blocks(
                    Paragraph(Text("For every real 0<q≤1/3, put B=({q} ∪ {q−q^n | n≥2} ∪ [q,D]) ∩ ([0,h] ∪ (h+(q/2)K)), where K=missingSums(q) is the compact set above. Then C(A)={0} ∪ ⋃_{j≥0} r^j B. The formula describes every real distance, in particular for q in the published Problem 10.2 interval (q₃,69/250), where q₃ is the root of 1−4q+2q³=0 between 1/4 and 69/250.")),
                    Paragraph(Text("Lemma 5.4 identifies the roots q_n of 1−4q+2q^n, and Theorem 5.5 gives q−q^n membership through q_n. Remark 6.3 extends chain A of Theorem 6.1 down to the strict threshold ρ≈0.275823, the root in (0.275,69/250) of q⁶+q⁴+q³+q²−4q+1=0. For ρ<q<69/250 chain A excludes (b,1/2], and zero excludes (q²,b). Since q−2q²>q², Corollary 3.10 gives C(A)⊆{0}∪{r^j b | j≥0}. Theorem 5.2 gives the reverse inclusion since q<q₂=1−1/√2. The complete center on (ρ,69/250) is therefore already a consequence of the paper. The strict chain overlap fails at ρ. Remark 6.3 also gives positive q−q³ examples at q=0.27 and q=0.275.")),
                    Paragraph(Text("On [69/250,1/3] the uniform formula recovers Theorem 6.2 and the §8 criterion for q−q², including the explicit cases of Theorem 8.7. Thus the continuous prior classification recovered in the new theorem range is (ρ,1/3]. Within Problem 10.2 the remaining interval is (q₃,ρ], for which the pinned preprint and bounded prior literature search did not locate the full center formula. Priority beyond the screened sources remains unverified. On 0<q≤1/4 the formula recovers the frozen Classification.all_distance_formula.")),
                    Paragraph(Text("The equivalence d∈C(A) iff d/r∈C(A) for 0≤d≤r/2 uses the same four copies as the frozen quarter-range proof. The inequality 3r/2<b keeps all possible partners of the first copy within that copy. The central points can move toward 1/2. For r/2<d≤r, the point r/2 has a negative left neighbor and a right neighbor in the first gap. For r<d<b, zero witnesses failure.")),
                    Paragraph(Text("On [b,q], side success is equivalent to invariance of A∩[0,(q−d)/r] under reflection about its midpoint. The points x≤q−d have a negative left neighbor and their right neighbor is controlled by left-side reflection. For x>q−d, the right neighbor lies in [q,1−q] since 2q≤1−q. Symmetric truncations at endpoints above r must reflect the first even gap to one of the two first even gaps. At q=1/3 its length equals r. Any other gap is inside a side copy of length r and cannot have length r, since the midpoint of that copy is in A. Consequently the endpoint above r is q or 1, and repeated division by r gives exactly the endpoints zero and q^k for k≥0. Thus the side distances are exactly q or q−q^n for n≥2. On [q,D] side success is automatic because q+D≤1−q.")),
                    Paragraph(Text("The central test is automatic on [0,h]. For h≤d≤D, if a central point has a neighbor outside [0,1], its other neighbor lies in [q,1−q]. Failure therefore occurs precisely when the two neighbors lie in the missing side gaps. Using V=qU ∪ (1−q+qU) and reflection of U, the failure condition is 2(d−h)/q∈U+U. Conversely a pair in this sumset constructs a central witness, using d+q≤1−q. Because these side and central tests are independent, their intersection covers all overlapping distance bands.")),
                    Paragraph(Text("For D<d≤1/2 put s=1−2d. If r<s<q, then s/q∈U+U and its witnesses produce two missing neighbors of a central point. If 0≤s≤r, choose r<t<min(b,h) and use x=1−d−t. Its left neighbor is negative and its right neighbor is in the reflected first gap. Distances above 1/2 fail at the midpoint. For each positive center distance, repeated division by r while the distance is at most r/2 reaches B after finitely many steps. Every point of B scales down by arbitrary powers of r."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-intersection-formula"),
                DeclarationHandle.Create("D5/S3/Topology/Measures/AdjointCantorvalDistance/Intersection.literal_intersection_formula"),
                H("Literal geometric achievement-set adjoint"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/glabpruswisniowski2025achievement"),
                    LibraryNoteRef.Create("D5/L/Analysis/jastrzebski2026center")),
                Blocks(
                    Paragraph(Text("For 0<q≤1/3 the actual distance center of the odd-filled adjoint of the series q^n indexed by n≥1 is the image of {0} ∪ ⋃_{j≥0} r^j B under d↦(q/(1−q))d. The literal model and normalization use the frozen Classification.literal_adjoint_image and Classification.distance_center_image, with positive q<1/2 for the geometric bridge. This supplies the corresponding part of survey Problem 35, with Classification.literal_all_distance_formula as the frozen quarter-range baseline."))),
                DescribeRole.Theorem))));
}
