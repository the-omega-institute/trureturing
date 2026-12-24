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
                    Paragraph(Text("Lemma 5.4 identifies the roots q_n of 1−4q+2q^n, and Theorem 5.5 gives q−q^n membership through q_n. Theorem 6.1 chain A, Table 1 and Remark 6.3 exclude (b,1/2] for ρ<q<69/250, where ρ≈0.275823 is the root in (0.275,69/250) of q⁶+q⁴+q³+q²−4q+1=0. Zero excludes [q−2q²,b). Corollary 3.10 and Theorem 5.2 give C(A)={0}∪{r^j b | j≥0}. The strict overlap U₃>L₄ becomes U₃=L₄=q−q³ at ρ. Remark 6.3 also gives q−q³ membership at q=0.27 and q=0.275."
                        + " https://arxiv.org/html/2612.09143v1#S6.Thmtheorem1 · https://arxiv.org/html/2612.09143v1#S6.T1 · https://arxiv.org/html/2612.09143v1#S6.Thmtheorem3 · https://arxiv.org/html/2612.09143v1#S3.Thmtheorem10 · https://arxiv.org/html/2612.09143v1#S5.Thmtheorem2")),
                    Paragraph(Text("Theorem 6.2 and the §8 criterion on [69/250,1/3] join the chain A argument to give the strict source overlap (ρ,1/3]. Theorem 8.7 gives explicit cases, including the trivial center at 1/3."
                        + " https://arxiv.org/html/2612.09143v1#S6.Thmtheorem2 · https://arxiv.org/html/2612.09143v1#S8.Thmtheorem4 · https://arxiv.org/html/2612.09143v1#S8.Thmtheorem7")),
                    Paragraph(Text("Combining the paper's exclusions gives the scaled-distance formula on [1379/5000,ρ]. For d in [U₃,L₄], the displacement (2d−1+2q)/r lies in (1−q+r,1). Lemma 8.3(ii) supplies two even-gap points whose sum is that displacement. The affine copies and reflection of §2.2 place the midpoint witness in [q,1−q] with both neighbors missing. This excludes the closed gap between the chain blocks, including their meeting point at ρ. The coverage through 1379/5000 is a deduction from those results. The paper leaves this combined interval implicit."
                        + " https://arxiv.org/html/2612.09143v1#S2.SS2 · https://arxiv.org/html/2612.09143v1#S8.Thmtheorem3")),
                    Paragraph(Text("The bounded screen of the pinned preprint and companion found no uniform center formula on (q₃,1379/5000). Publication priority beyond the screened sources remains unverified. On 0<q≤1/4 the formula recovers the frozen Classification.all_distance_formula."
                        + " https://arxiv.org/html/2612.09143v1#S10.Thmtheorem2 · https://cantorvals.piojas.pl/results/problem-10-2/")),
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
