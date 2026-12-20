using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Measures.AdjointCantorvalDistance;

internal sealed class CutoffDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Topology/Measures/AdjointCantorvalDistance/Cutoff.";
    private static readonly LibraryNoteRef Paper =
        LibraryNoteRef.Create("D5/L/Analysis/jastrzebski2026center");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact continuity criterion at small ratios in Problem 10.4.",
        H("Recovery at the cutoff and the continuity criterion"),
        Blocks(
            Paragraph(Text("Let K(q) be the missing odd-gap sums in [0,1] and r=q², b=q−r, h=1/2−q. The paper uses the even-gap complement M_q, with K(q)=qM_q by Lemma 8.3. For q>1/4 the upper part of the fundamental distance band is h+(q/2)(K(q)∩[a,∞)), where a=4−1/q. A discrete candidate d=q−q^k for k≥2 has coordinate s=2(d−h)/q=4−1/q−2q^(k−1). The even-gap coordinate is s/q=(4q−1−2q^k)/q²."
                + " https://arxiv.org/html/2612.09143v1#S8.Thmtheorem3")),
            Describe.Lean(DescribeId.Create("upper-cutoff-recovered"),
                DeclarationHandle.Create(Owner + "upper_cutoff_recovered"),
                H("Recovery of every present upper-cutoff distance"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("For 0<q≤69/250 with a∈K(q), every neighborhood of the distance q contains a point of the full center at every sufficiently close parameter. If K(q) accumulates at a from above, strictly surviving upper points give the approximation.")),
                    Paragraph(Text("Otherwise a is the maximum L=q/(1+q), or a left endpoint of a complementary gap in [0,L]. Every such gap is obtained from the first gap (rL,2r−rL) by the three affine branches. To see that the descent is finite for a point outside K, start with a positive distance to K and divide by r at each inverse branch. The hull has bounded diameter. The two endpoints of the first gap are images of L. Since L−2q³ lies in the open connector (2r,b), iterating the right branch gives interior points L−2q^(2j+3). Affine transport gives interior points a−2q^(m+2j) at each right-isolated endpoint for a suitable m≥3. Their corresponding discrete distances persist nearby and converge to q."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("continuous-at-iff-no-candidate-boundary"),
                DeclarationHandle.Create(Owner + "continuousAt_iff_no_candidate_boundary"),
                H("Exact continuity criterion on (1/4,69/250)"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("For 1/4<q<69/250, both the normalized and literal center maps are Hausdorff continuous exactly when s=4−1/q−2q^(k−1) lies off the real boundary of K(q) for every k≥3. The coordinate for k=2 stays strictly negative. At any boundary hit, a nearby odd-gap sum removes its isolated discrete distance. Every remaining present discrete distance persists through a strict negative coordinate or an interior point of K.")),
                    Paragraph(Text("For the upper Hausdorff condition, the side and central tests each move uniformly with the parameter. On the compact unit interval a point close to both fixed tests lies close to their intersection, by minimizing the maximum of the two point-to-set distances off an open neighborhood of the intersection. For the lower condition, match each present distance, using cutoff recovery when necessary, and use a finite cover of the compact target. A uniform estimate for the scale powers handles all scaled bands. Multiplication by q/(1−q) transfers the result to the literal series.")),
                    Paragraph(Text("Theorem 8.12(a) gives upper semicontinuity for the full geometric family. Parts (b)–(d) treat trivial centers and the published middle interval (69/250,237/500), where continuity is equivalent to avoiding the parameter boundary of E. Together with continuity at the two low-range endpoints and the locally trivial high range, the criterion supplies the remaining parameters in Problem 10.4."
                        + " https://arxiv.org/html/2612.09143v1#S8.Thmtheorem12"
                        + " https://arxiv.org/html/2612.09143v1#S10.Thmtheorem4"))),
                DescribeRole.Theorem))));
}
