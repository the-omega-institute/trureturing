using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Measures.AdjointCantorvalDistance;

internal sealed class HighRatioDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Topology/Measures/AdjointCantorvalDistance/HighRatio.";
    private static readonly LibraryNoteRef CenterPaper =
        LibraryNoteRef.Create("D5/L/Analysis/jastrzebski2026center");
    private static Formula Statement(string adjoint) => Disp(Seq(
        Forall, Sp, F.Id("q"), Colon, Sp, Call("Real"), Comma, Sp,
        Frac, Grp(D(4,7)), Grp(D(1,0,0)), Sp, Leq, Sp, F.Id("q"), Sp, Rightarrow, Sp,
        F.Id("q"), Sp, Lt, Sp, Frac, Grp(D(1)), Grp(D(2)), Sp, Rightarrow, Sp,
        Call("distanceCenter", Call(adjoint, F.Id("q"))), Sp, Eq, Sp,
        OpenBrace, D(0), CloseBrace));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform exclusion of positive center distances at high geometric ratios.",
        H("Trivial distance center of a high-ratio geometric adjoint"),
        Blocks(
            Paragraph(Text("The normalized adjoint fills the odd-order gaps of the geometric Cantor set in [0,1]. The even-order open gaps are precisely the missing points of the hull. A distance d belongs to C(A) when d ≥ 0 and every x in A has a point of A at distance d.")),
            Paragraph(Text("Theorem 8.1 of Jastrzębski and Marchwicki excludes b=q−q² for all 1/3<q<1/2. In the high-ratio range it uses the same translated central interval I+b, where I=(q,2b), and bounds the lengths of filled components. The proof here exhibits a reflected even gap in I+b."
                + " https://arxiv.org/html/2612.09143v1#S8.Thmtheorem1")),
            Paragraph(Text("Theorem 8.7(a) gives the full center {0} on [0.47,0.474]. Problem 10.1 asks about 0.474<q<1/2 and reports three chains of 24, 42 and 9 triples giving the full center on (0.474,0.485]. The proof here uses the affine geometry of §2.2, the two-neighbor exclusion of Lemma 3.2 and the scaling of Lemma 3.8 in a uniform translated-gap argument on [47/100,1/2)."
                + " https://arxiv.org/html/2612.09143v1#S8.Thmtheorem7"
                + " https://arxiv.org/html/2612.09143v1#S10.Thmtheorem1")),
            Paragraph(Text("Prior checks report companion coverage beyond 0.485 and pointwise rational chains including q=49/100. The full extent of companion overlap and publication priority remain unverified."
                + " https://cantorvals.piojas.pl/results/problem-10-1/")),
            Describe.Lean(DescribeId.Create("normalized-center-eq-singleton"),
                DeclarationHandle.Create(Owner + "normalized_center_eq_singleton"),
                H("Normalized adjoint"),
                StatementSource.FromAuthor(Statement("adjoint")),
                AssessedProvenance.FromRepo(CenterPaper),
                Blocks(
                    Paragraph(Text("Put r=q², b=q−r, e=1−2q, D=(1−r)/2 and E=q−q³. For an even gap G whose translate G−d lies in (0,d), any x in the translated interval and in A has x−d<0 and x+d in G. If the translate misses A, its midpoint lies in an even gap and the surviving endpoints of that gap force containment. The containing gap has at least the translated length, and equal lengths force alignment.")),
                    Paragraph(Text("For r/2<d≤b/2, intersect the filled interval [q³,r−q³] with (r−d,b−d) and (0,d). For b/2<d≤r, translate the left order-two gap and compare it with the two longest gaps. For r<d<b, use zero.")),
                    Paragraph(Text("At d=b, choose the first odd power P from q³,q⁵,… with P<e. The inequalities e<q³ and e²<qP put the even gap (1−b−(1−q)P,1−b−qP) inside (q+b,3b). Its midpoint minus b lies in (q,2b), with its left neighbor in the left order-two gap.")),
                    Paragraph(Text("For b<d≤D, translate (q−q³+q⁴,q−q⁴). Inside (0,r), only the two order-four gaps can contain a translate of its length, and their alignments occur at b and E. At E, use the reflected gap (1−b−q³+q⁴,1−b−q⁴). Its translate has offset (1−q)² from (q⁴,q³−q⁴) in (b,q). That offset lies strictly between b and b+(1−q)r, so neither order-four gap there aligns.")),
                    Paragraph(Text("For D≤d≤1/2, the right order-two gap gives a translate that misses both order-two gaps. Scaling the witnesses by rʲ covers all 0<d≤1/2, because the bands are (rʲ⁺¹/2,rʲ/2]. Above one half use the midpoint 1/2. Distance zero is realized by taking the same point."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-center-eq-singleton"),
                DeclarationHandle.Create(Owner + "literal_center_eq_singleton"),
                H("Literal adjoint of the one-based geometric achievement set"),
                StatementSource.FromAuthor(Statement("literalAdjoint")),
                AssessedProvenance.FromRepo(
                    CenterPaper, LibraryNoteRef.Create("D5/L/Topology/glabpruswisniowski2025achievement")),
                Blocks(
                    Paragraph(Text("Multiplication by the positive factor q/(1−q) sends the normalized digit sequence (1−q)qⁿ⁻¹ for n≥1 to qⁿ and preserves gap order. The frozen literal adjoint bridge applies to the actual subseries sums of qⁿ, indexed from one. Fact 2.1 scales the entire distance center by the same factor, so the singleton {0} is the literal center. This covers the high-ratio tail of survey Problem 35."
                        + " https://arxiv.org/html/2512.17285v1#Thmproblem35"))),
                DescribeRole.Theorem))));
}
