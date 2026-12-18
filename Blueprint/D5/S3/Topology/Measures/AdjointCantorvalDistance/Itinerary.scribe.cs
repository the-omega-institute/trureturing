using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Measures.AdjointCantorvalDistance;

internal sealed class ItineraryDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact itinerary criterion for the discrete distance candidates.",
        H("The itinerary of normalized even-gap sums"),
        Blocks(
            Paragraph(Text("Jastrzębski–Marchwicki Theorem 8.4 uses M_q=[0,1]∖(V+V). The definition evenMissingSums is this literal complement. For m in [0,1], membership in M_q is equivalent to qm in K=missingSums(q). Indeed, the even gaps consist of the two affine images qU and 1−q+qU. The two left or mixed summands in V+V give exactly the two branches of U+U through q after multiplication by q. Two right summands exceed 1. Since K⊆[0,q], K=qM_q. The compact recursion therefore gives M_q=rM_q ∪ (2q−rM_q) ∪ [2q,1−q] ∪ (1−q+rM_q), with r=q².")),
            Describe.Lean(DescribeId.Create("itinerary-iff"),
                DeclarationHandle.Create("D5/S3/Topology/Measures/AdjointCantorvalDistance/Itinerary.itinerary_iff"),
                H("The mathematical itinerary criterion, including infinite orbits"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Analysis/jastrzebski2026center")),
                Blocks(
                    Paragraph(Text("For every real q with 0<q≤1/3 and every real m, m∈M_q iff every natural-number iterate of itineraryStep(q) at m lies in [0,1]. The map is a total version of the paper's Φ_q. On 0<m≤1 it chooses the unique j≥0 with r^(j+1)<m≤r^j and puts μ=m/r^j. It sends acceptance on [2q,1−q] to the absorbing state 0. Rejection on (r,2q−r) or (1−q+r,1] goes to 2. The two continuing branches are (2q−μ)/r on [2q−r,2q) and (μ−1+q)/r on (1−q,1−q+r]. They stay in (0,1]. The map fixes 0 and sends out-of-range inputs to 2 for the stated parameters.")),
                    Paragraph(Text("Membership is preserved by each inverse branch and the finite accept and reject states have the required memberships. For an orbit remaining in [0,1] forever, an arbitrary point of M_q gives a terminal approximation at distance at most 1. Reversing n steps contracts the approximation error by at least a factor r at every step, including steps with extra division by r^j. Thus the original point is within r^n of M_q for every n, and closedness of M_q proves the infinite case. This supplies the full real-parameter criterion of Theorem 8.4, using the affine recursion."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("candidate-itinerary-iff"),
                DeclarationHandle.Create("D5/S3/Topology/Measures/AdjointCantorvalDistance/Itinerary.candidate_itinerary_iff"),
                H("All discrete distances governed by the paper's map"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Analysis/jastrzebski2026center")),
                Blocks(
                    Paragraph(Text("For every 0<q≤1/3 and natural n≥2, let d_n=q−q^n and m_n=(4q−2q^n−1)/q². Then d_n∈C(A) iff m_n≤0 or every iterate of itineraryStep(q) at m_n is in [0,1]. Equivalently for positive m_n, require m_n≤1 and no rejection, including an infinite itinerary. This answers the map clause of the published Problem 10.2 for every n≥3 and q∈(q₃,69/250); n=2 uses exactly the exceptional-set argument in Theorem 8.4.")),
                    Paragraph(Text("Every d_n passes the side test. When d_n≤h the central test is automatic, precisely m_n≤0. Otherwise the central test requires 2(d_n−h)/q∈K, so the scaling identity K=qM_q gives exactly m_n∈M_q. The itinerary theorem completes both directions. The result determines the set of real parameters by the stated mathematical map."))),
                DescribeRole.Theorem))));
}
