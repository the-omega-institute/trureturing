using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Measures.AdjointCantorvalDistance;

internal sealed class ItineraryDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact itinerary criterion for the discrete distance candidates.",
        H("The itinerary of normalized even-gap sums"),
        Blocks(
            Paragraph(Text("Write U and V for the unions of odd and even open gaps, respectively. The evenMissingSums definition is M_q=[0,1]∖(V+V) from Jastrzębski–Marchwicki §8.2. With r=q² and b=q−r, multiplication by q sends the left-left and mixed sums from V=qU ∪ (1−q+qU) to r(U+U) and b+r(U+U), respectively. These are the only branches of U+U contributing on [0,q], and two right summands in V+V exceed 1. Thus m∈M_q iff qm∈K for m∈[0,1], and K⊆[0,q] gives K=qM_q. Rescaling the compact recursion yields M_q=rM_q ∪ (2q−rM_q) ∪ [2q,1−q] ∪ (1−q+rM_q), the recurrence of Lemma 8.3.")),
            Describe.Lean(DescribeId.Create("itinerary-iff"),
                DeclarationHandle.Create("D5/S3/Topology/Measures/AdjointCantorvalDistance/Itinerary.itinerary_iff"),
                H("The mathematical itinerary criterion, including infinite orbits"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Analysis/jastrzebski2026center")),
                Blocks(
                    Paragraph(Text("Theorem 8.4 proves for 0<q≤1/3 and 0<m≤1 that m∈M_q iff its Φ_q orbit never rejects, including infinite orbits. For positive m in the unit interval the map chooses the unique j≥0 with r^(j+1)<m≤r^j and puts μ=m/r^j. The forward branches are (2q−μ)/r on [2q−r,2q) and (μ−1+q)/r on (1−q,1−q+r]. They stay in (0,1].")),
                    Paragraph(Text("The local totalization itineraryStep sends acceptance on [2q,1−q] to the absorbing state 0 and rejection on (r,2q−r) or (1−q+r,1] to the absorbing state 2. It fixes 0 and sends inputs outside [0,1] to 2. For every real m, membership in M_q is equivalent to every iterate lying in [0,1], including the initial point at iterate zero.")),
                    Paragraph(Text("The paper proves the infinite case by the growth of bad-set measure. The independent Lean proof uses closedness and backward approximations in M_q. Membership is preserved by continuation, and the finite accept and reject states have the required memberships. On either continuation branch the inverse map is r^j(2q−ry) or r^j(1−q+ry), so pulling back an approximant multiplies its error by at most r. Starting with 0 in M_q at any terminal iterate gives error at most 1 there. Pulling back k steps gives an actual point of M_q at distance at most r^k from the input, and closedness gives membership."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("candidate-itinerary-iff"),
                DeclarationHandle.Create("D5/S3/Topology/Measures/AdjointCantorvalDistance/Itinerary.candidate_itinerary_iff"),
                H("All discrete distances governed by the paper's map"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Analysis/jastrzebski2026center")),
                Blocks(
                    Paragraph(Text("For every 0<q≤1/3 and natural n≥2, let d_n=q−q^n and m_n=(4q−2q^n−1)/q². Then d_n∈C(A) iff m_n≤0 or every iterate of itineraryStep(q) at m_n is in [0,1]. For positive m_n, this requires m_n≤1 and no rejection, including an infinite itinerary. The m_n≤0 cases recover Theorem 5.5 up to the root q_n of Lemma 5.4. For n=2 and q>q₂, the criterion recovers the published exceptional-set application of Lemma 8.2 and Theorem 8.4. The variable-n reduction gives the map criterion for every n≥3, including the published Problem 10.2 interval (q₃,69/250) and the two positive examples in Remark 6.3.")),
                    Paragraph(Text("The bounded screen of the pinned preprint and companion found no uniform variable-exponent reduction across (q₃,69/250). The companion's finite grid gives decisions for n=3. Publication priority beyond the screened sources remains unverified."
                        + " https://arxiv.org/html/2612.09143v1#S10.Thmtheorem2 · https://cantorvals.piojas.pl/results/problem-10-2/")),
                    Paragraph(Text("Every d_n passes the side test. When d_n≤h the central test is automatic, precisely m_n≤0. Otherwise the central test requires 2(d_n−h)/q∈K, so the scaling identity K=qM_q gives exactly m_n∈M_q. The itinerary theorem completes both directions. The result determines the set of real parameters by the stated mathematical map."))),
                DescribeRole.Theorem))));
}
