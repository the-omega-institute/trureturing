using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Incidence;

internal sealed class SignedK4DivergenceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The signed K4 divergence bound is sharp, with complete classification of the edge configurations and their permitted outputs.",
        H("Sharp signed K4 divergence"),
        Blocks(
            Paragraph(Text("Index the six edges by 01, 02, 03, 12, 13, 23. A positive coefficient directs an edge from its smaller endpoint to its larger endpoint; a negative coefficient reverses that direction. For a ternary integer edge row a, D is incoming minus outgoing mass, obtained from the existing integer signedIncidence matrix. For an arbitrary four-entry integer row r with entries -3, 0, 3, set X=r-D. Write wt for support size. No zero-sum condition on r is assumed.")),
            Describe.Lean(DescribeId.Create("signed-k4-divergence"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Incidence/SignedK4Divergence.signed_k4_divergence"),
                H("The bound and its exact equality cases"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The theorem proves wt(a)+sum_v |X(v)| >= 3*[a != 0]+wt(r), together with an if-and-only-if equality classification. The empty row requires r=0. For a single edge, each endpoint independently has output zero or three times its divergence, and both other outputs vanish. A directed triangle requires D=r=0. A transitive triangle has D=2*(delta_t-delta_s) and r=3*(delta_t-delta_s) for distinct source s and sink t. The diamond has five edges, D=3*(delta_t-delta_s), and r=D, hence X=0. The triangle predicate requires exactly three supported edges and an isolated fourth vertex. The diamond conditions force the three directed source-to-sink paths, including the direct edge.")),
                    Paragraph(Text("At a vertex with divergence d, |r-d|-[r != 0] is at least min(|d|,2-|d|); its equality conditions distinguish |d|=0,1,2,3. The edge geometry supplies wt(a)+sum_v min(|D(v)|,2-|D(v)|) >= 3*[a != 0] and its exact geometric equality shapes. Only this geometric step uses a kernel-reduced check of the 3^6 edge assignments. The vertex estimate is proved once, and nonnegative vertex gaps are summed. The proof does not enumerate the 3^4 output rows for each edge assignment, and uses no native decision axiom."))),
                DescribeRole.Theorem),
            Paragraph(Text("Application scope: in the Hong-Wu-Xia Q9 all-four-core reduction, a fixed core triangle has four outside coordinates and six outside edges. After identifying these coordinates with vertices 0,1,2,3 and adopting the incidence orientation above, the outside coefficients give a, the mixed projection gives X, and the upper-layer equations give r=X+D in {-3,0,3}^4. The theorem makes the local slack wt(a)+sum_v|X(v)|-3*[a != 0]-wt(r) nonnegative and determines every zero-slack row. It is the local input to the h=8 support-pattern arguments for N<=8 in the 4+4 pattern and exclusion of N=10 in the 4+2+2 pattern. Those exclusions also require the projection identities, global weight and cancellation budgets, and core cocycle equations; this module proves the local inequality and equality classification, and does not formalize those additional hypotheses or settle the full Q9 question.")))));
}
