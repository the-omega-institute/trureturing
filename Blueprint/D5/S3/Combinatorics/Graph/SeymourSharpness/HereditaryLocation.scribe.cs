using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SeymourSharpness;

internal sealed class SeymourSharpnessHereditaryLocationDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Combinatorics/sadhukhan2026locating");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A Seymour vertex within the outdegree radius of every root",
        H("Hereditary Seymour existence gives an outdegree radius"),
        Blocks(
            Paragraph(Text("Sadhukhan and Sen's Theorem 1.3, arXiv:2606.30588v2, is a conditional theorem for arbitrary finite oriented graphs. Its proof is the shrinking-boundary construction in Section 4. The authors credit Felix's argument in a related context and a related shrinking-boundary construction in Proposition 4 of Espuny Díaz, Girão, Granet and Kronenberg. The general proof is Omega.Combinatorics.Graph.SeymourSharpness.hereditary_location; the theorem below directly cites that proof.")),
            Describe.Lean(DescribeId.Create("hereditary-location"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/SeymourSharpness/HereditaryLocation.hereditary_location"),
                H("Every root reaches a global Seymour vertex"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("For every universe u, every V:Type u with a Finite V instance, and every relation R:V->V->Prop, assume that for every nonempty set S of vertices there exists x:S with Good for the induced relation R_S(a,b)=R(a.val,b.val). Both induced neighborhoods are computed entirely in S, including the intermediate vertex of a two-edge walk. Then for every root v:V there exist w:V and a natural k such that k<=outDegree(R,v), Walk(R,k,v,w), and Good(R,w). The endpoint is good in the full original graph, and the walk uses that same R and has exact length k.")),
                    Paragraph(Text("Here ExactSecond(R,x,z) means z!=x, not R(x,z), and the existence of y with R(x,y) and R(y,z). The first and exact second degrees are the respective finite neighborhood cardinalities, and Good(R,x) means outDegree(R,x)<=secondDegree(R,x). Walk includes its length-zero constructor. Thus empty V is vacuous, and the bound includes zero outdegree and zero walks. There is no separate orientation, minimum-root, connectivity, tournament, composition, balance, graph-order or degree-cutoff hypothesis. The hereditary premise already rules out loops and reciprocal edges by its singleton and two-vertex cases; the proof only needs the initial boundary to be contained in the root first neighborhood.")),
                    Paragraph(Text("For a finite nonempty set T, let its outgoing boundary be the vertices outside T receiving an edge from T. Choose a good vertex x of the induced graph on T. If x is globally good, its existing root walk finishes the construction. Otherwise put P=N1_R(x) outside T and Q=N2_R(x) outside T. The induced first neighborhood is exactly N1_R(x) intersect T; induced exact second neighbors inject into N2_R(x) intersect T. Consequently local goodness and global badness give |Q|<|P|. Adjoin P. Every new edge from P to outside T union P ends in Q, so the new boundary is contained in (old boundary outside P) union Q and has strictly smaller cardinality.")),
                    Paragraph(Text("Initialize T={v}, whose boundary is contained in the first neighborhood of v, so its cardinality is at most outDegree(R,v). After i enlargements every vertex in T has an actual R-walk from v of some exact length at most i. Adjoining P extends each newly needed walk by one actual edge. Maintain i+|boundary(T)|<=outDegree(R,v). Strong induction on the boundary cardinality therefore produces the stated endpoint within the original degree budget. At empty boundary a globally bad local choice would force a negative boundary descent, so the local choice is globally good. This is the published conditional degree-radius theorem; it does not discharge the hereditary existence premise or resolve the sharper conjectural radius."))),
                DescribeRole.Theorem)), []));
}
