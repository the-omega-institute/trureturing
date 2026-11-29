using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SeymourSharpness;

internal sealed class SeymourSharpnessGapLocationDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Combinatorics/sadhukhan2026locating");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A deficit-sensitive Seymour location bound",
        H("A uniform deficit weights the outdegree radius"),
        Blocks(
            Paragraph(Text("The shrinking-boundary construction comes from Sadhukhan and Sen's Theorem 1.3 and Section 4, arXiv:2606.30588v2. They credit Felix's argument in a related context and the related construction in Proposition 4 of Espuny Díaz, Girão, Granet and Kronenberg. The quantitative extension here is repository-derived and makes no literature novelty claim.")),
            Describe.Lean(DescribeId.Create("gap-location"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/SeymourSharpness/GapLocation.gap_location"),
                H("Every root reaches a global Seymour vertex within a weighted budget"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every universe u, every V:Type u with a Finite V instance, every relation R:V->V->Prop and every natural c, assume two conditions. First, every nonempty set S of vertices has some x:S satisfying Good for the induced relation R_S(a,b)=R(a.val,b.val), with both neighborhoods and the intermediate vertex of every two-edge witness computed inside S. Second, for every x:V that fails Good in the full graph, secondDegree(R,x)+c<=outDegree(R,x). Then for every root v:V there exist w:V and a natural k such that c*k<=outDegree(R,v), Walk(R,k,v,w), and Good(R,w). The walk uses the same original R, has exact length k, and ends at a vertex good in the full graph; its budget uses the original root degree.")),
                    Paragraph(Text("ExactSecond(R,x,z) means z!=x, not R(x,z), and the existence of y with R(x,y) and R(y,z). The first and exact second degrees are the corresponding neighborhood cardinalities, and Good(R,x) means outDegree(R,x)<=secondDegree(R,x). The finite carrier is arbitrary and may be empty, in which case the assertion about each root is vacuous. The walk relation includes length zero. The result includes c=0 and zero outdegree. No orientation, connectivity, minimum-root, composition, balance, positive-c or degree-cutoff condition is imposed.")),
                    Paragraph(Text("For a finite nonempty set T choose a vertex x good in its induced relation. If x is globally bad, let A and B be its full first and exact second neighborhoods, and put P=A outside T and Q=B outside T. The induced first neighborhood has cardinality |A intersect T|. Forgetting subtype membership injects the induced exact second neighborhood into B intersect T. Thus local goodness gives |A intersect T|<=|B intersect T|. Combining this with |B|+c<=|A| gives |Q|+c<=|P|. Global badness also gives the strict inequality |Q|<|P|, including when c=0.")),
                    Paragraph(Text("The outgoing boundary after adjoining P is contained in (old boundary outside P) union Q, and P is contained in the old boundary. Hence its cardinality drops by at least c and also drops strictly. Start with T={v}, whose boundary is contained in the first neighborhood of v. After i enlargements every vertex in T has an actual root walk of some exact length at most i. Adding P extends the required walks by one actual edge. The invariant c*i+|boundary(T)|<=outDegree(R,v) survives every enlargement. Strong induction on boundary cardinality terminates at a globally good local choice. If its existing walk has length k<=i, multiplication by c gives the required budget. Strict descent supplies termination at c=0 without division or a positive-c assumption.")),
                    Paragraph(Text("Taking c=1 and using integral strictness of global badness recovers hereditary_location with its original statement. This conditional quantitative bound does not prove hereditary Seymour existence, ordinary Seymour existence, or Conjectures 1.4 and 1.6 of arXiv:2606.30588v2. In the paper's sharpness family, vertices in blocks with index less than r have deficit one. For r>0 those vertices already rule out the global deficit-three premise, so the family does not supply a general c=3 application."))),
                DescribeRole.Theorem)), []));
}
