using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.CyclicSeamGrid;

internal sealed class SquareGridFourDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Topology/CyclicSeamGrid/SquareGridFour.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Reflection and identity gluing on a four by four square grid distinguish return periods and coherent face signs.",
        H("The four by four torus and Klein seam grids"),
        Blocks(
            Paragraph(Text("The grid consists of the sixteen pairs (u,v), with u a residue modulo four and v a row from zero to three. The vertical step is the cyclic seam step, with seam either identity or negation. The horizontal step adds one to u.")),
            Paragraph(Text("The full-height and period-count results of Monodromy give eight fixed points and eight exact period-two points for the reflected seam. The four two-element orbits pair residues one and three at each row. For example at (0,0), R followed by H gives (1,0), while H followed by R gives (3,0). The identity seam fixes all sixteen points.")),
            Paragraph(Text("Horizontal edges have their positive direction from (u,v) to (u+1,v). Vertical edges go from (u,v) to its vertical successor. A face at (u,v) follows the lower horizontal edge, the right vertical edge, the upper horizontal edge, and the left vertical edge. At a reflected top seam, the upper horizontal edge starts at (-u-1,0) and is traversed positively. Everywhere else it is traversed negatively.")),
            Paragraph(Text("The sixteen indexed faces have four distinct corners apiece. The unordered endpoint pairs give thirty-two different edges, each with two incident faces, and every vertex occurs as a lower corner. The Euler count of these two finite grids is zero.")),
            Describe.Lean(DescribeId.Create("square-grid-coherent-face-signs"),
                DeclarationHandle.Create(Owner + "coherent4_iff"),
                H("Coherent face signs exist exactly for the identity seam"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A coherent choice assigns a Boolean sign to each face such that effective directions on any shared edge from distinct faces are opposite. The theorem states for any choice of seam and face signs that coherence is equivalent to the seam being identity and every face sign equalling the sign at (0,0). Ordinary horizontal and nonseam vertical incidences compel all signs to agree. Reflection gives a shared top edge traversed positively by both faces, contradicting that agreement. For identity gluing, every shared edge has opposite directions before assigning signs, so either constant assignment is coherent. Consequently there are exactly two coherent assignments for the identity seam and zero for the reflection seam."))),
                DescribeRole.Theorem),
            Paragraph(Text("The incidence statement is a finite combinatorial certificate. A manifold realization requires vertex-link and realization theorems in addition to these edge and face conditions.")))));
}
