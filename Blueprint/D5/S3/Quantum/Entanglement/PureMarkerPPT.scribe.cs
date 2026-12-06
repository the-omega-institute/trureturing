using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement;

internal sealed class PureMarkerPPTDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Entanglement/PureMarkerPPT.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "When does a surviving path coherence imply entanglement with a clock?",
        H("Pure clock states with a positive record kernel"),
        Blocks(
            Node("joint", "joint", "State after discarding the record", "The clock block at labels i and j is the corresponding record entry times the outer product of the two conditional clock kets. A trace-one record kernel and unit clock kets give a density operator.", DescribeRole.Definition),
            Node("ray", "SameRay", "Coinciding rays", "Two nonzero clock vectors give the same pure state after normalization exactly when one is a nonzero complex multiple of the other.", DescribeRole.Definition),
            Node("mask", "Mask", "Allowed record coherences", "Every nonzero entry of the record kernel must join two paths whose clock vectors define the same ray.", DescribeRole.Definition),
            Node("positive", "joint_positive", "Positivity", "A controlled clock preparation maps each path basis vector to its path label tensored with its clock ket. Congruence of the record kernel by this map gives the joint positive operator.", DescribeRole.Theorem),
            Node("result", "pure_marker_ppt_iff", "Positive partial transpose and separability", "The result holds for any finite path and clock dimensions, a positive record kernel and nonzero conditional vectors. The theorem transposes the path label. Full transposition preserves positivity and converts this to the owner’s clock partial transpose. A path-supported test vector has zero quadratic form on the clock partial transpose. Positivity then forces its entire image to vanish. This makes every two-coordinate minor of the joined clock vectors vanish. Conversely group the paths by clock ray; each group is a positive path block tensored with one pure clock projector. For the radar example all finite-width Gaussian overlaps are nonzero, so any two different occupied rays certify NPT. The Gaussian overlap calculation and the laboratory model are applications of the matrix theorem.", DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string name, string title, string explanation, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), role);
}
