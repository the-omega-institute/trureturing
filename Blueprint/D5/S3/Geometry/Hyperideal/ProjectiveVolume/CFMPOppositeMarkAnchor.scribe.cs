using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;
internal sealed class CFMPOppositeMarkAnchorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CFMPOppositeMarkAnchor", H("Anchors of actual opposite-mark components"), Blocks(
            Describe.Lean(DescribeId.Create("marked-pair"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOppositeMarkAnchor.markedPair"),
                H("Actual opposite-mark incidence"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A pair of marked owners is related when the two actual physical opposite slots of a tetrahedron realize those owners."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("actual-component-has-anchor"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOppositeMarkAnchor.actual_component_has_anchor"),
                H("Every covered component has a single-mark anchor"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Under the local opposite-mark condition and entirely unmarked coverage of every unmarked owner, every actual marked occurrence is connected through marked opposite pairs to an occurrence whose opposite owner is unmarked."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-marked-kernel-zero"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOppositeMarkAnchor.actual_marked_kernel_zero"),
                H("Actual joint-kernel injection"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A vector vanishing on the unmarked owners and annihilated by each full marked-cell row is zero if every marked physical occurrence has a nonzero row coefficient. The actual opposite-mark anchors propagate zero through the quotient owner graph."))), DescribeRole.Theorem)
        )));
}
