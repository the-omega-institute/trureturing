using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class SiteEquivariantBellExclusionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Orthogonal cyclic site data exclude the central singular Bell chart",
        H("Orthogonal cyclic site data exclude the central singular Bell chart"), Blocks(
            Describe.Lean(DescribeId.Create("cyclic-site-frame-has-no-bell-pair"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/SiteEquivariantBellExclusion.cyclic_site_frame_has_no_bell_pair"),
                H("Actual matched site rows bound the nonflat shear below the Bell gate"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A literal cyclic orbit of orthonormal matched-site rows and unit original-site diagonals force the squared shear to be at most 25/81 throughout the central interval. The exact rank-two Bell trace gate for the same two arrowhead sector Grams would require squared shear at least 7/16. This rules out the stated site-equivariant sector chart without assuming flat kernel coordinates. It does not extract cyclic equivariance from arbitrary Born-flat data or settle unrestricted dimension-six mutually unbiased bases."))), DescribeRole.Theorem))));
}
