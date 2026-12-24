using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class OrbitFreeBellExclusionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Original site diagonals exclude the central singular Bell chart without a row orbit",
        H("Original site diagonals exclude the central singular Bell chart without a row orbit"), Blocks(
            Describe.Lean(DescribeId.Create("arbitrary-site-frame-has-no-bell-pair"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/OrbitFreeBellExclusion.arbitrary_site_frame_has_no_bell_pair"),
                H("An arbitrary real orthogonal site frame cannot pass the central Bell gate"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In the cyclic rank-three arrowhead chart, the three simultaneous unit diagonals and an arbitrary real orthogonal site frame bound the squared shear by 1/8. Orthogonal-column energy summation forces one and only one row to have zero projection onto the coordinate-sum-zero plane. Its energy identity is a sum of squares that gives the shear cap; the actual rank-two Bell trace inequality instead demands squared shear at least 7/16. Neither a flat frame nor a literal cyclic row orbit is assumed. The theorem does not extract the cyclic arrowhead Grams from the unrestricted Born equations."))), DescribeRole.Theorem))));
}
