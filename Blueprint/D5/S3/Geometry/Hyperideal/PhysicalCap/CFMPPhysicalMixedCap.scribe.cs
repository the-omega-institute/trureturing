using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;
internal sealed class CFMPPhysicalMixedCapDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict ordinary-domain certificate on the physical cap cube",
        H("Strict ordinary-domain certificate on the physical cap cube"),
        Blocks(
            Describe.Lean(DescribeId.Create("physical-positive-cube-certificate"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalMixedCap.physical_box_cosine_ordinary"),
                H("All true edge-angle cosines are strictly inside the ordinary range"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact real corner propagation and the negative Gram determinant ensure that no tuple in the positive cap cube reaches the flat/extended angle boundary. The rational upper owner words are certified in the separate physical winding module."))),
                DescribeRole.Theorem),
            Paragraph(Text("Written geometric consequence (not asserted by the Lean declaration): the physical Luo–Yang cosine has a separately concave nonnegative-threshold square gap in each incident side; increasing the opposite length decreases its cosine. The signed table thus bounds each angle from below everywhere on its upper owner cap.")),
            Paragraph(Text("The negative true vertex-length Gram determinant is separately concave in all six edge variables. On the raw cube from 1 to 3 its 64 corner values are nonnegative and its upper corner has value 512, so positive raw lengths in the cube are ordinary. Choose a single positive lower cutoff near raw length 1, where all angles tend uniformly to zero. The normalized co-volume sum minus twice pi times total owner length has strictly inward-decreasing directions on every boundary face, yielding an interior critical point with all cone angles equal to twice pi.")),
            Paragraph(Text("Equal shared physical face lengths give the original face isometries and circular edge links then give an ordinary hyperbolic metric with totally geodesic boundary. This continuous assembly is written, not formalized here. This certificate does not rule out a uniform physical cap and makes no claim for arbitrary CFMP triangulations.")))));
}
