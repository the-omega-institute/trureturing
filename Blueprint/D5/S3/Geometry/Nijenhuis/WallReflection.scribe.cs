using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Nijenhuis;

internal sealed class WallReflectionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Nijenhuis/WallReflection";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Physical wall reflection and endpoint asymptotics.",
        H("Physical wall reflection and endpoint asymptotics"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("wallreflection-simplewallreflection"),
                DeclarationHandle.Create(Module + ".simpleWallReflection"),
                H("The two physical germs at each admissible simple wall state"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The unique germs at the same wall point, levels and tangential covector lie on opposite sides of physical time. In companion coordinates their projected velocity rays are the positive and negative rays of (1,−a), normalized by any continuous, absolutely homogeneous positive speed on that line. This includes the speed of any smooth positive-definite auxiliary metric. The line is the separated transverse direction and is normal for the Hamiltonian metric. The magnitude of the original dz momentum tends to infinity. The physical clock divided by the cube of the lifted time tends to c(0)/(6a²). On each physical side, the cube of the inward transverse displacement divided by the square of the time distance tends to 9c(0)/(2a²)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("wallreflection-originalwallreflection"),
                DeclarationHandle.Create(Module + ".originalWallReflection"),
                H("Reflection at any ordered wall approach"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Problem 16 of Bolsinov–Konyaev–Matveev, arXiv:2611.39065v1, §4.3, asks about a hit of the lower zero-eigenvalue wall. The monic quintic with c(0)>0 satisfies the growth hypotheses for every fixed real pair of levels. Every such approach has a finite simple endpoint. The centered incoming and unique outgoing germs have the same levels and limiting wall covector, and either choice of the signed wall momentum realizes both germs via the exact integral clock. Their normalized projected velocities are antipodal, and their original normal covectors diverge. The result includes p=0 and requires no simplicity of the vanishing separation polynomial at the tangential root."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("wallreflection-signed-lifts-compatible"),
                DeclarationHandle.Create(Module + ".signed_lifts_compatible"),
                H("Compatibility of the signed lifts"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The canonical change (u,P)↦(−u,−P) identifies opposite lifts around their common wall time. Their physical clocks and inverses agree locally. Their projections agree as original physical germs."))),
                DescribeRole.Theorem))));
}
