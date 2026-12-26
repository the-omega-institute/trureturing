using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;
internal sealed class CFMPGlobalAngleSupportDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact global owner-angle support", H("Exact global owner-angle support"), Blocks(
            Describe.Lean(DescribeId.Create("local-support-exact"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPGlobalAngleSupport.local_support_exact"),
                H("Exact tetrahedron fractional angle support"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every signed six-edge objective, the unit-vertex-budget tetrahedron angle body has its support attained by one of the fourteen explicit packets. The upper bound uses a constructive nonnegative four-vertex price certificate, not an assumed extremal description of the angle polytope."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-owner-support-exact"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPGlobalAngleSupport.actual_owner_support_exact"),
                H("Exact support on literal face-pairing cone-angle owners"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The protected actual pairing quotient P and angle aggregation M, with local vertex budgets Q, give the exact global support as a sum of tetrahedron packet supports. Every edge occurrence is retained even when several slots have the same owner. The bound is attained by an allowed actual angle allocation."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-degree-seven-angle-box"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPGlobalAngleSupport.actual_degree_seven_angle_box"),
                H("Uniform strict angle allocation around the full-turn target"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any finite actual face pairing with all occurrence degrees at least seven, every target within one third of the vertex cap about twice the cap is realized by strictly positive occurrence angles and strictly feasible local vertex budgets. Equal sharing uses the inherited occurrence degree and the protected owner sum. This is a global combinatorial angle allocation result; the extended co-volume projection and genuine nonflat metric realization are separate mathematical questions."))),
                DescribeRole.Theorem))));
}
