using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class ThreePhaseLatitudeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which part of a symmetric quadratic form does a third-turn scan of a small circle retain?",
        H("The trace and axial coefficient seen by a small-circle scan"),
        Blocks(
            Paragraph(Text("Choose an orthonormal frame with the observation axis first. A real symmetric form Q has axial coefficient A and trace T in this frame. At signed curvature k and phase t the unit vector is (k, cos t, sin t) divided by the square root of 1+k². Write M(Q,k,t) for the mean of the three values of Q at phases t, t+2π/3 and t−2π/3. Define C(Q,k)=(T+(2k²−1)A)/(2(1+k²)).")),
            Describe.Lean(DescribeId.Create("three-phase-latitude-mean"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/ThreePhaseLatitude.three_phase_latitude_mean"),
                H("Three samples determine the exact mean and the same-trace collision criterion"),
                StatementSource.FromAuthor(Disp(Seq(
                    F.Id("M"),Open,F.Id("Q"),Comma,F.Id("k"),Comma,F.Id("t"),Close,Sp,Eq,Sp,
                    F.Id("C"),Open,F.Id("Q"),Comma,F.Id("k"),Close,Sp,Land,Sp,F.Id("E"),Open,F.Id("Q"),Comma,F.Id("k"),Comma,F.Id("t"),Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Here E(Q,k,t) states that for every real symmetric form P of the same trace as Q and every phase u, M(Q,k,t)=M(P,k,u) if and only if 2k²=1 or the axial coefficients of P and Q agree. The two scans can start at different phases.")),
                    Paragraph(Text("Expanding the three samples cancels both mixed axial terms and the mixed tangent term. The squared cosines and squared sines each sum to three halves. The axial square remains unchanged. At k=5 this gives (T+49A)/52, while at 2k²=1 it gives T/3. For the forms with diagonal entries (1,0,0) and (0,1,0), curvature five gives 25/26 and 1/52 respectively."))),
                DescribeRole.Theorem))));
}
