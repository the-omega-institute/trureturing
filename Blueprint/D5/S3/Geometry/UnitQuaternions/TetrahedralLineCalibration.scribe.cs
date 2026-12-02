using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class TetrahedralLineCalibrationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fix an unoriented reference line with unit representative n. Prepare its twelve images under cyclic permutations and even sign changes of the coordinates. Compare each image v with its transport by a relative three-dimensional rotation of angle θ around the unit axis a. Let L be the uniform average of 1−⟨v,Rv⟩², s the sum of the fourth powers of the coordinates of n, and t the corresponding sum for a. Write c(s)=min(8s/9,4(1−s)/3).",
        H("Calibrating a line with twelve tetrahedral preparations"),
        Blocks(Describe.Lean(DescribeId.Create("line-calibration"),
            DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/TetrahedralLineCalibration.line_calibration_law"),
            H("The sharp lower bound and the best mount"),
            StatementSource.FromAuthor(Disp(Seq(Begin, Grp(F.Id("aligned")),
                F.Id("m"), Underscore, D(4), Amp, Eq, F.Id("s"), F.Id("t"), Slash, D(3), Plus, Open, D(1), Minus, F.Id("s"), Close, Open, D(1), Minus, F.Id("t"), Close, Slash, D(2), Comma, RowBreak,
                F.Id("L"), Amp, Geq, Sp, F.Id("c"), Open, F.Id("s"), Close, Sin, Caret, D(2), Open, Theta, Slash, D(2), Close,
                Comma, Quad, Sp, F.Id("c"), Open, F.Id("s"), Close, Leq, Sp, D(8), Slash, D(1,5), End, Grp(F.Id("aligned"))))),
            AssessedProvenance.FromRepo(), Blocks(
                Paragraph(Text("Each of the twelve preparations has a time-ordered pair of native Hurwitz addresses realizing it by actual quaternion conjugations. Rodrigues’ rotation formula gives ⟨v,Rv⟩=cos θ+(1−cos θ)⟨a,v⟩². The mean of ⟨a,v⟩² is 1/3. Expanding the fourth powers gives the displayed m₄, and L equals sin²(θ/2)[8/3−2(1−cos θ)(1/3+m₄)].")),
                Paragraph(Text("The sharp constant for each mount is c(s). At a half turn the body-diagonal axis gives 8s/9, and the coordinate axis gives 4(1−s)/3. The first is smaller for s≤3/5 and the second for s≥3/5. For nonidentity relative rotations, zero loss occurs precisely when both the reference line and the rotation axis are coordinate lines and the angle is a half turn modulo a full turn.")),
                Paragraph(Text("The largest uniform coefficient is 8/15, reached exactly when s=3/5. In the coordinate plane with ordered slope r≥1, that level requires r⁴−3r²+1=0 and gives r=(1+√5)/2. A primitive integer triple cannot give an optimal line: reducing the required equation 5∑xᵢ⁴=3(∑xᵢ²)² modulo 16 forces every coordinate to be even. The proof in fact applies whenever at least one coordinate is odd.")),
                Paragraph(Text("A randomized rational mount reaches the optimal coefficient. Choose a coordinate line with probability 2/5 and the body diagonal with probability 3/5. The measured mean is sin²(θ/2)(8/5+16 cos θ/15), independent of the rotation axis. It equals 8/15 at every half turn. The preparation and transport convention are described at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7327861440."))),
            DescribeRole.Theorem))));
}
