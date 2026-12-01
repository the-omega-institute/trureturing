using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class NativeQuarticMarginDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/UnitQuaternions/NativeQuarticMargin.";
    private static Formula V(string symbol) => F.Id(symbol);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which three native gates guarantee the largest fourth-moment contrast for an arbitrarily oriented probe?",
        H("The best three native settings for an unknown probe orientation"),
        Blocks(
            Paragraph(Text("A gate g=(h,k) consists of two Hurwitz half-units with positive real part and independently signed imaginary components. Pull the pure probe n=(x,y,z) back to h̄ n k, and let w be its j and k coordinates read as one complex number. Write B=438293520, C=979711921 and D=1073283121. In the source calibration the absolute fourth harmonic at this gate is |B Re(w⁴)+C Im(w⁴)|/D. Multiplying by (175392442826/3574557718839)·B/(4D) gives the physical fourth-moment contrast. This nonnegative amplitude uses the measured transverse fourth moment from the calibrated experiment. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7325190559")),
            Paragraph(Text("For a schedule of three gates, P(n) is the largest of its three physical contrasts. Put Q=x²+y²+z² and g₀=535423030043077792576800/1046952471862851297731608003. Let L mean P(n)≥g₀Q² for every real direction, W mean that the three classes are {0,3,9} or {4,5,7}, and U mean that some nonzero direction has P(n)≤g₀Q². Class numbers refer to the ten signed transverse coordinate pairs modulo a quarter turn. In the first family they are represented by −x+iz, −y, −x−iz. In the second they are −x+iy, −z, −x−iy. Within each family the three classes are distinct, so choosing one gate per class gives a unique unordered schedule. Let T count these schedules.")),
            Describe.Lean(DescribeId.Create("optimal-triples"),DeclarationHandle.Create(Prefix+"triple_margin"),
                H("The sharp worst-direction margin and its optimizing schedules"),
                StatementSource.FromAuthor(Disp(Seq(Open,V("L"),Sp,Iff,Sp,V("W"),Close,Sp,Land,Sp,V("U"),Sp,Land,Sp,V("T"),Sp,Eq,Sp,Num(256)))),
                AssessedProvenance.FromRepo(),Blocks(
                    Paragraph(Text("For a conjugate pair, the raw contrast numerators are |BR+CI| and |BR−CI| with R+iI=(x+iy)⁴. The average of their squares is B²R²+C²I². Since C≥B, at least one reaches B(x²+y²)². The axial readout reaches Bz⁴. The larger of (x²+y²)² and z⁴ is at least Q²/4. Swapping y and z proves the other family's floor. The direction (0,1,1) attains equality after normalization in both families.")),
                    Paragraph(Text("Integer Hamilton products at each of the three coordinate axes certify the transverse row pair of every one of the 64 native gates. A quarter turn leaves the fourth power unchanged. For each of the 218 other unordered class triples, one of 16 explicit integer directions gives strictly smaller contrast than the target. Each of the two maximizing families has class multiplicities 4,8,4, giving 128 choices per family. One physical address example uses A=(++−), B=(+−+) and the three gates (A,A),(A,B),(B,B)."))),DescribeRole.Theorem),
            Paragraph(Text("For the next statement write Hₐ(v), Hᵦ(v) for the two unnormalized contrast magnitudes. Their zero sets agree with the zero sets of the physical contrast because the calibration scale is positive. The statement asserts the existence of an integral vector v representing a mounting direction.")),
            Describe.Lean(DescribeId.Create("pair-obstruction"),DeclarationHandle.Create(Prefix+"pair_blind"),
                H("Two native gates always share a blind direction"),
                StatementSource.FromAuthor(Disp(Seq(V("v"),Sp,Neq,Sp,Num(0),Sp,Land,Sp,new Formula.Subscript(V("H"),V("a")),Sp,Eq,Sp,new Formula.Subscript(V("H"),V("b")),Sp,Eq,Sp,Num(0)))),
                AssessedProvenance.FromRepo(),Blocks(
                    Paragraph(Text("For transverse coordinates u,v the linear relation 19u+180v=0 makes the fourth harmonic vanish. For each pair of row classes take the cross product of the two corresponding plane normals. If it vanishes, choose a nonzero integral vector perpendicular to the common normal. Direct integer evaluation certifies nonzero norm and both zero readings for every pair. Dividing by the norm gives a unit blind direction by homogeneity."))),DescribeRole.Theorem))));
}
