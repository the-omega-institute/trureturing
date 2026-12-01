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
            Paragraph(Text("Fix the source population as follows. For p=3,7,23, choose uniformly from the integer tuples (a,b,c,d) with a²+b²+c²+d²=p² and gcd(a,b,c,d,p)=1. Give these three shells probabilities 754236511551/17682836251648, 385935635950571/1060970175098880 and 629780348455249/1060970175098880, respectively. With z₁=a+bi, z₂=c+di, the Hopf coordinate is W=−2iz₁z₂/p². The shell averages of Re(W⁴) are −512/2187, −66560/823543 and −1277301760/78310985281, evaluated by summing [u⁴−6u²v²+v⁴]/p⁸ for u=2(bc+ad), v=2(bd−ac) over those tuples and dividing by the shell population. Their weighted sum is M=−175392442826/3574557718839. The imaginary moment vanishes by reflection symmetry. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7325103764")),
            Paragraph(Text("The two calibrated paths send W to W and s²W, with s=(180−19i)/181=exp(iθ). The square symmetry leaves the azimuth-dependent part of the projected fourth population moment equal to MR⁴ cos(4φ)/8, where the probe's transverse coordinate is w=R exp(iφ). The two routes therefore give absolute contrast |M sin(4θ)|·|Im(conj(s)⁴w⁴)|/4. Squaring s gives (32039−6840i)/32761. Squaring its conjugate once more gives (C+iB)/D, with B=2·32039·6840=438293520, C=32039²−6840²=979711921 and D=32761²=1073283121. The absolute contrast is consequently (|M|B/(4D²))·|B Re(w⁴)+C Im(w⁴)|.")),
            Paragraph(Text("Apply a native bilateral gate (h,k) to the already formed Hopf pointer, with h,k chosen among the eight positive-real Hurwitz half-units. The same physical probe is pulled back to h̄ n k. Its j and k coordinates supply w in the formula above. The Lean scores use four times each pullback coordinate, so their fourth powers carry a factor of 256. The defined calibration coefficient is therefore |M|B/(4·256·D²). The population interpretation of the following mathematical results assumes this shell law, relative spin, common frame and order of operations. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7325190559")),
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
                    Paragraph(Text("For transverse coordinates u,v the linear relation 19u+180v=0 makes the fourth harmonic vanish. For any two integral transverse row maps, form the two integral plane normals. Their cross product supplies the direction when nonzero. In the parallel and zero-normal cases choose a perpendicular vector in the first coordinate plane, or its first axis if both projected normals vanish. The quartic factors through 19u+180v for all integral u,v. Applying this construction to the two actual gates yields a positive-norm blind direction. Dividing by the norm gives a unit blind direction by homogeneity."))),DescribeRole.Theorem))));
}
