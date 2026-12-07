using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.AngularReadouts;

internal sealed class QuarterTurnCalibrationDistanceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How far apart do two squared-affine coordinate readings keep the four quarter-turn images of a unit point?",
        H("A sharp distance for two calibration readings"),
        Blocks(
            Paragraph(Text("Choose real amplitudes a,b with 0≤b≤2a. These two inequalities imply a≥0. A unit direction is a real pair (x,y) with x²+y²=1. Put f(z)=(a+bz)²/2 and read the pair (f(x),f(y)). The distance d between two inputs is the larger absolute coordinate difference of their readings. Let L=ab−b²/2. Let U assert that for every unit (x,y), its distances to (−y,x), (−x,−y) and (y,−x) are all at least L. Let E assert that d((−1,0),(0,−1))=L.")),
            Describe.Lean(DescribeId.Create("quarter-turn-calibration-distance"),
                DeclarationHandle.Create("D5/S3/Geometry/AngularReadouts/QuarterTurnCalibrationDistance.quarter_turn_minimum"),
                H("Sharp separation of quarter-turn alternatives"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("U"), Sp, Land, Sp, F.Id("E")))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("For a quarter turn, the signed coordinate differences are ab(x+y)+e and ab(y−x)−e, with e=b²(x²−y²)/2. Since (x+y)²+(y−x)²=2, one linear factor has absolute value at least one. The error term has absolute value at most b²/2. The triangle inequality gives the first bound. Reversing the pair gives the reverse-quarter-turn bound. For opposite points the differences are 2abx and 2aby. The directions (−1,0) and (0,−1) realize L since b≤2a. At b=0 and at b=2a, the lower bound is zero and this pair has equal readings.")),
                    Paragraph(Text("For the minimal-arc application, a mounting fixes the scalar and axial coordinates and acts by an unknown orthogonal matrix M on the two transverse body axes j,k. Both transverse handednesses are allowed. Prepare the unit body reference j. Write Mj=u=(c,d). The native scalar-square rows (0,0,1,0) and (1,1,1,1)/2 on that reference give U=c² and V=(c+d)²/4. Its unit norm gives d²=1−U and cd=(4V−1)/2. Thus these exact readings determine the projector uuᵀ even on a coordinate axis. The possible columns of M are (σu,τJu), where J is a quarter turn in the laboratory plane and σ,τ are independent signs. Fixing a handedness would retain only two mountings.")),
                    Paragraph(Text("Prepare the pilot (a,a,b,b)/√2 in the body coordinates (1,i,j,k), with a²+b²=1. Its transverse input has equal components along the two body axes. Under a candidate mounting its transverse component equals b(σu+τJu)/√2. For b>0 the four possible unit directions are (σu+τJu)/√2. At b=0 the transverse component is zero and all four labelled readout pairs equal (1/2,1/2). The four directions form a square, since a quarter turn sends the sign pair (σ,τ) to (−τ,σ). Now expose two independently prepared copies at the labelled native rows (1,1,1,1)/2 and (1,1,1,−1)/2, using the same physical mounting. For a transverse unit direction v, put x=(v₁+v₂)/√2 and y=(v₁−v₂)/√2. This orthogonal change of coordinates carries the square to another square. The two scalar amplitudes are (a+bx)/√2 and (a+by)/√2. Their squares realize exactly the readouts in the theorem.")),
                    Paragraph(Text("In this symmetric pilot family the choice b/a=(√5−1)/2 gives L=(√5−1)/4. In each coordinate, an absolute error strictly below L/2 leaves the four closed error boxes disjoint. At equality the coordinate midpoint of an attaining pair belongs to both boxes. In the book’s separate prime-phase experiment, module D5.S3.Zeros.GRH exports the frozen root declaration riemannHypothesis. It supplies Re(ρ)=1/2 for a nontrivial zero ρ=1/2+iγ, which gives normalized prime-power phases exp(ikγ log p) in the stated angular convention. The finite distance proof uses real unit-circle coordinates."))),
                DescribeRole.Theorem))));
}
