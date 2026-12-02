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
            Paragraph(Text("Choose real amplitudes a,b with a≥0, b≥0 and b≤2a. A unit direction is a real pair (x,y) with x²+y²=1. Put f(z)=(a+bz)²/2 and read the pair (f(x),f(y)). The distance d between two inputs is the larger absolute coordinate difference of their readings. Let L=ab−b²/2. Let U assert that for every unit (x,y), its distances to (−y,x), (−x,−y) and (y,−x) are all at least L. Let E assert that d((−1,0),(0,−1))=L.")),
            Describe.Lean(DescribeId.Create("quarter-turn-calibration-distance"),
                DeclarationHandle.Create("D5/S3/Geometry/AngularReadouts/QuarterTurnCalibrationDistance.quarter_turn_minimum"),
                H("Sharp separation of quarter-turn alternatives"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("U"), Sp, Land, Sp, F.Id("E")))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("For a quarter turn, the signed coordinate differences are ab(x+y)+e and ab(y−x)−e, with e=b²(x²−y²)/2. Since (x+y)²+(y−x)²=2, one linear factor has absolute value at least one. The error term has absolute value at most b²/2. The triangle inequality gives the first bound. Reversing the pair gives the reverse-quarter-turn bound. For opposite points the differences are 2abx and 2aby. The directions (−1,0) and (0,−1) realize L since b≤2a. At b=0 and at b=2a, the lower bound is zero and this pair has equal readings.")),
                    Paragraph(Text("In the minimal-arc experiment the departure frame fixes the scalar and axial coordinates of a quaternion. Two reference squares determine the transverse reference line, leaving four possible signs for the two transverse axes. Prepare the same known unit pilot (a,a,b,b)/√2 twice, with a²+b²=1. The native address rows (1,1,1,1)/2 and (1,1,1,−1)/2 have orthogonal transverse restrictions and equal axial restrictions. The four possible readout pairs are the squared-affine readings of a unit-circle point and its successive quarter turns. Both preparations use the same unchanged mounting and the same axial amplitude. The four candidates use the reference line fixed by the first calibration. Two separate exact probabilities are measured, one for each address.")),
                    Paragraph(Text("In this symmetric pilot family the choice b/a=(√5−1)/2 gives L=(√5−1)/4. In each coordinate, an absolute error strictly below L/2 leaves the four closed error boxes disjoint. At equality the coordinate midpoint of an attaining pair belongs to both boxes. The frozen critical-line declaration supplies the phase input for the book’s separate prime-sampling experiment. This finite calibration estimate quantifies the ability to identify the mounting for the same geometric pair of paths. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7350143893"))),
                DescribeRole.Theorem))));
}
