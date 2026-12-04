using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class ScalarLatitudeThresholdDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How many fixed scalar quadratic contrasts can detect an imperfect three-point design?",
        H("Four scalar observations and their two geometric exceptions"),
        Blocks(
            Paragraph(Text("Three distinct unknown points on the circle have positive weights of total mass one. Each point determines the spatial unit direction (k,Re z,Im z)/√(1+k²). A scalar channel measures the mean value of one real symmetric quadratic on these directions at two common phases and subtracts the first reading from the second. Let g be their relative unit phase. A regular design has three equal weights and all three pairwise dot products of the planar unit-circle nodes equal to −1/2.")),
            Describe.Lean(DescribeId.Create("stereo-of-ne-east"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/ScalarLatitudeThreshold.stereo_of_ne_east"),
                H("Stereographic coverage away from the east point"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("z"), Sp, Neq, Sp, F.Id("east"), Sp,
                    Implies, Sp, Exists, Sp, F.Id("t"), Comma, Sp, F.Id("z"), Sp, Eq, Sp,
                    F.Id("stereo"), Open, F.Id("t"), Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("For a node (a,b) on the unit circle away from (1,0), the real coordinate t=b/(1−a) recovers the node as ((t²−1)/(1+t²),2t/(1+t²)). This gives a common coordinate for the non-east nodes in anchored moment designs."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalar-latitude-threshold"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/ScalarLatitudeThreshold.scalar_latitude_threshold"),
                H("The exact channel count for detecting the regular design"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("thresholdLaw"),Open,F.Id("m"),Comma,F.Id("k"),Comma,F.Id("g"),Comma,F.Id("reading"),Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("There exists a menu of m fixed quadratic forms for which zero in every channel forces regularity of every positive three-node design with distinct nodes if and only if m≥4, k≠0, and Im g≠0. An adequate four-channel menu takes the two axial–tangent cross terms, the difference of the two tangent squares and their mixed term. These detect the real and imaginary parts of the first and second circular moments. At a relative half-turn the second harmonic is invisible. At curvature zero the first is invisible. When both phases coincide every difference vanishes.")),
                    Paragraph(Text("To prove the lower bound one needs an attainable nonzero harmonic vector in the kernel of every menu of at most three scalar channels. Prescribe one node at 1 and write t=cot(φ/2) for the other two. Dividing their masses by (1+t²)² turns the four circular constraints into real moments a,b,c,d of orders zero through three. For Δ=ac−b²>0 the two Gaussian nodes bracket the mean b/a. Their forced fourth moment is (ad²−2bcd+c³)/Δ. The residual mass at 1 is positive throughout the box in which all four prescribed circular moment coordinates have absolute value at most one eighth. Scaling a nonzero kernel vector into that box constructs a distinct positive design with zero readings and nonzero harmonic defect.")),
                    Paragraph(Text("The upper bound follows by inverting the planar first- and second-harmonic differences whenever k≠0 and Im g≠0. The mean-projector coordinate formula gives the exact contrast of each quadratic. Regularity then follows from the three-node rigidity of the optimal two-phase measurement."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("anchored-circle-quadrature"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/ScalarLatitudeThreshold.anchored_circle_quadrature"),
                H("The exact image of three positive settings at a prescribed anchor"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("quadratureLaw"),Open,F.Id("quadratureReading"),Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("The target first two complex moments have real and imaginary parts (1−2(a+c),2(b+d)) and (1−8c,4(d−b)). Three distinct unit-circle nodes with positive weights summing to one, with the first fixed at the east point 1, realize them if and only if a>0, Δ=ac−b²>0 and ad²−2bcd+c³<(1−a−2c)Δ.")),
                    Paragraph(Text("The positive two-node real quadrature matches the four stereographic moments. After restoring the circular weights its two points occupy less than total mass one by the last strict inequality. The remaining positive mass goes at 1. For necessity, stereographically pull the two non-anchor nodes back to distinct real numbers x and y. Divide their circular weights by (1+x²)² and (1+y²)² to obtain positive weights u and v. The four readings recover their moments of orders zero through three. Then a=u+v, Δ=uv(x−y)² and the difference between the two sides of the last bound is the east weight times Δ. The third inequality is therefore strict for every such design. The moments determine the monic quadratic of the two real nodes through its two recurrence equations. Its distinct roots determine the two weights from their sum and first moment. Thus all realizations of the same four readings have the same three nodes and weights up to interchanging the non-anchor labels."))),
                DescribeRole.Theorem))));
}
