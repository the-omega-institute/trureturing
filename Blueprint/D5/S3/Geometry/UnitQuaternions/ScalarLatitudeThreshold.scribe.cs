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
                H("Three strictly positive settings from two strict moment minors"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("quadratureLaw"),Open,F.Id("quadratureReading"),Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("For real a,b,c,d assume a>0, ac−b²>0 and ad²−2bcd+c³<(1−a−2c)(ac−b²). Three distinct unit-circle nodes with strictly positive weights of sum one can realize the first two complex moments having real and imaginary parts (1−2(a+c),2(b+d)) and (1−8c,4(d−b)). The first node is fixed at the east point 1.")),
                    Paragraph(Text("The positive two-node real quadrature matches the four stereographic moments. After restoring the circular weights its two points occupy less than total mass one by the last strict inequality. The remaining positive mass goes at 1. The stereographic parametrization keeps the two Gaussian nodes distinct from one another and from the prescribed point."))),
                DescribeRole.Theorem))));
}
