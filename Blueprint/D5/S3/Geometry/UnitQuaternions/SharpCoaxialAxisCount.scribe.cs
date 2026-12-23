using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class SharpCoaxialAxisCountDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How many fixed lines suffice to distinguish real quaternions by coaxial preparation and observation?",
        H("Five directions suffice and every four directions miss a pair"),
        Blocks(
            Paragraph(Text("Write B(p,n) for the projection of the quaternion-conjugated direction back onto the prepared line, normalized by the squared norm of p and the squared length of its nonzero direction n. The comparison uses signals of the same nonzero norm. Global sign and quaternion conjugation generate the equivalence class visible even to observation along every line.")),
            Describe.Lean(DescribeId.Create("sharp-coaxial-axis-count"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/SharpCoaxialAxisCount.sharp_axis_count"),
                H("Minimum number of fixed noiseless coaxial measurements"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("K"), Open, F.Id("A"), Comma, Sp, F.Id("B"), Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("For any list A of m directions, the law K first classifies a specified five-line design. Use the y and z axes and all three pairwise coordinate bisectors. Two equal-norm signals yield equal readings on these lines exactly when they are related by sign and conjugation. Its second clause concerns every list of at most four nonzero directions. Some equal-norm signals in distinct classes give identical readings on that entire list. This includes the empty list and repeated directions.")),
                    Paragraph(Text("Let H be the difference between the imaginary vectors’ two outer products. Equality of a line reading says that its quadratic measurement on H equals the trace of H times the squared length of the direction. The five lines leave one free coefficient. Taking the yy entry as s gives diagonal entries −s,s,s and off-diagonal entries s,s,0 in xy,xz,yz order. Its determinant is −3s³. A difference of two rank-one outer products has zero determinant, so every coefficient vanishes. The imported CoaxialHurwitzFingerprint theorem already proves this exact five-line classification, selecting the five nonzero indices of its six-entry table. We reuse that result to identify the full equivalence class.")),
                    Paragraph(Text("Pad any list shorter than four with the nonzero x direction. The padded design contains a nonzero test direction even when the original list is empty. Its four readings impose at most four homogeneous linear conditions on six real symmetric coefficients. A two-dimensional subspace of their kernel contains a nonzero singular matrix because its determinant changes sign on antipodal matrices. If the eigenvalue entries at two distinct indices were both nonzero and had the same sign, including when their values coincide, the observed trace equality along any one nonzero direction would force that line to contain both orthogonal eigenvectors. The remaining singular matrices factor as a difference of real vector outer products. Completing the two vectors with real scalar parts gives indistinguishable signals of a common positive norm.")),
                    Paragraph(Text("For example, omit the xy bisector from this design. Imaginary vectors (1,−1,0) and (1,1,0), with the same scalar part, then agree on the four retained lines. Their xy readings differ. The lower bound also follows for abstract real projection magnitudes in dimension three from Dan Edidin, Projections and phase retrieval, Theorem 1.6, DOI 10.1016/j.acha.2015.12.004. The imported five-line classification provides a concrete mounting for the normalized quaternion measurement. The universal obstruction for four lines proves its minimality. Without a common norm, independent nonzero rescaling also preserves that measurement."))),
                DescribeRole.Theorem))));
}
