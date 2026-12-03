using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class TetrahedralMirrorVarianceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Let a,n be triples of coordinate indeterminates. For each of the three cyclic shifts and four even sign changes of n, form the signed overlap p with a. Write Δ for the sum over these twelve controls minus the sum after interchanging the first two coordinates of n. Put N=(∑aᵢ²)(∑nᵢ²), D(x)=(x₁²−x₂²)(x₁²−x₃²)(x₂²−x₃²), and F=D(a)D(n). For independent offset K, bias B and gain C, let ℓ(p)=K−(B+C p²)². Denote the changes in the sums of p⁶ and p⁸ by G₆ and G₈. Write V for the change in the sum of ℓ².",
        H("The variance of a reflected tetrahedral line mount"),
        Blocks(Describe.Lean(DescribeId.Create("mirror-variance"),
            DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/TetrahedralMirrorVariance.mirror_variance_law"),
            H("Alternating moments, loss variance and directional slack"),
            StatementSource.FromAuthor(Disp(Seq(Begin, Grp(F.Id("aligned")),
                F.Id("G"), Underscore, D(6), Amp, Eq, D(6,0), F.Id("F"), Comma, Quad, Sp,
                F.Id("G"), Underscore, D(8), Eq, D(1,1,2), F.Id("N"), F.Id("F"), Comma, RowBreak,
                F.Id("V"), Amp, Eq, F.Id("C"), Caret, D(3), Open, D(2,4,0), F.Id("B"), Plus, D(1,1,2), F.Id("C"), F.Id("N"), Close, F.Id("F"),
                End, Grp(F.Id("aligned"))))),
            AssessedProvenance.FromRepo(), Blocks(
                Paragraph(Text("The uniform mean of the loss is the same for the two mounts. Consequently Δ∑ℓ² divided by twelve is the difference of their variances. The theorem computes all twelve original and reflected overlaps and certifies equality of the coefficients of the normalized signed integer polynomials. One channel gives each alternating moment, one the unchanged sum of losses, one the squared-loss difference, and one the directional bound’s polynomial certificate.")),
                Paragraph(Text("To read a rational half-angle parameter h=u/v on nonzero rays, put K=(vN)², B=(v−2u)N and C=2u. Dividing ℓ by (vN)² gives the projective loss 1−(1−2h+2hp²/N)². For normalized directions the variance difference is therefore (2h)³(20−64h/3)D(n)D(a). It vanishes at h=15/16 for every pair of directions.")),
                Paragraph(Text("For the sharp directional bound, write the three squared coordinates as x+z,y+z,z with x,y,z≥0. Put S=x+y and H=S+3z. The fifth coefficient identity expresses 4(H⁶−108D²) as (S²−3(x−y)²)²(S²+12xy)+12z(H⁵+H⁴S+H³S²+H²S³+HS⁴+S⁵). This is nonnegative. At z=0 and (x−y)/S=1/√3 the slack vanishes. Taking both directions at such mounts gives the largest |D(n)D(a)|, namely 1/108 for unit directions.")),
                Paragraph(Text("The same physical path pair has h=361/32761. Its coordinate axis gives the same loss histogram after reflection. Rotating both transports together sends the axis to (2,3,6)/7. For the line represented by (1,2,3), the variance difference then equals 322287017419699200/948669370993939188391063. The normalization and exact example are derived at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7328422647."))),
            DescribeRole.Theorem))));
}
