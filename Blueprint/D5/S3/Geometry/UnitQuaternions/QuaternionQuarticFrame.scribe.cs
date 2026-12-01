using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class QuaternionQuarticFrameDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The four coordinate axes eⱼ = 1, i, j, k form an orthonormal frame in the real Hamilton quaternions. Left multiplication by a unit quaternion q transports the whole frame. Write T(q) for the sum of the four tensors (qeⱼ)⊗⁴, each with 256 real entries. For any two unit quaternions q and r, let s = conjugate(q)r have coordinates s₀, s₁, s₂, s₃. Write P for their sum of fourth powers and m for their largest absolute value. Set t=s₀². The one-view squared Frobenius distance is A = ‖T(q)−T(r)‖². Mount both inputs on the right by u = (1+2i+2j)/3 and add the second squared tensor distance to obtain B = A + ‖T(qu)−T(ru)‖². Write P′ for the sum of fourth powers of the coordinates of conjugate(u)su. The corresponding squared chord distances are h = 2−2m to the nearest of the eight signed axes and k = 2−2|s₀| to the nearest of the two central signs.",
        H("Distances between fourth tensors of quaternion frames"),
        Blocks(Describe.Lean(DescribeId.Create("quartic-frame-distance"),
            DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/QuaternionQuarticFrame.quartic_frame_law"),
            H("One view detects the eight signed axes and two views detect the central sign"),
            StatementSource.FromAuthor(Disp(Seq(
                Begin, Grp(F.Id("aligned")), F.Id("A"), Amp, Eq, D(8), Open, D(1), Minus, F.Id("P"), Close, Comma, Quad, Sp,
                F.Id("A"), Eq, D(0), Iff, Sp, F.Id("s"), InMacro, Sp, F.Id("Q"), Underscore, D(8), Comma, RowBreak,
                Amp,
                D(6), F.Id("h"), Leq, Sp, F.Id("A"), Leq, Sp, D(1,6), F.Id("h"), Comma, RowBreak,
                F.Id("B"), Amp, Eq, D(8), Open, D(2), Minus, F.Id("P"), Minus, F.Id("P"), Apos, Close, Comma, RowBreak,
                Amp, Frac, Grp(D(8)), Grp(D(9)), Open, D(1), Minus, F.Id("t"), Close, Open, D(1), Plus, D(3,5), F.Id("t"), Close, Leq, Sp, F.Id("B"), Leq, Sp, D(1,6), Open, D(1), Minus, F.Id("t"), Caret, D(2), Close, Minus, Frac, Grp(D(1,6)), Grp(D(3)), Open, D(1), Minus, F.Id("t"), Close, Caret, D(2), Comma, RowBreak,
                Amp, Frac, Grp(D(4)), Grp(D(9)), F.Id("k"), Leq, Sp, F.Id("B"), Leq, Sp, D(3,2), F.Id("k"), Comma, RowBreak,
                F.Id("B"), Amp, Eq, D(0), Iff, Sp, F.Id("r"), Eq, Pm, Sp, F.Id("q"), End, Grp(F.Id("aligned"))))),
            AssessedProvenance.FromRepo(), Blocks(
                Paragraph(Text("Equality T(q)=T(r) holds exactly when s belongs to Q₈ = {±1, ±i, ±j, ±k}. The two-view distance also satisfies B ≥ (8/9)(1−t)(1+35t), and B=0 exactly when r=q or r=−q.")),
                Paragraph(Text("For two fourth tensor powers, their inner product is the fourth power of the dot product of their generating vectors. In the two quaternion frames, these dot products comprise four signed permutations of the coordinates of s. Thus the tensor inner product is 4P. Each tensor has squared norm 4, giving A=8(1−P). On the unit sphere m lies between 1/2 and 1, and m⁴ ≤ P ≤ m² gives both chord estimates.")),
                Paragraph(Text("The relative spin in the mounted view is conjugate(u)su. Its real coordinate stays fixed. Its imaginary coordinates undergo a rotation whose largest absolute matrix entry is 8/9. For a unit direction, the sum of squared projections onto one original axis and one rotated axis is at most 1+8/9. Bound each imaginary fourth sum by its largest squared coordinate times its energy and apply this projection inequality. The two-view expansion then gives B ≥ 8(2−2t²−(17/9)(1−t)²) = (8/9)(1−t)(1+35t), including the case of zero imaginary part. In each view three times the sum of the imaginary fourth powers is at least the square of their total energy, by Cauchy–Schwarz. The exact expression for B therefore gives B ≤ 16(1−t²)−(16/3)(1−t)² ≤ 16(1−t²). Applying the one-view chord estimate to each view yields B ≤ 32k.")),
                Paragraph(Text("For the positive unit normalizations of 745+144i and 756+65i the one-view Frobenius distance is 13680/32761. The squared distance A is its square. The source derivation is at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7324282167."))),
            DescribeRole.Theorem))));
}
