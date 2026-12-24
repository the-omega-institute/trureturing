using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Measures;

internal sealed class PlanarAchievementSquareDocument : IScribeDocumentDefinition
{
    private static Formula V(string name) => F.Id(name);
    private static Formula Implies => Seq(Sp, Rightarrow, Sp);
    private static Formula Par(Formula f) => Seq(Open, f, Close);

    private static Formula Statement()
    {
        var q = V("q");
        var delta = V("delta");
        var a = V("a");
        var r = V("r");
        var near = Call("NearCorners", q, delta, a);
        var radius = Seq(Frac, Grp(Seq(D(1), Minus, delta)), Grp(Seq(D(2), Par(Seq(D(1), Minus, q)))));
        var square = Call("closedBall", Call("center", a), r);
        return new Formula.Aligned([
            Seq(D(0), Lt, q, Lt, D(1), Comma, Sp, D(0), Leq, Sp, delta, Implies),
            Seq(Par(Seq(Forall, Sp, a, Comma, Sp, near, Implies, Call("AbsSummable", a))),
                Sp, Land, Sp),
            Par(Seq(Forall, Sp, r, Comma, Sp, D(0), Leq, Sp, r, Implies,
                Par(Seq(Par(Seq(Forall, Sp, a, Comma, Sp, near, Implies, square, Sp, Subseteq, Sp,
                    Call("achievement", a))), Sp, Leftrightarrow, Sp,
                    Par(Seq(delta, Leq, D(2), q, Minus, D(1), Sp, Land, Sp, r, Leq, Sp, radius))))))
        ]);
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An exact uniform radius for squares centered at half the sum of planar blocks.",
        H("Centered squares in planar achievement sets"),
        Blocks(
            Paragraph(Text("Problem 27 of the achievement-set survey asks for sufficient conditions for nonempty planar interior. Fix invertible planar coordinates and use the sup norm of the coordinate pair. Each block has two vectors, a(n, false) and a(n, true), and the exponents start at zero.")),
            Paragraph(Text("NearCorners(q, δ, a) means that for every n and each of the four sign pairs (s, t), the signed block s a(n, false) + t a(n, true), divided by q^n, is within sup distance δ of (s, t). The two signs can be chosen independently at every index.")),
            Paragraph(Text("AbsSummable(a) means that the sum of the norms over all term indices is finite. The achievement set consists of the actual sums of subseries over arbitrary subsets of those indices. The center is half the total sum. A closed ball in these coordinates is the axis-aligned closed square with the stated radius.")),
            Describe.Lean(DescribeId.Create("uniform-centered-square"),
                DeclarationHandle.Create("D5/S3/Topology/Measures/PlanarAchievementSquare.uniform_centered_square"),
                H("Exact uniform centered radii"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/glabpruswisniowski2025achievement")),
                Blocks(
                    Paragraph(Text("Adding or subtracting two signed block sums recovers twice each individual vector. Each such sum has norm at most (1 + δ) q^n, which gives absolute convergence for every nonnegative error bound.")),
                    Paragraph(Text("Replace each Boolean choice e by the sign 2e − 1. A point x is a Boolean subsum exactly when twice x minus twice the center is the sum of a signed series over the blocks. Grouping the original indexed subseries in pairs preserves its sum by absolute convergence.")),
                    Paragraph(Text("Put R = (1 − δ)/(1 − q). When δ ≤ 2q − 1, every residual of norm at most R lies within R − 1 of the corner with matching coordinate signs, since R ≥ 2. The corresponding normalized signed block lies within δ of that corner. The distance to the block is at most R − 1 + δ = qR, so subtracting it and dividing by q gives the next residual in the same square. The unnormalized residual tends to zero as q^n. The affine relation with Boolean subsums halves the resulting radius. The radius is positive even at δ = 2q − 1, which gives the sufficient condition for interior.")),
                    Paragraph(Text("For a sharp radius bound, take the two axial vectors of length (1 − δ) q^n in each block. Every first coordinate of a signed sum has absolute value at most (1 − δ)/(1 − q). A centered square of any larger radius has an axial point beyond the corresponding Boolean bound.")),
                    Paragraph(Text("Above the threshold take d = min(δ, q). Because δ ≥ 0 and q > 0, we have 0 ≤ d ≤ δ, and 2q − 1 < d < 1 follows from δ > 2q − 1 and q < 1. Take the two axial vectors of length 1 + d in the first block and length (1 − d) q^n at each later index n. Their normalized errors are d. The first coordinate of the signed tail has magnitude at most q(1 − d)/(1 − q), strictly less than the first coordinate magnitude 1 + d of the head. Thus no signed choice gives zero and the Boolean set misses its center.")),
                    Paragraph(Text("At q = 1/2 and δ = 0, the largest guaranteed radius is 1. For 0 < q < 1/2 the axial example with d = 0 misses its center even at δ = 0. The threshold for interior anywhere and the shared-digit geometric classification of Problem 28 remain open here."))),
                DescribeRole.Theorem))));
}
