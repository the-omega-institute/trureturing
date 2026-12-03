using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class HopfBilinearEightDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An unknown unit probe n and an unknown unit pointer p in three-dimensional real space determine the matrix M=npᵀ. Regard both vectors as pure imaginary Hamilton quaternions. Each of the eight sign triples, ordered +++, ++−, +−+, +−−, −++, −+−, −−+, −−−, defines a unit quaternion with real coordinate 1/2 and imaginary coordinates equal to the triple divided by two. Address 8i+j reads the dot product of n with the imaginary part of hᵢ p conjugate(hⱼ). Let L₈ denote the matrix measurement at addresses 3, 23, 40, 42, 49, 54, 61, 62, in that order. The output is Y(n,p). For any real linear map L on 3-by-3 matrices, Separation(L) means distinct outer products of pairs of unit vectors have distinct data.",
        H("Joint recovery of a unit probe and pointer"),
        Blocks(Describe.Lean(DescribeId.Create("joint-native-outer-product"),
            DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/HopfBilinearEight.joint_readout_law"),
            H("Eight native channels achieve the minimum for global joint recovery"),
            StatementSource.FromAuthor(Disp(Seq(Begin, Grp(F.Id("aligned")),
                F.Id("Y"), Open, F.Id("n"), Comma, F.Id("p"), Close, Amp, Eq, F.Id("Y"), Open, F.Id("a"), Comma, F.Id("b"), Close, Iff, Sp, F.Id("n"), F.Id("p"), Caret, Grp(F.Id("T")), Eq, F.Id("a"), F.Id("b"), Caret, Grp(F.Id("T")), Iff, Sp, Open, F.Id("a"), Comma, F.Id("b"), Close, Eq, Pm, Sp, Open, F.Id("n"), Comma, F.Id("p"), Close, Comma, RowBreak,
                F.Id("Separation"), Open, F.Id("L"), Close, Amp, Iff, Sp, Forall, Sp, F.Id("D"), InMacro, Sp, Ker, Sp, F.Id("L"), Comma, Quad, Sp, F.Id("det"), Open, F.Id("D"), Close, Eq, D(0), Implies, Sp, F.Id("D"), Eq, D(0), Comma, RowBreak,
                F.Id("Separation"), Open, F.Id("L"), Close, Amp, Implies, Sp, F.Id("m"), Geq, Sp, D(8), End, Grp(F.Id("aligned"))))),
            AssessedProvenance.FromRepo(), Blocks(
                Paragraph(Text("Here m is the number of real scalar channels. The eight native formulas agree entry by entry with the matrix readout. Their kernel consists exactly of multiples of the matrix with rows (−1,1,1), (1,1,−1), (1,0,1), whose determinant is −4. Every reachable reading has exactly one unit outer product in its fibre. Two such matrices with equal data have a difference in the kernel, and their difference has determinant zero. The nonsingular kernel generator forces the difference to vanish. Unit length then leaves exactly simultaneous reversal of both vectors.")),
                Paragraph(Text("For fewer than eight channels the kernel in the nine-dimensional matrix space contains two independent matrices. A continuous path of combinations joins the first matrix to its negative without crossing zero. Their determinants have opposite signs or are zero, so the kernel contains a nonzero singular matrix D. Express D as the sum of two outer products. Rotate the two left factors and the two right factors by the same planar rotation; the sum is preserved. A quarter-turn interchanges the Frobenius lengths of the two terms. Continuity gives equal positive lengths at some point of the closed quarter-turn, possibly an endpoint. Normalizing the four factors and reversing one sign now expresses D as a positive multiple of the difference of two distinct unit outer products. These produce identical observations.")),
                Paragraph(Text("The same construction proves the singular-kernel criterion at any channel count. For the eight native rows the linear fibre through any solution M₀ is M₀+tK. Enforcing rank one on a reachable fibre identifies the unique unit outer product. Source derivation and an exact rational example appear at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7325631799."))),
            DescribeRole.Theorem))));
}
