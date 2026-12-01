using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.WrappedGyroscope;

internal sealed class TwoSpeedSeparationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/WrappedGyroscope/TwoSpeedSeparation.";
    private static Formula V(string x) => F.Id(x);
    private static Formula Half(Formula x) => new Formula.Fraction(x, D(2));
    private static Formula Minimax() => Seq(
        Call("min", V("S")), Sp, Eq, Sp, Half(Call("dist", Seq(V("u"), Comma, D(0)))));
    private static Formula Antipodes() => Seq(
        V("A"), Sp, Minus, Sp, V("B"), Sp, Eq, Sp, Pi, Comma, Sp,
        Call("min", V("S")), Sp, Eq, Sp, Half(Pi));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which separation between two signed gyroscope readings is guaranteed before their common angular offset is known?",
        H("A two-speed test for coincident gyroscope readings"),
        Blocks(
            Paragraph(Text("Prepare both gyroscopes with the same initial lab pointer, use torque-free transport along the matched waist paths, and undo the arrival boosts in the same final lab. For a unit marker in the waist tangent plane let δ be the signed Levi–Civita angle difference and η the difference of signed turns. The physical calculation gives the relative reading D(g)=δ−gη modulo 2π, where g=Γ−1 is the excess of the Lorentz factor over one. The formal statements start with this affine circular readout. They apply to arbitrary real g, η and gap h, and thus to every pair of physically admissible settings g and g+h. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7313281212")),
            Paragraph(Text("Use the shortest-arc metric on the circle of circumference 2π. Write A=D(g), B=D(g+h), u=hη modulo 2π, and S for the set of possible values of max(dist(A,0),dist(B,0)) as the offset δ ranges over all real angles. A zero reading represents coincidence of the two routes at that setting.")),
            Describe.Lean(
                DescribeId.Create("minimax"), DeclarationHandle.Create(Prefix+"two_speed_minimax"),
                H("Half the wrapped change is the sharp guarantee"),
                StatementSource.FromAuthor(Disp(Minimax())), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Subtracting the two signed readings cancels both the initial offset and the starting setting, giving A−B=u. Their two distances from coincidence sum to at least dist(u,0) by the triangle inequality. For sharpness choose a representative r of u in (−π,π] and set δ=gη+r/2. Then A and B are the angles r/2 and −r/2 and have equal distance |r|/2 from zero. This also covers repeated readings, full windings and the tie between semicircles.")),
                    Paragraph(Text("For example, if hη=3π/2, the shortest representative is −π/2 and the largest guaranteed reading is π/4. The minimizing offset gives the signed readings −π/4 and π/4. The attainment concerns unrestricted angular offsets. An individual pair of paths has its own geometrically fixed δ."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("antipodes"), DeclarationHandle.Create(Prefix+"odd_quarter_turn_antipodes"),
                H("A Lorentz-factor difference of two forces opposite directions"),
                StatementSource.FromAuthor(Disp(Antipodes())), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take h=2 and let 2η=(2k+1)π for any integer k. Then A−B=π on the circle for every δ, so the distance between the signed readings is π. The first result gives the minimum larger deviation from coincidence as π/2. For η=π/2 and g=1, δ=π gives A=π/2 and B=−π/2. These opposite directions become identical if the detector records an unoriented line.")),
                    Paragraph(Text("The ideal right-corner waist construction has η among ±π/2 and ±3π/2. Each case obeys the odd-quarter-turn hypothesis. This specializes the circular theorem to the directed pointer and ideal bends of the source protocol. For rounded bends one can use the first formula with the actual value of η."))),
                DescribeRole.Theorem))));
}
