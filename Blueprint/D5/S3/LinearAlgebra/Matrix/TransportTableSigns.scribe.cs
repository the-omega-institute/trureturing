using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class TransportTableSignsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/LinearAlgebra/Matrix/TransportTableSigns.";
    private static Formula V(string name) => F.Id(name);
    private static Formula Square(Formula value) => Seq(value, Caret, Grp(D(2)));
    private static Formula SquaredTable(string matrix) => Seq(V("Q"), Open, V(matrix), Close);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The detector records Q(A), the nine entrywise squares of a real three-dimensional transport matrix A. If F and G are proper input and output mountings, the observed transport is G⁻¹AF. At heights n=0,1 let Dₙ and Bₙ denote the direct and two-leg transports. Their difference of squared tables is Eₙ(F,G)=Q(G⁻¹BₙF)−Q(G⁻¹DₙF). A vanishing residual at both heights means the two paths produce exactly the same detector readings in the same mounting.",
        H("Squared transport tables in shared endpoint frames"),
        Blocks(
            Describe.Lean(DescribeId.Create("endpoint-signs"), DeclarationHandle.Create(Prefix+"squared_table_iff_endpoint_signs"),
                H("The ambiguity of a single orthogonal table"),
                StatementSource.FromAuthor(Disp(Seq(Forall, Sp, V("A"), Comma, V("B"), Sp, InMacro, Sp, V("O"), Open, D(3), Close, Comma, Sp,
                    SquaredTable("B"), Eq, SquaredTable("A"), Sp, Iff, Sp, Exists, Sp, V("U"), Comma, V("V"), Sp, InMacro, Sp, V("S"), Colon, Sp,
                    V("B"), Eq, V("U"), V("A"), V("V")))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Here S consists of diagonal three-by-three matrices with diagonal entries ±1. For each pair of rows the three entrywise products sum to zero. Their absolute values fix the three products up to a common sign. Two rows with overlapping supports share at least two columns, since one shared nonzero entry cannot have zero dot product. If all three row pairs overlap, a common column makes their signs consistent. Otherwise the unconstrained pair can be assigned the missing relative sign. Each corrected column then agrees up to its independent sign, including when a component vanishes. Omega Unification §3.4.1.1 derives this ambiguity by complementary minors and support rectangles. See https://github.com/the-omega-institute/trureturing-books/blob/291c9ec539229aa9dd8672466da2cb14bff20226/books/omega-unification/en/ch03-s04-poisson-preparations-and-clock-readouts.md#L867.")),
                    Paragraph(Text("For proper rotations the two sign matrices have equal determinant. Negating both in odd dimension makes both proper when necessary. A proper diagonal sign matrix is the identity or the half-turn about one coordinate axis. If the relative twist has square different from the identity, both ends require half-turns."))), DescribeRole.Theorem),
            Paragraph(Text("For the two-height criterion, H comprises the following hypotheses. At each height (Dₙ⁻¹Bₙ)²≠1, Dₙ=MₙSₙ⁻¹ and Bₙ=MₙSₙ, with proper rotations Mₙ and Sₙ. The half-angle matrix Sₙ fixes the first coordinate and acts on its perpendicular plane by the block with rows (cₙ,−zₙ) and (zₙ,cₙ), The block belongs to SO(3), so its tangent row has cₙ²+zₙ²=1. The nondegenerate relative twist forces zₙ≠0. Put R=M₀⁻¹M₁. Every unit tangent vector v satisfies vᵀRv≠0. Its tangent block has rows (1−2(X²+Z²), 2(YZ−sX)) and (2(YZ+sX), 1−2(X²+Y²)). These four relations suffice, in particular for quaternion coordinates (s,X,Y,Z) of R.")),
            Describe.Lean(DescribeId.Create("simultaneous-mounting"), DeclarationHandle.Create(Prefix+"shared_mounting_quaternion_iff"),
                H("The two-height mounting criterion when the tangent-plane quadratic form has no unit zero"),
                StatementSource.FromAuthor(Disp(Seq(V("H"), Sp, Implies, Sp, Open, Open, Exists, Sp, V("F"), Comma, V("G"), Sp, InMacro, Sp,
                    V("SO"), Open, D(3), Close, Colon, Sp, V("E"), Underscore, Grp(D(0)), Open, V("F"), Comma, V("G"), Close, Eq,
                    V("E"), Underscore, Grp(D(1)), Open, V("F"), Comma, V("G"), Close, Eq, D(0), Close, Sp, Iff, Sp,
                    Lvert, D(2), V("s"), V("X"), Rvert, Sp, Le, Sp, Square(V("Y")), Plus, Square(V("Z")), Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Writing H(v)=2vvᵀ−I for the half-turn about a unit axis v, the half-angle factorization gives H(Mₙᵀw)=SₙH(v)Sₙ. Tracing this identity forces 4zₙ²v₁²=0. Thus the input line is tangent and Mₙ sends it to the selected output line. The columns selected from one proper mounting are equal lines or orthogonal. Nonvanishing vᵀRv rules out one equal pair at one endpoint with an orthogonal pair at the other. Two orthogonal tangent directions and their orthogonal images can be completed by cross products to two actual proper frames.")),
                    Paragraph(Text("In tangent coordinates (u,v) and (−v,u), output orthogonality is a binary quadratic. Its discriminant is 4[(Y²+Z²)²−(2sX)²]. A real homogeneous quadratic has a nonzero null direction exactly at nonnegative discriminant, including a double root. A shared mounting exists at equality.")),
                    Paragraph(Text("For a detector illustration take S at each height with (c,z)=(3/5,4/5), M₀=I and M₁ rotating the tangent plane with cosine 7/25 and sine 24/25. The midpoint quaternion (4/5,3/5,0,0) violates the inequality, so every mounting distinguishes at least one height, while the unmounted first-height tables agree. With M₀=M₁=I, the same two half-angle matrices give identical squared tables at both heights in the identity mounting. The nonvanishing condition also covers negative tangent forms. For quaternion (3/5,4/5,0,0) the form equals −7/25 on every unit tangent vector. The observed experiment is described at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7302879263."))), DescribeRole.Theorem),
            Paragraph(Text("For the unrestricted criterion let U denote the same two nondegenerate twists, midpoint factorizations, half-angle blocks and relative tangent-block coordinates. The four parameters s,X,Y,Z are arbitrary real numbers realizing those entries.")),
            Describe.Lean(DescribeId.Create("all-midpoint-angles"), DeclarationHandle.Create(Prefix+"shared_mounting_all_angles_iff"),
                H("Shared mounting for every relative midpoint angle"),
                StatementSource.FromAuthor(Disp(Seq(V("U"), Sp, Implies, Sp, Open, Open, Exists, Sp, V("F"), Comma, V("G"), Sp, InMacro, Sp,
                    V("SO"), Open, D(3), Close, Colon, Sp, V("E"), Underscore, Grp(D(0)), Open, V("F"), Comma, V("G"), Close, Eq,
                    V("E"), Underscore, Grp(D(1)), Open, V("F"), Comma, V("G"), Close, Eq, D(0), Close, Sp, Iff, Sp,
                    Lvert, D(2), V("s"), V("X"), Rvert, Sp, Le, Sp, Square(V("Y")), Plus, Square(V("Z")), Sp, Lor, Sp,
                    Open, D(2), Square(V("s")), Sp, Le, Sp, D(1), Sp, Land, Sp, D(2), Square(V("X")), Sp, Le, Sp, D(1), Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("If a unit tangent vector v satisfies vᵀRv=0, both heights can use the same input line. Its two midpoint images are perpendicular, so their cross product completes an output mounting. If no such direction exists, the same-line versus perpendicular-line exclusions still work at both endpoints. Thus the original discriminant condition and the existence of a zero tangent Rayleigh quotient exhaust the possibilities.")),
                    Paragraph(Text("Orthogonality of the two tangent columns forces either X=0 or s²+X²+Y²+Z²=1. When X=0 the perpendicular-pair inequality always holds. For example, the identity relative rotation has tangent-block parameters (2,0,0,0), whose squared norm is 4. In the unit case the tangent-plane quadratic form has extreme values L=2s²−1 and T=1−2X². Algebraically its binary discriminant is −4LT, while T−L=2(Y²+Z²)≥0. A nonzero real null direction therefore exists exactly when L≤0≤T. The weak inequalities include both endpoint coincidences.")),
                    Paragraph(Text("For the unit quaternion (2/3,2/3,1/3,0) the perpendicular-pair condition fails, but both mixed inequalities hold. In a concrete path pair with first midpoint I, this yields a shared mounting even though the identity mounting distinguishes the second path pair. The registration implements the rational rotation itself and tests the complete two-height observable. See https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7303892861."))), DescribeRole.Theorem))));
}
