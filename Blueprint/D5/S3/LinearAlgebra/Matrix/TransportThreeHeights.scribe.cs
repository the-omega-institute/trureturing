using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class TransportThreeHeightsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/LinearAlgebra/Matrix/TransportThreeHeights.";
    private static Formula V(string name) => F.Id(name);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For three heights n=0,1,2 write Dₙ and Bₙ for the direct and two-leg proper transports. With proper endpoint frames F,G, the observation Eₙ(F,G) is the entrywise square of G⁻¹BₙF minus the entrywise square of G⁻¹DₙF, as a complete 3×3 table. The hypotheses T require (Dₙ⁻¹Bₙ)²≠I at each height, Dₙ=MₙSₙ⁻¹ and Bₙ=MₙSₙ, with Mₙ,Sₙ proper. The half-angle block Sₙ fixes the first coordinate and rotates its tangent plane with rows (cₙ,−zₙ) and (zₙ,cₙ). The unit row and nondegenerate twist imply cₙ²+zₙ²=1 and zₙ≠0. For every distinct pair i,j, writing Rᵢⱼ=Mᵢ⁻¹Mⱼ, assume every unit tangent w satisfies wᵀRᵢⱼw≠0 and Rᵢⱼw differs from both w and −w.",
        H("Three transport heights in shared endpoint frames"),
        Blocks(
            Describe.Lean(DescribeId.Create("three-heights"), DeclarationHandle.Create(Prefix+"three_height_obstruction"),
                H("Three individually admissible pairs can rule out a single shared mounting"),
                StatementSource.FromAuthor(Disp(Seq(V("T"), Sp, Implies, Sp, Neg, Sp, Exists, Sp, V("F"), Comma, V("G"), Sp, InMacro, Sp,
                    V("SO"), Open, D(3), Close, Colon, Sp, Forall, Sp, D(0), Sp, Le, Sp, V("n"), Sp, Le, Sp, D(2), Comma, Sp,
                    V("E"), Underscore, Grp(V("n")), Open, V("F"), Comma, V("G"), Close, Eq, D(0)))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("If all three squared residuals vanished, each height would select a tangent input coordinate axis and an output coordinate axis on its midpoint image line. A three-frame has at most two tangent axes, since three tangent columns would make its first row zero. Two heights therefore select the same tangent input axis w. Distinct output axes would give wᵀRᵢⱼw=0. Equal output axes force Rᵢⱼw to be a signed copy of w. The hypotheses exclude all three alignments.")),
                    Paragraph(Text("Take midpoints I,Q,Q², where the unit quaternion of Q is (59,2,22,0)/63, and use the same relative half-angle block (3/5,4/5) at all heights. Every two-height subset has a working shared pair of frames. The margins in |2sX|≤Y²+Z² are 248/3969 for Q and 5326520/15752961 for Q², with the same values for their inverses. The corresponding tangent quadratic forms are positive, and both relative rotations fix no unit tangent vector. Positivity also excludes a negative copy. A third sample therefore distinguishes the paths in every mounting. The kernel-checked registration constructs all three proper transports and all six ordered pair comparisons. See https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7304153492."))), DescribeRole.Theorem))));
}
