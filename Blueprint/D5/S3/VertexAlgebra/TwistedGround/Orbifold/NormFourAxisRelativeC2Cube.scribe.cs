using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.TwistedGround.Orbifold;

internal sealed class NormFourAxisRelativeC2CubeDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Cube.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The vacuum cubic relation kills three applications of the odd axis mode L(−2) modulo relative C2.",
        H("The Cubic Relation on Odd Relative C2 Classes"),
        Blocks(
            Paragraph(Text("Assume det(D.G) is a unit, B(a,a) = 4, and s² = 1. For the fixed norm-four "
                + "state e, the Virasoro mode L(n) on the odd twisted sector is ρ(e,n+1).")),
            Describe.Lean(DescribeId.Create("axis-vacuum-c2-trivial-action"),
                DeclarationHandle.Create(Prefix + "vacuum_c2_acts_trivially"),
                H("Vacuum C2 sources act trivially by their minus-one mode"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a vacuum descendant u in the ambient vacuum C2 subspace, "
                    + "the class of ρ(u,−1)m is zero for every odd twisted state m. The mode evaluation "
                    + "is linear in the fixed source, so the result for each actual minus-two product "
                    + "extends to their span. See "),
                    Ref("D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2.minus_two_iterate_mem"),
                    Text("."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("axis-relative-c2-cube"),
                DeclarationHandle.Create(Prefix + "axis_cube_mod"),
                H("The cube of L(−2) kills every odd class"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The level-six vacuum null relation puts L(−2)³ applied to the vacuum in "
                        + "vacuum C2. Vacuum creation and associativity modulo vacuum C2 put the left-associated "
                        + "minus-one cube (e_(−1)e)_(−1)e in that subspace. See "),
                        Ref("D5/S3/VertexAlgebra/Lattice/NormFourVacuumNull.level_six_vacuum_null"),
                        Text(" and "), Ref("D5/S3/VertexAlgebra/Lattice/NormFourVacuumC2Algebra"), Text(".")),
                    Paragraph(Text("The minus-one mode of that cube has zero relative class on every odd "
                        + "twisted state. Two applications of the minus-one iterate identity identify its class "
                        + "with that of ρ(e,−1)³m, which is L(−2)³m. See "),
                        Ref("D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Product.minus_one_iterate_mod"),
                        Text("."))),
                DescribeRole.Theorem))));
}
