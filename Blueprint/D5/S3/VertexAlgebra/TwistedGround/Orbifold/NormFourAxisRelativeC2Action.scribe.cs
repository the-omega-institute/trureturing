using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.TwistedGround.Orbifold;

internal sealed class NormFourAxisRelativeC2ActionDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Action.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Negative modes of one norm-four axis descend to its odd relative C2 quotient.",
        H("Negative Axis Modes on the Relative Quotient"),
        Blocks(
            Paragraph(Text("Assume det(D.G) is a unit, B(a,a) = 4, and s² = 1. A fixed-source mode ρ(u,p) "
                + "with u an axis vacuum descendant and p ≤ 0 preserves the axis relative C2 subspace. "
                + "Commuting it past a generator ρ(v,−2) leaves terms with outer indices p−2−i ≤ −2 "
                + "and sources still in the vacuum descendant space. See "),
                Ref("D5/S3/VertexAlgebra/TwistedGround/Orbifold/FixedSourceIsing.odd_commutator"), Text(".")),
            Entry("axis-relative-c2-descended-mode", "quotientMode", "Descended Virasoro mode",
                "For n ≤ −1, L(n) is a fixed-source mode at index n+1 ≤ 0. "
                + "It induces an endomorphism that sends the class of m to the class of L(n)m.",
                DescribeRole.Definition),
            Entry("axis-relative-c2-deep-mode-vanishing", "axisMode_zero_mod", "Higher negative modes vanish",
                "For n ≤ −3, the fixed-source index is at most −2, so the class of L(n)m is zero for every m."),
            Entry("axis-relative-c2-commuting-modes", "quotientMode_commute", "The two remaining modes commute",
                "Before projection, the commutator [L(−1), L(−2)] is L(−3). Its class is zero on every input."),
            Entry("axis-relative-c2-descended-cube", "quotientMode_cube", "Cubic nilpotence as an operator",
                "On each representative the cube of the descended mode is the class of L(−2) cubed "
                + "applied to that representative. Surjectivity of the projection gives a zero endomorphism."))));

    private static DocumentBlock Entry(string id, string declaration, string heading, string prose,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(heading), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
