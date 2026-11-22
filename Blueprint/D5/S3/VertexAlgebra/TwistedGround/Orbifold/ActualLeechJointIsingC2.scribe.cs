using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.TwistedGround.Orbifold;

internal sealed class ActualLeechJointIsingC2Document : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite family spans the odd relative C2 image of each Leech joint highest-weight cyclic span.",
        H("Joint Cyclic Reduction in the Actual Leech Relative Quotient"),
        Blocks(
            Entry("leech-joint-c2-representative", "representative", "Representatives indexed by axis exponents",
                "For an odd twisted vector v, apply the product of XₚⁱYₚʲ to its class, where Xₚ and Yₚ "
                + "are the descended Lₚ(−2) and Lₚ(−1). Choose i in {0, 1, 2} and j in {0, 1} independently "
                + "for each axis p. Commutativity makes the product independent of axis order.",
                DescribeRole.Definition),
            Entry("leech-joint-c2-exponent-count", "exponent_family_count", "Size of the indexing family",
                "The 48 signed axes give 6^48 exponent assignments, hence at most 6^48 distinct classes per v."),
            Entry("leech-joint-c2-negative-word-reduction", "negativeWord_reduce", "Reduction of each negative word",
                "For each axis p, assume Lₚ(0)v = hₚv for hₚ in {0, 1/2, 1/16} and Lₚ(n)v = 0 for n > 0. "
                + "The class of every negative word on v is a scalar multiple of a single representative. "
                + "An outer mode commutes past the other axis factors. At its own factor Lₚ(−2) increments i, "
                + "and Lₚ(−1) either increments j or uses the square relation on v to reset j and increment i "
                + "with its scalar. A third Xₚ factor or a mode at index at most −3 gives zero."),
            Entry("leech-joint-c2-cyclic-image-span", "joint_cyclic_image_span", "Exact span for one joint cyclic vector",
                "Under the same highest-weight hypotheses on v, its joint negative-mode cyclic span maps "
                + "onto the span of the indicated representatives. The reverse inclusion uses the word "
                + "obtained by concatenating the chosen powers for all axes."),
            Paragraph(Text("Passing from one cyclic vector to the whole odd sector uses the separately proved "
                + "finite joint generation theorem. The cofiniteness proof identifies its odd modes with these "
                + "modes through their common assembled frame action.")))));

    private static DocumentBlock Entry(string id, string declaration, string heading, string prose,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(heading), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
