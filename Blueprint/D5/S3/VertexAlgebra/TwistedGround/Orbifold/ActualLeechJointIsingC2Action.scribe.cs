using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.TwistedGround.Orbifold;

internal sealed class ActualLeechJointIsingC2ActionDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2Action.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The signed Leech axis modes act and commute on the full odd relative C2 quotient.",
        H("The Actual Leech Axis Actions on the Odd Relative Quotient"),
        Blocks(
            Paragraph(Text("For lattice data with det(D.G) a unit, the full odd relative C2 subspace "
                + "allows every fixed lattice source. See "),
                Ref("D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechExtensionC2.relativeOddC2"), Text(".")),
            Entry("leech-joint-c2-fixed-source-preservation", "fixed_mode_preserves_relativeOddC2",
                "Preservation by nonpositive fixed-source modes",
                "Translation puts the image of every fixed-source mode of index at most −2 in full odd "
                + "relative C2. Commuting a nonpositive mode past a minus-two generator gives correction "
                + "terms at indices at most −2, so every such mode preserves the subspace."),
            Entry("leech-joint-c2-axis-inclusion", "axis_relativeC2_le", "From one axis to all fixed sources",
                "For such lattice data, each generating product of the relative C2 subspace of an axis "
                + "is a generating product for full odd relative C2, by inclusion of its source."),
            Entry("leech-joint-c2-odd-mode-identification", "axisMode_on_odd", "Agreement with the assembled frame",
                "For each actual signed Leech axis p, applying its assembled Virasoro mode to (0,v) "
                + "gives (0, Lₚ(n)v), with Lₚ(n) the corresponding fixed-source mode on Leech odd states."),
            Entry("leech-joint-c2-vanishing-modes", "quotientMode_eq_zero", "Vanishing below mode minus two",
                "For each actual Leech axis, n ≤ −3 gives a fixed-source coefficient at most −2. "
                + "The induced endomorphism of the full odd relative quotient is zero."),
            Describe.Lean(DescribeId.Create("leech-joint-c2-commuting-modes"),
                DeclarationHandle.Create(Prefix + "quotientModes_commute"),
                H("Pairwise commutativity of the negative quotient modes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For distinct actual Leech axes, the frame modes already commute "
                    + "on the assembled carrier. On the same axis equal indices commute, while unequal "
                    + "negative indices have a Virasoro commutator proportional to Lₚ(m+n), with m+n ≤ −3 "
                    + "and zero central term. It vanishes upon projection. The distinct-axis input is "),
                    Ref("D5/S3/VertexAlgebra/Lattice/LeechFrame/ActualLeechIsingFrame.axis_modes_commute"),
                    Text("."))), DescribeRole.Theorem),
            Entry("leech-joint-c2-descended-cube", "quotientMode_cube", "Cubic nilpotence on the common quotient",
                "Each actual frame charge has norm four and each sign squares to one. Apply the rank-one "
                + "cubic relation and include that axis relative subspace in the full one. "
                + "The descended Lₚ(−2) cubed is zero."),
            Describe.Lean(DescribeId.Create("leech-joint-c2-highest-weight-square"),
                DeclarationHandle.Create(Prefix + "odd_highest_weight_square"),
                H("Square of the first descendant on the cyclic vector"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For an odd highest-weight vector v of the actual axis p, assume "
                    + "Lₚ(0)v = hv, all positive modes kill v, and h is 0, 1/2, or 1/16. Then "
                    + "Lₚ(−1)²v = c Lₚ(−2)v, with c = 0, 4/3, or 3/4 respectively. "
                    + "At weight zero the first descendant itself vanishes. See "),
                    Ref("D5/S3/VertexAlgebra/TwistedGround/Orbifold/FixedSourceIsingHighestWeight.highest_weight_zero_level_one"),
                    Text(" and "),
                    Ref("D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Cyclic.odd_highest_weight_level_two"),
                    Text("."))), DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string declaration, string heading, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(heading), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
