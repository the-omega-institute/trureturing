using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.Quandles;

internal sealed class TaFreeQuandleQuotientsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGroups/ta2026mediallatinquandles");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two named order-81 quandles in Ta Remark 6.3 are quotients of every free commutative quandle of finite rank at least four.",
        H("Ta’s two order-81 free-quandle quotients"),
        Blocks(
            Node("C1", "The first coordinate carrier",
                "C1 is the product of four copies of ZMod 3.", DescribeRole.Definition),
            Node("C3", "The third coordinate carrier",
                "C3 is the product ZMod 3 × ZMod 3 × ZMod 9.", DescribeRole.Definition),
            Node("op1", "The D(1) operation",
                "On C1, form the loop product by adding the coordinates and adding "
                + "(x₂y₃ − x₃y₂)(x₄ − y₄) to the first coordinate. "
                + "The operation op1(x,y) is the loop product of −x and −y.",
                DescribeRole.Definition),
            Node("op3", "The D(3) operation",
                "On C3, form the loop product by adding the coordinates and adding "
                + "3(x₁y₂ − x₂y₁)(x₃ − y₃) to the third coordinate, using the residue "
                + "representatives for the first two coordinates. "
                + "The operation op3(x,y) is the loop product of 5x and 5y.",
                DescribeRole.Definition),
            Node("medial", "Mediality",
                "An operation is medial when (x*y)*(z*t)=(x*z)*(y*t) for all four inputs.",
                DescribeRole.Definition),
            Node("quandle1", "The first quandle structure",
                "The Quandle instance on C1 uses op1 as its action. Its explicit inverse "
                + "translations solve the three additive coordinates and then the central coordinate.",
                DescribeRole.Definition),
            Node("quandle3", "The third quandle structure",
                "The Quandle instance on C3 uses op3 as its action. Reducing the third "
                + "coordinate modulo three determines the correction in each inverse translation.",
                DescribeRole.Definition),
            Node("commRelation", "The supplied commutativity relations",
                "The presentation adds act(a,b)=act(b,a) for every pair of quandle terms.",
                DescribeRole.Definition),
            Node("Free", "The free commutative quandle",
                "Free X is the existing presented-quandle quotient on generators X with commRelation.",
                DescribeRole.Definition),
            Node("generator", "The generator map",
                "The generator map sends each x in X to the corresponding generator term class.",
                DescribeRole.Definition),
            Node("IsFreeCommutative", "The universal property",
                "The operation on F is commutative. Every assignment of X to any commutative "
                + "quandle extends to a unique action-preserving homomorphism from F.",
                DescribeRole.Definition),
            Node("result", "Both quotient maps exist",
                "For every finite type X of cardinality at least four, Free X with its generator "
                + "map is free among commutative quandles. Both named target operations are "
                + "nonmedial. There is a surjective quandle homomorphism from Free X to C1 "
                + "and a surjective quandle homomorphism from Free X to C3. In D(1), zero "
                + "and the second, third and fourth basis vectors generate the entire carrier. "
                + "In D(3), zero and the three coordinate basis vectors generate the entire "
                + "carrier. In each model, the action at zero recovers the loop product, "
                + "and repetitions of axis generators give the desired coordinates. "
                + "An associator supplies the first coordinate generator of D(1). "
                + "The presentation lift maps any four selected free generators to the selected values.",
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("ta-2026-remark-6-3-free-quandle-quotients"),
                    ResolutionKind.Proved)))));

    private static DocumentBlock Node(string name, string title, string prose, DescribeRole role,
        OpenProblemResolutionClaim? claim = null) =>
        Describe.Lean(
            DescribeId.Create("ta-free-quotient-" + name.ToLowerInvariant()),
            DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(),
            name is "C1" or "C3" or "op1" or "op3" or "medial"
                ? AssessedProvenance.FromLiterature(Source)
                : AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role, claim);
}
