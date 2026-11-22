using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.TwistedGround.Orbifold;

internal sealed class NormFourAxisRelativeC2Document : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Actual fixed-source products in the relative C2 subspace of one norm-four axis.",
        H("Relative C2 for a Norm-Four Axis"),
        Blocks(
            Paragraph(Text("Work with lattice data D and a proof that det(D.G) is a unit. Let S be the vacuum "
                + "descendant space of the axis with charge a and complex parameter s. Each state of S is "
                + "included in the fixed lattice sector. Write ρ(u,n) for the integer mode n of the actual "
                + "fixed-source field on the negative twisted parity sector.")),
            Describe.Lean(DescribeId.Create("axis-relative-c2-span"),
                DeclarationHandle.Create(Prefix + "relativeC2"),
                H("Relative subspace of the odd twisted sector"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take the complex span of ρ(u,−2)m over u in S and arbitrary odd "
                    + "twisted states m."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("axis-relative-c2-higher-modes"),
                DeclarationHandle.Create(Prefix + "higher_mode_mem"),
                H("All axis-source products at index at most minus two"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Assume B(a,a) = 4 and s² = 1. Translation preserves S. "
                    + "The derivative identity for ρ(Tu,n) expresses ρ(u,n−1) using the nonzero scalar −n "
                    + "when n ≤ −2. Induction puts all these products in the relative subspace. See "),
                    Ref("D5/S3/VertexAlgebra/TwistedGround/Orbifold/OriginalOrbifoldTranslation.vm_translation"),
                    Text("."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("axis-relative-c2-minus-two-iterate"),
                DeclarationHandle.Create(Prefix + "minus_two_iterate_mem"),
                H("The minus-one mode of a vacuum C2 generator"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Under B(a,a) = 4 and s² = 1, the minus-one mode of the actual fixed "
                    + "product u_(−2)v sends every odd twisted state into relative C2. The fixed-source "
                    + "Borcherds iterate has outer indices −2−i and −3−i for i ≥ 0. Every term therefore "
                    + "lies in the relative subspace. See "),
                    Ref("D5/S3/VertexAlgebra/TwistedGround/Orbifold/OriginalOrbifoldField.fixedParitySlice_borcherds"),
                    Text("."))), DescribeRole.Theorem))));
}
