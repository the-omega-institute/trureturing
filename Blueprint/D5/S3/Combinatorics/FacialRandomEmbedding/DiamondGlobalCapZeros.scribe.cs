using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbedding;

internal sealed class DiamondGlobalCapZerosDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact collision and root certificate for a diamond cap polynomial",
        H("The exact collision and root certificate for a diamond cap polynomial"), Blocks(
            Describe.Lean(DescribeId.Create("diamond-cap-uniform-total-collapse"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbedding/DiamondGlobalCapZeros.uniform_total_collapse"),
                H("All cap zeros coincide at unit mark tilt"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The ordinary through, even cyclic and odd cyclic inventories agree at unit mark fugacity, and the unique-cap correction cancels. The exact polynomial in cap fugacity is a pure power. The equality concerns the explicit physical transfer polynomial, not an end-to-end derivation from raw graph flags."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-cap-seeded-power"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbedding/DiamondGlobalCapZeros.seeded_power"),
                H("An affine-log fixed point gives an exact cap zero"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Taking the nth power of the exponential correction gives the required affine factor exactly. The seed is recoverable from the candidate point and its logarithm, preventing collisions between distinct seeds. Existence of the global all-root fixed points is a separate analytic argument."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-cap-radial-exclusion"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbedding/DiamondGlobalCapZeros.affine_radial_lower"),
                H("A nonnegative affine correction gives an exact radial exclusion"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a normalized cap root in the closed unit disk, the real part of the affine factor is bounded below by its positive endpoint intercept. This forces an explicit inner exclusion from the normalized root equation, rather than inferring root locations from a numerical plot."))),
                DescribeRole.Theorem))));
}
