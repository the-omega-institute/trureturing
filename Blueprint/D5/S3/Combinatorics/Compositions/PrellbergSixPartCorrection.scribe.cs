using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Compositions;

internal sealed class PrellbergSixPartCorrectionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Compositions/PrellbergSixPartCorrection.";
    private static readonly LibraryNoteRef Prellberg =
        LibraryNoteRef.Create("D5/L/Algebra/prellberg2026positivity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Disjoint correction chains reserve the divisor-three contribution in the five-cut rank census.",
        H("Correction chains for six positive parts"),
        Blocks(
            Describe.Lean(DescribeId.Create("six-part-correction-chains"),
                DeclarationHandle.Create(Owner + "correctionChains"),
                H("Correction chains and their ranks"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For n≥9 and gcd(n,6)=3, let a=n−6. The five weak cuts are "
                        + "nondecreasing integers in [0,a], and their rank is their sum. "
                        + "For each integer s from zero through floor(a/3), the correction chain "
                        + "has n+1 vertices, with successive ranks from 3s through 3s+n.")),
                    Paragraph(Text(
                        "At n=9 the chains start at (0,0,0,0,0) and (0,0,1,1,1). "
                        + "Their incremented coordinates, numbered from zero, are 434343222 and "
                        + "104321043 respectively. For larger admissible totals start at "
                        + "(0,0,s,s,s). Raise the fifth cut to a, the fourth cut to a, "
                        + "the second cut to s, and the first cut to s. Keep the first n+1 "
                        + "vertices of this 2a+1 vertex path. Its third cut remains s, "
                        + "so different anchors give disjoint chains."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("six-part-correction-rank-census"),
                DeclarationHandle.Create(Owner + "correctionPartition"),
                H("Separate the Gaussian rank census"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Prellberg),
                Blocks(Paragraph(Text(
                    "The chains and the cuts outside their image partition the rectangle. "
                    + "The Gaussian polynomial for the rectangle counts every cut by rank. "
                    + "The correction sums q^(3s+j) over the anchors s and offsets 0≤j≤n. "
                    + "Its anchor factor is the divisor-three term in Prellberg’s equation (2). "
                    + "The complementary sum counts the remaining cuts by rank."))),
                DescribeRole.Definition))));
}
